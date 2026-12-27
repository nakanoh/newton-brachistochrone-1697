#!/usr/bin/env python3
# Copyright 2026 Hirofumi Nakano
# Licensed under the Apache License, Version 2.0. See LICENSE.
"""Audit the Newton package. Requires Python 3.10+ and no third-party Python modules.

The default mode rebuilds the package and asks Lean for every source declaration's
type and axiom footprint. --verify-log is an offline consistency check of saved
evidence against the current files, not a replacement for running Lean.
"""

from __future__ import annotations

import argparse
import hashlib
import json
import re
import subprocess
import sys
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
WORK = ROOT / "1697" / "journals" / "newton-brachistochrone-1697"
NS = "Papers.newton_brachistochrone_1697"
PAPERS = WORK.joinpath(*NS.split("."))
LOG = ROOT / "audit_log.txt"
ALLOWED = ("propext", "Classical.choice", "Quot.sound")
BANNED = re.compile(r"\b(?:sorry|admit|native_decide|unsafe|axiom|sorryAx)\b")
DECL = re.compile(
    r"(?m)^[ \t]*(?:@\[[^\n]*?\][ \t]*)*"
    r"(?:(?:public|protected|private|noncomputable|nonrec|partial)\s+)*"
    r"(theorem|lemma|def|abbrev|structure|inductive|opaque|class)\s+([^\s(:{\[]+)"
)
MAIN = re.compile(r'''(?m)^[ \t]*-[ \t]+declaration:[ \t]*["']?([^\s"'#]+)''')


def require(ok: bool, message: str) -> None:
    if not ok:
        raise ValueError(message)


def sha(data: bytes) -> str:
    return hashlib.sha256(data).hexdigest()


def code_only(text: str) -> str:
    """Mask line comments, nested block comments and strings, keeping line breaks."""
    out = list(text)
    depth = i = 0
    while i < len(text):
        if text.startswith("/-", i):
            depth += 1
            out[i:i + 2] = "  "
            i += 2
        elif depth and text.startswith("-/", i):
            depth -= 1
            out[i:i + 2] = "  "
            i += 2
        elif depth:
            if text[i] != "\n":
                out[i] = " "
            i += 1
        elif text.startswith("--", i):
            end = text.find("\n", i)
            if end < 0:
                end = len(text)
            out[i:end] = " " * (end - i)
            i = end
        elif text[i] == '"':
            end = i + 1
            while end < len(text) and text[end] != '"':
                end += 2 if text[end] == "\\" else 1
            require(end < len(text), "unclosed string")
            out[i:end + 1] = re.sub(r"[^\n]", " ", text[i:end + 1])
            i = end + 1
        else:
            i += 1
    require(depth == 0, "unclosed block comment")
    return "".join(out)


def inventory():
    files = sorted(PAPERS.rglob("*.lean"))
    require(bool(files), "no paper modules found")
    require(set(files) == set((WORK / "Papers").rglob("*.lean")),
            "unexpected Lean source outside the paper namespace")
    header = ["Newton 1697 | Lean declaration audit", "Scope: authored paper modules only"]
    for item in ("lean-toolchain", "lakefile.toml", "lake-manifest.json", "formalization.yaml"):
        header.append(f"SHA256 {item} {sha((WORK / item).read_bytes())}")
    modules, names = [], {}
    lines = 0
    for path in files:
        rel = path.relative_to(WORK)
        module = ".".join(rel.with_suffix("").parts)
        modules.append(module)
        data = path.read_bytes()
        text = data.decode("utf-8")
        n = len(text.splitlines())
        lines += n
        for match in BANNED.finditer(text):
            line = text.count("\n", 0, match.start()) + 1
            raise ValueError(f"{rel}:{line}: prohibited token {match.group()!r}")
        header.append(f"MODULE {module} lines={n} forbidden=0 sha256={sha(data)}")
        code = code_only(text)
        # The package uses one full namespace per file, with dotted declaration names.
        spaces = re.findall(r"(?m)^[ \t]*namespace\s+(\S+)", code)
        found = list(DECL.finditer(code))
        require(all(s == NS for s in spaces) and (not found or bool(spaces)),
                f"{rel}: expected namespace {NS}")
        for match in found:
            kind, short = match.groups()
            name = NS + "." + short
            line = code.count("\n", 0, match.start()) + 1
            require(name not in names, f"duplicate declaration {name}")
            names[name] = (kind, rel.as_posix(), line)
    yaml = (WORK / "formalization.yaml").read_text(encoding="utf-8")
    main = MAIN.findall(yaml)
    require(bool(main), "formalization.yaml contains no main result declarations")
    require(len(main) == len(set(main)), "repeated main result declaration")
    for name in main:
        require(name in names, f"main result missing from source inventory: {name}")
        require(names[name][0] in ("theorem", "lemma"), f"expected proved result: {name}")
    proofs = sum(kind in ("theorem", "lemma") for kind, _, _ in names.values())
    header.extend([
        f"TOTAL modules={len(files)} lines={lines} declarations={len(names)} "
        f"proofs={proofs} main_results={len(main)}",
        "Forbidden tokens (including comments and strings): "
        "sorry=0 admit=0 native_decide=0 unsafe=0 axiom=0 sorryAx=0",
        "Permitted axioms: " + ", ".join(ALLOWED),
        "Toolchain: " + (WORK / "lean-toolchain").read_text(encoding="utf-8").strip(),
        "lake build: PASS (exit 0)",
        "lake env lean --stdin --json: PASS (exit 0)",
    ])
    return header, modules, names, set(main)


def run(args: list[str], stdin: str | None = None) -> str:
    proc = subprocess.run(args, cwd=WORK, input=stdin, capture_output=True,
                          encoding="utf-8", errors="replace", check=False)
    if proc.returncode:
        raise ValueError(f"{' '.join(args)} failed (exit {proc.returncode})\n"
                         f"{proc.stdout}\n{proc.stderr}")
    return proc.stdout


def query(modules, names):
    version = (WORK / "lean-toolchain").read_text().strip().split(":v")[-1]
    require(f"version {version}," in run(["lake", "env", "lean", "--version"]),
            "Lean version does not match lean-toolchain")
    run(["lake", "build"])
    commands = [f"import {m}" for m in modules]
    for name in names:
        commands.extend([f"#check @{name}", f"#print axioms {name}"])
    raw = run(["lake", "env", "lean", "--stdin", "--json"], "\n".join(commands) + "\n")
    messages = {}
    for record in raw.splitlines():
        msg = json.loads(record)
        line = msg["pos"]["line"]
        require(msg["severity"] == "information" and line not in messages,
                f"unexpected Lean output at query line {line}: {msg['data']}")
        messages[line] = msg["data"]
    require(set(messages) == set(range(len(modules) + 1, len(commands) + 1)),
            "incomplete or extraneous Lean diagnostics")
    output = []
    for i, name in enumerate(names):
        line = len(modules) + 2 * i + 1
        typ = messages[line]
        require(bool(re.match(r"@?" + re.escape(name) + r"(?:\.\{[^}]*\})?\s*:", typ)),
                f"unexpected #check result for {name}: {typ}")
        # Lean may wrap longer axiom lists even for a three-element footprint.
        output.append(" ".join(messages[line + 1].split()))
    return output


def render(header, names, primary, answers) -> bytes:
    require(len(answers) == len(names), "wrong number of axiom reports")
    lines = header.copy()
    used = set()
    for (name, (kind, path, lineno)), answer in zip(names.items(), answers):
        if answer != f"'{name}' does not depend on any axioms":
            match = re.fullmatch(re.escape(f"'{name}' depends on axioms: ") + r"\[([^\]]+)\]", answer)
            require(match is not None, f"unexpected axiom report for {name}: {answer}")
            symbols = match[1].split(", ")
            require(len(set(symbols)) == len(symbols) and set(symbols).issubset(ALLOWED),
                    f"unapproved axiom report: {answer}")
            used.update(symbols)
        flag = " MAIN" if name in primary else ""
        lines.extend(["", f"BEGIN {kind}{flag} {name} ({path}:{lineno})",
                      f"#check @{name}  [OK]", f"#print axioms {name}", answer])
    lines.extend(["", "Axioms used: " + ", ".join(a for a in ALLOWED if a in used),
                  f"PASS checked={len(names)} axiom_reports={len(answers)} "
                  f"main_results={len(primary)} unexpected_axioms=0"])
    body = ("\n".join(lines) + "\n").encode("utf-8")
    return body + f"Report SHA256 {sha(body)}\n".encode("ascii")


def main() -> None:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--verify-log", action="store_true",
                        help="validate audit_log.txt against current files without running Lean")
    args = parser.parse_args()
    header, modules, names, primary = inventory()
    if args.verify_log:
        stored = LOG.read_bytes()
        answers = [s for s in stored.decode("utf-8").splitlines() if s.startswith("'")]
        require(stored == render(header, names, primary, answers),
                "log, inventory or digest mismatch; rerun the full audit")
        print(f"PASS saved evidence matches {len(modules)} modules and {len(names)} declarations")
        return
    answers = query(modules, names)
    require((header, modules, names, primary) == inventory(), "inputs changed during the build")
    report = render(header, names, primary, answers)
    pending = LOG.with_suffix(".txt.tmp")
    pending.write_bytes(report)
    pending.replace(LOG)
    print(f"PASS lake build and Lean checks for {len(modules)} modules, "
          f"{len(names)} declarations, {len(primary)} main results. Wrote {LOG.name}")


if __name__ == "__main__":
    try:
        main()
    except (ValueError, KeyError, OSError) as exc:
        sys.exit(f"AUDIT FAILED: {exc}")
