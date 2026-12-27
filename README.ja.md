# Newton の最速降下線と冪和問題（1697 年）

**第 I 問の大域的最小性と第 II 問の冪和恒等式・曲線の存在を Lean 4 で証明しました。** 入口は [Main.lean](1697/journals/newton-brachistochrone-1697/Papers/newton_brachistochrone_1697/Main.lean) です。第 I 問の `problemI` と第 II 問の `problemII` を一度に読み込めます。

| 検証項目 | ローカルでの実測結果 | 記録 |
|---|---|---|
| Lean・Mathlib・PaperLib | v4.37.0。依存 11 件のコミットを照合 | [各リビジョン](verification/revisions.txt) |
| 規模 | 9 モジュール、1,325 行、証明済み定理 78 件、定義・構造体 14 件 | [宣言の型と定義本体](verification/statements.txt) |
| ビルド | `lake build`、キャッシュ無効の Lake ビルドともにエラー 0 件 | [Lake](verification/lake-build.txt) |
| 別の出力先での再検証 | 空の出力先に 9 ソースを個別に再コンパイル | [直接コンパイル](verification/direct-build.txt) |
| 禁止トークン | 自作 Lean 全ファイルでコメント・文字列を含め 0 件 | [監査ログ](audit_log.txt) |
| `#check` と `#print axioms` | 主要 36 定理を含む、ソースに明記した 92 宣言すべてで成功 | [宣言別の公理](audit_log.txt) |
| 投稿先の静的検査 | ディレクトリ、メタデータ、ソースオプションが合格 | [check-static](verification/period-static.txt) |
| PaperLib の監査 | 生成分込み 168 宣言が合格。外部の大定理の仮定は 0 件。依存 4,627 モジュールと照合し重複宣言 0 件 | [period_ci audit](verification/period-audit.txt) |
| カーネル再検査 | `leanchecker` で 9 モジュールすべて成功 | [再検査記録](verification/kernel-replay.txt) |

公理の和集合は `propext`、`Classical.choice`、`Quot.sound` のみです。92 は名前を付けた宣言の件数、168 は Lean が生成する宣言を含む件数です。行数はヘッダー、コメント、空行を含みます。重複検査はロードされた宣言に対する検査です。別のリポジトリで同じ数学的内容が証明されているかどうかは、この数字からは判断できません。

## 原典との対応

対象は匿名で掲載された Newton の短報『Acta Eruditorum』1697 年 5 月号 [223 頁](https://archive.org/details/s1id13206640/page/223/mode/1up)・[224 頁](https://archive.org/details/s1id13206640/page/224/mode/1up) です。第 I 問はサイクロイドの相似作図と最速性を扱います。**短報には大域的最小性の解析的証明が省かれています。** ここで使う時刻シフトによる証明は、[Gary Lawlor（1996 年）の法線比較](https://doi.org/10.2307/2975375) に着想を得た現代的な証明です。時刻シフトや絶対連続な運動に対する一意性の議論を Newton 本人に帰属させていません。

第 II 問では、原文の係数条件と、実際に交点を持つ曲線の構成を区別しました。後者は条件を満たす対象が存在することを示す現代的な具体例です。史料、符号規約、関連形式化、主張の範囲は[投稿用の英文 README](1697/journals/newton-brachistochrone-1697/README.md) に記載しています。

## 証明の読み方

共通の名前空間は `Papers.newton_brachistochrone_1697` です。各ファイルは [Papers/newton_brachistochrone_1697](1697/journals/newton-brachistochrone-1697/Papers/newton_brachistochrone_1697) にあります。主要定理 36 件の完全修飾名とファイルは [formalization.yaml](1697/journals/newton-brachistochrone-1697/formalization.yaml) にまとめました。

| ファイル | 行数 | 主要な定理・定義 | 証明した内容 |
|---|---:|---|---|
| Motion.lean | 54 | `Motion`, `ac_nonincreasing` | 許容運動と、ほとんど至る所での微分不等式から端点を比較する補題 |
| Angle.lean | 203 | `existsUnique_angle`, `newton_similarity`, `newton_parameters` | 半角の存在一意性、参照サイクロイド上の点、距離比、半径・時間の決定 |
| Cycloid.lean | 101 | `cycloid_at_rest`, `cycloid_energy`, `cycloidMotion` | 静止出発、エネルギー等式、絶対連続性、到達 |
| Comparison.lean | 173 | `Motion.ae_comparison_identity`, `Motion.comparison_le`, `Motion.time_lower_bound`, `Motion.level_lower_bound` | 平方完成と早着の排除、同高の場合の下限 |
| Rigidity.lean | 123 | `Motion.comparison_nonpos`, `Motion.comparison_zero`, `Motion.unique_cycloid` | 正の時刻シフトの極限、速度の一致、閉区間での軌道の一致 |
| Vertical.lean | 149 | `Motion.depth_bound`, `vertical_optimal`, `not_motion_of_neg_depth` | 鉛直落下の下限・達成、負の深さへの到達不能 |
| Main.lean | 149 | `problemI`, `problemI_left`, `level_optimal`, `origin_optimal`, `has_fastest_iff` | 左右の一意性、境界での達成、全終点の分類 |
| PowerSums.lean | 125 | `newton_power_sum`, `quadratic_power_sums`, `cubic_power_sums`, `quadratic_recurrence`, `cubic_recurrence` | 一般の Newton 恒等式、二次・三次の因数分解と冪和の漸化式 |
| Radial.lean | 248 | `PositiveRadial.intersections`, `PositiveRadial.secant`, `odd_constant_zero`, `problemII` | 正の連続動径、単純閉曲線、交点集合と二次式の根集合の一致、有向・無向の実例 |

### 第 I 問で何を最小化したか

深さを正とし、重力加速度 $g>0$ とします。時間 $D\ge 0$ の許容運動には両座標の `AbsolutelyContinuousOnInterval`、始点と終点、区間全体での非負の深さ、ほとんど至る所での $x'^2+y'^2\le 2gy$ だけを課します。折り返し、停止、鉛直接線、上昇区間も許されます。

正の $X,Y$ に対して $H(s)=X\sin^2s-Y(s-\sin s\cos s)$ の零点を開区間 $(0,\pi)$ で一意に求めます。$R=Y/(2\sin^2s)$、$a=\sqrt{R/g}$、$T=2as$ と定めます。参照半径 $R_0>0$ 上の点は $Q=(R_0/R)(X,Y)$ で、相似比 $AB/AQ=R/R_0$ も証明しています。

早着を仮定したときだけ $e=T-D>0$ と置くと、$\theta=(t+e)/(2a)$ は区間全体で正かつ $\pi$ 未満です。このため $F_e=x+y\cos\theta/\sin\theta-gat$ を分母非零のもとで微分できます。平方完成により $F_e$ は非増加で、端点値 $F_e(D)=ga(T-D)>0$ は $F_e(0)=0$ と矛盾します。

等時間では正の内点を固定してシフトを右からゼロに近づけます。終点からの比較でもう一方の不等式が得られるため、内点で比較関数が恒等的にゼロです。したがって二つの速度誤差がほとんど至る所で消え、絶対連続性と始点の一致から閉区間全体の位置が一致します。

| 終点 | 結論 |
|---|---|
| $X\ne0, Y>0$ | 左側は水平反転を使い、最小時間とその時間を達成する軌道の一意性を証明しました。区間外の関数値には条件を課しません。 |
| $X=0, Y>0$ | $G_e=y/(t+e)-gt/2$ から $Y\le gD^2/2$ が従います。自由落下が $\sqrt{2Y/g}$ で到達します。 |
| $X\ne0, Y=0$ | $s=\pi$、$R=\lvert X\rvert/(2\pi)$ で一弧全体を使います。早着の時間差の半分だけずらすため、終端でも正弦はゼロになりません。 |
| 原点 | 最小時間は 0 です。 |
| $Y<0$ | 到達不能です。 |

鉛直・同高では下限と達成を証明しました。軌道の一意性を主張する定理の範囲は $X\ne0,Y>0$ です。全終点をまとめた `has_fastest_iff` は、最速運動が存在する必要十分条件が $Y\ge0$ であることを示します。

### 第 II 問で何が一定になるか

二次式の根を $u,v$ とし、$Q=-(u+v)$、$R=uv$ とします。この規約では $u^3+v^3=-Q^3+3QR$ です。したがって原文の係数式 $Q^3-3QR$ に対応する定数の符号が反転します。三次式の三乗和は $-Q^3+3QR-3S$ です。三根の場合は重複度を含む代数的恒等式です。任意の三次式に相異なる実交点が三つ存在するとは仮定していません。

幾何的構成では、単位方向 $w$ に対して交点がちょうど $u=r(w)>0$ と $v=-r(-w)<0$ になることを示します。正整数 $k$、$C>0$、$0<b<C/2$ のもとで $r(w)=(C/2+b\operatorname{Re}w)^{1/k}$ は連続かつ正です。無向和はすべての $k$ で $C$、偶数の有向和も $C$ です。奇数では方向を反転すると有向和の符号が変わるため、全方向で一定なら必ずゼロです。対称な動径に対する証明と単位円の例を収録しました。

## 投稿形式と再現方法

投稿単位は [1697/journals/newton-brachistochrone-1697](1697/journals/newton-brachistochrone-1697) の 1 ディレクトリです。雑誌掲載の原典に合わせて `journals` を選びました。ZIP 直下の日本語 README、検証記録、スクリプト、[GitHub Actions](.github/workflows/ci.yml) は単独利用向けです。投稿先の共通ワークフローとは分けています。

[1654 年の先例](https://github.com/google-deepmind/formal-papers-1600s/tree/6b9a3212b00306b8dc7ec2b0d0de5fe36596cbb9/1654/other/pascal-fermat-regle-des-partis-1654) は v4.36.0 です。[新規投稿のガイド](https://github.com/google-deepmind/formal-papers/blob/a83cc06f548cf3e81555fba2de928e8d66fbe8e5/CONTRIBUTING.md) と [時代別 CI](https://github.com/google-deepmind/formal-papers-1600s/blob/6b9a3212b00306b8dc7ec2b0d0de5fe36596cbb9/.github/workflows/ci.yml) を確認し、今回はリリース版 v4.37.0 に統一しました。プロジェクト名はハイフン区切り、モジュール名はアンダースコア区切りです。メタデータは v0.4、コードは [Apache-2.0](LICENSE) です。既存の投稿名に合わせて著者欄を Hirofumi Nakano とし、OpenAI Codex による実装と検査、自己評価であることを記載しました。

### 保存ログだけを検査する場合

展開したディレクトリで Python 3.10 以上を使用します。外部パッケージは不要です。

```bash
python3 scripts/audit.py --verify-log
```

このモードではソース、ツールチェーン、設定、マニフェスト、メタデータのハッシュと宣言一覧、各公理報告、レポートの整合性を調べます。Lean の再実行は次の手順で行います。

### 証明を再検証する場合

Bash、Git、elan、Python 3.11 以上を想定しています。初回は依存ライブラリの取得にネットワークが必要です。ZIP 直下から以下を実行します。

```bash
set -euo pipefail
PAPER=1697/journals/newton-brachistochrone-1697
mapfile -t targets < scripts/mathlib-targets.txt
(
  cd "$PAPER"
  lake resolve-deps
  lake exe mathlib/cache get --repo=leanprover-community/mathlib4 "${targets[@]}"
)
python3 scripts/audit.py
python3 scripts/audit.py --verify-log
(
  cd "$PAPER"
  python3 .lake/packages/PaperLib/scripts/period_ci.py check-static --paper-dir .
  python3 .lake/packages/PaperLib/scripts/period_ci.py audit --paper-dir .
  LEAN_NUM_THREADS=1 lake env leanchecker -v Papers.newton_brachistochrone_1697
)
```

通常実行の [audit.py](scripts/audit.py) は `lake build` 後に各宣言の型と公理を Lean に問い合わせ、全件成功した場合だけ `audit_log.txt` を更新します。禁止語は `sorry`、`admit`、`native_decide`、`unsafe`、`axiom`、`sorryAx` です。監査用の問い合わせは標準入力から渡すので投稿用モジュールには残りません。

## 検証環境と範囲

この環境では Git の HTTPS 証明書検証でエラーが生じたため、各依存を GitHub のソースアーカイブから取得し、記録されたコミット ID が配布マニフェストの全 11 件と一致することを確認しました。ローカル検証のときだけ Lake の依存先を該当ソースに指定しました。ZIP 内のマニフェストは Git 用で、ローカル上書き、依存本体、ビルド済みファイル、原稿画像は含みません。記録では実行環境固有のパスを短縮しました。

GitHub からの新規クローンと、GitHub がホストする Actions の実行は未検証です。同梱ワークフローは YAML と各 Bash ステップの構文を検査しました。投稿先での採否や独立した史料査読は未確定です。push・PR 作成・外部投稿は行っていません。
