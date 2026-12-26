# 孤立点延長、Chow の定理、Lefschetz の因子定理

Lean 4.33.1 で [Left to Solve のホッジ予想](https://lefttosolve.com/p/wp-hodge-conjecture) の座標・チェイン・周期の定義を用いた研究記録。[前回の証明](https://github.com/ogawa-tdu/open-math-agents/tree/244bcf17d07f445ea479b4da152bd93561ff7e29/research/hodge-lelong) に残っていた `IsolatedExtension n` と `Divisor11` を証明した。前回分の解説は ZIP の `Lelong.ja.md` に同梱した。

## 証明した命題

[HRSRamified](src/HRSRamified.lean) の `OMA.HodgeStein.isolated` は、任意の自然数 $n$ に対し、前回定義した `IsolatedExtension n` そのものを証明する。閉集合 $C\subseteq\mathbb C^{n+1}$ が原点を集積点に持ち、原点以外では複素三次元の滑らかな埋め込みチャートを持つとする。このとき原点のある近傍で $C$ は有限個の正則関数の共通零点集合になる。拡大縮小不変性、既約性、連結性はいずれも仮定しない。原点以外にも特異点のある解析集合や一般の例外部分集合を扱う Remmert–Stein 定理はここでの主張の範囲外である。

[HRSMain](src/HRSMain.lean) で次を導いた。

- `surface_of_extension` はコンパクトな連結複素曲面のアフィン錐に上の定理を適用し、頂点での Taylor 係数の斉次化を経て `ProjAlg` を得る。
- `divisor11_via_extension` は滑らかな射影三次元多様体 $Y$ について `Divisor11 hs` を示す。有理コホモロジー類の周期が $(1,1)$ 型なら、その Poincaré 双対は $Y$ に含まれる滑らかな射影曲面の $H_4$ からの押し出しの有理線形包 `flagSpan Y` に入る。ここで使う各曲面は滑らかな超平面切断曲線を持つ。個々の因子の向き付き基本類との同定は主張していない。
- `section_flags` は四次元多様体の滑らかな超平面切断 $Y$ に対し、さらに `diagonal Y 3 2 = flagSpan Y` とチェイン上の `AtDegree Y 3 2` を示す。
- `fourfold_curves` は任意の滑らかな射影四次元多様体 $X$ で `AtDegree X 4 1` を示す。`middle_via_extension` は `AtDegree X 4 2 ↔ Primitive22 hs` を、`fourfold_remaining` は **`Fourfold X ↔ Primitive22 hs ∧ AtDegree X 4 3`** を示す。`k` は有理ホモロジーの次数 $2k$ の半分である。四次元の全次数の結論には原始 $(2,2)$ 類と複素次元 3 の台に関する二つの命題が残る。

## 分岐点を含む射影の証明

1. [HRSRegular](src/HRSRegular.lean) で、原点を囲む球面と $C$ の交わりを核が避け、稠密な点集合で局所的に開になる複素線形射影 $P$ を有限個選ぶ。射影先は $\mathbb C^3$ で、核の共通部分は原点だけになる。
2. [HRSManifoldOpen](src/HRSManifoldOpen.lean) で、球内のコンパクトな切り取りの正則なファイバーを局所的に正則な枝で列挙する。例外集合は、各点を通るある複素直線と、各方向の稠密な平行直線族のそれぞれの上で高々可算になる。
3. [HRSRemovableOne](src/HRSRemovableOne.lean) と [HRSRemovable](src/HRSRemovable.lean) で、可算個の特異点の除去と円周平均を使い、有界正則関数を射影先の球全体に延長する。[HRSSheets](src/HRSSheets.lean) では、ファイバーの点数がある値に等しいかを表す指示関数にこれを適用し、一致の定理から枝の本数 $k$ を固定する。
4. [HRSTuple](src/HRSTuple.lean) で、各線形形式 $L$ について $\prod_j(t-L(z_j))$ の係数を延長する。番号の入れ替えは係数に影響せず、コンパクト性から有界になる。[HRSCluster](src/HRSCluster.lean) では、正則なファイバーの点を並べた組の集積点を一つ選ぶ。全ての $L$ で同じ組を使えるため、異なる枝に由来する値を混ぜた余分な解を排除できる。
5. [HRSRegularDense](src/HRSRegularDense.lean) で元の集合の各点へ正則なファイバーの点を近づけ、[HRSProbes](src/HRSProbes.lean) の高々 $nk+1$ 個の線形形式でファイバーを復元する。[HRSGlue](src/HRSGlue.lean) で全射影の有限個の方程式をまとめて原点を含む近傍を切り出す。

## 別証明と再利用

[Demailly の Remmert–Stein と Chow の議論](https://people.math.harvard.edu/~demarco/Math274/Demailly_ComplexAnalyticDiffGeom.pdf#page=118) を参照した。別経路として、[OpenAI/math の Cone.cuts_high](https://github.com/openai/math/blob/25d68c071b4859f800ddbe07a3d51f37830104d2/lean/OAI/NumberTheory/Transcendence/Geo/An/ChowCuts.lean) とその依存元を含む 30 モジュールを Lean 4.33.1 に移植した。[変更点](OPENAI-NOTICE.md) と [ライセンス](OPENAI-LICENSE) を同梱した。

[HRSChow](src/HRSChow.lean) の `projective_equations` は任意次元の射影空間内のコンパクトな滑らかな複素部分多様体について、十分大きい各次数でアフィン錐全体を有限個の同次数の斉次方程式で切り出す。この経路で `smooth_chow`、`divisor11`、`middle` も得た。孤立点延長の証明では正則逆写像などの補題を再利用したが、錐の斉次方程式の存在を仮定していない。

## 検証

[監査ファイル](src/HRSAudit.lean) が主要な型と公理依存を出力する。[ログ](audit.log) と [ソース・依存先の指紋](stage.log) を収録した。研究用ブランチへの公開であり、Left to Solve での解決認定は受けていない。

ZIP を展開し、Bash、Python 3、Lean 4.33.1 と [固定版 formal-conjectures](https://github.com/google-deepmind/formal-conjectures/tree/9097e2f90e66d2f6244209cb1c07f7120d17ec53) のビルドを用意する。次の手順で空のビルド先に再現できる。

```bash
sha256sum -c SHA256SUMS
export FORMAL_CONJECTURES=/path/to/formal-conjectures
export HODGE_OLEAN_DIR="$(mktemp -d)"
export HODGE_JOBS=2
bash replay.sh HRSAudit
```
