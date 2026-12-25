# Fubini–Study 正規座標での内積比較と捻った直線束の大域生成

[主定理](src/HSPMain.lean) は、公式の `SmoothProj n d Y` を使い、[HolLine](src/HKSection.lean) で表した任意の正則直線束 $L$ に対して、十分大きいすべての整数 $q$ で $L\otimes\mathcal O_Y(q)$ が有限個の正則大域切断で生成されることを示す。

```lean
theorem kodaira_global_generation (hs : SmoothProj n d Y) (L : HolLine Y d) :
    ∃ k : ℕ, ∀ q : ℕ, k ≤ q → Generated (twist L (standard hs) q)
```

`Generated` は、有限個の正則切断のうち各点で少なくとも一つが非零になるという定義。正則性は公式の局所持ち上げで判定する。多様体の次元に制限はない。`SmoothPairing`、局所ノルム下界、`RHSLocalization` はすべて証明の中で導かれ、最終定理の仮定には現れない。これは既知の大域生成定理の形式化である。非常に豊富であることやホッジ予想全体の証明は含まない。

## 一つのチャートで大域内積を計算する

有限アトラスの $i$ 番目で、単位分解の成分 $\rho_i$ が正である座標領域を `Active` とする。$i$ から $j$ への座標変換を $T_{ij}$、逆向きの微分を $B_{ij}=DT_{ji}(T_{ij}(x))$ と書く。[HSPBase](src/HSPBase.lean) の `ratio`、`vol`、`gram` は次の係数である。$\rho_j$ は点における値で、重ならないチャートからの寄与は 0 とする。

$$
a_{ij}=\rho_j |\det_{\mathbb R}DT_{ij}|,\qquad
m_i=\sum_j a_{ij},\qquad
G_i=\sum_j a_{ij} B_{ij} B_{ij}^{*}.
$$

もとの大域内積は各チャートのユークリッド内積の重み付き和である。体積の係数 $m_i$ と微分に掛かる行列 $G_i$ はその定義から導いた。Fubini–Study 計量と大域内積を最初から同一視する必要はない。

- [HSPChangeIntegral](src/HSPChangeIntegral.lean) は Mathlib の [変数変換定理](https://leanprover-community.github.io/mathlib4_docs/Mathlib/MeasureTheory/Function/Jacobian.html) を用い、コンパクトな局所台への各積分の移動と可積分性を証明する。
- [HSPChangeFrame](src/HSPChangeFrame.lean) と [HSPChangeGram](src/HSPChangeGram.lean) は、[secDb_transfer](src/HGDetect.lean) とエルミート計量の変換則から、直線束の遷移関数とその共役の積を消す。
- [embed_change と db_change](src/HSPChange.lean) が、それぞれ $m_i$ と $G_i$ を使う局所積分と大域内積の等式を与える。

## 弱い発散式の符号と重み

局所重みを $e^{-\phi}$ とし、実テスト関数 $b$、切断関数 $\chi$ に対して $t=e^\phi\chi b$ を局所枠で定める。[lift_test](src/HSPTest.lean) はこれをチャート外でゼロとなる滑らかな大域切断に延長する。[probe_grad](src/HSPJet.lean) では既存の $\mathrm{db}=2\bar\partial$、$\mathrm{grad}=2\partial$ の規約を使い

$$
e^{-\phi}\overline{\mathrm{db}_j t}
= b\,\mathrm{grad}_j\chi+\chi\,\mathrm{grad}_j b
+\chi b\,\mathrm{grad}_j\phi
$$

を示す。したがって必要な係数は

$$
V=\chi G_i,\qquad H_\varnothing=\chi m_i,\qquad
H_l=-\sum_j(\mathrm{grad}_j\chi)(G_i)_{jl}.
$$

[HSPRaw](src/HSPRaw.lean) は $L^2$ 代表から滑らかな局所成分をほとんど至る所で回収する。[HSPResidual](src/HSPResidual.lean) と [HSPSmooth](src/HSPSmooth.lean) が、任意の二つの滑らかな切断 $s,r$ に対して同じ $t$ で、局所の残差が $\langle Jt,Js\rangle-\langle Dt,Dr\rangle$ と一致することを示す。ここで $J$ は滑らかな切断の埋め込み、$D$ はその Dolbeault 微分である。

## 正規座標から二つの比較を同時に満たす被覆へ

1. [HSPNormal](src/HSPNormal.lean) が Fubini–Study 正規座標を構成し、中心で標準軸が正規直交し、引き戻した形式の一階変分が消えることを証明する。交差上での [逆計量の変換則](src/HSPNormalTransition.lean) と [ヤコビアンの変換則](src/HSPNormalJac.lean) を同時に使う。
2. [precise_atlas](src/HSPNormalPrecise.lean) は任意の $\varepsilon>0$ に対して、全チャートの `Active` で $|m_i-1|\le\varepsilon$ かつ $|(G_i-I)_{jl}|\le\varepsilon$ となる一つの有限被覆を与える。互いに異なるチャートが交わる各点で正規直交すると仮定する必要はない。
3. [HSPRegularGram](src/HSPRegularGram.lean) で $G_i$ の正定値性を示し、[inverse_cut](src/HSPInverseCut.lean) で切断関数の台の上で $A=I-G_i^{-1}$ となる滑らかな行列を作る。台の外へ延長しても $\sum_{jl}|A_{jl}|^2\le 1/8$ で、全成分に共通の Lipschitz 定数が存在する。[realize](src/HSPConstruct.lean) により $(I-A)V=\chi I$ となる。
4. [compact_cover と choose_cutoffs](src/HSPCoverCut.lean) で `Active` の中に全体を覆うコンパクト集合を取り、[capture_threshold](src/HSPCover.lean) で切断関数の高さを選ぶ。これにより前回の [RHSLocalization](RHS.ja.md) に必要な下界 $8\|Ds\|^2\le\sum_{i,j}\mathrm{capture}_i((Ds)_{ij})$ が成り立つ。
5. [comparison_atlas](src/HSPMain.lean) が一つのアトラスと係数で、どの計量とどの $q$ にも二つの比較が成立することを示す。曲率の正値性を必要とする局所化の段階で初めて $q$ を十分大きく取る。そこから前回の弱解の正則化と局所エネルギー評価を経て大域生成を得る。

## 関連研究と再検証

[OpenAI/math の局所化](https://github.com/openai/math/blob/25d68c071b4859f800ddbe07a3d51f37830104d2/lean/OAI/AlgebraicGeometry/DivisorClass/Chern/BaseCutoffGlobal.lean) と [Dolbeault 作用素の評価](https://github.com/openai/math/blob/25d68c071b4859f800ddbe07a3d51f37830104d2/lean/OAI/AlgebraicGeometry/DivisorClass/Chern/Positive/DolbeaultCoercivity.lean) を調査した。このパッケージは Left to Solve の [Hodge conjecture](https://lefttosolve.com/p/wp-hodge-conjecture) の多様体の定義と、先行する [大域 L² 構成](GlobalL2.ja.md)、[Weyl 補題](Weyl.ja.md)、[局所エネルギー評価](RHS.ja.md) に基づいている。

[HSPAudit](src/HSPAudit.lean) が主要な型と定義を表示し、今回の 150 宣言の公理依存を調べる。[最終ログ](audit.log) と [各ファイルの検証記録](stage.log) を参照。Lean 4.33.1 で依存グラフ 968 モジュールを確認した。既存ビルドはソースと依存関係のハッシュが一致したものを再利用した。公式問題文の未解決の主命題は今回の証明には使用していない。

Bash、Python 3、Lean 4.33.1、[指定コミットの formal-conjectures](https://github.com/google-deepmind/formal-conjectures/tree/9097e2f90e66d2f6244209cb1c07f7120d17ec53) と対応する Mathlib のビルドを用意する。展開したディレクトリで以下を実行すると、空の出力先から再検証できる。

```bash
sha256sum -c SHA256SUMS
export FORMAL_CONJECTURES=/path/to/formal-conjectures
export HODGE_OLEAN_DIR="$(mktemp -d)"
export HODGE_JOBS=2
bash replay.sh HSPAudit
```
