# 零点因子と解析的 Lefschetz (1,1) 定理

[Left to Solve のホッジ予想](https://lefttosolve.com/p/wp-hodge-conjecture) の射影座標、滑らかさ、周期、特異ホモロジーを使う Lean 4.33.1 の研究資料。既知の古典定理をこのモデルで形式化した。ホッジ予想全体の解決は主張しない。

## 証明済みの範囲

複素次元 2 以上の滑らかな射影多様体 $Y$ で、有理 2 次コホモロジー類を周期汎関数 $p$ で表す。$p$ の複素化が閉じた $(1,1)$ 形式の周期の張る空間に属すれば、正整数 $m$ と滑らかで連結な二つの有効解析的 Cartier 因子 $D_+,D_-$ があり、

$$m p=c_1(D_+)-c_1(D_-).$$

[lefschetz_divisors](src/HPLDivisor.lean) はこの主張を追加の幾何学的仮定なしで証明する。整数値の特異コサイクル代表が与えられた場合は [integral_lefschetz](src/HPLMoving.lean) により $m=1$ でよい。比較は有理係数で行い、整数係数コホモロジーの捩れについては主張しない。任意の正次元で使える [rational_lefschetz](src/HPLMoving.lean) は、両方の因子について任意に指定した可算集合を避けられることも示す。連結性には次元 2 以上を使う。

- [大域生成](../hodge-kodaira/src/HSPMain.lean) と [標準束の対数](src/HPLStandard.lean) を [共通の被覆](src/HPLTwist.lean) に移す。$L(q)$ と零類から作った束の同じ次数の捻りを使うので、差を取ると超平面類の項が消える。
- [局所方程式](src/HPLCartier.lean) は稠密な非零集合を持つ。これによる消去則で重なりの単元が一意に決まる。[EqClass と atlas_class](src/HPLChern.lean) は局所方程式の比の対数から求めた類を、指数完全列で得た直線束の第一 Chern 類と比較する。固定した被覆で既存の Čech 比較を使う。零点の外では特異コサイクルが完全で、そこに台を持つすべての 2 サイクルで周期が消える。
- [一次ジェットの全射性](src/HPLJetAtlas.lean) と [パラメータの零測度評価](src/HPLAvoid.lean) から、ほとんどすべての線形結合が [横断的](src/HPLBertini.lean) になる。[局所逆写像](src/HPLOpen.lean) を使って [公式のチャート条件](src/HPLCharts.lean) を導く。
- [高さ関数](src/HPLHeight.lean) は $|s|^2/(|s|^2+\sum_j |s_j|^2)$。零点の外で $s_j/s$ の組は [はめ込み](src/HPLQuotient.lean) になる。以前の弱 Lefschetz の変形を [再利用](src/HPLDescent.lean) し、[連結性](src/HPLConnected.lean) と [滑らかな超平面切断の存在](src/HPLCut.lean) を証明した。
- [lefschetz_homology と section_diagonal](src/HPLHomology.lean) は三次元で Poincaré 双対を取り、二つの滑らかな解析的曲面の $H_4$ からの押し出しの差を得る。四次元多様体の滑らかな超平面切断上では任意の対角 4 類に適用できる。[近傍レトラクション](src/HPLCap.lean) に代数性は必要ない。各押し出しの元を符号まで指定した向き付き基本類と同定する主張は含めていない。

## Poincaré–Lelong の正規化

[複素一変数の分布恒等式](src/HPLMass.lean) は $\Delta\log|z|=2\pi\delta_0$。正則化、部分積分、極座標、極限を用いる。[正則な曲線への制限](src/HPLSlice.lean) では局所消滅次数 $m$ を使って質量 $2\pi m$ を得る。これはその曲線への制限の次数であり、曲線の選び方に依存し得る。切断が曲線に沿って恒等的に消える場合は除く。[任意の正則な局所方程式をもつ因子](src/HPLSliceRegular.lean) では各零点で有限次数の曲線が取れる。

横断的な零点で [正規座標](src/HPLNormal.lean) を取り、切断の局所方程式を $z_1$ とする。計量の局所重みを $e^{-w}$、$B_{u,v}=4\partial_u\bar\partial_v$ とおく。任意の複素方向と座標領域にコンパクトな台を持つ滑らかな複素数値関数 $\varphi$ について [lelong_levi](src/HPLMassIntrinsic.lean) が次を与える。

$$\int \log\|s\|_M\,B_{u,v}\varphi
=2\pi u_1\overline{v_1}\int\varphi(0,y)\,dy
-\tfrac12\int (B_{u,v}w)\varphi.$$

[補集合と枠の変換](src/HPLComplement.lean) では零点を避けるテストに対する特異項の消滅と、同一座標での局所枠の変更に対する曲率項の一致を示す。一般の特異因子の多変数カレント等式や、座標変換を含む大域カレントの貼り合わせは未証明。第一 Chern 類の比較は上記の局所方程式から直接行った。

## 代数性に残る箇所

[HPLMain](src/HPLMain.lean) は `IsolatedExtension n` を仮定して `Divisor11` を導き、四次元の `AtDegree X 4 2` と `Primitive22` の同値を示す。この仮定は [原点だけを除いて滑らかな複素三次元の閉集合](src/HPLPuncture.lean) が原点近くで有限個の解析関数の共通零点になるという Remmert–Stein 型の命題。これは定理の明示的な前提として残る。

コンパクトな複素曲面のアフィン錐が閉じており、原点以外で滑らかなことは証明済み。原点での解析的な方程式を得た後は、[直線上の Taylor 係数の一意性](src/HPLConeTaylor.lean) と [多重線形写像の斉次多項式化](src/HPLPolynomial.lean) により、公式の [ProjAlg](src/HPLChow.lean) が従う。一般の原始 $(2,2)$ 類の代数性は別の未解決問題である。

## 参照と再検証

[Demailly の Lelong–Poincaré 公式と第一 Chern 類](https://people.math.harvard.edu/~demarco/Math274/Demailly_ComplexAnalyticDiffGeom.pdf#page=271)、[Remmert–Stein と Chow の議論](https://people.math.harvard.edu/~demarco/Math274/Demailly_ComplexAnalyticDiffGeom.pdf#page=118)、[OpenAI/math の正則 Chern 類の生成](https://github.com/openai/math/blob/main/lean/OAI/AlgebraicGeometry/DivisorClass/Chern/HolomorphicChernSpan.lean) を確認した。最後の実装は射影スキームのモデルを使う。今回の形式化は従来のプロジェクター座標を保ち、同梱した旧証明と Mathlib の上で検証した。

[監査ファイル](src/HPLAudit.lean) と [ログ](audit.log) に型と公理依存を記録した。新規の公開宣言 290 件は `propext`、`Classical.choice`、`Quot.sound` の範囲に収まる。依存先を含む 1,039 モジュールの検証で、ソースと依存先のハッシュが一致するビルドを再利用した。上流の未解決命題への依存はない。これは研究用の検証記録であり、Left to Solve による公式採択を意味しない。

ZIP を展開し、Bash、Python 3、Lean 4.33.1 と [固定した formal-conjectures](https://github.com/google-deepmind/formal-conjectures/tree/9097e2f90e66d2f6244209cb1c07f7120d17ec53) のビルドを用意して実行する。

```bash
sha256sum -c SHA256SUMS
export FORMAL_CONJECTURES=/path/to/formal-conjectures
export HODGE_OLEAN_DIR="$(mktemp -d)"
export HODGE_JOBS=2
bash replay.sh HPLAudit
```
