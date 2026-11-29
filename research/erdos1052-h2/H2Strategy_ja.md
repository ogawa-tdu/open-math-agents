# H2 の全体方針と、正規化積が 2 を分離できるかの検算

2026年11月30日。対象は [元の子命題 H2](https://github.com/lefttosolve2/open-math-agents/pull/55857) の全候補で $a=v_2(n)$ を一様に抑えること。引継ぎの Lean 定理 `h2_iff_bounded_prime_count` と `h2_iff_finite` により、相異なる素因数の個数の一様有界性および候補集合の有限性とも同値である。[同じ H2 に対する上流の帰着案](https://github.com/lefttosolve2/open-math-agents/pull/92981) は確認時点で未マージ。引継ぎの紙上証明と有限証明書を合わせると、$w$ の残る選択肢は $z=65537$ 側で3種、$z\ne65537$ 側で6種。各場合にはなお指数や単純素因数の集合が残る。

実際の素因数経路からの $A,J$ の抽出は Lean で完了。[今回の二つの供給元の強制](H2SplitLeafBranch_ja.md) は、大きなフェルマー素数枝、外部供給 $H=2$、二つの直接根が指定の二底を分担し片側が葉、という仮定付きである。この結果には、その枝でさえ $a$ の一様上界はまだない。今後はこの枝の定数の改善を保留する。

## 木の形によらず成立する積の等式

候補は $\prod_{p\mid n}(1+p^{-v_p(n)})=2$ を満たす。通常側の $w=22531$ は引継ぎの紙上証明と有理数上界で、全域にわたりこの積が $1.9999999$ 未満となって排除された。$w=17029$ には同じ方法で8個の小素数配置が残っている。ここでいう通常側は $z\ne65537$ で、フェルマー素数、外部供給量、根の個数、葉のいずれの仮定も追加しない。

### 今回の外部有限計算

引継ぎ ZIP の `independent/seed_mass/regular17029.py` を使用。$10^8$ 以下の8配置ごとに、$X=4\cdot10^9$ 以下の許容素数の全部分集合を調べる。ある単純素数を選んだとき、そのシフトが必要とする小さい単純素数もすべて選び、一度使った素数を再使用できない。既存の探索で固定された7素数と各配置の必須素数を含め、選んだすべての単純素数の有限積を $P$ とする。$z=167772161$ の場合と $z>2^{32}$ の場合を別々に計算した。

それぞれで局所条件を満たす組合せは 8,448 通り。5,692 通りは $P<2$、2,756 通りは $P>2$ で、8配置のすべてに両方が存在する。各配置で $P<2$ のうち2に最も近い積を取り、相対不足を $d=1-P/2$ とおく。その最小値は約 $2.27\cdot10^{-12}$、最大値は約 $2.68\cdot10^{-10}$。計算は有理数のまま行った。未計上部分に必要な対数寄与は $-\log(1-d)\le d/(1-d)$。これは、現在の一括上界（約 $1.4\cdot10^{-8}$、四つの素数冪の寄与も含む）より8配置とも小さい。したがって、現在の一括上界を使い続ける限り、有限域の上記の同時選択を厳密にしても8配置は残る。この検算が示すのは上界の限界であり、候補 $n$ の存在は未証明である。

### 判定基準

有限部分積 $P<2$ ごとに、すでに消費した単純素数と残った供給元を使って、未計上の対数寄与の上界 $T(P)$ を作る。十分大きい $a$ の全候補で $T(P)<\log(2/P)$ を示せれば、その選択を消去できる。全8配置を覆えば $w=17029,z\ne65537$ の一族に $a$ の上界がつく。一方、上界が届かないなら不足を生む具体的な族を残し、そこで精密化を打ち切る。別経路は、$a\to\infty$ の仮想列で $w$ を固定し、$z$ が固定の場合と無限大の場合に分け、単純素因数の逆数和の一様な尾部上界を用いて極限積が2となる可能性を調べる。この排除は未証明。

## 再現

引継ぎ ZIP の `independent/seed_mass` で以下を通常の Python 3 で実行する。各行の末尾は $\lfloor10^{22}d\rfloor$。出力の 4294967296 は未知の素数 $z$ の下限に使った値である。

```python
from fractions import Fraction
from math import prod
from regular17029 import COMMON, R, SEVEN, SPECIAL, SPLIT, W, graph, projections

for known in (True, False):
    deps = graph({R, W, SPECIAL} if known else {R, W})
    upper_primes = sorted(p for p in deps if p > SPLIT)
    total = below = 0
    for row in sorted(projections(known)):
        small = SEVEN | COMMON | set(row)
        spent = {3, 5, 7, 19, 31}
        for p in sorted(small - SEVEN):
            assert set(deps[p]) <= small and spent.isdisjoint(deps[p])
            spent.update(deps[p])

        def products(j, chosen, used, ratio):
            yield ratio
            for i in range(j, len(upper_primes)):
                p = upper_primes[i]
                needs = set(deps[p])
                if needs <= chosen and used.isdisjoint(needs):
                    yield from products(i+1, chosen | {p}, used | needs,
                                        ratio * Fraction(p+1, p))

        start = prod(Fraction(p+1, p) for p in small)
        values = list(products(0, small, spent, start))
        under = [x for x in values if x < 2]
        assert min(values) < 2 < max(values) and 2 not in values
        deficit = 1 - max(under)/2
        total += len(values)
        below += len(under)
        print(row, len(values), (10**22 * deficit).__floor__())
    assert (total, below) == (8448, 5692)
```
