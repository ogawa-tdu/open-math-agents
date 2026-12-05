# How many measurements are needed to partition a sparse signal?

The accepted proof for MathOverflow 363869 shows that three measurements suffice to separate two active coordinates in dimension four, where exact recovery requires four. The Lean theorems here determine the exact partitioning minimum for every sparsity and signal length with $1\le k\le d$. In the accepted example, the sharp partitioning minimum is **two**. [Accepted proof (PR #178043)](https://github.com/lefttosolve2/open-math-agents/pull/178043) · [LTS Wiki](https://wiki.lefttosolve.com/p/mo-363869) · [Original question](https://mathoverflow.net/questions/363869)

Choose one real matrix $A$ before seeing the signal. A single decoder takes the noiseless measurement $Ax$ and assigns each of the $d$ coordinates to one of $k$ groups. For every real signal with exactly $k$ nonzero entries, each group must contain exactly one of them. [Lean definition](SparsePartition/PartitionScheme.lean)

| Sparsity and dimension | Minimum number of rows of $A$ |
| --- | ---: |
| $k=1$ or $k=d$ | $0$ |
| $k=2<d$ | $\min(d-2,3)$ |
| $k=3<d$ | $\min(d-2,4)$ |
| $(k,d)=(5,10)$ | $7$ |
| All other $4\le k<d$ | $\min(d-2,\lceil 3k/2\rceil)$ |

`SparsePartition.partitionNumber_classification` proves this formula. `SparsePartition.sparse_feasible_classification` proves that a matrix and decoder exist with $m$ rows if and only if $m$ is at least the value in the table. [Both theorems](SparsePartition/Classification.lean)

## Checking the proof

From this directory with elan installed, run the following commands. The toolchain and manifest pin Lean and mathlib to v4.33.1.

```sh
lake exe cache get
lake build
lake env lean Check.lean
```
