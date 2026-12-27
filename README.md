# The Rank of Perturbed Triangular Matrices under a Rowwise $\ell_1$ Bound

This Lean 4 formalization determines the minimum real rank and normalized ternary factorization
width up to absolute factors for perturbed unit lower triangular matrices under a rowwise
$\ell_1$ upper-triangular error budget. It also proves ordered bounded-signal separation.

## Mathematical Overview

Let $n \ge 1$ and $C \ge 0$. A real $n \times n$ matrix $A$ is feasible at budget $C$ if
$A_{ii} = 1$, $\lvert A_{ij} \rvert \le 1$ for $j < i$, and the strict upper-triangular absolute
row sum $U_i(A) = \sum_{j > i} \lvert A_{ij} \rvert$ satisfies $U_i(A) \le C$ for every row $i$.
Let $R(n, C)$ be the minimum real rank of such a matrix, and let $W(n, C)$ be the minimum width
$d$ of a normalized factorization $A = PQ$ with $P \in \mathbb{R}^{n \times d}$ having unit
$\ell_1$ row norms ($\sum_k \lvert P_{ik} \rvert = 1$) and $Q$ having ternary entries in
$-1, 0, 1$.

1. **Theorem 1 (Rank and normalized width order, `triangular_order`):** For every $n \ge 2$ and
   $0 < \varepsilon \le 1$, putting $\gamma = 1 + \log(1/\varepsilon)$ and
   $z = n \gamma / (\gamma + \log n)$ (natural logarithms), every $\varepsilon$-admissible matrix
   satisfies $\operatorname{rank}(A) \ge z / 16$, and there exists a normalized ternary
   factorization of width at most $\min(n, 1201 z)$.
2. **Theorem 2 (Large-budget order, `large_budget_order`):** For $n \ge 1$, $C \ge 1$,
   $k = \lceil C \rceil$, and $m = \lceil n / k \rceil$, every matrix with unit diagonal, lower
   entries bounded by $1$ in magnitude, and $U_i(A) \le C$ (with no separate upper-entry cap) has
   rank at least $m / (16 (1 + \log m))$, while normalized ternary width is at most
   $\min(n, 3603 m / (1 + \log m))$.
3. **Lemma 3 and Proposition 4 (Weighted determinant lower bound, `weighted_determinant`,
   `rank_lower`):** For real square matrices $A, B$ with row Euclidean norms at most $a, b$ and
   $0 \le q \le 1$, $\lvert \det(A + B) \rvert q^{\operatorname{rank} A} \le (q a + b)^n$.
   For $A$ feasible at $0 < \varepsilon \le 1$, a diagonal shift yields
   $n \log((1 + \varepsilon) / (7 \varepsilon / 4)) \le (\operatorname{rank} A) \log(4 \sqrt{n} / \varepsilon)$.
4. **Theorem 5, Lemmas 6–8, and Proposition 9 (Recursive binary-tree construction,
   `parametric_width`, `split_exists`, `tree_exists`, `extract_width`, `uniform_width`):** For
   $\beta(p) = ((1/2)^p + (3/2)^p) / 2$, Sylvester sign-matrix tensor splits achieve fractional
   moment at most $\beta(p)^t$ on $2^t$ rows. Take $0 < p,\varepsilon \le 1$, $0 < \delta < 1$
   and nonnegative integers $a,b$ with $\beta(p)^a \le \delta\varepsilon^p/2$ and
   $\beta(p)^b \le 1/2$. For any positive integers $n,m$, joining panels along a binary tree
   with $m$ leaves and applying Markov pruning gives
   $W(n, \varepsilon) \le \min(n, n / ((1 - \delta) m) + 2^{m(a + 4 b)})$.
   For $n \ge 2$, a specific parameter choice gives the uniform bound
   $W(n, \varepsilon) \le \min(n, (84 \log(1/\varepsilon) + 1200) n / \log n)$.
5. **Lemmas 10–11 (Reverse greedy coloring, `unit_budget_submatrix`, `large_rank_lower`):**
   If all upper row sums are at most $k$ and $k(m-1) < n$, weighted reverse greedy $k$-coloring
   extracts an order-preserving $m \times m$ principal submatrix of unit upper budget.
6. **Proposition 12 and Corollary 13 (Ordered signal separation, `first_difference`,
   `ordered_separation`, `ternary_separation`):** Suppose $PQ$ is $\varepsilon$-admissible,
   the factors are normalized, and $x,y$ agree before $i$. If $\lVert Qx-Qy\rVert_\infty \le \eta$
   and $\lvert x_j-y_j\rvert \le L$ for $j>i$ with $L \ge 0$, then
   $\lvert x_i-y_i\rvert \le \eta+\varepsilon L$. Thus a single ternary matrix separates
   every pair whose nonzero coordinate differences have magnitudes in $[g,L]$ whenever
   $g > \eta+\varepsilon L$.

## Key Literature Context

- T. Milo, *Perturbed triangular matrices have high rank: proof and applications*,
  arXiv:2612.14876v3, 2026 (entrywise upper perturbation Theorem 1.2 and MUB Gram baseline
  Proposition 4.1).
- P. Indyk, S. Mahabadi, S. Oveis Gharan, and A. Rezaei, *Composable core-sets for determinant
  maximization problems via spectral spanners*, SODA 2020 / arXiv:1807.11648v2 (Lemma 4.3).
- N. Alon, *Problems and results in extremal combinatorics I*, Discrete Math. 273:31–53, 2003,
  and *Perturbed identity matrices have high rank: proof and applications*, Combin. Probab.
  Comput. 18:3–15, 2009.
- B. Bukh and C. Cox, *Nearly orthogonal vectors and small antipodal spherical codes*, Israel J.
  Math. 238:359–388, 2020; Yu. V. Malykhin, Math. Notes 117(5):880–884, 2025.
- J. Hadamard, *Résolution d'une question relative aux déterminants*, Bull. Sci. Math. 17, 1893;
  J. J. Sylvester, Phil. Mag. 34, 1867.
- S. Kreutzer, S. Oum, P. Seymour, D. van der Zypen, and D. R. Wood, *Majority colourings of
  digraphs*, Electron. J. Combin. 24(2), 2017; M. Anastos, A. Lamaison, R. Steiner, and T. Szabó,
  Electron. J. Combin. 28(2), 2021.
- P. Erdős and A. Rényi (1963), B. Lindström (1964, 1965), D. G. Cantor and W. H. Mills (1966),
  N. H. Bshouty (COLT 2009), M. Kulhandjian, H. Kulhandjian, and C. D'Amours (BlackSeaCom 2021),
  and Y.-H. Li and I.-H. Wang (arXiv:2101.12653v3, 2022).
- Q. Liu, A. Chung, C. Szepesvári, and C. Jin (COLT 2022, $\ell_1$-eluder dimension), D. Russo
  and B. Van Roy (MOR 2014), G. Li, P. Kamath, D. J. Foster, and N. Srebro (NeurIPS 2022,
  crediting G. Mahajan), and K. Wang, K. Zhou, R. Wu, N. Kallus, and W. Sun (NeurIPS 2023).

## Verification

This repository builds on Lean `v4.37.1` and Mathlib:

- [Challenge.lean](Challenge.lean) imports **only Mathlib** and states all fourteen formal
  theorems, propositions, corollaries, and lemmas in elementary real matrix algebra.
- [Solution.lean](Solution.lean) proves every statement in [comparator.json](comparator.json)
  using only the standard axioms `propext`, `Quot.sound`, and `Classical.choice`.
- The Gram-matrix Hadamard inequality in
  `PerturbedTriangularRank/LinearAlgebra/SingularValues/GramHadamard.lean` uses
  `hadamard_det_inequality` from vendored Apache-2.0 modules of
  [AxiomMath/erh-totally-real](https://github.com/AxiomMath/erh-totally-real/blob/c578e9b1b80b7d649bde82eb8f0ff02d176ae301/lean/Lib/General/LinearAlgebra/MinorProducts.lean)
  (A. A. Swaminathan) under `Vendor/AxiomMatrixTools/`, with preserved `LICENSE`, `NOTICE`,
  `ATTRIBUTION.md`, and `ORIGIN.md`.

```sh
lake exe cache get
lake build
```

## Authorship and Licence

Ryan Saklad directed the work of Claude Opus 5.6, GPT 6.3 Astra, and Gemini 4 Neon, which produced
most of the arguments, Lean 4 proofs, and exposition.

Copyright 2026 Ryan Saklad. Apache License 2.0 (see `LICENSE`).
