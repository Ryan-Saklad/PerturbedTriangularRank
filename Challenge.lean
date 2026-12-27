module

public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.LinearAlgebra.Matrix.Block
public import Mathlib.LinearAlgebra.Matrix.Rank

/-! # The rank of perturbed triangular matrices under a rowwise ℓ₁ bound

A real `n × n` matrix `A` is `ε`-admissible if `A i i = 1`, `|A i j| ≤ 1` for all `i, j`, and the
strict upper-triangular row sum `upperMass A i = ∑_{j > i} |A i j|` is at most `ε` for every row.
A normalized factorization `A = P * Q` of width `d` uses real row functionals `P` of `ℓ₁` norm `1`
and ternary columns `Q ∈ {-1, 0, 1}^{d × n}`. These fourteen statements establish:

1. Matching rank and normalized width bounds `z / 16 ≤ R(n, ε) ≤ W(n, ε) ≤ min(n, 1201 z)` for
   `n ≥ 2` and `0 < ε ≤ 1`, where `z = n (1 + log(1/ε)) / (1 + log(1/ε) + log n)` (Theorem 1).
2. Matching large-budget bounds for `C ≥ 1` at effective size `m = ⌈n / ⌈C⌉⌉` (Theorem 2).
3. The rank-weighted determinant inequality and explicit logarithmic rank lower bound
   (Lemma 3 and Proposition 4).
4. The recursive fractional-moment tree construction, single-bit split, node tree, Markov pruning,
   and explicit uniform natural-log width bound (Theorem 5, Lemmas 6–8, and Proposition 9).
5. Reverse greedy coloring to a unit-budget principal submatrix and the resulting large-budget rank
   lower bound without an upper entry cap (Lemmas 10 and 11).
6. Sequential first-difference control and ordered ternary signal separation
   (Proposition 12 and Corollary 13). -/

@[expose] public section

noncomputable section

namespace PerturbedTriangularRank.Main

open Matrix Finset

/-! ## Row masses, admissibility, normalized factorizations, and signal separation -/

/-- Sum of absolute values in row `i` of `A`. -/
def rowMass {I J : Type} [Fintype J] (A : Matrix I J ℝ) (i : I) : ℝ :=
  ∑ j, |A i j|

/-- Sum of absolute values strictly above the diagonal in row `i` of `A`. -/
def upperMass {I : Type} [Fintype I] [LinearOrder I] (A : Matrix I I ℝ) (i : I) : ℝ :=
  ∑ j, if i < j then |A i j| else 0

/-- Unit diagonal, entries bounded by `1` in magnitude, and strict upper row mass at most `ε`. -/
def Admissible {I : Type} [Fintype I] [LinearOrder I] (ε : ℝ) (A : Matrix I I ℝ) : Prop :=
  (∀ i, A i i = 1) ∧ (∀ i j, |A i j| ≤ 1) ∧ ∀ i, upperMass A i ≤ ε

/-- Unit `ℓ₁`-norm rows for `P` and ternary entries `{-1, 0, 1}` for `Q`. -/
def Normalized {I J : Type} [Fintype J] (P : Matrix I J ℝ) (Q : Matrix J I ℝ) : Prop :=
  (∀ i, rowMass P i = 1) ∧ (∀ j i, Q j i = -1 ∨ Q j i = 0 ∨ Q j i = 1)

/-- Existence of a normalized ternary factorization of width `d ≤ min(n, w)` whose product is
`ε`-admissible and has real rank at most `d`. -/
def WidthAt (n : ℕ) (ε w : ℝ) : Prop :=
  ∃ (d : ℕ) (P : Matrix (Fin n) (Fin d) ℝ) (Q : Matrix (Fin d) (Fin n) ℝ),
    d ≤ n ∧ d ≤ w ∧ Normalized P Q ∧ Admissible ε (P * Q) ∧ (P * Q).rank ≤ d

/-- Single-bit fractional moment `β(p) = ((1/2)^p + (3/2)^p) / 2`. -/
def beta (p : ℝ) : ℝ :=
  ((1 / 2 : ℝ) ^ p + (3 / 2 : ℝ) ^ p) / 2

/-- Recursive height-cost bound `S(0) = 0`, `S(h + 1) = h + 1 + 2 S(h)`. -/
def heightCost : ℕ → ℕ
  | 0 => 0
  | h + 1 => h + 1 + 2 * heightCost h

/-- Accumulated fractional-moment upper bound `u_h = q (1 - 2^(-h))`. -/
def loss (q : ℝ) (h : ℕ) : ℝ :=
  q * (1 - (1 / 2 : ℝ) ^ h)

/-- Existence of a ternary `d × n` matrix (`d ≤ min(n, w)`) separating all pairs of bounded
signals whose coordinate differences are either `0` or at least `g` under `ℓ∞` measurement
discrepancy at most `η`. -/
def Separated (n : ℕ) (w L g η : ℝ) : Prop :=
  ∃ (d : ℕ) (Q : Matrix (Fin d) (Fin n) ℝ), d ≤ n ∧ d ≤ w ∧
    (∀ k i, Q k i = -1 ∨ Q k i = 0 ∨ Q k i = 1) ∧
    ∀ x y : Fin n → ℝ, (∀ i, |x i - y i| ≤ L) →
      (∀ i, x i = y i ∨ g ≤ |x i - y i|) →
      (∀ k, |(Q *ᵥ x) k - (Q *ᵥ y) k| ≤ η) → x = y

/-! ## Principal theorems and formal lemmas -/

/-- Matching rank and normalized width order for `n ≥ 2` and `0 < ε ≤ 1` (Theorem 1). -/
theorem triangular_order :
    ∀ {n : ℕ} {ε : ℝ}, 2 ≤ n → 0 < ε → ε ≤ 1 →
      let z := n * (1 + Real.log (1 / ε)) / (1 + Real.log (1 / ε) + Real.log n)
      (∀ A : Matrix (Fin n) (Fin n) ℝ, Admissible ε A → z / 16 ≤ A.rank) ∧
        WidthAt n ε (1201 * z) := by
  sorry

/-- Matching large-budget order for `n ≥ 1` and `C ≥ 1` at `k = ⌈C⌉`, `m = ⌈n / k⌉` (Theorem 2). -/
theorem large_budget_order :
    ∀ {n k m : ℕ} {C : ℝ}, 0 < n → 0 < k → 0 < m → 1 ≤ C → k < C + 1 → C ≤ k →
      k * (m - 1) < n → n ≤ k * m →
      (∀ A : Matrix (Fin n) (Fin n) ℝ, (∀ i, A i i = 1) →
        (∀ i j, j < i → |A i j| ≤ 1) → (∀ i, upperMass A i ≤ C) →
        m / (16 * (1 + Real.log m)) ≤ A.rank) ∧
      WidthAt n C (3603 * m / (1 + Real.log m)) := by
  sorry

/-- Rank-weighted determinant bound for a sum of two real square matrices (Lemma 3). -/
theorem weighted_determinant :
    ∀ {I : Type} [Fintype I] [DecidableEq I] (A B : Matrix I I ℝ) {a b q : ℝ},
      0 ≤ a → 0 ≤ b → 0 ≤ q → q ≤ 1 → (∀ i, ∑ j, A i j ^ 2 ≤ a ^ 2) →
      (∀ i, ∑ j, B i j ^ 2 ≤ b ^ 2) →
      |(A + B).det| * q ^ A.rank ≤ (q * a + b) ^ Fintype.card I := by
  sorry

/-- Explicit logarithmic rank lower bound on any nonempty finite linear order (Proposition 4). -/
theorem rank_lower :
    ∀ {I : Type} [Fintype I] [LinearOrder I] [Nonempty I] (A : Matrix I I ℝ) {ε : ℝ},
      0 < ε → ε ≤ 1 → Admissible ε A →
      Fintype.card I * Real.log ((1 + ε) / (7 * ε / 4)) ≤
        A.rank * Real.log (4 * Real.sqrt (Fintype.card I) / ε) := by
  sorry

/-- Parametric finite-width bound for arbitrary leaf count `m` (Theorem 5). -/
theorem parametric_width :
    ∀ {n m a b : ℕ} {p ε δ : ℝ}, 0 < n → 0 < m → 0 < p → p ≤ 1 → 0 < ε → ε ≤ 1 →
      0 < δ → δ < 1 → beta p ^ a ≤ δ * ε ^ p / 2 → beta p ^ b ≤ 1 / 2 →
      WidthAt n ε (n / ((1 - δ) * m) + (2 : ℝ) ^ (m * (a + 4 * b))) := by
  sorry

/-- Tensor-power split on `2^t` indices with fractional moment bound `β(p)^t` (Lemma 6). -/
theorem split_exists :
    ∀ (p : ℝ) (t : ℕ),
      ∃ (I : Type) (_ : Fintype I) (_ : LinearOrder I) (D F T : Matrix I I ℝ),
        Fintype.card I = 2 ^ t ∧
        (∀ i, rowMass D i = 1) ∧
        (∀ i j, F i j = -1 ∨ F i j = 0 ∨ F i j = 1) ∧
        (∀ i j, T i j = -1 ∨ T i j = 0 ∨ T i j = 1) ∧
        D * F = 1 ∧ (∀ i, T i i = 1) ∧ T.IsLowerTriangular ∧
        (∑ i, rowMass (D * T) i ^ p) ≤ Fintype.card I * beta p ^ t := by
  sorry

/-- Balanced binary-tree panel with `m` leaves, `m w` rows, and width at most
`2^(a(m - 1) + b S(h))` (Lemma 7). -/
theorem tree_exists :
    ∀ {p q : ℝ}, 0 < p → p ≤ 1 → 0 ≤ q → q ≤ 1 →
      ∀ (a b : ℕ), beta p ^ a ≤ q / 2 → beta p ^ b ≤ 1 / 2 →
      ∀ (h m : ℕ), 0 < m → m ≤ 2 ^ h →
        ∃ (I J : Type) (_ : Fintype I) (_ : Fintype J) (_ : LinearOrder I) (_ : LinearOrder J)
          (P : Matrix I J ℝ) (Q : Matrix J I ℝ) (B H : Matrix J J ℝ),
          Fintype.card I = m * Fintype.card J ∧ 0 < Fintype.card J ∧
          Fintype.card J ≤ 2 ^ (a * (m - 1) + b * heightCost h) ∧
          Normalized P Q ∧ Normalized B H ∧ B * H = 1 ∧ (∀ i, (P * Q) i i = 1) ∧
          (∑ i, upperMass (P * Q) i ^ p) ≤ Fintype.card I * loss q h ∧
          (∑ j, rowMass (B * Q) j ^ p) ≤ Fintype.card J * (1 + loss q h) := by
  sorry

/-- Markov pruning and ordered principal restriction from a fractional-moment bound (Lemma 8). -/
theorem extract_width :
    ∀ {I J : Type} [Fintype I] [LinearOrder I] [Fintype J] {n : ℕ} {ε w p δ : ℝ}
      (P : Matrix I J ℝ) (Q : Matrix J I ℝ),
      Normalized P Q → (∀ i, (P * Q) i i = 1) → 0 < ε → 0 < p →
      (n : ℝ) ≤ (1 - δ) * Fintype.card I → (Fintype.card J : ℝ) ≤ w →
      (∑ i, upperMass (P * Q) i ^ p) ≤ Fintype.card I * (δ * ε ^ p) →
      WidthAt n ε w := by
  sorry

/-- Explicit uniform natural-log width bound for `n ≥ 2` and `0 < ε ≤ 1` (Proposition 9). -/
theorem uniform_width :
    ∀ {n : ℕ} {ε : ℝ}, 2 ≤ n → 0 < ε → ε ≤ 1 →
      WidthAt n ε ((84 * Real.log (1 / ε) + 1200) * n / Real.log n) := by
  sorry

/-- Reverse greedy `k`-coloring extracting an `m × m` unit-budget principal submatrix (Lemma 10). -/
theorem unit_budget_submatrix :
    ∀ {I : Type} [Fintype I] [LinearOrder I] {k m : ℕ} (A : Matrix I I ℝ),
      0 < k → k * (m - 1) < Fintype.card I → (∀ i, upperMass A i ≤ k) →
      ∃ e : Fin m ↪o I, ∀ i, upperMass (A.submatrix e e) i ≤ 1 := by
  sorry

/-- Large-budget rank lower bound without an upper entry cap (Lemma 11). -/
theorem large_rank_lower :
    ∀ {I : Type} [Fintype I] [LinearOrder I] {k m : ℕ} (A : Matrix I I ℝ),
      0 < k → 0 < m → k * (m - 1) < Fintype.card I → (∀ i, A i i = 1) →
      (∀ i j, j < i → |A i j| ≤ 1) → (∀ i, upperMass A i ≤ k) →
      m / (16 * (1 + Real.log m)) ≤ A.rank := by
  sorry

/-- First-coordinate disagreement bound for bounded signals under a normalized factorization
(Proposition 12). -/
theorem first_difference :
    ∀ {I J : Type} [Fintype I] [LinearOrder I] [Fintype J]
      (P : Matrix I J ℝ) (Q : Matrix J I ℝ) {ε L η : ℝ},
      Normalized P Q → Admissible ε (P * Q) → 0 ≤ L →
      ∀ (x y : I → ℝ) (i : I), (∀ j, j < i → x j = y j) →
        (∀ j, i < j → |x j - y j| ≤ L) →
        (∀ k, |(Q *ᵥ x) k - (Q *ᵥ y) k| ≤ η) →
        |x i - y i| ≤ η + ε * L := by
  sorry

/-- Any normalized width bound yields a single ternary separating matrix (Corollary 13). -/
theorem ordered_separation :
    ∀ {n : ℕ} {ε w L g η : ℝ}, WidthAt n ε w → 0 ≤ L → η + ε * L < g →
      Separated n w L g η := by
  sorry

/-- Explicit ternary separation width for `n ≥ 2` and `0 < ε ≤ 1` (Corollary 13). -/
theorem ternary_separation :
    ∀ {n : ℕ} {ε L g η : ℝ}, 2 ≤ n → 0 < ε → ε ≤ 1 → 0 ≤ L → η + ε * L < g →
      Separated n ((84 * Real.log (1 / ε) + 1200) * n / Real.log n) L g η := by
  sorry

end PerturbedTriangularRank.Main
