module

public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.LinearAlgebra.Matrix.Block
public import Mathlib.LinearAlgebra.Matrix.Rank
public import PerturbedTriangularRank.LinearAlgebra.Factorization.TriangularLarge
public import PerturbedTriangularRank.LinearAlgebra.Factorization.TriangularOrder
public import PerturbedTriangularRank.LinearAlgebra.Factorization.TriangularReadout

/-! # Solutions: the rank of perturbed triangular matrices under a rowwise ℓ₁ bound

All definitions match `Challenge.lean` identically. The private bridge connects them to the
standalone `PerturbedTriangularRank.LinearAlgebra.Factorization.TriangularRank` development. -/

@[expose] public section

noncomputable section

namespace PerturbedTriangularRank.Main

open Matrix Finset

/-! ## Shared definitions (matching Challenge.lean) -/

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

/-! ## Bridge to PerturbedTriangularRank.LinearAlgebra.Factorization.TriangularRank -/

section Bridge

private theorem heightCost_eq_lib (h : ℕ) :
    heightCost h = PerturbedTriangularRank.LinearAlgebra.Factorization.TriangularRank.heightCost h := by
  induction h with
  | zero => rfl
  | succ h ih =>
    simp only [heightCost,
      PerturbedTriangularRank.LinearAlgebra.Factorization.TriangularRank.heightCost, ih]

end Bridge

/-! ## Principal theorem proofs -/

section Proofs

/-- Matching rank and normalized width order for `n ≥ 2` and `0 < ε ≤ 1` (Theorem 1). -/
theorem triangular_order :
    ∀ {n : ℕ} {ε : ℝ}, 2 ≤ n → 0 < ε → ε ≤ 1 →
      let z := n * (1 + Real.log (1 / ε)) / (1 + Real.log (1 / ε) + Real.log n)
      (∀ A : Matrix (Fin n) (Fin n) ℝ, Admissible ε A → z / 16 ≤ A.rank) ∧
        WidthAt n ε (1201 * z) :=
  PerturbedTriangularRank.LinearAlgebra.Factorization.TriangularRank.triangularOrder

/-- Matching large-budget order for `n ≥ 1` and `C ≥ 1` at `k = ⌈C⌉`, `m = ⌈n / k⌉` (Theorem 2). -/
theorem large_budget_order :
    ∀ {n k m : ℕ} {C : ℝ}, 0 < n → 0 < k → 0 < m → 1 ≤ C → k < C + 1 → C ≤ k →
      k * (m - 1) < n → n ≤ k * m →
      (∀ A : Matrix (Fin n) (Fin n) ℝ, (∀ i, A i i = 1) →
        (∀ i j, j < i → |A i j| ≤ 1) → (∀ i, upperMass A i ≤ C) →
        m / (16 * (1 + Real.log m)) ≤ A.rank) ∧
      WidthAt n C (3603 * m / (1 + Real.log m)) :=
  PerturbedTriangularRank.LinearAlgebra.Factorization.TriangularRank.largeBudgetOrder

/-- Rank-weighted determinant bound for a sum of two real square matrices (Lemma 3). -/
theorem weighted_determinant :
    ∀ {I : Type} [Fintype I] [DecidableEq I] (A B : Matrix I I ℝ) {a b q : ℝ},
      0 ≤ a → 0 ≤ b → 0 ≤ q → q ≤ 1 → (∀ i, ∑ j, A i j ^ 2 ≤ a ^ 2) →
      (∀ i, ∑ j, B i j ^ 2 ≤ b ^ 2) →
      |(A + B).det| * q ^ A.rank ≤ (q * a + b) ^ Fintype.card I :=
  PerturbedTriangularRank.LinearAlgebra.Factorization.TriangularRank.weightedDeterminant

/-- Explicit logarithmic rank lower bound on any nonempty finite linear order (Proposition 4). -/
theorem rank_lower :
    ∀ {I : Type} [Fintype I] [LinearOrder I] [Nonempty I] (A : Matrix I I ℝ) {ε : ℝ},
      0 < ε → ε ≤ 1 → Admissible ε A →
      Fintype.card I * Real.log ((1 + ε) / (7 * ε / 4)) ≤
        A.rank * Real.log (4 * Real.sqrt (Fintype.card I) / ε) :=
  PerturbedTriangularRank.LinearAlgebra.Factorization.TriangularRank.rankLower

/-- Parametric finite-width bound for arbitrary leaf count `m` (Theorem 5). -/
theorem parametric_width :
    ∀ {n m a b : ℕ} {p ε δ : ℝ}, 0 < n → 0 < m → 0 < p → p ≤ 1 → 0 < ε → ε ≤ 1 →
      0 < δ → δ < 1 → beta p ^ a ≤ δ * ε ^ p / 2 → beta p ^ b ≤ 1 / 2 →
      WidthAt n ε (n / ((1 - δ) * m) + (2 : ℝ) ^ (m * (a + 4 * b))) :=
  PerturbedTriangularRank.LinearAlgebra.Factorization.TriangularRank.parametricWidth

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
  intro p t
  obtain ⟨I, fi, li, hcard, ⟨s⟩⟩ :=
    PerturbedTriangularRank.LinearAlgebra.Factorization.TriangularRank.split_exists p t
  exact ⟨I, fi, li, s.B, s.H, s.L, hcard, s.unit, s.sign, s.small, s.cancel, s.diagonal,
    s.lower, s.budget⟩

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
  intro p q hp hp1 hq hq1 a b ha hb h m hm hmh
  obtain ⟨I, J, fi, fj, li, lj, hI, hJ, hJle, ⟨panel⟩⟩ :=
    PerturbedTriangularRank.LinearAlgebra.Factorization.TriangularRank.tree_exists
      hp hp1 hq hq1 a b ha hb h m hm hmh
  rw [← heightCost_eq_lib] at hJle
  exact ⟨I, J, fi, fj, li, lj, panel.P, panel.Q, panel.B, panel.H, hI, hJ, hJle,
    ⟨panel.unitP, panel.signQ⟩, ⟨panel.unitB, panel.signH⟩, panel.cancel, panel.diagonal,
    panel.upper, panel.entry⟩

/-- Markov pruning and ordered principal restriction from a fractional-moment bound (Lemma 8). -/
theorem extract_width :
    ∀ {I J : Type} [Fintype I] [LinearOrder I] [Fintype J] {n : ℕ} {ε w p δ : ℝ}
      (P : Matrix I J ℝ) (Q : Matrix J I ℝ),
      Normalized P Q → (∀ i, (P * Q) i i = 1) → 0 < ε → 0 < p →
      (n : ℝ) ≤ (1 - δ) * Fintype.card I → (Fintype.card J : ℝ) ≤ w →
      (∑ i, upperMass (P * Q) i ^ p) ≤ Fintype.card I * (δ * ε ^ p) →
      WidthAt n ε w := by
  intro I J _ _ _ n ε w p δ P Q hnorm hdiag hε hp hn hw hsum
  exact PerturbedTriangularRank.LinearAlgebra.Factorization.TriangularRank.extract_width
    P Q hnorm.1 hnorm.2 hdiag hε hp hn hw hsum

/-- Explicit uniform natural-log width bound for `n ≥ 2` and `0 < ε ≤ 1` (Proposition 9). -/
theorem uniform_width :
    ∀ {n : ℕ} {ε : ℝ}, 2 ≤ n → 0 < ε → ε ≤ 1 →
      WidthAt n ε ((84 * Real.log (1 / ε) + 1200) * n / Real.log n) :=
  PerturbedTriangularRank.LinearAlgebra.Factorization.TriangularRank.uniformWidth

/-- Reverse greedy `k`-coloring extracting an `m × m` unit-budget principal submatrix (Lemma 10). -/
theorem unit_budget_submatrix :
    ∀ {I : Type} [Fintype I] [LinearOrder I] {k m : ℕ} (A : Matrix I I ℝ),
      0 < k → k * (m - 1) < Fintype.card I → (∀ i, upperMass A i ≤ k) →
      ∃ e : Fin m ↪o I, ∀ i, upperMass (A.submatrix e e) i ≤ 1 := by
  intro I _ _ k m A hk hn ha
  exact PerturbedTriangularRank.LinearAlgebra.Factorization.TriangularRank.unit_budget_submatrix
    A hk hn ha

/-- Large-budget rank lower bound without an upper entry cap (Lemma 11). -/
theorem large_rank_lower :
    ∀ {I : Type} [Fintype I] [LinearOrder I] {k m : ℕ} (A : Matrix I I ℝ),
      0 < k → 0 < m → k * (m - 1) < Fintype.card I → (∀ i, A i i = 1) →
      (∀ i j, j < i → |A i j| ≤ 1) → (∀ i, upperMass A i ≤ k) →
      m / (16 * (1 + Real.log m)) ≤ A.rank := by
  intro I _ _ k m A hk hm hn hd hl ha
  exact PerturbedTriangularRank.LinearAlgebra.Factorization.TriangularRank.large_rank_lower
    A hk hm hn hd hl ha

/-- First-coordinate disagreement bound for bounded signals under a normalized factorization
(Proposition 12). -/
theorem first_difference :
    ∀ {I J : Type} [Fintype I] [LinearOrder I] [Fintype J]
      (P : Matrix I J ℝ) (Q : Matrix J I ℝ) {ε L η : ℝ},
      Normalized P Q → Admissible ε (P * Q) → 0 ≤ L →
      ∀ (x y : I → ℝ) (i : I), (∀ j, j < i → x j = y j) →
        (∀ j, i < j → |x j - y j| ≤ L) →
        (∀ k, |(Q *ᵥ x) k - (Q *ᵥ y) k| ≤ η) →
        |x i - y i| ≤ η + ε * L :=
  PerturbedTriangularRank.LinearAlgebra.Factorization.TriangularRank.firstDifference

/-- Any normalized width bound yields a single ternary separating matrix (Corollary 13). -/
theorem ordered_separation :
    ∀ {n : ℕ} {ε w L g η : ℝ}, WidthAt n ε w → 0 ≤ L → η + ε * L < g →
      Separated n w L g η :=
  PerturbedTriangularRank.LinearAlgebra.Factorization.TriangularRank.orderedSeparation

/-- Explicit ternary separation width for `n ≥ 2` and `0 < ε ≤ 1` (Corollary 13). -/
theorem ternary_separation :
    ∀ {n : ℕ} {ε L g η : ℝ}, 2 ≤ n → 0 < ε → ε ≤ 1 → 0 ≤ L → η + ε * L < g →
      Separated n ((84 * Real.log (1 / ε) + 1200) * n / Real.log n) L g η :=
  PerturbedTriangularRank.LinearAlgebra.Factorization.TriangularRank.ternarySeparation

end Proofs

end PerturbedTriangularRank.Main
