module

public import PerturbedTriangularRank.LinearAlgebra.Factorization.TriangularRankStatement
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

@[expose] public section

/-! Finite-width statements for unit row functionals paired with ternary vectors. -/

namespace PerturbedTriangularRank.LinearAlgebra.Factorization.TriangularRank

/-- Width at most `w`, also capped at the trivial identity width, with the
ordinary real rank bounded by the exhibited factor width. -/
def WidthAt (n : ℕ) (ε w : ℝ) : Prop :=
  ∃ (d : ℕ) (P : Matrix (Fin n) (Fin d) ℝ) (Q : Matrix (Fin d) (Fin n) ℝ),
    d ≤ n ∧ d ≤ w ∧ Normalized P Q ∧ Admissible ε (P * Q) ∧ (P * Q).rank ≤ d

/-- A single-bit fractional moment. -/
noncomputable def beta (p : ℝ) : ℝ := ((1 / 2 : ℝ) ^ p + (3 / 2 : ℝ) ^ p) / 2

/-- For any number `m` of leaves, pruning a fraction at most `δ` loses at most
one block in the width. The two exponents pay for the tolerance and the tree height. -/
def ParametricWidth : Prop :=
  ∀ {n m a b : ℕ} {p ε δ : ℝ}, 0 < n → 0 < m → 0 < p → p ≤ 1 → 0 < ε → ε ≤ 1 →
    0 < δ → δ < 1 → beta p ^ a ≤ δ * ε ^ p / 2 → beta p ^ b ≤ 1 / 2 →
    WidthAt n ε (n / ((1 - δ) * m) + (2 : ℝ) ^ (m * (a + 4 * b)))

/-- A single explicit constant works at every positive tolerance up to one.
The identity cap is part of `WidthAt`. -/
def UniformWidth : Prop :=
  ∀ {n : ℕ} {ε : ℝ}, 2 ≤ n → 0 < ε → ε ≤ 1 →
    WidthAt n ε ((84 * Real.log (1 / ε) + 1200) * n / Real.log n)

/-- Matching rank bounds up to absolute factors, including the cap at full rank. -/
def TriangularOrder : Prop :=
  ∀ {n : ℕ} {ε : ℝ}, 2 ≤ n → 0 < ε → ε ≤ 1 →
    let z := n * (1 + Real.log (1 / ε)) / (1 + Real.log (1 / ε) + Real.log n)
    (∀ A : Matrix (Fin n) (Fin n) ℝ, Admissible ε A → z / 16 ≤ A.rank) ∧
      WidthAt n ε (1201 * z)

end PerturbedTriangularRank.LinearAlgebra.Factorization.TriangularRank
