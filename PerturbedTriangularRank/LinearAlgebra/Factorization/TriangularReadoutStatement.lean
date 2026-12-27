module

public import PerturbedTriangularRank.LinearAlgebra.Factorization.TriangularWidthStatement

@[expose] public section

/-! Ordered separation of bounded signals using ternary linear measurements. -/

namespace PerturbedTriangularRank.LinearAlgebra.Factorization.TriangularRank

open Matrix

/-- At the first possible point of disagreement the row functional reads the
difference in the signal up to the upper budget and the measurement error. -/
def FirstDifference : Prop :=
  ∀ {I J : Type} [Fintype I] [LinearOrder I] [Fintype J]
    (P : Matrix I J ℝ) (Q : Matrix J I ℝ) {ε L η : ℝ},
    Normalized P Q → Admissible ε (P * Q) → 0 ≤ L →
    ∀ (x y : I → ℝ) (i : I), (∀ j, j < i → x j = y j) →
      (∀ j, i < j → |x j - y j| ≤ L) →
      (∀ k, |(Q *ᵥ x) k - (Q *ᵥ y) k| ≤ η) →
      |x i - y i| ≤ η + ε * L

/-- A single fixed ternary matrix separates every pair of signals whose
coordinates are either equal or at least `g` apart, with differences bounded by `L`. -/
def Separated (n : ℕ) (w L g η : ℝ) : Prop :=
    ∃ (d : ℕ) (Q : Matrix (Fin d) (Fin n) ℝ), d ≤ n ∧ d ≤ w ∧
      (∀ k i, Q k i = -1 ∨ Q k i = 0 ∨ Q k i = 1) ∧
      ∀ x y : Fin n → ℝ, (∀ i, |x i - y i| ≤ L) →
        (∀ i, x i = y i ∨ g ≤ |x i - y i|) →
        (∀ k, |(Q *ᵥ x) k - (Q *ᵥ y) k| ≤ η) → x = y

/-- Every admissible normalized width supplies the corresponding separation guarantee. -/
def OrderedSeparation : Prop :=
  ∀ {n : ℕ} {ε w L g η : ℝ}, WidthAt n ε w → 0 ≤ L → η + ε * L < g →
    Separated n w L g η

/-- Explicit ternary measurement count at any positive tolerance at most one. -/
def TernarySeparation : Prop :=
  ∀ {n : ℕ} {ε L g η : ℝ}, 2 ≤ n → 0 < ε → ε ≤ 1 → 0 ≤ L → η + ε * L < g →
    Separated n ((84 * Real.log (1 / ε) + 1200) * n / Real.log n) L g η

end PerturbedTriangularRank.LinearAlgebra.Factorization.TriangularRank
