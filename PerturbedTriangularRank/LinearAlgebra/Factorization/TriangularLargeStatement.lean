module

public import PerturbedTriangularRank.LinearAlgebra.Factorization.TriangularWidthStatement

@[expose] public section

/-! Tolerances above one in the one-sided matrix problem. -/

namespace PerturbedTriangularRank.LinearAlgebra.Factorization.TriangularRank

/-- When the allowed row mass is at least one, the relevant size is
`m = ⌈n / ⌈C⌉⌉`. Lower-triangle entries have magnitude at most one.
The upper triangle has no separate entry cap in the lower bound. -/
def LargeBudgetOrder : Prop :=
  ∀ {n k m : ℕ} {C : ℝ}, 0 < n → 0 < k → 0 < m → 1 ≤ C → k < C + 1 → C ≤ k →
    k * (m - 1) < n → n ≤ k * m →
    (∀ A : Matrix (Fin n) (Fin n) ℝ, (∀ i, A i i = 1) →
      (∀ i j, j < i → |A i j| ≤ 1) → (∀ i, upperMass A i ≤ C) →
      m / (16 * (1 + Real.log m)) ≤ A.rank) ∧
    WidthAt n C (3603 * m / (1 + Real.log m))

end PerturbedTriangularRank.LinearAlgebra.Factorization.TriangularRank
