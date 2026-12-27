module

public import Mathlib.LinearAlgebra.Matrix.Rank
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.Real.Sqrt

@[expose] public section

/-! Rank and width under one-sided bounds on real matrices. -/

namespace PerturbedTriangularRank.LinearAlgebra.Factorization.TriangularRank

/-- The sum of absolute values in one row. -/
def rowMass {I J : Type} [Fintype J] (A : Matrix I J ℝ) (i : I) : ℝ :=
  ∑ j, |A i j|

/-- The part of the absolute row sum strictly above the diagonal. -/
def upperMass {I : Type} [Fintype I] [LinearOrder I] (A : Matrix I I ℝ) (i : I) : ℝ :=
  ∑ j, if i < j then |A i j| else 0

/-- A unit diagonal, bounded entries and at most `ε` absolute mass after each pivot. -/
def Admissible {I : Type} [Fintype I] [LinearOrder I] (ε : ℝ) (A : Matrix I I ℝ) : Prop :=
  (∀ i, A i i = 1) ∧ (∀ i j, |A i j| ≤ 1) ∧ ∀ i, upperMass A i ≤ ε

/-- The columns are ternary vectors. Each corresponding functional has unit dual norm
on the cube. -/
def Normalized {I J : Type} [Fintype J] (P : Matrix I J ℝ) (Q : Matrix J I ℝ) : Prop :=
  (∀ i, rowMass P i = 1) ∧ (∀ j i, Q j i = -1 ∨ Q j i = 0 ∨ Q j i = 1)

/-- A rank-sensitive form of Hadamard's inequality for a sum of two matrices. -/
def WeightedDeterminant : Prop :=
  ∀ {I : Type} [Fintype I] [DecidableEq I] (A B : Matrix I I ℝ) {a b q : ℝ},
    0 ≤ a → 0 ≤ b → 0 ≤ q → q ≤ 1 → (∀ i, ∑ j, A i j ^ 2 ≤ a ^ 2) →
    (∀ i, ∑ j, B i j ^ 2 ≤ b ^ 2) →
    |(A + B).det| * q ^ A.rank ≤ (q * a + b) ^ Fintype.card I

/-- An explicit finite-size rank lower bound. -/
def RankLower : Prop :=
  ∀ {I : Type} [Fintype I] [LinearOrder I] [Nonempty I] (A : Matrix I I ℝ) {ε : ℝ},
    0 < ε → ε ≤ 1 → Admissible ε A →
    Fintype.card I * Real.log ((1 + ε) / (7 * ε / 4)) ≤
      A.rank * Real.log (4 * Real.sqrt (Fintype.card I) / ε)

end PerturbedTriangularRank.LinearAlgebra.Factorization.TriangularRank
