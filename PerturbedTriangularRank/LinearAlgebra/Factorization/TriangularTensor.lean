module

public import PerturbedTriangularRank.LinearAlgebra.Factorization.TriangularRankStatement
public import Mathlib.Order.Prod.Lex.Basic
public import Mathlib.Order.Sum.Order
public import Mathlib.Analysis.MeanInequalitiesPow

@[expose] public section

/-! # Matrix products with the lexicographic order

A leading lower triangular factor with diagonal one preserves all upper
row masses of the second factor. A trailing identity also preserves them.
-/

namespace PerturbedTriangularRank.LinearAlgebra.Factorization.TriangularRank

open Matrix Finset

noncomputable section

variable {I J K L M N : Type}

/-- Every row has absolute sum one. -/
def UnitRows [Fintype J] (A : Matrix I J ℝ) : Prop := ∀ i, rowMass A i = 1

/-- The available entries of the design matrix are signs and zero. -/
def Ternary (A : Matrix I J ℝ) : Prop := ∀ i j, A i j = -1 ∨ A i j = 0 ∨ A i j = 1

/-- The product with a ternary matrix has entries of magnitude at most one. -/
theorem entry_bound [Fintype J] {P : Matrix I J ℝ} {Q : Matrix J K ℝ}
    (hp : UnitRows P) (hq : Ternary Q) (i : I) (j : K) : |(P * Q) i j| ≤ 1 := by
  rw [Matrix.mul_apply]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  rw [← hp i]
  exact sum_le_sum fun k _ => by rcases hq k j with h|h|h <;> simp [h]

theorem rowMass_nonneg [Fintype J] (A : Matrix I J ℝ) (i : I) : 0 ≤ rowMass A i :=
  sum_nonneg fun _ _ => abs_nonneg _

theorem upperMass_nonneg [Fintype I] [LinearOrder I] (A : Matrix I I ℝ) (i : I) :
    0 ≤ upperMass A i := by
  exact sum_nonneg fun _ _ => by split <;> positivity

@[simp] theorem rowMass_one [Fintype I] [DecidableEq I] (i : I) :
    rowMass (1 : Matrix I I ℝ) i = 1 := by simp [rowMass, Matrix.one_apply, apply_ite abs]

@[simp] theorem upperMass_one [Fintype I] [LinearOrder I] (i : I) :
    upperMass (1 : Matrix I I ℝ) i = 0 := by
  refine sum_eq_zero fun j _ => ?_
  by_cases h : i < j
  · simp [h, h.ne]
  · simp [h]

theorem ternary_one [DecidableEq I] : Ternary (1 : Matrix I I ℝ) := by
  intro i j
  by_cases h : i = j <;> simp [Matrix.one_apply, h]

/-- The Kronecker product with lexicographic indices. -/
def lexKron (A : Matrix I J ℝ) (B : Matrix K L ℝ) : Matrix (I ×ₗ K) (J ×ₗ L) ℝ :=
  of fun x y => A (ofLex x).1 (ofLex y).1 * B (ofLex x).2 (ofLex y).2

@[simp] theorem tensor_apply (A : Matrix I J ℝ) (B : Matrix K L ℝ)
    (i : I) (k : K) (j : J) (l : L) :
    lexKron A B (toLex (i, k)) (toLex (j, l)) = A i j * B k l := rfl

theorem sum_pair [Fintype I] [Fintype K] (f : I ×ₗ K → ℝ) :
    ∑ x, f x = ∑ i, ∑ k, f (toLex (i, k)) := Fintype.sum_prod_type f

theorem sum_choice [Fintype I] [Fintype K] (f : I ⊕ₗ K → ℝ) :
    ∑ x, f x = (∑ i, f (Sum.inlₗ i)) + ∑ k, f (Sum.inrₗ k) := Fintype.sum_sum_type f

theorem tensor_one_one [DecidableEq I] [DecidableEq J] :
    lexKron (1 : Matrix I I ℝ) (1 : Matrix J J ℝ) = 1 := by
  ext ⟨i, j⟩ ⟨k, l⟩
  change (1 : Matrix I I ℝ) i k * (1 : Matrix J J ℝ) j l =
    (1 : Matrix (I ×ₗ J) (I ×ₗ J) ℝ) (toLex (i,j)) (toLex (k,l))
  rw [Matrix.one_apply, Matrix.one_apply, Matrix.one_apply]
  by_cases hi : i = k <;> by_cases hj : j = l <;> simp [hi, hj]

theorem tensor_mul [Fintype J] [Fintype L]
    (A : Matrix I J ℝ) (B : Matrix K L ℝ) (C : Matrix J M ℝ) (D : Matrix L N ℝ) :
    lexKron A B * lexKron C D = lexKron (A * C) (B * D) := by
  ext ⟨i, k⟩ ⟨m, n⟩
  change (lexKron A B * lexKron C D) (toLex (i,k)) (toLex (m,n)) = (A * C) i m * (B * D) k n
  rw [Matrix.mul_apply, sum_pair, Matrix.mul_apply, Matrix.mul_apply, sum_mul]
  refine sum_congr rfl fun j _ => ?_
  rw [mul_sum]
  exact sum_congr rfl fun l _ => by simp only [tensor_apply]; ring

theorem rowMass_tensor [Fintype J] [Fintype L] (A : Matrix I J ℝ) (B : Matrix K L ℝ)
    (i : I) (k : K) :
    rowMass (lexKron A B) (toLex (i, k)) = rowMass A i * rowMass B k := by
  rw [rowMass, sum_pair, rowMass, rowMass, sum_mul]
  exact sum_congr rfl fun j _ => by simp only [tensor_apply, abs_mul, mul_sum]

theorem UnitRows.lexKron [Fintype J] [Fintype L] {A : Matrix I J ℝ} {B : Matrix K L ℝ}
    (ha : UnitRows A) (hb : UnitRows B) : UnitRows (TriangularRank.lexKron A B) := by
  rintro ⟨i, k⟩
  exact (rowMass_tensor A B i k).trans (by rw [ha i, hb k, one_mul])

theorem Ternary.lexKron {A : Matrix I J ℝ} {B : Matrix K L ℝ} (ha : Ternary A)
    (hb : Ternary B) : Ternary (TriangularRank.lexKron A B) := by
  rintro ⟨i, k⟩ ⟨j, l⟩
  change A i j * B k l = -1 ∨ A i j * B k l = 0 ∨ A i j * B k l = 1
  rcases ha i j with h|h|h <;> rcases hb k l with h'|h'|h' <;> norm_num [h, h']

theorem diagonal_tensor {A : Matrix I I ℝ} {B : Matrix K K ℝ} (ha : ∀ i, A i i = 1)
    (hb : ∀ k, B k k = 1) (x : I ×ₗ K) : lexKron A B x x = 1 := by
  simp [lexKron, ha, hb]

theorem lower_tensor [LinearOrder I] [LinearOrder K] {A : Matrix I I ℝ} {B : Matrix K K ℝ}
    (ha : A.IsLowerTriangular) (hb : B.IsLowerTriangular) :
    (lexKron A B).IsLowerTriangular := by
  intro x y h
  change x < y at h
  rcases Prod.Lex.lt_iff.mp h with h|h
  · simp [lexKron, ha h]
  · simp [lexKron, hb h.2]

theorem upperMass_leading [Fintype I] [Fintype K] [LinearOrder I] [LinearOrder K]
    {A : Matrix I I ℝ} (B : Matrix K K ℝ) (ha : A.IsLowerTriangular)
    (hd : ∀ i, A i i = 1) (i : I) (k : K) :
    upperMass (lexKron A B) (toLex (i, k)) = upperMass B k := by
  rw [upperMass, sum_pair, sum_eq_single i]
  · simp [Prod.Lex.toLex_lt_toLex, hd, upperMass]
  · intro j _ hji
    refine sum_eq_zero fun l _ => ?_
    by_cases hij : i < j
    · simp [Prod.Lex.toLex_lt_toLex, hij, ha hij]
    · simp [Prod.Lex.toLex_lt_toLex, hij, hji.symm]
  · simp

theorem upperMass_trailing [Fintype I] [Fintype K] [LinearOrder I] [LinearOrder K]
    (A : Matrix I I ℝ) (i : I) (k : K) :
    upperMass (lexKron A (1 : Matrix K K ℝ)) (toLex (i, k)) = upperMass A i := by
  rw [upperMass, sum_pair]
  refine sum_congr rfl fun j _ => ?_
  rw [sum_eq_single k]
  · simp [Prod.Lex.toLex_lt_toLex]
  · intro l _ hl
    simp [hl.symm]
  · simp

/-- Horizontal concatenation with the first block preceding the second. -/
def cols (A : Matrix I J ℝ) (B : Matrix I K ℝ) : Matrix I (J ⊕ₗ K) ℝ :=
  of fun i j => Sum.elim (A i) (B i) (ofLex j)

/-- Vertical concatenation in the same order. -/
def rows (A : Matrix J I ℝ) (B : Matrix K I ℝ) : Matrix (J ⊕ₗ K) I ℝ :=
  of fun i => Sum.elim A B (ofLex i)

theorem rowMass_cols [Fintype J] [Fintype K] (A : Matrix I J ℝ) (B : Matrix I K ℝ)
    (i : I) : rowMass (cols A B) i = rowMass A i + rowMass B i := by
  rw [rowMass, sum_choice]
  rfl

theorem UnitRows.rows [Fintype I] {A : Matrix J I ℝ} {B : Matrix K I ℝ}
    (ha : UnitRows A) (hb : UnitRows B) : UnitRows (TriangularRank.rows A B) := by
  rintro (i|k)
  · exact ha i
  · exact hb k

theorem Ternary.cols {A : Matrix I J ℝ} {B : Matrix I K ℝ}
    (ha : Ternary A) (hb : Ternary B) : Ternary (TriangularRank.cols A B) := by
  rintro i (j|k)
  · exact ha i j
  · exact hb i k

theorem mul_cols [Fintype J] (A : Matrix I J ℝ) (B : Matrix J K ℝ) (C : Matrix J L ℝ) :
    A * cols B C = cols (A * B) (A * C) := by
  ext i (j|k) <;> rfl

theorem upperMass_inl [Fintype J] [Fintype K] [LinearOrder J] [LinearOrder K] [Fintype I]
    (A : Matrix J I ℝ) (B : Matrix K I ℝ) (C : Matrix I J ℝ) (D : Matrix I K ℝ)
    (j : J) : upperMass (rows A B * cols C D) (Sum.inlₗ j) =
      upperMass (A * C) j + rowMass (A * D) j := by
  rw [upperMass, sum_choice]
  simp only [Sum.inlₗ, Sum.inrₗ, Sum.Lex.inl_lt_inl_iff, Sum.Lex.inl_lt_inr, ite_true]
  rfl

theorem upperMass_inr [Fintype J] [Fintype K] [LinearOrder J] [LinearOrder K] [Fintype I]
    (A : Matrix J I ℝ) (B : Matrix K I ℝ) (C : Matrix I J ℝ) (D : Matrix I K ℝ)
    (k : K) : upperMass (rows A B * cols C D) (Sum.inrₗ k) = upperMass (B * D) k := by
  rw [upperMass, sum_choice]
  simp only [Sum.inlₗ, Sum.inrₗ, Sum.Lex.inr_lt_inr_iff, Sum.Lex.not_inr_lt_inl, ite_false,
    sum_const_zero, zero_add]
  rfl

theorem diagonal_rows_cols [Fintype I] {A : Matrix J I ℝ} {B : Matrix K I ℝ}
    {C : Matrix I J ℝ} {D : Matrix I K ℝ} (ha : ∀ j, (A * C) j j = 1)
    (hb : ∀ k, (B * D) k k = 1) (x : J ⊕ₗ K) : (rows A B * cols C D) x x = 1 := by
  rcases x with (j|k)
  · exact ha j
  · exact hb k

end

end PerturbedTriangularRank.LinearAlgebra.Factorization.TriangularRank
