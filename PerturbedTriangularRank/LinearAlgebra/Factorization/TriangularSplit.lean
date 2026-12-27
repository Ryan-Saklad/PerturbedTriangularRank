module

public import PerturbedTriangularRank.LinearAlgebra.Factorization.TriangularTensor
public import PerturbedTriangularRank.LinearAlgebra.Factorization.TriangularWidthStatement
public import Mathlib.LinearAlgebra.Matrix.Notation

@[expose] public section

/-! # The two-coordinate split

The product of the normalized inverse sign matrix with a unit lower
triangular matrix has absolute row sums `1/2` and `3/2`. Tensor products
multiply their fractional moments.
-/

namespace PerturbedTriangularRank.LinearAlgebra.Factorization.TriangularRank

open Matrix Finset

noncomputable section

variable {I J : Type} [Fintype I] [Fintype J] [LinearOrder I] [LinearOrder J]

/-- A split provides complementary changes of coordinates and one
lower triangular matrix. Only the cross product needs a moment bound. -/
structure Split (I : Type) [Fintype I] [LinearOrder I] (p b : ℝ) where
  B : Matrix I I ℝ
  H : Matrix I I ℝ
  L : Matrix I I ℝ
  unit : UnitRows B
  sign : Ternary H
  small : Ternary L
  cancel : B * H = 1
  diagonal : ∀ i, L i i = 1
  lower : L.IsLowerTriangular
  budget : (∑ i, rowMass (B * L) i ^ p) ≤ Fintype.card I * b

theorem beta_pos (p : ℝ) : 0 < beta p := by unfold beta; positivity

private def bit (p : ℝ) : Split (Fin 2) p (beta p) where
  B := !![1/2, 1/2; -1/2, 1/2]
  H := !![1, -1; 1, 1]
  L := !![1, 0; -1, 1]
  unit := by intro i; fin_cases i <;> norm_num [rowMass, Fin.sum_univ_two]
  sign := by intro i j; fin_cases i <;> fin_cases j <;> norm_num
  small := by intro i j; fin_cases i <;> fin_cases j <;> norm_num
  cancel := by
    ext i j
    fin_cases i <;> fin_cases j <;> norm_num [Matrix.mul_apply, Fin.sum_univ_two, Matrix.one_apply]
  diagonal := by intro i; fin_cases i <;> norm_num
  lower := by
    intro i j h
    change i < j at h
    fin_cases i <;> fin_cases j <;> simp_all
  budget := by
    norm_num [beta, rowMass, Matrix.mul_apply, Fin.sum_univ_two]
    linarith

private def Split.product {p b c : ℝ} (s : Split I p b) (t : Split J p c)
    (hb : 0 ≤ b) : Split (I ×ₗ J) p (b * c) where
  B := lexKron s.B t.B
  H := lexKron s.H t.H
  L := lexKron s.L t.L
  unit := s.unit.lexKron t.unit
  sign := s.sign.lexKron t.sign
  small := s.small.lexKron t.small
  cancel := by rw [tensor_mul, s.cancel, t.cancel, tensor_one_one]
  diagonal := diagonal_tensor s.diagonal t.diagonal
  lower := lower_tensor s.lower t.lower
  budget := by
    rw [tensor_mul, sum_pair]
    simp_rw [rowMass_tensor, Real.mul_rpow (rowMass_nonneg _ _) (rowMass_nonneg _ _), ← mul_sum, ← sum_mul]
    refine (mul_le_mul s.budget t.budget
      (sum_nonneg fun _ _ => Real.rpow_nonneg (rowMass_nonneg _ _) _) (by positivity)).trans_eq ?_
    simp only [Fintype.card_lex, Fintype.card_prod, Nat.cast_mul]
    ring

/-- On `2^t` coordinates the cost at a split is bounded by the `t`th
power of the one-bit moment. -/
theorem split_exists (p : ℝ) (t : ℕ) :
    ∃ (I : Type) (_ : Fintype I) (_ : LinearOrder I),
      Fintype.card I = 2 ^ t ∧ Nonempty (Split I p (beta p ^ t)) := by
  induction t with
  | zero =>
    rw [pow_zero, pow_zero]
    refine ⟨Fin 1, inferInstance, inferInstance, rfl, ⟨⟨1, 1, 1, rowMass_one,
      ternary_one, ternary_one, one_mul _, ?_, ?_, ?_⟩⟩⟩
    · simp
    · intro i j h
      change i < j at h
      simp [h.ne]
    · simp
  | succ t ih =>
    obtain ⟨I, fi, li, hi, ⟨s⟩⟩ := ih
    rw [pow_succ, pow_succ]
    exact ⟨I ×ₗ Fin 2, inferInstance, inferInstance, by simp [hi],
      ⟨s.product (bit p) (pow_nonneg (beta_pos p).le _)⟩⟩

end

end PerturbedTriangularRank.LinearAlgebra.Factorization.TriangularRank
