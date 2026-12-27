module

public import Vendor.AxiomMatrixTools.MinorProducts
public import Mathlib.Analysis.Matrix.Order
public import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Order

@[expose] public section

/-! # Hadamard's inequality for Gram panels -/

namespace PerturbedTriangularRank.LinearAlgebra.SingularValues

open Matrix
open scoped MatrixOrder ComplexOrder

section Complexification

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- A real positive semidefinite matrix stays positive semidefinite as a complex matrix. -/
theorem posSemidef_map_ofReal {A : Matrix n n ℝ} (hA : A.PosSemidef) :
    (A.map Complex.ofRealHom).PosSemidef := by
  obtain ⟨B, hB⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp hA.nonneg
  have h_map : A.map Complex.ofRealHom =
      (B.map Complex.ofRealHom)ᴴ * B.map Complex.ofRealHom := by
    rw [hB, star_eq_conjTranspose, Matrix.map_mul,
      conjTranspose_map _ (fun x => by simp)]
  rw [h_map]
  exact posSemidef_conjTranspose_mul_self _

/-- The complex determinant of a real matrix has the modulus of its real determinant. -/
theorem norm_det_map_ofReal (A : Matrix n n ℝ) : ‖(A.map Complex.ofRealHom).det‖ = |A.det| := by
  rw [← RingHom.mapMatrix_apply, ← RingHom.map_det, Complex.ofRealHom_eq_coe, Complex.norm_real,
    Real.norm_eq_abs]

end Complexification

section Hadamard

/-- Hadamard's inequality for a complex positive semidefinite matrix on any finite index type:
`|det z| ≤ ∏ i, |z i i|`. -/
theorem norm_det_le_prod_norm_diag {ι : Type*} [Fintype ι] [DecidableEq ι] {z : Matrix ι ι ℂ}
    (hz : z.PosSemidef) : ‖z.det‖ ≤ ∏ i, ‖z i i‖ := by
  let e := Fintype.equivFin ι
  have h := Vendor.AxiomMatrixTools.hadamard_det_inequality (hz.submatrix e.symm)
  rw [det_submatrix_equiv_self] at h
  refine h.trans_eq ?_
  exact Fintype.prod_equiv e.symm _ _ fun i => rfl

/-- Hadamard's inequality for a real Gram matrix: the Gram determinant `det (Xᵀ X)` of the
columns of a real `m × k` panel `X` is at most the product of their squared lengths. -/
theorem det_gram_le_prod_sq_norm {m k : Type*} [Fintype m] [Fintype k] [DecidableEq k]
    (X : Matrix m k ℝ) : (Xᵀ * X).det ≤ ∏ j, ∑ i, X i j ^ 2 := by
  have hpsd : (Xᵀ * X).PosSemidef := by
    simpa using posSemidef_conjTranspose_mul_self X
  have h := norm_det_le_prod_norm_diag (posSemidef_map_ofReal hpsd)
  rw [norm_det_map_ofReal, abs_of_nonneg hpsd.det_nonneg] at h
  refine h.trans_eq (Finset.prod_congr rfl fun j _ => ?_)
  simp only [map_apply, Complex.ofRealHom_eq_coe, Complex.norm_real, Real.norm_eq_abs,
    Matrix.mul_apply, transpose_apply]
  rw [abs_of_nonneg (Finset.sum_nonneg fun i _ => mul_self_nonneg _)]
  exact Finset.sum_congr rfl fun i _ => (sq _).symm

end Hadamard

end PerturbedTriangularRank.LinearAlgebra.SingularValues
