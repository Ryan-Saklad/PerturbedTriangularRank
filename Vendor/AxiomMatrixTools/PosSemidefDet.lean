/-
Copyright 2026 Anthropic, PBC.
Released under the Apache License, Version 2.0, in LICENSE; see NOTICE and ATTRIBUTION.md.
Local port of `lean/Lib/General/LinearAlgebra/HermitianMatrices.lean` lines 29–69 and 124–126 of
`AxiomMath/erh-totally-real`; the namespace `New` becomes `Vendor.AxiomMatrixTools`.
-/
module

public import Vendor.AxiomMatrixTools.OstrowskiTaussky
public import Mathlib.LinearAlgebra.Matrix.SchurComplement
public import Mathlib.Data.Matrix.Block

@[expose] public section

/-!
# Determinants of positive semidefinite matrices

* `norm_det_le_norm_det_of_posSemidef`: `0 ≤ P ≤ Q` implies `|det P| ≤ |det Q|`.
* `norm_det_sq_le_of_posSemidef`: if the block matrix with rows `(P, A)` and `(B, Q)` is positive
  semidefinite, then `|det A|² ≤ |det P| |det Q|`.
* `principalMinor`: the principal minor on the indices satisfying a predicate `p`.
-/

namespace Vendor.AxiomMatrixTools

open Matrix ComplexOrder

section PosSemidefDet

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {P Q : Matrix ι ι ℂ}

/-- If `P` and `Q - P` are positive semidefinite complex square matrices, that is `0 ≤ P ≤ Q` in
the Loewner order, then `|det P| ≤ |det Q|`. -/
lemma norm_det_le_norm_det_of_posSemidef (hP : P.PosSemidef) (h_le : (Q - P).PosSemidef) :
    ‖P.det‖ ≤ ‖Q.det‖ := by
  -- The Ostrowski–Taussky bound `|det H| ≤ 2 ^ card ι * |det Θ|` (for `0 ≤ H ≤ Θ + Θᴴ`) at
  -- `H = 2 P` and `Θ = Q`; the factors `2 ^ card ι` cancel.
  have h_sum : (Q + Qᴴ - (P + P)).PosSemidef := by
    simpa [hP.1.eq, sub_add_sub_comm] using h_le.add h_le.conjTranspose
  simpa [← two_smul ℂ P] using ostrowski_taussky (hP.add hP) h_sum

/-- Cauchy–Schwarz inequality for determinants: if the complex block matrix with rows `(P, A)` and
`(B, Q)`, all blocks square of the same size, is positive semidefinite, then
`|det A|² ≤ |det P| * |det Q|`. -/
lemma norm_det_sq_le_of_posSemidef {A B : Matrix ι ι ℂ} (h : (fromBlocks P A B Q).PosSemidef) :
    ‖A.det‖ ^ 2 ≤ ‖P.det‖ * ‖Q.det‖ := by
  by_cases hQ : Q.det = 0
  · -- A vector `v` killed by `Q` makes `(0, v)` isotropic for the block matrix, hence killed by it;
    -- so `A v = 0` and `det A = 0`.
    obtain ⟨v, hv, hQv⟩ := exists_mulVec_eq_zero_iff.2 hQ
    have h_kernel : fromBlocks P A B Q *ᵥ (0 ⊕ᵥ v) = 0 :=
      (h.dotProduct_mulVec_zero_iff (x := 0 ⊕ᵥ v)).1
        (by simp [fromBlocks_mulVec, hQv, dotProduct])
    have hAv : A *ᵥ v = 0 := by simpa [fromBlocks_mulVec, hQv, funext_iff] using h_kernel
    simp [hQ, exists_mulVec_eq_zero_iff.1 ⟨v, hv, hAv⟩]
  -- Otherwise `Q` is positive definite and the Schur complement `P - A Q⁻¹ Aᴴ` is semidefinite.
  have hQ_pos : Q.PosDef := (h.submatrix Sum.inr).posDef_iff_det_ne_zero.2 hQ
  let : Invertible Q := hQ_pos.isUnit.invertible
  obtain ⟨-, rfl, -, -⟩ := isHermitian_fromBlocks_iff.1 h.isHermitian
  have h_schur : (P - A * Q⁻¹ * Aᴴ).PosSemidef := (hQ_pos.fromBlocks₂₂ P A).1 h
  have h_det : ‖(A * Q⁻¹ * Aᴴ).det‖ ≤ ‖P.det‖ :=
    norm_det_le_norm_det_of_posSemidef (hQ_pos.inv.posSemidef.mul_mul_conjTranspose_same A) h_schur
  have h_left : ‖(A * Q⁻¹ * Aᴴ).det‖ = ‖A.det‖ ^ 2 / ‖Q.det‖ := by simp [field]
  rwa [h_left, div_le_iff₀ (norm_pos_iff.2 hQ)] at h_det

end PosSemidefDet

/-- The principal minor of the complex matrix `y` on the set of indices satisfying `p`. -/
noncomputable def principalMinor {n : Type*} [Fintype n] [DecidableEq n] (y : Matrix n n ℂ)
    (p : n → Prop) [DecidablePred p] : ℂ :=
  (toSquareBlockProp y p).det

end Vendor.AxiomMatrixTools
