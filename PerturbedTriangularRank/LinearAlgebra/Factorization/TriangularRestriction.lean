module

public import PerturbedTriangularRank.LinearAlgebra.Factorization.TriangularTensor
public import PerturbedTriangularRank.LinearAlgebra.Factorization.TriangularWidthStatement
public import Mathlib.Data.Finset.Sort

@[expose] public section

/-! Extracting a panel of prescribed size from an ordered family with
a fractional bound on the upper row masses. -/

namespace PerturbedTriangularRank.LinearAlgebra.Factorization.TriangularRank

open Finset

noncomputable section

variable {I J : Type} [Fintype I] [LinearOrder I] [Fintype J] {n : ℕ} {ε w : ℝ}

/-- Restriction to any ordered subset can only lower the upper row sums. -/
theorem upperMass_restrict [LinearOrder J] (A : Matrix I I ℝ) (e : J ↪o I) (j : J) :
    upperMass (A.submatrix e e) j ≤ upperMass A (e j) := by
  let f (i : I) := if e j < i then |A (e j) i| else 0
  have h : ∑ i ∈ univ.image e, f i ≤ upperMass A (e j) :=
    sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun i _ _ => by unfold f; split <;> positivity)
  rw [sum_image e.injective.injOn] at h
  simpa [f, upperMass] using h

theorem widthAt_identity (hn : (n : ℝ) ≤ w) (hε : 0 ≤ ε) : WidthAt n ε w := by
  refine ⟨n, 1, 1, le_rfl, hn, ⟨rowMass_one, ternary_one⟩, ?_, ?_⟩
  · refine ⟨by simp, entry_bound rowMass_one ternary_one, ?_⟩
    intro i
    simpa using hε
  · exact (Matrix.rank_mul_le_left _ _).trans (Matrix.rank_le_width _)

theorem WidthAt.mono {v : ℝ} (h : WidthAt n ε w) (hle : w ≤ v) : WidthAt n ε v := by
  obtain ⟨d, P, Q, hd, hw, hrest⟩ := h
  exact ⟨d, P, Q, hd, hw.trans hle, hrest⟩

/-- An ordered principal selection preserves width and the norm bounds,
with the identity as fallback if the selection is smaller than the width. -/
theorem restrict_width (P : Matrix I J ℝ) (Q : Matrix J I ℝ)
    (hp : UnitRows P) (hq : Ternary Q) (hd : ∀ i, (P * Q) i i = 1)
    (hε : 0 ≤ ε) (hw : (Fintype.card J : ℝ) ≤ w) (e : Fin n ↪o I)
    (he : ∀ i, upperMass (P * Q) (e i) ≤ ε) : WidthAt n ε w := by
  by_cases h : n ≤ Fintype.card J
  · exact widthAt_identity ((by exact_mod_cast h : (n : ℝ) ≤ Fintype.card J).trans hw) hε
  let f := (Fintype.equivFin J).symm
  let U := P.submatrix e f
  let V := Q.submatrix f e
  have hu : UnitRows U := by
    intro i
    exact (f.sum_comp (fun j => |P (e i) j|)).trans (hp _)
  have hv : Ternary V := fun i j => hq _ _
  have hm : U * V = (P * Q).submatrix e e := by
    ext i j
    exact f.sum_comp (fun k => P (e i) k * Q k (e j))
  refine ⟨Fintype.card J, U, V, le_of_not_ge h, hw, ⟨hu, hv⟩, ⟨?_, entry_bound hu hv, ?_⟩,
    (Matrix.rank_mul_le_left _ _).trans (Matrix.rank_le_width _)⟩
  · rw [hm]
    exact fun i => hd (e i)
  · rw [hm]
    exact fun i => (upperMass_restrict (P * Q) e i).trans (he i)

private theorem many_good_rows {p δ : ℝ} (A : Matrix I I ℝ) (hp : 0 < p) (hε : 0 < ε)
    (h : ∑ i, upperMass A i ^ p ≤ Fintype.card I * (δ * ε ^ p)) :
    (1 - δ) * Fintype.card I ≤ ((univ.filter (fun i => upperMass A i ≤ ε)).card : ℝ) := by
  let s := univ.filter fun i => upperMass A i ≤ ε
  have hbad : (sᶜ.card : ℝ) * ε ^ p ≤ Fintype.card I * (δ * ε ^ p) := by
    calc
      _ = ∑ _i ∈ sᶜ, ε ^ p := by simp
      _ ≤ ∑ i ∈ sᶜ, upperMass A i ^ p := by
        refine sum_le_sum fun i hi => Real.rpow_le_rpow hε.le ?_ hp.le
        have hn : i ∉ s := mem_compl.mp hi
        exact (lt_of_not_ge fun hle => hn (mem_filter.mpr ⟨mem_univ _, hle⟩)).le
      _ ≤ ∑ i, upperMass A i ^ p := sum_le_sum_of_subset_of_nonneg (subset_univ _)
        fun i _ _ => Real.rpow_nonneg (upperMass_nonneg A i) _
      _ ≤ _ := h
  rw [← mul_assoc] at hbad
  have hc := le_of_mul_le_mul_right hbad (Real.rpow_pos_of_pos hε p)
  have hs : (s.card : ℝ) + (sᶜ.card : ℝ) = Fintype.card I := by
    exact_mod_cast card_add_card_compl s
  change _ ≤ (s.card : ℝ)
  linarith

/-- At most a fraction `δ` of the rows exceeds the tolerance.
Reindex a suitable principal restriction in its induced order. -/
theorem extract_width {p δ : ℝ} (P : Matrix I J ℝ) (Q : Matrix J I ℝ)
    (hp : UnitRows P) (hq : Ternary Q) (hd : ∀ i, (P * Q) i i = 1)
    (he : 0 < ε) (hpow : 0 < p) (hn : (n : ℝ) ≤ (1 - δ) * Fintype.card I)
    (hw : (Fintype.card J : ℝ) ≤ w)
    (h : ∑ i, upperMass (P * Q) i ^ p ≤ Fintype.card I * (δ * ε ^ p)) : WidthAt n ε w := by
  have hgood := hn.trans (many_good_rows _ hpow he h)
  have hg : n ≤ (univ.filter fun i => upperMass (P * Q) i ≤ ε).card := by exact_mod_cast hgood
  obtain ⟨s, hs, hsn⟩ := exists_subset_card_eq hg
  exact restrict_width P Q hp hq hd he.le hw (s.orderEmbOfFin hsn)
    fun i => (mem_filter.mp (hs (s.orderEmbOfFin_mem hsn i))).2

end

end PerturbedTriangularRank.LinearAlgebra.Factorization.TriangularRank
