module

public import PerturbedTriangularRank.LinearAlgebra.Factorization.TriangularReadoutStatement
public import PerturbedTriangularRank.LinearAlgebra.Factorization.TriangularUniform

@[expose] public section

/-! The one-sided nature of the error gives a sequential separation guarantee. -/

namespace PerturbedTriangularRank.LinearAlgebra.Factorization.TriangularRank

open Matrix Finset

private theorem dual_bound {I J : Type} [Fintype J] (P : Matrix I J ℝ) (u : J → ℝ) {η : ℝ}
    (hp : ∀ i, rowMass P i = 1) (hu : ∀ k, |u k| ≤ η) (i : I) : |(P *ᵥ u) i| ≤ η := by
  change |∑ j, P i j * u j| ≤ η
  calc
    _ ≤ ∑ j, |P i j * u j| := abs_sum_le_sum_abs _ _
    _ ≤ ∑ j, |P i j| * η := sum_le_sum fun j _ => by
      rw [abs_mul]
      exact mul_le_mul_of_nonneg_left (hu j) (abs_nonneg _)
    _ = η := by rw [← sum_mul, show (∑ j, |P i j|) = 1 from hp i, one_mul]

/-- The bounded dual norm controls measurement error, and every term
before the pivot vanishes by hypothesis. -/
theorem firstDifference : FirstDifference := by
  intro I J _ _ _ P Q ε L η hnorm hA hL x y i hpre htail hm
  let z := x - y
  let A := P * Q
  have hz (j : I) (h : j < i) : z j = 0 := sub_eq_zero.mpr (hpre j h)
  have hout : |(A *ᵥ z) i| ≤ η := by
    rw [show A = P * Q from rfl, ← mulVec_mulVec]
    apply dual_bound P _ hnorm.1
    intro k
    rw [show z = x - y from rfl, mulVec_sub]
    exact hm k
  let r (j : I) := if i < j then A i j * z j else 0
  have he : (A *ᵥ z) i = z i + ∑ j, r j := by
    change (∑ j, A i j * z j) = _
    rw [show z i = ∑ j, (if i = j then z i else 0) by simp, ← sum_add_distrib]
    refine sum_congr rfl fun j _ => ?_
    rcases lt_trichotomy i j with h|h|h
    · simp [r, h, h.ne]
    · subst j
      simp [r, A, hA.1]
    · simp [r, h.ne', h.not_gt, hz j h]
  have hr : |∑ j, r j| ≤ ε * L := by
    calc
      _ ≤ ∑ j, |r j| := abs_sum_le_sum_abs _ _
      _ ≤ upperMass A i * L := by
        rw [upperMass, sum_mul]
        refine sum_le_sum fun j _ => ?_
        by_cases h : i < j
        · simp only [r, h, ite_true, abs_mul]
          exact mul_le_mul_of_nonneg_left (htail j h) (abs_nonneg _)
        · simp [r, h]
      _ ≤ _ := mul_le_mul_of_nonneg_right (hA.2.2 i) hL
  change |z i| ≤ _
  calc
    _ = |(A *ᵥ z) i - ∑ j, r j| := by rw [he, add_sub_cancel_right]
    _ ≤ _ := (abs_sub _ _).trans (add_le_add hout hr)

/-- The same measurements separate the whole signal class. -/
theorem orderedSeparation : OrderedSeparation := by
  intro n ε w L g η hw hL hgap
  obtain ⟨d, P, Q, hd, hdw, hnorm, hA, _⟩ := hw
  refine ⟨d, Q, hd, hdw, hnorm.2, ?_⟩
  intro x y hb hs hm
  by_contra hne
  let s := univ.filter fun i => x i ≠ y i
  have hn : s.Nonempty := by
    obtain ⟨i, hi⟩ := Function.ne_iff.mp hne
    exact ⟨i, mem_filter.mpr ⟨mem_univ _, hi⟩⟩
  let i := s.min' hn
  have hi : x i ≠ y i := (mem_filter.mp (s.min'_mem hn)).2
  have hpre (j : Fin n) (h : j < i) : x j = y j := by
    by_contra hne'
    exact h.not_ge (s.min'_le _ (mem_filter.mpr ⟨mem_univ _, hne'⟩))
  exact hgap.not_ge (((hs i).resolve_left hi).trans
    (firstDifference P Q hnorm hA hL x y i hpre (fun j _ => hb j) hm))

/-- The constructed panel separates bounded signals with coordinate gaps. -/
theorem ternarySeparation : TernarySeparation := by
  intro n ε L g η hn he he1 hL hgap
  exact orderedSeparation (uniformWidth hn he he1) hL hgap

end PerturbedTriangularRank.LinearAlgebra.Factorization.TriangularRank
