module

public import PerturbedTriangularRank.LinearAlgebra.Factorization.TriangularOrder
public import Mathlib.Combinatorics.Pigeonhole

@[expose] public section

/-! Greedy coloring from the last row back to the first reduces a
large absolute row budget to one on each color class. -/

namespace PerturbedTriangularRank.LinearAlgebra.Factorization.TriangularRank

open Finset

variable {I : Type} [Fintype I] [LinearOrder I] {k m : ℕ}

private theorem color_subset (A : Matrix I I ℝ) (hk : 0 < k)
    (ha : ∀ i, upperMass A i ≤ k) (s : Finset I) :
    ∃ f : I → Fin k, ∀ i ∈ s,
      (∑ j ∈ s with f j = f i, if i < j then |A i j| else 0) ≤ 1 := by
  have : NeZero k := ⟨hk.ne'⟩
  induction s using Finset.induction_on_min with
  | empty => exact ⟨fun _ => 0, by simp⟩
  | insert i s hi ih =>
    obtain ⟨f, hf⟩ := ih
    have hni : i ∉ s := fun h => (hi i h).false
    let w (j : I) := if i < j then |A i j| else 0
    have hsum : ∑ j ∈ s, w j ≤ (univ : Finset (Fin k)).card • (1 : ℝ) := by
      simp only [card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
      exact (sum_le_sum_of_subset_of_nonneg (subset_univ _)
        (fun j _ _ => by unfold w; split <;> positivity)).trans (ha i)
    obtain ⟨c, _, hc⟩ := exists_sum_fiber_le_of_maps_to_of_sum_le_nsmul
      (f := f) (fun _ _ => mem_univ _) univ_nonempty hsum
    refine ⟨Function.update f i c, ?_⟩
    intro j hj
    rw [sum_filter, sum_insert hni]
    rcases mem_insert.mp hj with rfl|hj
    · simp only [lt_self_iff_false, ite_false, ite_self, zero_add, Function.update_self]
      rw [sum_filter] at hc
      refine le_trans (le_of_eq ?_) hc
      exact sum_congr rfl fun l hl => by simp [Function.update_of_ne (hi l hl).ne', w]
    · have hij := hi j hj
      simp only [Function.update_of_ne hij.ne', not_lt.mpr hij.le, ite_false, ite_self, zero_add]
      have h := hf j hj
      rw [sum_filter] at h
      refine le_trans (le_of_eq ?_) h
      exact sum_congr rfl fun l hl => by simp [Function.update_of_ne (hi l hl).ne']

/-- When there are more than `k(m-1)` indices and the upper row masses are
at most `k`, some ordered principal submatrix of size `m` has masses at most one. -/
theorem unit_budget_submatrix (A : Matrix I I ℝ) (hk : 0 < k)
    (hn : k * (m - 1) < Fintype.card I) (ha : ∀ i, upperMass A i ≤ k) :
    ∃ e : Fin m ↪o I, ∀ i, upperMass (A.submatrix e e) i ≤ 1 := by
  obtain ⟨f, hf⟩ := color_subset A hk ha univ
  obtain ⟨c, _, hc⟩ := exists_lt_card_fiber_of_mul_lt_card_of_maps_to
    (s := univ) (t := univ) (f := f) (n := m - 1)
    (fun _ _ => mem_univ _) (by simpa using hn)
  obtain ⟨s, hs, hm⟩ := exists_subset_card_eq (show m ≤ (univ.filter fun i => f i = c).card by omega)
  let e := s.orderEmbOfFin hm
  have he (i : Fin m) : f (e i) = c := (mem_filter.mp (hs (s.orderEmbOfFin_mem hm i))).2
  refine ⟨e, fun i => ?_⟩
  have hsub : univ.image e ⊆ univ.filter (fun j => f j = f (e i)) := by
    intro j hj
    obtain ⟨l, _, rfl⟩ := mem_image.mp hj
    exact mem_filter.mpr ⟨mem_univ _, (he l).trans (he i).symm⟩
  have h := (sum_le_sum_of_subset_of_nonneg
    (f := fun j => if e i < j then |A (e i) j| else 0) hsub
    (fun j _ _ => by split <;> positivity)).trans (hf (e i) (mem_univ _))
  rw [sum_image e.injective.injOn] at h
  simpa [upperMass] using h

private theorem rank_at_one (hm : 0 < m) (A : Matrix (Fin m) (Fin m) ℝ) (h : Admissible 1 A) :
    m / (16 * (1 + Real.log m)) ≤ A.rank := by
  by_cases h1 : m = 1
  · subst m
    have hA : A = 1 := by
      ext i j
      have := Subsingleton.elim i j
      subst j
      simp [h.1]
    rw [hA, Matrix.rank_one]
    norm_num
  have hl := (triangularOrder (n := m) (ε := 1) (by omega) zero_lt_one le_rfl).1 A h
  simpa [div_div, mul_comm] using hl

/-- The principal panel may be chosen first, before using any lower
entry bound. Its upper entries are then automatically bounded by one. -/
theorem large_rank_lower (A : Matrix I I ℝ) (hk : 0 < k) (hm : 0 < m)
    (hn : k * (m - 1) < Fintype.card I) (hd : ∀ i, A i i = 1)
    (hl : ∀ i j, j < i → |A i j| ≤ 1) (ha : ∀ i, upperMass A i ≤ k) :
    m / (16 * (1 + Real.log m)) ≤ A.rank := by
  obtain ⟨e, he⟩ := unit_budget_submatrix A hk hn ha
  refine (rank_at_one hm (A.submatrix e e) ⟨fun i => hd _, ?_, he⟩).trans ?_
  · intro i j
    rcases lt_trichotomy i j with h|h|h
    · have hentry := single_le_sum (s := univ)
        (f := fun l => if i < l then |A (e i) (e l)| else 0)
        (fun l _ => by split <;> positivity) (mem_univ j)
      simp only [h, ite_true] at hentry
      exact hentry.trans (he i)
    · subst j
      simp [hd]
    · exact hl _ _ (e.strictMono h)
  · exact_mod_cast A.rank_submatrix_le e e

end PerturbedTriangularRank.LinearAlgebra.Factorization.TriangularRank
