module

public import PerturbedTriangularRank.LinearAlgebra.Factorization.TriangularColoring
public import PerturbedTriangularRank.LinearAlgebra.Factorization.TriangularLargeStatement

@[expose] public section

/-! Duplicating both factors matches the lower bound from reverse greedy coloring. -/

namespace PerturbedTriangularRank.LinearAlgebra.Factorization.TriangularRank

open Finset

variable {I J : Type} [Fintype I] [LinearOrder I] [Fintype J] {n t k m : ℕ}

private theorem within_copy (r : Fin t) :
    ∑ l : Fin t, (if r < l then (1 : ℝ) else 0) ≤ (t : ℝ) - 1 := by
  have h : (∑ l : Fin t, ((if r < l then (1 : ℝ) else 0) +
      (if r = l then 1 else 0))) ≤ ∑ _ : Fin t, (1 : ℝ) := by
    refine sum_le_sum fun l _ => ?_
    by_cases h : r = l
    · simp [h]
    · by_cases h' : r < l <;> simp [h, h']
  simp only [sum_add_distrib, sum_ite_eq, mem_univ, ite_true, sum_const, card_univ,
    Fintype.card_fin, nsmul_eq_mul, mul_one] at h
  linarith

private theorem duplicate_mass (A : Matrix I I ℝ) (hd : ∀ i, A i i = 1) (i : I)
    (r : Fin t) :
    upperMass (A.submatrix (fun x : I ×ₗ Fin t => (ofLex x).1)
      (fun x => (ofLex x).1)) (toLex (i, r)) ≤
      t * upperMass A i + (t - 1 : ℝ) := by
  rw [upperMass, sum_pair]
  calc
    _ = ∑ j, ((t : ℝ) * (if i < j then |A i j| else 0) +
        if i = j then ∑ l : Fin t, (if r < l then (1 : ℝ) else 0) else 0) := by
      refine sum_congr rfl fun j _ => ?_
      by_cases h : i = j
      · subst j
        simp [Prod.Lex.toLex_lt_toLex, hd]
      · by_cases h' : i < j <;> simp [Prod.Lex.toLex_lt_toLex, h, h']
    _ ≤ _ := by
      rw [sum_add_distrib, ← mul_sum, sum_ite_eq, ite_eq_left (mem_univ _)]
      exact add_le_add_right (within_copy r) _

private theorem duplicate_width {w C : ℝ} (hw : WidthAt m 1 w) (hn : n ≤ m * t)
    (hc : 1 ≤ C) (ht : 2 * (t : ℝ) - 1 ≤ C) : WidthAt n C w := by
  obtain ⟨d, P, Q, _, hd, ⟨hp,hq⟩, ⟨hdiag, _, ha⟩, _⟩ := hw
  let g := fun x : Fin m ×ₗ Fin t => (ofLex x).1
  let U := P.submatrix g id
  let V := Q.submatrix id g
  have hprod : U * V = (P * Q).submatrix g g := rfl
  have hsize : n ≤ (univ : Finset (Fin m ×ₗ Fin t)).card := by simpa using hn
  obtain ⟨s, _, hs⟩ := exists_subset_card_eq hsize
  refine restrict_width U V (fun x => hp (g x)) (fun i x => hq i (g x))
    (fun x => hdiag (g x)) (zero_le_one.trans hc) (by simpa using hd) (s.orderEmbOfFin hs) ?_
  intro i
  rw [hprod]
  generalize s.orderEmbOfFin hs i = x
  rcases x with ⟨j,r⟩
  exact (duplicate_mass _ hdiag j r).trans (by
    have hu := mul_le_mul_of_nonneg_left (ha j) (Nat.cast_nonneg (α := ℝ) t)
    linarith)

/-- Budgets at least one scale the effective dimension by the ceiling
of the budget. The lower bound allows arbitrary upper entries within that budget. -/
theorem largeBudgetOrder : LargeBudgetOrder := by
  intro n k m C _ hk hm hc hk1 hck hsmall hlarge
  constructor
  · intro A hd hl ha
    exact large_rank_lower A hk hm (by simpa using hsmall) hd hl fun i => (ha i).trans hck
  · let t := (k + 2) / 3
    have hkt : k ≤ 3 * t := by unfold t; omega
    have ht : 2 * (t : ℝ) - 1 ≤ C := by
      by_cases h : k = 1
      · have : t = 1 := by unfold t; omega
        rw [this, Nat.cast_one]
        linarith
      · have ha : 2 * t ≤ k := by unfold t; omega
        have hb : 2 * (t : ℝ) ≤ k := by exact_mod_cast ha
        linarith
    have hn : n ≤ 3 * m * t := hlarge.trans
      ((Nat.mul_le_mul_right m hkt).trans_eq (by ring))
    have hw := (triangularOrder (n := 3 * m) (ε := 1) (by omega) zero_lt_one le_rfl).2
    refine (duplicate_width hw hn hc ht).mono ?_
    have hm1 : 1 ≤ (m : ℝ) := by exact_mod_cast (show 1 ≤ m from hm)
    have hlo := Real.log_nonneg hm1
    have hlog := Real.log_le_log (by linarith : 0 < (m : ℝ))
      (by linarith : (m : ℝ) ≤ 3 * m)
    simp only [div_one, Real.log_one, add_zero, mul_one, Nat.cast_mul, Nat.cast_ofNat]
    rw [← mul_div_assoc, show 1201 * (3 * (m : ℝ)) = 3603 * m by ring]
    exact div_le_div_of_nonneg_left (by positivity) (by positivity) (by linarith)

end PerturbedTriangularRank.LinearAlgebra.Factorization.TriangularRank
