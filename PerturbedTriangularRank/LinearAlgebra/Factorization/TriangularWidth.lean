module

public import PerturbedTriangularRank.LinearAlgebra.Factorization.TriangularTree
public import PerturbedTriangularRank.LinearAlgebra.Factorization.TriangularRestriction
public import Mathlib.Data.Nat.Log

@[expose] public section

/-! # Width at all finite sizes

Block repetition followed by an ordered restriction avoids a loss from
rounding the dimension down to a power of two.
-/

namespace PerturbedTriangularRank.LinearAlgebra.Factorization.TriangularRank

open Finset

noncomputable section

variable {I J : Type} [Fintype I] [Fintype J] [LinearOrder I] [LinearOrder J]

private theorem repeat_width {p ε δ : ℝ} {n m : ℕ} (hp : 0 < p)
    (hε : 0 < ε) (hδ : δ < 1) (hm : 0 < m) (hj : 0 < Fintype.card J)
    (hi : Fintype.card I = m * Fintype.card J) (x : Panel I J p (δ * ε ^ p)) :
    WidthAt n ε (n / ((1 - δ) * m) + Fintype.card J) := by
  have hd : 0 < 1 - δ := sub_pos.mpr hδ
  have hi' : 0 < Fintype.card I := hi.symm ▸ Nat.mul_pos hm hj
  let t := ⌈(n : ℝ) / ((1 - δ) * Fintype.card I)⌉₊
  let D : Matrix (Fin t) (Fin t) ℝ := 1
  have unitD : UnitRows D := rowMass_one
  have lowerD : D.IsLowerTriangular := by
    intro i j h
    change i < j at h
    simp [D, h.ne]
  have diaD : ∀ i, D i i = 1 := by simp [D]
  refine extract_width (lexKron D x.P) (lexKron D x.Q) (unitD.lexKron x.unitP)
    (ternary_one.lexKron x.signQ) ?_ hε hp (δ := δ) ?_ ?_ ?_
  · rw [tensor_mul, show D * D = D from Matrix.one_mul _]
    exact diagonal_tensor diaD x.diagonal
  · simp only [Fintype.card_lex, Fintype.card_prod, Fintype.card_fin, Nat.cast_mul]
    have hl : n / ((1 - δ) * Fintype.card I) ≤ (t : ℝ) := Nat.le_ceil _
    refine ((div_le_iff₀ (by positivity)).mp hl).trans_eq ?_
    ring
  · simp only [Fintype.card_lex, Fintype.card_prod, Fintype.card_fin, Nat.cast_mul]
    have ht : (t : ℝ) < n / ((1 - δ) * Fintype.card I) + 1 :=
      Nat.ceil_lt_add_one (by positivity)
    refine (mul_le_mul_of_nonneg_right ht.le (by positivity : 0 ≤ (Fintype.card J : ℝ))).trans_eq ?_
    rw [hi, Nat.cast_mul]
    field_simp
  · rw [tensor_mul, show D * D = D from Matrix.one_mul _, sum_pair]
    simp only [upperMass_leading _ lowerD diaD, sum_const, card_univ, nsmul_eq_mul,
      Fintype.card_lex, Fintype.card_prod, Nat.cast_mul, mul_assoc]
    exact mul_le_mul_of_nonneg_left x.upper (by positivity)

private theorem clog_cost {m : ℕ} (hm : 0 < m) : heightCost (Nat.clog 2 m) ≤ 4 * m := by
  have he := heightCost_add (Nat.clog 2 m)
  by_cases h : Nat.clog 2 m = 0
  · rw [h, heightCost]
    omega
  have hl : 2 ^ (Nat.clog 2 m - 1) < m := Nat.pow_lt_of_lt_clog (by omega)
  have hz : 2 ^ Nat.clog 2 m = 2 ^ (Nat.clog 2 m - 1) * 2 := by
    rw [← pow_succ, Nat.sub_add_cancel (by omega)]
  omega

/-- Every integer leaf count works. The price of rounding the number
of blocks up is bounded by the width of one tree. -/
theorem parametricWidth : ParametricWidth := by
  intro n m a b p ε δ _ hm hp hp1 he he1 hd hd1 ha hb
  have hq : 0 ≤ δ * ε ^ p := by positivity
  have hq1 : δ * ε ^ p ≤ 1 :=
    (mul_le_of_le_one_right hd.le (Real.rpow_le_one he.le he1 hp.le)).trans hd1.le
  let h := Nat.clog 2 m
  obtain ⟨I, J, fi, fj, oi, oj, hI, hJ, hw, ⟨x⟩⟩ := tree_exists hp hp1 hq hq1 a b ha hb
    h m hm (Nat.le_pow_clog (by decide) _)
  have x' : Panel I J p (δ * ε ^ p) :=
    { x with
      upper := x.upper.trans (mul_le_mul_of_nonneg_left (loss_le hq _) (by positivity))
      entry := x.entry.trans (mul_le_mul_of_nonneg_left (by linarith [loss_le hq h]) (by positivity)) }
  refine (repeat_width hp he hd1 hm hJ hI x').mono (add_le_add_right ?_ _)
  have hn : a * (m - 1) + b * heightCost h ≤ m * (a + 4 * b) := by
    refine (Nat.add_le_add (Nat.mul_le_mul_left a (Nat.sub_le _ _))
      (Nat.mul_le_mul_left b (clog_cost hm))).trans_eq ?_
    ring
  exact_mod_cast hw.trans (Nat.pow_le_pow_right (by decide) hn)

end

end PerturbedTriangularRank.LinearAlgebra.Factorization.TriangularRank
