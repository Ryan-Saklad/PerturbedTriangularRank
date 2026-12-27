module

public import PerturbedTriangularRank.LinearAlgebra.Factorization.TriangularWidth

@[expose] public section

/-! Explicit constants for the triangular factorization. -/

namespace PerturbedTriangularRank.LinearAlgebra.Factorization.TriangularRank

open Real

private theorem bit_bound : beta (1 / 2) ^ 21 ≤ 1 / 2 := by
  have h1 : √(1 / 2 : ℝ) ≤ 708 / 1000 := by
    nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 1 / 2)]
  have h2 : √(3 / 2 : ℝ) ≤ 1225 / 1000 := by
    nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3 / 2)]
  have h : beta (1 / 2) ≤ 967 / 1000 := by
    unfold beta
    rw [← sqrt_eq_rpow, ← sqrt_eq_rpow]
    linarith
  exact (pow_le_pow_left₀ (beta_pos _).le h 21).trans (by norm_num)

private theorem choose_length {ε : ℝ} (he : 0 < ε) (he1 : ε ≤ 1) :
    ∃ a : ℕ, beta (1 / 2) ^ a ≤ 1 / 2 * ε ^ (1 / 2 : ℝ) / 2 ∧
      8 * ((a : ℝ) + 4 * 21) * log 2 + 2 ≤ 84 * log (1 / ε) + 1200 := by
  let u := ⌈log (1 / ε) / (2 * log 2)⌉₊
  have h2 : 0 < log 2 := log_pos (by norm_num)
  have hL : 0 ≤ log (1 / ε) := log_nonneg ((one_le_div he).mpr he1)
  have hlow : log (1 / ε) ≤ u * (2 * log 2) :=
    (div_le_iff₀ (by positivity)).mp (Nat.le_ceil _)
  have hhi : (u : ℝ) * (2 * log 2) < log (1 / ε) + 2 * log 2 := by
    have h : (u : ℝ) < log (1 / ε) / (2 * log 2) + 1 := Nat.ceil_lt_add_one (by positivity)
    linarith [(lt_div_iff₀ (by positivity : 0 < 2 * log 2)).mp (sub_lt_iff_lt_add.mpr h)]
  have hp : (1 / 2 : ℝ) ^ u ≤ ε ^ (1 / 2 : ℝ) := by
    apply (log_le_log_iff (by positivity) (by positivity)).mp
    rw [log_pow, log_rpow he, log_div (by norm_num) (by norm_num), log_one]
    rw [log_div (by norm_num) he.ne', log_one] at hlow
    linarith
  refine ⟨21 * (u + 2), ?_, ?_⟩
  · rw [pow_mul]
    refine (pow_le_pow_left₀ (by have := beta_pos (1 / 2); positivity) bit_bound _).trans ?_
    rw [pow_add]
    linarith
  · push_cast
    linarith [log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)]

private theorem fill_dimension {n : ℕ} (hn : 2 ≤ n) (a : ℕ) {ε : ℝ}
    (he : 0 < ε) (he1 : ε ≤ 1) (ha : beta (1 / 2) ^ a ≤ 1 / 2 * ε ^ (1 / 2 : ℝ) / 2) :
    WidthAt n ε ((8 * ((a : ℝ) + 4 * 21) * log 2 + 2) * n / log n) := by
  let K := a + 4 * 21
  let H := (K : ℝ) * log 2
  have hn' : 1 < (n : ℝ) := by exact_mod_cast (show 1 < n from hn)
  have hx := log_pos hn'
  have hH : 0 < H := by
    have h2 := log_pos (by norm_num : (1 : ℝ) < 2)
    unfold H K
    positivity
  have heq : 8 * ((a : ℝ) + 4 * 21) * log 2 + 2 = 8 * H + 2 := by
    unfold H K
    push_cast
    ring
  rw [heq]
  let m := ⌊log n / (2 * H)⌋₊
  have hsmall : (m : ℝ) * (2 * H) ≤ log n :=
    (le_div_iff₀ (by positivity)).mp (Nat.floor_le (by positivity))
  have hlarge : log n < ((m : ℝ) + 1) * (2 * H) :=
    (div_lt_iff₀ (by positivity)).mp (Nat.lt_floor_add_one _)
  by_cases hzero : m = 0
  · rw [hzero, Nat.cast_zero] at hlarge
    apply widthAt_identity _ he.le
    rw [le_div_iff₀ hx, mul_comm]
    exact mul_le_mul_of_nonneg_right (by linarith) (by positivity)
  have hm : 0 < m := Nat.pos_of_ne_zero hzero
  have hml : 1 ≤ (m : ℝ) := by exact_mod_cast (show 1 ≤ m from hm)
  have hln : log n ≤ 4 * m * H := by nlinarith
  have hpow : (2 : ℝ) ^ (m * K) ≤ √(n : ℝ) := by
    apply (log_le_log_iff (by positivity) (by positivity)).mp
    rw [log_pow, log_sqrt (by positivity), Nat.cast_mul]
    unfold H at hsmall
    linarith
  have hroot : √(n : ℝ) * log n ≤ 2 * n := by
    have ht := Real.log_le_sub_one_of_pos (show 0 < √(n : ℝ) by positivity)
    rw [log_sqrt (by positivity)] at ht
    nlinarith [Real.sq_sqrt (show 0 ≤ (n : ℝ) by positivity), Real.sqrt_nonneg (n : ℝ)]
  have hwidth := parametricWidth (n := n) (m := m) (ε := ε) (δ := 1 / 2) (p := 1 / 2)
    (by omega) hm (by norm_num) (by norm_num) he he1 (by norm_num) (by norm_num) ha bit_bound
  refine hwidth.mono ?_
  rw [le_div_iff₀ hx, add_mul]
  have hfirst : n / ((1 - (1 / 2 : ℝ)) * m) * log n ≤ 8 * H * n := by
    rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
    exact (mul_le_mul_of_nonneg_left hln (by positivity : 0 ≤ (n : ℝ))).trans_eq (by ring)
  have hsecond := (mul_le_mul_of_nonneg_right hpow hx.le).trans hroot
  change _ + (2 : ℝ) ^ (m * K) * log n ≤ _
  linarith

/-- Unit-norm analysis and a ternary design suffice at every size, with
the explicit bound specialized from the fractional-moment tradeoff. -/
theorem uniformWidth : UniformWidth := by
  intro n ε hn he he1
  obtain ⟨a, ha, hcost⟩ := choose_length he he1
  refine (fill_dimension hn a he he1 ha).mono ?_
  have hlog : 0 ≤ log n := log_nonneg (by exact_mod_cast (show 1 ≤ n by omega))
  exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hcost (by positivity)) hlog

end PerturbedTriangularRank.LinearAlgebra.Factorization.TriangularRank
