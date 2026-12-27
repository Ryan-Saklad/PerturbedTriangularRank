module

public import PerturbedTriangularRank.LinearAlgebra.Factorization.TriangularUniform
public import PerturbedTriangularRank.LinearAlgebra.Factorization.TriangularRankLower

@[expose] public section

/-! Matching finite bounds for one-sided absolute row mass. -/

namespace PerturbedTriangularRank.LinearAlgebra.Factorization.TriangularRank

open Real

private theorem log_shift {ε : ℝ} (he : 0 < ε) (he1 : ε ≤ 1) :
    1 + log (1 / ε) ≤ 8 * log ((1 + ε) / (7 * ε / 4)) := by
  have h0 := log_le_sub_one_of_pos (show (0 : ℝ) < 7 / 8 by norm_num)
  have heq : (8 / 7 : ℝ) = (7 / 8 : ℝ)⁻¹ := by norm_num
  have h : (8 / 7 : ℝ) / √ε ≤ (1 + ε) / (7 * ε / 4) := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    have hAM : 2 * √ε ≤ 1 + ε := by nlinarith [sq_nonneg (√ε - 1), sq_sqrt he.le]
    nlinarith [sq_sqrt he.le, mul_le_mul_of_nonneg_right hAM (sqrt_nonneg ε)]
  have h1 := log_le_log (by positivity) h
  rw [log_div (by positivity) (by positivity), heq, log_inv, log_sqrt he.le] at h1
  rw [log_div (by norm_num) he.ne', log_one]
  linarith [log_nonpos he.le he1]

private theorem log_scale {ε N : ℝ} (he : 0 < ε) (he1 : ε ≤ 1) (hn : 1 ≤ N) :
    log (4 * √N / ε) ≤ 2 * (1 + log (1 / ε) + log N) := by
  have hn' : 0 < N := zero_lt_one.trans_le hn
  rw [log_div (by positivity) he.ne', log_mul (by norm_num) (by positivity),
    log_sqrt hn'.le, log_div (by norm_num) he.ne', log_one,
    show (4 : ℝ) = 2 ^ 2 from by norm_num, log_pow]
  push_cast
  linarith [log_nonneg hn, log_nonpos he.le he1, log_le_sub_one_of_pos (show (0 : ℝ) < 2 by norm_num)]

/-- The minimum real rank and the minimum normalized ternary width
are both within absolute factors of `n (1+log(1/ε)) / (1+log(1/ε)+log n)`. -/
theorem triangularOrder : TriangularOrder := by
  intro n ε hn he he1
  have hn1 : 1 < (n : ℝ) := by exact_mod_cast (show 1 < n from hn)
  have hlog := log_pos hn1
  have hx := log_nonneg ((one_le_div he).mpr he1)
  dsimp only
  constructor
  · intro A ha
    have : NeZero n := ⟨by omega⟩
    have hl := rankLower A he he1 ha
    rw [Fintype.card_fin] at hl
    rw [div_le_iff₀ (by norm_num), div_le_iff₀ (by positivity)]
    have hm := mul_le_mul_of_nonneg_left (log_shift he he1) (Nat.cast_nonneg (α := ℝ) n)
    have hu := mul_le_mul_of_nonneg_left (log_scale he he1 hn1.le) (Nat.cast_nonneg (α := ℝ) A.rank)
    linarith
  · obtain ⟨d, P, Q, hd, hw, hrest⟩ := uniformWidth hn he he1
    refine ⟨d, P, Q, hd, ?_, hrest⟩
    rw [← mul_div_assoc, le_div_iff₀ (by positivity)]
    have hd' : (d : ℝ) ≤ n := by exact_mod_cast hd
    have hm := mul_le_mul_of_nonneg_right hd' (show 0 ≤ 1 + log (1 / ε) by positivity)
    have hu := (le_div_iff₀ hlog).mp hw
    nlinarith

end PerturbedTriangularRank.LinearAlgebra.Factorization.TriangularRank
