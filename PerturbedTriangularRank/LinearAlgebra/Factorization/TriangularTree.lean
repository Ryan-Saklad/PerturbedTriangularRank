module

public import PerturbedTriangularRank.LinearAlgebra.Factorization.TriangularPanel

@[expose] public section

/-! # Balanced binary decompositions with any number of leaves

The split cost has a constant part for each of the `m-1` internal vertices.
Its height-dependent part is bounded by summing all heights in a complete tree.
-/

namespace PerturbedTriangularRank.LinearAlgebra.Factorization.TriangularRank

open Finset

noncomputable section

/-- A bound for the sum of the heights of internal vertices. -/
def heightCost : ℕ → ℕ
  | 0 => 0
  | h + 1 => h + 1 + 2 * heightCost h

theorem heightCost_add (h : ℕ) : heightCost h + (h + 2) = 2 * 2 ^ h := by
  induction h with
  | zero => decide
  | succ h ih => rw [heightCost, pow_succ]; omega

/-- The cost of all cross terms accumulated up to height `h`. -/
def loss (q : ℝ) (h : ℕ) : ℝ := q * (1 - (1 / 2 : ℝ) ^ h)

theorem loss_nonneg {q : ℝ} (hq : 0 ≤ q) (h : ℕ) : 0 ≤ loss q h :=
  mul_nonneg hq (sub_nonneg.mpr (pow_le_one₀ (by norm_num) (by norm_num)))

theorem loss_le {q : ℝ} (hq : 0 ≤ q) (h : ℕ) : loss q h ≤ q :=
  mul_le_of_le_one_right hq (sub_le_self _ (by positivity))

private theorem next_loss {q p : ℝ} {a b : ℕ} (hq : 0 ≤ q) (hq1 : q ≤ 1)
    (ha : beta p ^ a ≤ q / 2) (hb : beta p ^ b ≤ 1 / 2) (h : ℕ) :
    loss q h + beta p ^ (a + b * (h + 1)) * (1 + loss q h) ≤ loss q (h + 1) := by
  have hu := loss_nonneg hq h
  have hu1 := (loss_le hq h).trans hq1
  have hβ := beta_pos p
  rw [pow_add, pow_mul]
  calc
    _ ≤ loss q h + (q / 2) * (1 / 2 : ℝ) ^ (h + 1) * 2 := by
      apply add_le_add_right
      exact mul_le_mul (mul_le_mul ha (pow_le_pow_left₀ (by positivity) hb _)
        (by positivity) (by positivity)) (by linarith) (by linarith) (by positivity)
    _ = _ := by unfold loss; rw [pow_succ]; ring

private def Panel.enlarge {I J : Type} [Fintype I] [Fintype J] [LinearOrder I] [LinearOrder J]
    {p u v : ℝ} (x : Panel I J p u) (h : u ≤ v) : Panel I J p v :=
  { x with
    upper := x.upper.trans (mul_le_mul_of_nonneg_left h (by positivity))
    entry := x.entry.trans (mul_le_mul_of_nonneg_left (by linarith) (by positivity)) }

/-- In a tree with `m` leaves there are exactly `m` times as many rows
as internal coordinates. The common size is bounded in terms of the two
parts of the split cost. -/
theorem tree_exists {p q : ℝ} (hp : 0 < p) (hp1 : p ≤ 1) (hq : 0 ≤ q) (hq1 : q ≤ 1)
    (a b : ℕ) (ha : beta p ^ a ≤ q / 2) (hb : beta p ^ b ≤ 1 / 2)
    (h m : ℕ) (hm : 0 < m) (hmh : m ≤ 2 ^ h) :
    ∃ (I J : Type) (_ : Fintype I) (_ : Fintype J) (_ : LinearOrder I) (_ : LinearOrder J),
      Fintype.card I = m * Fintype.card J ∧ 0 < Fintype.card J ∧
      Fintype.card J ≤ 2 ^ (a * (m - 1) + b * heightCost h) ∧
      Nonempty (Panel I J p (loss q h)) := by
  induction h generalizing m with
  | zero =>
    rw [pow_zero] at hmh
    have : m = 1 := by omega
    subst m
    exact ⟨Fin 1, Fin 1, inferInstance, inferInstance, inferInstance, inferInstance,
      by simp, by simp, by simp [heightCost], ⟨leaf hp (loss_nonneg hq _)⟩⟩
  | succ h ih =>
    by_cases hm1 : m = 1
    · subst m
      exact ⟨Fin 1, Fin 1, inferInstance, inferInstance, inferInstance, inferInstance,
        by simp, by simp, by rw [Fintype.card_fin]; exact Nat.one_le_pow _ _ (by decide),
        ⟨leaf hp (loss_nonneg hq _)⟩⟩
    rw [pow_succ] at hmh
    let l := m / 2
    let r := m - l
    have hl : 0 < l := by unfold l; omega
    have hr : 0 < r := by unfold r l; omega
    have hlr : l + r = m := by unfold r l; omega
    obtain ⟨I, J, fi, fj, oi, oj, hi, hj, hj', ⟨x⟩⟩ :=
      ih l hl (by unfold l; omega)
    obtain ⟨K, L, fk, fl, ok, ol, hk, hl0, hl', ⟨y⟩⟩ :=
      ih r hr (by unfold r l; omega)
    obtain ⟨R, fr, ordr, hR, ⟨s⟩⟩ := split_exists p (a + b * (h + 1))
    have hb0 := pow_nonneg (beta_pos p).le (a + b * (h + 1))
    refine ⟨JoinRows R I J K L, JoinWidth R J L, inferInstance, inferInstance, inferInstance,
      inferInstance, ?_, ?_, ?_,
      ⟨(join s x y hp hp1 (loss_nonneg hq _) hb0).enlarge (next_loss hq hq1 ha hb h)⟩⟩
    · simp only [JoinRows, JoinWidth, Fintype.card_lex, Fintype.card_sum,
        Fintype.card_prod, hi, hk]
      rw [← hlr]
      ring
    · simp only [JoinWidth, Fintype.card_lex, Fintype.card_prod, hR]
      positivity
    · simp only [JoinWidth, Fintype.card_lex, Fintype.card_prod, hR]
      refine (Nat.mul_le_mul_left _ (Nat.mul_le_mul hj' hl')).trans_eq ?_
      rw [← pow_add, ← pow_add, heightCost]
      have hm2 : m - 1 = 1 + (l - 1) + (r - 1) := by omega
      rw [hm2]
      congr 1
      ring

end

end PerturbedTriangularRank.LinearAlgebra.Factorization.TriangularRank
