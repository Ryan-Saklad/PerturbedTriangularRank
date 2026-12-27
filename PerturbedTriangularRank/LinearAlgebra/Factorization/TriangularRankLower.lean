module

public import PerturbedTriangularRank.LinearAlgebra.Factorization.TriangularRankStatement
public import PerturbedTriangularRank.LinearAlgebra.SingularValues.GramHadamard

@[expose] public section

/-! # A determinant bound for one-sided perturbations

Milo (arXiv:2612.14876v3) studies entrywise perturbations. For an aggregate
row bound we use a diagonal shift and multilinearity, keeping only sets of
independent rows in the determinant expansion.
-/

namespace PerturbedTriangularRank.LinearAlgebra.Factorization.TriangularRank

open Matrix Finset

variable {I : Type} [Fintype I]

private theorem card_le_rank_of_shared_rows [DecidableEq I]
    (A M : Matrix I I ℝ) (s : Finset I) (h : M.det ≠ 0)
    (he : ∀ i ∈ s, ∀ j, A i j = M i j) : s.card ≤ A.rank := by
  have hi : IsUnit M.det := isUnit_iff_ne_zero.mpr h
  have hmul : A.submatrix (Subtype.val : ↥s → I) id *
      M⁻¹.submatrix id (Subtype.val : ↥s → I) = 1 := by
    ext i j
    have hu := congrArg (fun B : Matrix I I ℝ => B i j) (M.mul_nonsing_inv hi)
    have hid : ((1 : Matrix I I ℝ) i j) = (1 : Matrix (↥s) (↥s) ℝ) i j := by
      rw [Matrix.one_apply, Matrix.one_apply]
      simp only [Subtype.val_inj]
    rw [← hid, ← hu]
    change (∑ k, A i k * M⁻¹ k j) = ∑ k, M i k * M⁻¹ k j
    exact sum_congr rfl fun k _ => by rw [he i i.property]
  have hle := rank_mul_le_left (A.submatrix (Subtype.val : ↥s → I) id)
    (M⁻¹.submatrix id (Subtype.val : ↥s → I))
  rw [hmul, rank_one, Fintype.card_coe] at hle
  exact hle.trans (rank_submatrix_le A _ _)

private theorem det_mixed_le [DecidableEq I] (A B : Matrix I I ℝ) (s : Finset I)
    {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hA : ∀ i, ∑ j, A i j ^ 2 ≤ a ^ 2) (hB : ∀ i, ∑ j, B i j ^ 2 ≤ b ^ 2) :
    |(of (s.piecewise A B)).det| ≤ a ^ s.card * b ^ sᶜ.card := by
  let M := of (s.piecewise A B)
  have hg := PerturbedTriangularRank.LinearAlgebra.SingularValues.det_gram_le_prod_sq_norm Mᵀ
  rw [transpose_transpose, det_mul, det_transpose, ← sq] at hg
  apply (sq_le_sq₀ (abs_nonneg _) (by positivity)).mp
  rw [sq_abs]
  refine hg.trans ?_
  rw [← Finset.prod_mul_prod_compl s, mul_pow, pow_right_comm a, pow_right_comm b,
    ← prod_const, ← prod_const]
  refine mul_le_mul (prod_le_prod₀ (fun _ _ => by positivity) fun i hi => ?_)
    (prod_le_prod₀ (fun _ _ => by positivity) fun i hi => ?_) (by positivity) (by positivity)
  · simpa [M, Finset.piecewise, hi] using hA i
  · have hni : i ∉ s := mem_compl.mp hi
    simpa [M, Finset.piecewise, hni] using hB i

/-- In a row expansion of `det(A+B)` no nonzero term uses more than
`rank A` rows of `A`. Weighting each such row by a contraction gives the bound. -/
theorem weightedDeterminant : WeightedDeterminant := by
  intro I _ _ A B a b q ha hb hq hq1 hA hB
  have hsum : (A + B).det = ∑ s : Finset I, (of (s.piecewise A B)).det :=
    detRowAlternating.toMultilinearMap.map_add_univ A B
  have hprod := Fintype.prod_add (fun _ : I => q * a) (fun _ => b)
  simp only [prod_const, card_univ] at hprod
  rw [hsum, hprod]
  refine (mul_le_mul_of_nonneg_right (abs_sum_le_sum_abs _ _) (by positivity)).trans ?_
  rw [sum_mul]
  refine sum_le_sum fun s _ => ?_
  by_cases h : (of (s.piecewise A B)).det = 0
  · rw [h, abs_zero, zero_mul]
    positivity
  have hs := card_le_rank_of_shared_rows A (of (s.piecewise A B)) s h
    (fun i hi j => by simp [Finset.piecewise, hi])
  have hlo := pow_le_pow_of_le_one hq hq1 hs
  refine (mul_le_mul (det_mixed_le A B s ha hb hA hB) hlo (by positivity)
    (by positivity)).trans_eq ?_
  rw [mul_pow]
  ring

private theorem shifted_row {ε : ℝ} [LinearOrder I] (A : Matrix I I ℝ) (i : I)
    (h : upperMass A i ≤ ε) :
    ∑ j, (if i = j then ε else if i < j then - A i j else 0) ^ 2 ≤ (3 * ε / 2) ^ 2 := by
  let f (j : I) := if i < j then |A i j| else 0
  have hf (j : I) (_ : j ∈ univ) : 0 ≤ f j := by unfold f; split <;> positivity
  have hsum := (Finset.sum_sq_le_sq_sum_of_nonneg hf).trans
    (pow_le_pow_left₀ (sum_nonneg hf) h 2)
  have he (j : I) :
      (if i = j then ε else if i < j then - A i j else 0) ^ 2 =
        (if i = j then ε ^ 2 else 0) + f j ^ 2 := by
    by_cases h1 : i = j
    · simp [h1, f]
    · by_cases h2 : i < j <;> simp [h1, h2, f]
  simp_rw [he]
  rw [sum_add_distrib]
  simp only [sum_ite_eq, mem_univ, ite_true]
  nlinarith [sq_nonneg ε]

/-- A unit diagonal becomes `1+ε` after adding the same shift used to control the
strict upper row. Hadamard's inequality then costs only `√n` per independent row. -/
theorem rankLower : RankLower := by
  intro I _ _ _ A ε hε hε1 hA
  let n : ℝ := Fintype.card I
  have hn : 1 ≤ n := by
    unfold n
    exact_mod_cast (show 1 ≤ Fintype.card I from Fintype.card_pos)
  have hroot : 1 ≤ Real.sqrt n := Real.one_le_sqrt.mpr hn
  let B : Matrix I I ℝ := of fun i j =>
    if i = j then ε else if i < j then - A i j else 0
  have ht : (A + B).IsLowerTriangular := by
    intro i j hij
    change i < j at hij
    simp [B, hij, hij.ne]
  have hd : (A + B).det = (1 + ε) ^ Fintype.card I := by
    rw [det_of_isLowerTriangular _ ht]
    simp [B, hA.1]
  have ha (i : I) : ∑ j, A i j ^ 2 ≤ Real.sqrt n ^ 2 := by
    rw [Real.sq_sqrt (by linarith : 0 ≤ n)]
    calc
      _ ≤ ∑ _j : I, (1 : ℝ) ^ 2 := sum_le_sum fun j _ =>
        (sq_le_sq.mpr (by simpa using hA.2.1 i j))
      _ = n := by simp [n]
  have hb (i : I) : ∑ j, B i j ^ 2 ≤ (3 * ε / 2) ^ 2 := shifted_row A i (hA.2.2 i)
  let q := ε / (4 * Real.sqrt n)
  have hq : 0 < q := by
    have : 0 < Real.sqrt n := by linarith
    unfold q
    positivity
  have hq1 : q ≤ 1 := (div_le_one (by linarith : 0 < 4 * Real.sqrt n)).mpr (by linarith)
  have h := weightedDeterminant A B (Real.sqrt_nonneg n) (by positivity) hq.le hq1 ha hb
  have hx : q * Real.sqrt n + 3 * ε / 2 = 7 * ε / 4 := by
    have : 0 < Real.sqrt n := by linarith
    unfold q
    field_simp
    ring
  rw [hd, abs_of_pos (by positivity), hx] at h
  have hlog := Real.log_le_log (by positivity) h
  have hqinv : 4 * Real.sqrt (Fintype.card I) / ε = q⁻¹ := by simp [q, n]
  rw [Real.log_mul (by positivity) (by positivity), Real.log_pow, Real.log_pow, Real.log_pow] at hlog
  rw [hqinv, Real.log_inv, Real.log_div (by positivity) (by positivity)]
  linarith

end PerturbedTriangularRank.LinearAlgebra.Factorization.TriangularRank
