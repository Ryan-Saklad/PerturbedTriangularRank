module

public import PerturbedTriangularRank.LinearAlgebra.Factorization.TriangularSplit

@[expose] public section

/-! # Joining two ordered panels

The auxiliary moment budget is for the cost of entering a subtree from
its left. It allows a whole subtree to be charged at a single split.
-/

namespace PerturbedTriangularRank.LinearAlgebra.Factorization.TriangularRank

open Matrix Finset

noncomputable section

variable {R I J K L : Type} [Fintype R] [Fintype I] [Fintype J] [Fintype K] [Fintype L]

private theorem cross_bound {p u b v : ℝ} (hp : 0 < p) (hp1 : p ≤ 1) (hb : 0 ≤ b)
    {f : R → ℝ} {g : I → ℝ} {h : L → ℝ}
    (hf : ∀ r, 0 ≤ f r) (hg : ∀ i, 0 ≤ g i) (hh : ∀ l, 0 ≤ h l)
    (sf : ∑ r, f r ^ p ≤ Fintype.card R * b) (sg : ∑ i, g i ^ p ≤ Fintype.card I * u)
    (sh : ∑ l, h l ^ p ≤ Fintype.card L * v) :
    (∑ r, ∑ i, ∑ l, (g i + f r * h l) ^ p) ≤
      Fintype.card R * (Fintype.card I * (Fintype.card L : ℝ)) * (u + b * v) := by
  calc
    _ ≤ ∑ r, ∑ i, ∑ l, (g i ^ p + f r ^ p * h l ^ p) := by
      refine sum_le_sum fun r _ => sum_le_sum fun i _ => sum_le_sum fun l _ => ?_
      rw [← Real.mul_rpow (hf r) (hh l)]
      exact Real.rpow_add_le_add_rpow (hg i) (mul_nonneg (hf r) (hh l)) hp.le hp1
    _ = Fintype.card R * ((Fintype.card L : ℝ) * ∑ i, g i ^ p) +
         Fintype.card I * ((∑ r, f r ^ p) * ∑ l, h l ^ p) := by
      simp only [sum_add_distrib, sum_const, card_univ, nsmul_eq_mul, ← mul_sum, ← sum_mul]
    _ ≤ Fintype.card R * ((Fintype.card L : ℝ) * (Fintype.card I * u)) +
         Fintype.card I * ((Fintype.card R * b) * (Fintype.card L * v)) := by
      apply add_le_add
      · exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left sg (by positivity))
          (by positivity)
      · exact mul_le_mul_of_nonneg_left (mul_le_mul sf sh
          (sum_nonneg fun l _ => Real.rpow_nonneg (hh l) _) (by positivity)) (by positivity)
    _ = _ := by ring

variable [LinearOrder R] [LinearOrder I] [LinearOrder J] [LinearOrder K] [LinearOrder L]

/-- A panel consists of one analysis/design pair and one auxiliary inverse pair.
The upper cost and the entry cost are bounded in fractional mean. -/
structure Panel (I J : Type) [Fintype I] [Fintype J] [LinearOrder I] [LinearOrder J]
    (p u : ℝ) where
  P : Matrix I J ℝ
  Q : Matrix J I ℝ
  B : Matrix J J ℝ
  H : Matrix J J ℝ
  unitP : UnitRows P
  unitB : UnitRows B
  signQ : Ternary Q
  signH : Ternary H
  cancel : B * H = 1
  diagonal : ∀ i, (P * Q) i i = 1
  upper : (∑ i, upperMass (P * Q) i ^ p) ≤ Fintype.card I * u
  entry : (∑ j, rowMass (B * Q) j ^ p) ≤ Fintype.card J * (1 + u)

variable {p u b : ℝ}

/-- A single row and column, with no upper cost. -/
def leaf (hp : 0 < p) (hu : 0 ≤ u) : Panel (Fin 1) (Fin 1) p u where
  P := 1
  Q := 1
  B := 1
  H := 1
  unitP := rowMass_one
  unitB := rowMass_one
  signQ := ternary_one
  signH := ternary_one
  cancel := one_mul _
  diagonal := by simp
  upper := by simpa [Real.zero_rpow hp.ne'] using hu
  entry := by simp [hu]

/-- The indices at a join include both child panels, ordered first by branch,
then by the new split coordinate. -/
abbrev JoinRows (R I J K L : Type) :=
  (R ×ₗ (I ×ₗ L)) ⊕ₗ (R ×ₗ (J ×ₗ K))

/-- A common coordinate space serves both branches at a join. -/
abbrev JoinWidth (R J L : Type) := R ×ₗ (J ×ₗ L)

variable (s : Split R p b) (x : Panel I J p u) (y : Panel K L p u)

/-- The combined analysis uses the two inverse matrices on a left branch
and inserts identities on a right branch. -/
def joinedP : Matrix (JoinRows R I J K L) (JoinWidth R J L) ℝ :=
  rows (lexKron s.B (lexKron x.P y.B)) (lexKron 1 (lexKron 1 y.P))

/-- The design uses the matching sign matrix on a left branch and the
unit lower triangular split on a right branch. -/
def joinedQ : Matrix (JoinWidth R J L) (JoinRows R I J K L) ℝ :=
  cols (lexKron s.H (lexKron x.Q y.H)) (lexKron s.L (lexKron 1 y.Q))

private theorem left_upper (r : R) (i : I) (l : L) :
    upperMass (joinedP s x y * joinedQ s x y) (Sum.inlₗ (toLex (r, toLex (i, l)))) =
      upperMass (x.P * x.Q) i + rowMass (s.B * s.L) r * rowMass (y.B * y.Q) l := by
  rw [joinedP, joinedQ, upperMass_inl]
  simp only [tensor_mul, s.cancel, y.cancel, Matrix.mul_one, rowMass_tensor,
    x.unitP i, one_mul]
  rw [upperMass_leading _ (by intro i j h; change i < j at h; simp [h.ne])
    (by simp), upperMass_trailing]

private theorem right_upper (r : R) (j : J) (k : K) :
    upperMass (joinedP s x y * joinedQ s x y) (Sum.inrₗ (toLex (r, toLex (j, k)))) =
      upperMass (y.P * y.Q) k := by
  rw [joinedP, joinedQ, upperMass_inr]
  simp only [tensor_mul, Matrix.one_mul]
  rw [upperMass_leading _ s.lower s.diagonal,
    upperMass_leading _ (by intro i j h; change i < j at h; simp [h.ne]) (by simp)]

private theorem entry_cost (r : R) (j : J) (l : L) :
    rowMass (lexKron s.B (lexKron x.B y.B) * joinedQ s x y) (toLex (r, toLex (j, l))) =
      rowMass (x.B * x.Q) j + rowMass (s.B * s.L) r * rowMass (y.B * y.Q) l := by
  rw [joinedQ, mul_cols, rowMass_cols]
  simp only [tensor_mul, s.cancel, y.cancel, rowMass_tensor, rowMass_one,
    x.unitB j, one_mul, mul_one]

/-- The sum at a join admits a common upper bound for both children, with
one extra cross term. The construction works at unequal child sizes. -/
def join (hp : 0 < p) (hp1 : p ≤ 1) (hu : 0 ≤ u) (hb : 0 ≤ b) :
    Panel (JoinRows R I J K L) (JoinWidth R J L) p (u + b * (1 + u)) where
  P := joinedP s x y
  Q := joinedQ s x y
  B := lexKron s.B (lexKron x.B y.B)
  H := lexKron s.H (lexKron x.H y.H)
  unitP := (s.unit.lexKron (x.unitP.lexKron y.unitB)).rows
    ((show UnitRows (1 : Matrix R R ℝ) from rowMass_one).lexKron
      ((show UnitRows (1 : Matrix J J ℝ) from rowMass_one).lexKron y.unitP))
  unitB := s.unit.lexKron (x.unitB.lexKron y.unitB)
  signQ := (s.sign.lexKron (x.signQ.lexKron y.signH)).cols (s.small.lexKron (ternary_one.lexKron y.signQ))
  signH := s.sign.lexKron (x.signH.lexKron y.signH)
  cancel := by simp only [tensor_mul, s.cancel, x.cancel, y.cancel, tensor_one_one]
  diagonal := by
    unfold joinedP joinedQ
    apply diagonal_rows_cols
    · simp only [tensor_mul, s.cancel, y.cancel]
      exact diagonal_tensor (by simp) (diagonal_tensor x.diagonal (by simp))
    · simp only [tensor_mul, Matrix.one_mul]
      exact diagonal_tensor s.diagonal (diagonal_tensor (by simp) y.diagonal)
  upper := by
    rw [sum_choice]
    simp only [sum_pair, left_upper, right_upper, JoinRows, Fintype.card_lex,
      Fintype.card_sum, Fintype.card_prod, Nat.cast_add, Nat.cast_mul]
    rw [add_mul]
    apply add_le_add
    · exact cross_bound hp hp1 hb (rowMass_nonneg _) (upperMass_nonneg _) (rowMass_nonneg _)
        s.budget x.upper y.entry
    · simp only [sum_const, card_univ, nsmul_eq_mul]
      calc
        _ ≤ Fintype.card R * (Fintype.card J * (Fintype.card K * u)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left y.upper (by positivity)) (by positivity)
        _ = Fintype.card R * (Fintype.card J * (Fintype.card K : ℝ)) * u := by ring
        _ ≤ _ := by gcongr; exact le_add_of_nonneg_right (by positivity)
  entry := by
    simp only [sum_pair, entry_cost, JoinWidth, Fintype.card_lex,
      Fintype.card_prod, Nat.cast_mul]
    rw [← add_assoc]
    exact cross_bound hp hp1 hb (rowMass_nonneg _) (rowMass_nonneg _) (rowMass_nonneg _)
      s.budget x.entry y.entry

end

end PerturbedTriangularRank.LinearAlgebra.Factorization.TriangularRank
