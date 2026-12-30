import Mathlib.Tactic
import Mathlib.Algebra.Order.Star.Real
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.LinearAlgebra.Matrix.PosDef

/-! Selected matrix identities and finite estimates for the stopped walk.
The Brownian construction, tail bounds and integration in time are
given in the written proof. -/
namespace MatchingLoss
open Matrix Finset

variable {n m : ℕ}

theorem principal_ratio (H : Matrix (Fin (n+1)) (Fin (n+1)) ℝ)
    (hn : H.det ≠ 0) (i : Fin (n+1)) :
    (H.submatrix i.succAbove i.succAbove).det = H.det * H⁻¹ i i := by
  rw [Matrix.inv_def, Matrix.smul_apply, smul_eq_mul, Ring.inverse_eq_inv,
      ← mul_assoc, mul_inv_cancel₀ hn, one_mul, Matrix.adjugate_apply,
      Matrix.det_succ_row _ i, sum_eq_single i]
  · have d : (H.updateRow i (Pi.single i 1)).submatrix i.succAbove i.succAbove =
        H.submatrix i.succAbove i.succAbove := by
      ext j k
      simp [Matrix.updateRow_apply, Fin.succAbove_ne]
    rw [d, pow_add, ← mul_pow, show (-1 : ℝ) * -1 = 1 by norm_num, one_pow]
    simp
  · intro j _ hj
    simp [hj]
  · simp

theorem add_row (H : Matrix (Fin n) (Fin n) ℝ) (hn : H.det ≠ 0)
    (u : Matrix (Fin 1) (Fin n) ℝ) (a : ℝ) :
    (H + a • (uᵀ * u)).det =
      H.det * (1 + a * (u * H⁻¹ * uᵀ) 0 0) := by
  have e : H + a • (uᵀ * u) = H * (1 + (H⁻¹ * (a • uᵀ)) * u) := by
    rw [Matrix.mul_add, Matrix.mul_one, ← Matrix.mul_assoc,
        ← Matrix.mul_assoc, Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hn),
        Matrix.one_mul, Matrix.smul_mul]
  rw [e, Matrix.det_mul, Matrix.det_one_add_mul_comm _ u, Matrix.det_fin_one,
      Matrix.add_apply, Matrix.one_apply_eq, Matrix.mul_smul, Matrix.mul_smul,
      ← Matrix.mul_assoc, Matrix.smul_apply, smul_eq_mul]

theorem rank_cost (D : Matrix (Fin m) (Fin n) ℝ)
    (V : Matrix (Fin n) (Fin n) ℝ) (a : ℝ) (h : (1+a • (Dᵀ*D))*V=1) :
    (1-V).rank ≤ m := by
  have e : 1 - V = (a • Dᵀ) * D * V := by
    rw [Matrix.smul_mul, Matrix.smul_mul]
    rw [Matrix.add_mul, Matrix.one_mul, Matrix.smul_mul] at h
    exact sub_eq_iff_eq_add.mpr (by rw [add_comm, h])
  rw [e]
  apply (Matrix.rank_mul_le_left _ _).trans
  apply (Matrix.rank_mul_le_left _ _).trans
  simpa using (Matrix.rank_le_card_width (a • Dᵀ))

noncomputable def H (D : Matrix (Fin m) (Fin n) ℝ) (a : ℝ) :=
  1 + a • (Dᵀ * D)

theorem ridge (D : Matrix (Fin m) (Fin n) ℝ) {a : ℝ} (ha : 0 ≤ a) :
    (H D a).PosDef := by
  apply Matrix.PosDef.one.add_posSemidef
  apply Matrix.PosSemidef.smul _ ha
  simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using
    Matrix.posSemidef_conjTranspose_mul_self D

theorem unit_det (D : Matrix (Fin m) (Fin n) ℝ) {a : ℝ} (ha : 0 ≤ a) :
    IsUnit (H D a).det :=
  (Matrix.isUnit_iff_isUnit_det _).mp (ridge D ha).isUnit

theorem protection (D : Matrix (Fin m) (Fin n) ℝ) {a : ℝ} (ha : 0 ≤ a) :
    1 - a • (D * (H D a)⁻¹ * Dᵀ) = (H Dᵀ a)⁻¹ := by
  have e : H Dᵀ a * D = D * H D a := by
    unfold H
    rw [Matrix.transpose_transpose,Matrix.add_mul, Matrix.mul_add,
      Matrix.one_mul,Matrix.mul_one,Matrix.smul_mul, Matrix.mul_smul, Matrix.mul_assoc]
  have u : H Dᵀ a * (1 - a • (D * (H D a)⁻¹ * Dᵀ)) = 1 := by
    rw [Matrix.mul_sub, Matrix.mul_one, Matrix.mul_smul, ← Matrix.mul_assoc,
      ← Matrix.mul_assoc, e, Matrix.mul_assoc D (H D a) (H D a)⁻¹,
      Matrix.mul_nonsing_inv _ (unit_det D ha), Matrix.mul_one]
    unfold H
    rw [Matrix.transpose_transpose, add_sub_cancel_right]
  have h := congrArg (fun W => (H Dᵀ a)⁻¹ * W) u
  rwa [← Matrix.mul_assoc, Matrix.nonsing_inv_mul _ (unit_det Dᵀ ha),
      Matrix.one_mul,Matrix.mul_one] at h

theorem protected_variance (D : Matrix (Fin m) (Fin n) ℝ) {a : ℝ}
    (ha : 0 < a) (i : Fin m) :
    (D * (H D a)⁻¹ * Dᵀ) i i ≤ a⁻¹ := by
  have h := ((ridge Dᵀ ha.le).inv.posSemidef.diag_nonneg (i := i))
  rw [← protection D ha.le,Matrix.sub_apply, Matrix.one_apply_eq,
    Matrix.smul_apply,smul_eq_mul] at h
  apply (mul_le_mul_iff_right₀ ha).mp
  rw [mul_inv_cancel₀ ha.ne']
  exact sub_nonneg.mp h

theorem loss_psd (D : Matrix (Fin m) (Fin n) ℝ) {a : ℝ} (ha : 0 ≤ a) :
    (1 - (H D a)⁻¹).PosSemidef := by
  have eq := protection Dᵀ ha
  rw [transpose_transpose] at eq
  rw [← eq, sub_sub_cancel]
  apply Matrix.PosSemidef.smul _ ha
  have h := (ridge Dᵀ ha).inv.posSemidef.conjTranspose_mul_mul_same D
  simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using h

theorem diag_control (D : Matrix (Fin m) (Fin n) ℝ) {a : ℝ}
    (ha : 0 ≤ a) (i : Fin n) :
    (H D a)⁻¹ i i ≤ 1 := by
  have h := (loss_psd D ha).diag_nonneg (i := i)
  rw [Matrix.sub_apply,Matrix.one_apply_eq] at h
  exact sub_nonneg.mp h

theorem ridge_rank (D : Matrix (Fin m) (Fin n) ℝ) {a : ℝ} (ha : 0 ≤ a) :
    (1-(H D a)⁻¹).rank ≤ m :=
  rank_cost D _ a (Matrix.mul_nonsing_inv _ (unit_det D ha))

/-- A deferral event costs a factor of two. Here A and B are
the old and new determinants, with counts d and d+1. -/
theorem defer_step {A B U : ℝ} (d : ℕ)
    (h : (2:ℝ)^d * A ≤ U) (half : B ≤ A/2) :
    (2:ℝ)^(d+1) * B ≤ U := by
  rw [pow_succ, mul_assoc]
  exact le_trans (mul_le_mul_of_nonneg_left (by linarith : 2*B ≤ A) (by positivity)) h

theorem list_step {A B U : ℝ} (d r : ℕ)
    (hu : 1 ≤ U) (h : (2:ℝ)^d * A ≤ U^r) (growth : B ≤ A*U) :
    (2:ℝ)^d * B ≤ U^(r+1) := by
  rw [pow_succ]
  exact le_trans (mul_le_mul_of_nonneg_left growth (by positivity))
    (by rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right h (by linarith))

theorem deferral_count {A U : ℝ} (d r : ℕ)
    (ha : 1 ≤ A) (h : (2:ℝ)^d * A ≤ U^r) :
    d * Real.log 2 ≤ r * Real.log U := by
  have b : (2:ℝ)^d ≤ U^r :=
    (le_mul_of_one_le_right (by positivity) ha).trans h
  simpa only [Real.log_pow] using Real.log_le_log (by positivity) b

theorem fourth_tail {u : ℝ} (hu : 0 < u) :
    u^4 * Real.exp (-u) ≤ 24 := by
  rw [Real.exp_neg, ← div_eq_mul_inv]
  apply (div_le_iff₀ (Real.exp_pos u)).mpr
  have e := Real.pow_div_factorial_le_exp u hu.le 4
  norm_num [Nat.factorial] at e
  linarith

/-- The survival estimate controls the largest eigenvalue. -/
theorem hs_bound {ι : Type*} [Fintype ι] (e : ι → ℝ) (L R : ℝ)
    (h : ∀ i, 0 ≤ e i) (u : ∀ i, e i ≤ L)
    (hl : 0 ≤ L) (tr : ∑ i, e i ≤ R) : ∑ i, e i ^ 2 ≤ L*R := by
  refine le_trans ?_ (mul_le_mul_of_nonneg_left tr hl)
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro i _
  rw [pow_two]
  exact mul_le_mul_of_nonneg_right (u i) (h i)

theorem off_diagonal (A : Matrix (Fin n) (Fin n) ℝ) :
    (∑ i, ∑ j, (if i = j then (0:ℝ) else A i j)^2) ≤ ∑ i, ∑ j, A i j ^ 2 := by
  apply sum_le_sum
  intro i _
  apply sum_le_sum
  intro j _
  split_ifs
  · simpa using sq_nonneg (A i j)
  · exact le_rfl

/-- The entropy loss is at most the sum of squared deviations
divided by the dimension, given the eigenvalues of the unscaled matrix. -/
theorem deficit_cost (e : Fin n → ℝ)
    (h : ∀ i, 0 ≤ e i) (tr : ∑ i, e i = (n:ℝ)) :
    ∑ i, e i * Real.log (e i) ≤ ∑ i, (e i - 1)^2 := by
  have hu (i : Fin n) : e i * Real.log (e i) ≤ (e i-1)^2+(e i-1) := by
    rcases (h i).eq_or_lt with hz|hp
    · rw [←hz]; norm_num
    · nlinarith [mul_le_mul_of_nonneg_left (Real.log_le_sub_one_of_pos hp) (h i)]
  have he := sum_le_sum (s := univ) (fun i _ => hu i)
  simpa [sum_add_distrib,sum_sub_distrib,tr] using he

/-- Counting weighted errors over several strides. -/
theorem multiple_count (P : Finset ℕ) (N : ℕ) (w : ℕ → ℝ)
    (hw : ∀ n, 0 ≤ w n) (c : ∀ n ∈ Ico 1 N, (P.filter fun q => q ∣ n).card ≤ 3) :
    (∑ q ∈ P, ∑ n ∈ (Ico 1 N).filter (fun n => q ∣ n), w n) ≤
      3*∑ n ∈ Ico 1 N, w n := by
  simp_rw [sum_filter]
  rw [Finset.sum_comm, mul_sum]
  apply sum_le_sum
  intro n hn
  rw [← Finset.sum_filter, sum_const, nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast c n hn) (hw n)

#print axioms defer_step
#print axioms list_step
#print axioms deferral_count
#print axioms fourth_tail
#print axioms hs_bound
#print axioms off_diagonal
#print axioms deficit_cost
#print axioms multiple_count

#print axioms principal_ratio
#print axioms add_row
#print axioms rank_cost
#print axioms ridge
#print axioms unit_det
#print axioms protection
#print axioms protected_variance
#print axioms loss_psd
#print axioms diag_control
#print axioms ridge_rank
end MatchingLoss
