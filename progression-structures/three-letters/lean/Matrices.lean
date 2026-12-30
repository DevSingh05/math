import Mathlib.Tactic
import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff

/-! Finite calculations for "Products of unitary matrices along a rotation".
The operator limits, entropy inequalities and spectral arguments are
written separately. -/

namespace RotationMatrices
open Finset

variable {r : Type} [Fintype r] [DecidableEq r]
abbrev M (r : Type) := Matrix r r ℂ

/-- One product rule step for the logarithmic derivative. -/
theorem derivative (a b da db : M r) (ha : star a * a = 1) :
    star (a * b) * (da * b + a * db) =
      star b * (star a * da) * b + star b * db := by
  rw [star_mul, mul_add]
  simp only [mul_assoc]
  rw [← mul_assoc (star a) a db, ha, one_mul]

/-- A field of projections propagated through all factors. -/
theorem transport (a p : ℕ → M r)
    (h : ∀ i, p (i+1) * a i = a i * p i)
    (b : ℕ → M r) (hb : b 0 = 1) (step : ∀ i, b (i+1) = a i * b i) :
    ∀ n, p n * b n = b n * p 0 := by
  intro n
  induction n with
  | zero => simp [hb]
  | succ n ih => rw [step, ← mul_assoc, h n, mul_assoc, ih, mul_assoc]

omit [DecidableEq r] in
theorem projected_step (a b p q : M r) (hq : q * b = b * p) (hp : p * p = p) :
    (a * q) * (b * p) = a * b * p := by
  rw [← mul_assoc, mul_assoc a, hq, mul_assoc a (b*p), mul_assoc b, hp, mul_assoc]

/-- Trace error after moving the origin along its orbit. -/
theorem trace_error (a b c p q : M r) (ha : star a * a = 1)
    (hq : star a * q = p * star a) :
    (c * b * star a * q).trace - (b * p).trace =
      ((c-a) * b * p * star a).trace := by
  have hh : (a * (b * p) * star a).trace = (b*p).trace := by
    rw [Matrix.trace_mul_cycle, ha, one_mul]
  rw [mul_assoc (c*b), hq, ← mul_assoc (c*b), sub_mul, sub_mul, sub_mul,
    Matrix.trace_sub, mul_assoc a b p, hh]

theorem iterate_error {R : Type*} [SeminormedRing R] (n : ℕ)
    (a : ℕ → R) (b : R) (h : ∀ i, ‖a i‖ ≤ 1)
    (p q : ℕ → R) (hp : p 0 = q 0) (hq : ∀ i, ‖q i‖ ≤ 1)
    (h1 : ∀ i, p (i+1) = a i * p i) (h2 : ∀ i, q (i+1) = b * q i) :
    ‖p n - q n‖ ≤ ∑ i ∈ range n, ‖a i - b‖ := by
  induction n with
  | zero => simp [hp]
  | succ n ih =>
    rw [h1, h2, sum_range_succ,
      show a n*p n-b*q n = a n*(p n-q n)+(a n-b)*q n by noncomm_ring]
    apply le_trans (norm_add_le _ _)
    apply add_le_add
    · exact (norm_mul_le _ _).trans ((mul_le_of_le_one_left (norm_nonneg _) (h n)).trans ih)
    · exact (norm_mul_le _ _).trans (mul_le_of_le_one_right (norm_nonneg _) (hq n))

theorem annihilate (a : M r) :
    Polynomial.aeval a a.charpoly = 0 :=
  Matrix.aeval_self_charpoly a

theorem root_distance (s : Finset ℕ) (z : ℂ) (roots : ℕ → ℂ)
    (ε : ℝ) (he : 0 ≤ ε)
    (h : ∀ i ∈ s, ε ≤ ‖z - roots i‖) :
    ε^s.card ≤ ‖∏ i ∈ s, (z - roots i)‖ := by
  rw [norm_prod]
  simpa only [prod_const] using prod_le_prod (fun _ _ => he) h

theorem outside_mass (s bad : Finset ℕ) (w f : ℕ → ℝ)
    (ε : ℝ) (h : bad ⊆ s) (hw : ∀ i ∈ s, 0 ≤ w i)
    (hf : ∀ i ∈ bad, ε ≤ f i ^ 2) :
    ε * ∑ i ∈ bad, w i ≤ ∑ i ∈ s, f i ^ 2 * w i := by
  rw [mul_sum]
  exact (sum_le_sum fun i hi => mul_le_mul_of_nonneg_right
    (hf i hi) (hw i (h hi))).trans (sum_le_sum_of_subset_of_nonneg h
      fun i hi _ => mul_nonneg (sq_nonneg _) (hw i hi))

theorem increment_sum (H : ℕ → ℝ) (m h : ℕ) :
    ∑ j ∈ range m, (H (h+j)-H j) = ∑ j ∈ range h, (H (m+j)-H j) := by
  rw [sum_sub_distrib, sum_sub_distrib]
  have eq : ∑ i ∈ range (m+h), H i = ∑ i ∈ range (h+m), H i := by
    rw [Nat.add_comm m h]
  rw [sum_range_add, sum_range_add] at eq
  linarith

theorem block_average (H : ℕ → ℝ) (m h : ℕ) (A : ℝ)
    (mono : Monotone H) (hh : ∀ j ≤ h, H j ≤ (j:ℝ)) (bad : ℕ → ℝ)
    (bound : ∀ j < m, H (h+j)-H j ≤ A+bad j) :
    (h:ℝ)*H m ≤ (m:ℝ)*A + ∑ j ∈ range m, bad j + h*h := by
  have lower : ∑ _j ∈ range h, (H m - (h:ℝ)) ≤
        ∑ j ∈ range h, (H (m+j)-H j) := by
    refine sum_le_sum fun j hj => sub_le_sub (mono (by omega)) ?_
    have hj' : j ≤ h := le_of_lt (mem_range.mp hj)
    exact (hh j hj').trans (by exact_mod_cast hj')
  rw [← increment_sum, sum_const, card_range, nsmul_eq_mul] at lower
  have upper := sum_le_sum (s := range m) fun j hj => bound j (mem_range.mp hj)
  rw [sum_add_distrib, sum_const, card_range, nsmul_eq_mul] at upper
  linarith

theorem entropy_loss (H : ℕ → ℝ) (h n : ℕ) (δ : ℝ)
    (step : ∀ j : ℕ, H (j+h)-H j ≤ h-δ) :
    H (n*h) ≤ H 0 + n*(h-δ) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Nat.succ_mul, Nat.cast_succ]
    linarith [step (n*h)]

theorem child_share (x p err : ℝ) (h : x ≤ err) (hp : 0 ≤ p)
    (he : err ≤ 1/2) (hs : err ≤ p/4) :
    p/4 ≤ p*(1-x) - err := by
  nlinarith

/-- A spectral cell away from the selected arcs has either
small weight or makes the characteristic polynomial large. -/
theorem concentrated {w c ε r : ℝ} (hc : 0 < c)
    (hout : c * w ≤ r) (he : r ≤ c * ε) : w ≤ ε :=
  le_of_mul_le_mul_left (hout.trans he) hc

theorem entropy_selection (s : Finset ℕ) (p loss : ℕ → ℝ)
    {t H : ℝ} (hp : ∀ i ∈ s, 0 ≤ p i) (hl : ∀ i ∈ s, 0 ≤ loss i)
    (cap : ∑ i ∈ s, p i * loss i ≤ H) :
    t * ∑ i ∈ s.filter (fun i => t ≤ loss i), p i ≤ H := by
  rw [mul_sum]
  apply le_trans _ cap
  apply le_trans _ (sum_le_sum_of_subset_of_nonneg
    (filter_subset (fun i => t ≤ loss i) s)
    (fun i hi _ => mul_nonneg (hp i hi) (hl i hi)))
  apply sum_le_sum
  intro i hi
  rw [mul_comm]
  exact mul_le_mul_of_nonneg_left (mem_filter.mp hi).2 (hp i (mem_filter.mp hi).1)

theorem translated_product (z w a : ℂ) :
    z*w - z*a = z*(w-a) := by ring

theorem matching_arc (a b s : ℝ) (hs : s ≠ 0) :
    a - s*((a-b)/s) = b := by
  field_simp
  ring

#print axioms concentrated
#print axioms entropy_selection
#print axioms translated_product
#print axioms matching_arc
#print axioms derivative
#print axioms transport
#print axioms projected_step
#print axioms trace_error
#print axioms iterate_error
#print axioms annihilate
#print axioms root_distance
#print axioms outside_mass
#print axioms increment_sum
#print axioms block_average
#print axioms entropy_loss
#print axioms child_share
end RotationMatrices
