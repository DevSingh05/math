import Mathlib.Tactic

/-! Selected identities and estimates for reading some of the terms
of an arithmetic progression. -/
namespace MaskRows
open Finset
variable {I J : Type}

/-- A sum of squares of column correlations can instead be evaluated
on pairs of rows. -/
theorem gram (s : Finset I) (t : Finset J) (x : I → J → ℝ) :
    (∑ i ∈ s, ∑ j ∈ s, (∑ a ∈ t, x i a * x j a)^2) =
    ∑ a ∈ t, ∑ b ∈ t, (∑ i ∈ s, x i a * x i b)^2 := by
  have h {A : Type} (u : Finset A) (f : A → ℝ) :
      (∑ i ∈ u, f i)^2 = ∑ i ∈ u, ∑ j ∈ u, f i * f j := by
    rw [sq,sum_mul]
    simp_rw [mul_sum]
  simp_rw [h t, h s]
  rw [sum_comm (s := s) (t := s)]
  apply Eq.trans (b := ∑ a ∈ t, ∑ j ∈ s, ∑ b ∈ t, ∑ i ∈ s,
      x i a * x j a * (x i b * x j b))
  · rw [sum_comm (s := t)]
    apply sum_congr rfl
    intro j _
    rw [sum_comm (s := s)]
    exact sum_congr rfl fun _ _ => sum_comm
  · apply sum_congr rfl
    intro a _
    rw [sum_comm]
    refine sum_congr rfl fun b _ => ?_
    rw [sum_comm]
    refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
    ring

theorem moment {a : ℝ} {k : ℕ} (ha : |a| ≤ 1) (hk : 2 ≤ k) :
    a^k ≤ a^2 := by
  have hh := pow_le_pow_of_le_one (abs_nonneg a) ha hk
  rw [sq_abs,← abs_pow] at hh
  exact (le_abs_self _).trans hh

/-- When the next draw is not one of the earlier ones, the correction
for each previously sampled location removes two identical factors. -/
theorem cancel_pair (t : Finset I) [DecidableEq I] (x : I → ℝ)
    (hx : ∀ i ∈ t, x i ^ 2 = 1) :
    (∏ j ∈ t, x j) * (∑ i ∈ t, x i) =
      ∑ i ∈ t, ∏ j ∈ t.erase i, x j := by
  rw [mul_sum]
  apply sum_congr rfl
  intro i hi
  rw [← mul_prod_erase t x hi]
  linear_combination (∏ j ∈ t.erase i, x j) * hx i hi

theorem two {S M b : ℝ} (hm : 1 < M) (hs : 4*S^2 ≤ M)
    (h : M * (M-1) * b = S^2-M) : b ≤ -3/(4*M) := by
  have hp : 0 < M := by linarith
  apply (le_div_iff₀ (by positivity : 0 < 4*M)).mpr
  apply le_of_mul_le_mul_right _ (show 0 < M-1 by linarith)
  linarith

theorem majorant {x y s p q r M j : ℝ}
    (hm : 0 < M) (hj : 0 ≤ j) (hs : |s| * q ≤ M*r/8)
    (hr : j*p ≤ M*r/16) (hp : |x| ≤ p) (hq : |y| ≤ q)
    (hz : M/2 ≤ M-j) (hn : 0 ≤ r) :
    |s*y-j*x| ≤ (M-j)*r := by
  have h := abs_sub_le (s*y) 0 (j*x)
  rw [sub_zero,zero_sub,abs_neg,abs_mul,abs_mul,abs_of_nonneg hj] at h
  linarith [mul_le_mul_of_nonneg_left hq (abs_nonneg s),
            mul_le_mul_of_nonneg_left hp hj,mul_le_mul_of_nonneg_right hz hn,
            mul_nonneg hm.le hn]

/-- Total length lost in two boundary strips. -/
theorem strips {T X Y e : ℝ} (_ht : 0 ≤ T) (hx : 0 < X) (hy : 0 < Y)
    (a : 2*T ≤ e*X) (b : 2*T ≤ e*Y) :
    (T*X+T*Y)/(X*Y) ≤ e := by
  apply (div_le_iff₀ (by positivity : 0 < X*Y)).mpr
  linarith [mul_le_mul_of_nonneg_left a hy.le, mul_le_mul_of_nonneg_left b hx.le]

/-- A message with A occupied cells gives this exact normalization
for the collision weight used in the singleton argument. -/
theorem messages (s : Finset I) (p : I → ℝ)
    (hp : ∀ i ∈ s, 0 < p i) :
    ∑ i ∈ s, p i ^ 2 * (1 / p i)^2 = (s.card:ℝ) := by
  calc
    _ = ∑ _i ∈ s, (1:ℝ) := by
      apply sum_congr rfl
      intro i hi
      have := hp i hi
      field_simp
    _ = _ := by simp

/-- Messages: energy in non-singleton moments after summing the
square roots of the posterior probabilities. -/
theorem posterior (s : Finset I) (p r : I → ℝ) (hr : ∀ i ∈ s, 0 ≤ r i) :
    (∑ i ∈ s, p i * Real.sqrt (r i))^2 ≤
      (s.card:ℝ)*(∑ i ∈ s, p i ^ 2 * r i) := by
  have hs := sum_mul_sq_le_sq_mul_sq s (fun _ => (1:ℝ))
    (fun i => p i * Real.sqrt (r i))
  simp only [one_mul, one_pow,sum_const,nsmul_eq_mul,mul_one,mul_pow] at hs
  have he : ∑ i ∈ s, p i ^ 2 * Real.sqrt (r i)^2 =
      ∑ i ∈ s, p i ^ 2 * r i := by
    exact sum_congr rfl fun i hi => by rw [Real.sq_sqrt (hr i hi)]
  rwa [he] at hs

/-- Averaging the quadratic Walsh term after symmetrization. -/
theorem separation {A B E K M : ℝ} (hA : K ≤ A)
    (hB : B ≤ -3/(4*M)) (hM : 0 < M) (hK : 0 ≤ K)
    (hE : |E| ≤ K/(4*M)) :
    K/(2*M) ≤ |B*A+E| := by
  have low : 4*M*B ≤ -3 := by
    have h := (le_div_iff₀ (by positivity : 0 < 4*M)).mp hB
    linarith
  have hL := mul_le_mul_of_nonneg_right low (hK.trans hA)
  have hU := (le_div_iff₀ (by positivity : 0 < 4*M)).mp hE
  apply (div_le_iff₀ (by positivity : 0 < 2*M)).mpr
  have hn := mul_le_mul_of_nonneg_right (neg_le_abs (B*A+E)) hM.le
  have he := mul_le_mul_of_nonneg_right (le_abs_self E) hM.le
  linarith

end MaskRows
#print axioms MaskRows.gram
#print axioms MaskRows.moment
#print axioms MaskRows.cancel_pair
#print axioms MaskRows.two
#print axioms MaskRows.majorant
#print axioms MaskRows.strips
#print axioms MaskRows.messages
#print axioms MaskRows.posterior
#print axioms MaskRows.separation
