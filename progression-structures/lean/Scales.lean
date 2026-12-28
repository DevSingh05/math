import Mathlib.Tactic

namespace Scales
open Finset

/-- Form of the angular argument, separating the low-degree contribution. -/
theorem tail {a b c d x k : ℝ} (hk : 0 < k)
    (h₂ : b ≤ 2*a) (h₃ : 3*(a-x) ≤ b)
    (h₄ : c ≤ k*a) (h₅ : d/10 ≤ c) : d/(30*k) ≤ x := by
  have h : a ≤ 3*x := by linarith
  rw [div_le_iff₀ (by positivity : 0 < 30*k)]
  linarith [mul_le_mul_of_nonneg_left h hk.le]

/-- Both lower bounds and upper bounds on the mass of the same tail. -/
theorem quantile {q p v w : ℝ} (hq : 0 < q) (hp : 0 < p)
    (hv : 0 ≤ v) (hw : 0 < w)
    (h : Real.sqrt (v/w) / (60*p) < 1/q) :
    (q/(60*p))^2*v ≤ w := by
  rw [div_lt_div_iff₀ (by positivity) hq,one_mul] at h
  have ht := pow_le_pow_left₀ (by positivity) h.le 2
  rw [mul_pow,Real.sq_sqrt (by positivity)] at ht
  rw [div_pow,div_mul_eq_mul_div,div_le_iff₀ (by positivity)]
  rw [div_mul_eq_mul_div,div_le_iff₀ hw] at ht
  linarith only [ht]

/-- If index s is a near-return rank, the short gap also gives a near return. -/
theorem gap {s q m k r : ℝ} (hk : 0 < k) (hq : 0 < q)
    (hr : r ≤ 8*s/k) (hs : s*q ≤ m) : r ≤ 8*m/(q*k) := by
  apply hr.trans
  rw [div_le_div_iff₀ hk (by positivity)]
  linarith only [mul_le_mul_of_nonneg_right hs hk.le]

/-- Squared noise in j steps on projecting to the odd grid. -/
theorem noise {r l q m U u j T L : ℝ}
    (hm : 0 < m) (hq : 0 < q) (ht : 0 < T) (hl : 0 < L)
    (hr : 0 ≤ r) (he : r ≤ 4*l/(q*T))
    (hj : j ≤ (120*L*U/m)^2*T) (hs : m=4*L*l)
    (hu : U^2 ≤ u^2) :
    j*r ≤ 14400*L*u^2/(m*q) := by
  have h := mul_le_mul hj he hr (show 0 ≤ (120*L*U/m)^2*T by positivity)
  apply h.trans
  have h₀ : l=m/(4*L) := by rw [eq_div_iff (by positivity)]; linarith
  rw [h₀]
  calc
    _ = 14400*L*U^2/(m*q) := by field_simp; ring
    _ ≤ _ := by gcongr

/-- The quantile integral on a near-return group pays at least a constant
    times the largest scale divided by the selected lag. -/
theorem pay {m q u U b L : ℝ} (hm : 0 < m) (hu : 0 < u) (hU : 0 < U)
    (hb : 0 < b) (hl : 0 < L) (he : b*u=2*q) (hs : U ≤ u) :
    m/q/(8*L) ≤ (m*q/u)/(2*L*U)/b^2 := by
  have hq : 0 < q := by nlinarith [mul_pos hb hu]
  have h : b=2*q/u := (eq_div_iff hu.ne').mpr he
  rw [h]
  calc
    _ = (m*q/u)/(2*L*u)/(2*q/u)^2 := by field_simp; norm_num
    _ ≤ _ := by gcongr

theorem group {n : ℕ} (A : Finset ℕ) (hs : A ⊆ range (n+1))
    {u b q : ℝ} (hq : 0 < q)
    (hi : ∀ i ∈ A, b*u ≤ 2*(2:ℝ)^i) (hl : q ≤ b*u) :
    (A.card:ℝ) ≤ 4*(2:ℝ)^n / q := by
  have h : (∑ i ∈ range (n+1), (2:ℝ)^i) = (2:ℝ)^(n+1)-1 := by
    clear hs
    induction n with
    | zero => norm_num
    | succ n ih => rw [sum_range_succ,ih,pow_succ _ (n+1)]; ring
  have e := sum_le_sum (s:=A) (fun i h => hi i h)
  rw [sum_const,nsmul_eq_mul,← mul_sum] at e
  have g := sum_le_sum_of_subset_of_nonneg (f:=fun i => (2:ℝ)^i) hs (by intros; positivity)
  rw [h,pow_succ] at g
  rw [le_div_iff₀ hq]
  linarith only [mul_le_mul_of_nonneg_left hl (show 0 ≤ (A.card:ℝ) by positivity),e,g]

end Scales

#print axioms Scales.tail
#print axioms Scales.quantile
#print axioms Scales.gap
#print axioms Scales.noise
#print axioms Scales.pay
#print axioms Scales.group
