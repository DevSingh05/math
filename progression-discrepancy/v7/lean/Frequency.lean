import Mathlib.Tactic
import Mathlib.Analysis.Real.Pi.Bounds

namespace StepFrequency
def y : ℚ := 18013/100000
def z : ℚ := 8952363/80000000
def b : ℚ := 577351/1000000
def c : ℚ := z*9/5
def f (n : ℚ) := 1054/1000-n-c
def w (m n : ℚ) := 27*m/f n
def δ (n : ℚ) := 2*c*(189/1000)/f n
def v (m n : ℚ) :=
  ((1+w m n)*b-2/3-δ n*(1-b)/b)/(2*(w m n+1/3))
def charge (m n : ℚ) :=
  f n*(4/3)*(2/3+(w m n+1/3)*(v m n)^2)
def a₀ : ℚ := 2848/10000
def a₁ : ℚ := 335/10000
def a₂ : ℚ := 38/1000
def cost :=
  y*(800955825/100000000+134471479/100000000)/3+
  z*(4386301/1000000+124134326/100000000)/6+
  charge a₀ a₁/9+charge a₁ a₂/27+charge a₂ a₂/54

/-! Numerical bounds and the exponential moment iteration in the continuous
digit test. The finite weighted inequalities in iteration are inputs from
the conditional digit law. -/
set_option maxHeartbeats 1800000
open Finset Real

theorem price : cost < 876826705/10^9 := by
  norm_num [cost,charge,a₀,a₁,a₂,v,w,δ,f,c,z,b,y]

theorem row : cost+234920121/800000000/10^9 < 876826706/10^9 := by
  linarith [price]

theorem pi_bound : π^2 < 986960441/100000000 := by
  nlinarith [Real.pi_pos,Real.pi_lt_d20]

theorem first_margin :
    (27393:ℝ)/4000*(999999450/10^9)*(999999999/10^9)/(2*π^2) >
    (125805/10^5)^2*(876826706/10^9)/4 + 9/10^10 := by
  apply (lt_div_iff₀ (by positivity)).mpr
  linarith only [pi_bound]

theorem second_margin :
    (27393:ℝ)/4000*(999999988/10^9)*(999999999/10^9)/(2*π^2) >
    (12580504/10^7)^2*(876826706/10^9)/4 + 9/10^10 := by
  apply (lt_div_iff₀ (by positivity)).mpr
  linarith only [pi_bound]

theorem step_cost :
    (8:ℚ)*(12580504/10^7)^2 < 13*(999999999/10^9) ∧
    (12580504:ℚ)^2/10^14*(1/4+6/10^6) < 2/5*(999999999/10^9) := by
  norm_num

theorem scales :
    (4:ℚ)+14/3 < 9 ∧ (4:ℚ)-2*14/3 < -5 ∧
    (9:ℚ)-2*5 < 0 ∧ (-28:ℚ)+5+2*14 = 5 ∧
    ((-28:ℚ)-5)/2 < -14 ∧ (5:ℚ)+28 < 2*30 ∧
    (9:ℚ)+30-5 = 34 ∧ (9:ℚ)+30-5+1 = 35 := by norm_num

theorem exponent_losses {η : ℚ} (hη : η ≤ 1/10^10) :
    1/4+η+34*η/4 < 26/100 ∧ 1/4+η+35*η/4 < 251/1000 ∧
    2*(251/1000+123/1000) < 3/4-30*η/4 ∧
    1/4+η < (3/4-30*η/4)/2 ∧
    -3/2+33*η/4 < -149/100 := by
  constructor
  · linarith
  constructor
  · linarith
  constructor
  · linarith
  constructor <;> linarith

theorem powers :
    (2:ℚ) < (10443/10000)^16 ∧
    (2/3:ℚ)^15 < (684/1000)^16 ∧
    (10443/10000:ℚ)+1/15*(684/1000) < 109/100 ∧
    (109/100:ℚ) < 1+139/1600+(139/1600)^2/2 := by norm_num

theorem overshoot :
    ((122/1000:ℚ)-(139/100)*(87/1000))/16 > 6/10^5 := by norm_num

theorem continuous_digit {A t : ℝ} (ha : 60000000 ≤ A) (ht : t ≤ 24) :
    2*(1-1/3+1/10-1/42)-2*t/A > 148/100 := by
  have hp : 0 < A := by linarith
  rw [gt_iff_lt, lt_sub_comm, div_lt_iff₀ hp]
  linarith

theorem two_tails :
    (74/100:ℚ)*(87/1000)/60000000 > 35*(1/10^10)/4 ∧
    (74/100:ℚ)*(87/1000)/3000000000 > 35*(2/10^12)/4 ∧
    (6/10^5:ℚ) > 35*(1/10^10)/4 := by norm_num

theorem retained :
    (540/10^9:ℚ)*(869/10000)*(74/100)*60000000 > 205/100 ∧
    (11/10^9:ℚ)*(869/10000)*(74/100)*3000000000 > 205/100 := by norm_num

theorem good :
    (2:ℝ)/5 * 4 * π^2 * (1001/1000)^2 * (124/1000) < 2 := by
  linarith only [pi_bound]

theorem contradiction {g r I L : ℝ}
    (hg : g ≤ 2*L) (hr : r ≤ L/20)
    (hi : I ≤ g+r) (hlo : (205/100)*L < I) : False := by
  linarith

theorem iteration {ι : Type*} (s : Finset ι) (p : ι → ℝ)
    (V : ℕ → ι → ℝ) (n : ℕ) (a : ℝ)
    (hp : ∀ x ∈ s, 0 ≤ p x)
    (mass : ∑ x ∈ s, p x = 1)
    (cond : ∀ j < n, ∑ x ∈ s, p x * exp (-(∑ i ∈ range (j+1), V i x)) ≤
         (1-2*a) * ∑ x ∈ s, p x * exp (-(∑ i ∈ range j, V i x))) :
    (∑ x ∈ s.filter (fun x => ∑ i ∈ range n, V i x < a*n), p x)
         ≤ exp (-a*n) := by
  let u (j : ℕ) (x : ι) := p x * exp (-(∑ i ∈ range j, V i x))
  have h0 (j : ℕ) (x) (hx : x ∈ s) : 0 ≤ u j x :=
    mul_nonneg (hp x hx) (exp_pos _).le
  have h (j : ℕ) (hj : j ≤ n) :
      ∑ x ∈ s, u j x ≤ exp (-2*a*j) := by
    induction j with
    | zero => simp [u, mass]
    | succ j ih =>
      apply le_trans (cond j hj)
      have hh : 1-2*a ≤ exp (-2*a) := by linarith [add_one_le_exp (-2*a)]
      apply le_trans (mul_le_mul_of_nonneg_right hh (sum_nonneg (h0 j)))
      rw [Nat.cast_succ, mul_add, mul_one, add_comm, exp_add]
      exact mul_le_mul_of_nonneg_left (ih (by omega)) (exp_pos _).le
  apply le_of_mul_le_mul_left _ (exp_pos (-a*n))
  rw [mul_sum, ← exp_add, show -a*(n:ℝ)+ -a*n = -2*a*n by ring]
  refine le_trans ?_ (h n le_rfl)
  refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg (filter_subset (fun x => ∑ i ∈ range n, V i x < a*n) s)
    (fun x hx _ => h0 n x hx))
  refine sum_le_sum fun x hx => ?_
  obtain ⟨hs,hv⟩ := mem_filter.mp hx
  unfold u
  rw [mul_comm]
  apply mul_le_mul_of_nonneg_left _ (hp x hs)
  rw [exp_le_exp]
  linarith

#print axioms price
#print axioms row
#print axioms pi_bound
#print axioms first_margin
#print axioms second_margin
#print axioms step_cost
#print axioms scales
#print axioms exponent_losses
#print axioms powers
#print axioms overshoot
#print axioms continuous_digit
#print axioms two_tails
#print axioms retained
#print axioms good
#print axioms contradiction
#print axioms iteration

end StepFrequency
