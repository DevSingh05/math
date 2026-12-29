import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

namespace AllStepMargin
open Real

theorem pi_squared : π^2 < 986960441/100000000 := by
  nlinarith [Real.pi_pos,Real.pi_lt_d20]

theorem exact_margin :
    (27393:ℝ)/4000*(999999935/1000000000)*(999999999/1000000000)/(2*(986960441/100000000)) -
    (1258050/1000000)^2*(876827001/1000000000)/4 =
      136545505406158111839/1579136705600000000000000000 := by
  norm_num

theorem margin :
    (27393:ℝ)/4000*(999999935/1000000000)*(999999999/1000000000)/(2*π^2) >
    (1258050/1000000)^2*(876827001/1000000000)/4 + 80/1000000000 := by
  apply (lt_div_iff₀ (by positivity)).mpr
  linarith only [pi_squared]

theorem crude :
    (8:ℝ)*(1258050/1000000)^2 < 13*(999999999/1000000000) := by norm_num

/-- Combining full starts and the end intervals with the transfer
loss. Here a=1/A and b=K/L in the notation of the paper. -/
theorem good_step {a b v t : ℝ} (ha : a ≤ 1/1000000) (hb : b ≤ 1/1000000)
    (hv : v ≤ (1258050/1000000)^2*(1/4+4*a+2*b))
    (ht : 999999999/1000000000*t ≤ v) : t < 2/5 := by
  linarith only [ha,hb,hv,ht]

theorem full_start {e v : ℝ}
    (h : v ≤ (1-e)*(1/2)^2 + e*(3/2)^2) {a : ℝ} (he : e ≤ 2*a) :
    v ≤ 1/4+4*a := by
  linarith

/-- Combining a uniform base error and the lower bound on the multiplier. -/
theorem positive_factor {H e : ℝ} (h : 1/200 ≤ H) (he : e ≤ (64/10^10)^2) :
    (1-1/10^9)*H ≤ H-e := by linarith

theorem near_pole {m k u v : ℝ} (hm : 0 < m) (hk : k ≤ m/2)
    (h : (m-k)*m*(4*u)^2 ≤ 8*m^2*v) : u^2 ≤ v := by
  apply le_of_mul_le_mul_left _ (show 0 < m^2 by positivity)
  linarith only [h, mul_le_mul_of_nonneg_right hk (show 0 ≤ m*u^2 by positivity)]

theorem compare {I z ε A D : ℝ}
    (hi : 0 ≤ I) (hz : 0 ≤ z) (he : 0 ≤ ε) (hd : 0 ≤ D)
    (lo : (27393/4000)*(999999935/1000000000)*z ≤ 2*π^2*I+A*ε)
    (up : (999999999/1000000000)*I ≤
                  (1258050/1000000)^2/4*(876827001/1000000000)*z+D*ε) :
    z ≤ 100000000*(A+20*D)*ε := by
  linarith only [lo, up, mul_le_mul_of_nonneg_right pi_squared.le hi,
                 hz, mul_nonneg hd he]

/-- Numerical ceiling for the two fixed comparison coefficients. -/
theorem ceiling :
    (27393:ℝ)/4000/(2*π^2) < (1258051/1000000)^2*(876827000/1000000000)/4 := by
  apply (div_lt_iff₀ (by positivity)).mpr
  have hp : (9869604:ℝ)/1000000 < π^2 := by nlinarith [Real.pi_gt_d20]
  linarith only [hp]

#print axioms ceiling
#print axioms positive_factor
#print axioms near_pole
#print axioms compare
#print axioms pi_squared
#print axioms exact_margin
#print axioms margin
#print axioms crude
#print axioms good_step
#print axioms full_start
end AllStepMargin
