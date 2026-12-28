import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

namespace NewMargin
open Real

theorem pi_squared : π^2 < 986960441/100000000 := by
  nlinarith [Real.pi_pos,Real.pi_lt_d20]

theorem exact_margin :
    (27393:ℝ)/4000*(1499999/1500000)*(99999/100000)/(2*(986960441/100000000)) -
    (125661/100000)^2*(878828/1000000)/4 =
      2485544229450583173/9869604410000000000000000 := by
  norm_num

theorem margin :
    (27393:ℝ)/4000*(1499999/1500000)*(99999/100000)/(2*π^2) >
    (125661/100000)^2*(878828/1000000)/4 + 1/4000000 := by
  apply (lt_div_iff₀ (by positivity)).mpr
  linarith only [pi_squared]

theorem crude :
    (8:ℝ)*(125661/100000)^2 < 13*(99999/100000) := by norm_num

/-- Combining full starts and the end intervals with the transfer
loss. Here a=1/A and b=K/L in the notation of the paper. -/
theorem good_step {a b v t : ℝ} (ha : a ≤ 1/1000000) (hb : b ≤ 1/1000000)
    (hv : v ≤ (125661/100000)^2*(1/4+4*a+2*b))
    (ht : 99999/100000*t ≤ v) : t < 2/5 := by
  linarith only [ha,hb,hv,ht]

theorem full_start {e v : ℝ}
    (h : v ≤ (1-e)*(1/2)^2 + e*(3/2)^2) {a : ℝ} (he : e ≤ 2*a) :
    v ≤ 1/4+4*a := by
  linarith

#print axioms pi_squared
#print axioms exact_margin
#print axioms margin
#print axioms crude
#print axioms good_step
#print axioms full_start
end NewMargin
