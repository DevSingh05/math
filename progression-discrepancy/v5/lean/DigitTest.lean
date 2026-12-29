import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Scalar estimates for the large digit argument

These lemmas take the bounds on mass, the hit count and the contributions
from the two kinds of steps as inputs. The continued fraction argument,
the smoothing estimates and the bounds for the discarded sets are separate.
-/
namespace DigitTest
open Real
noncomputable section

def A₀ : ℝ := 4100000000
def n (X : ℝ) : ℕ := ⌊(17/1000)*log X⌋₊

theorem log_four : log 4 < 14/10 := by
  rw [show (4:ℝ) = 2*2 by norm_num, Real.log_mul (by norm_num) (by norm_num)]
  linarith only [Real.log_two_lt_d9]

/-- The square-root moment estimate after the stopping time. -/
theorem overshoot {X : ℝ} (hx : 1 ≤ X) :
    4 ^ n X * X ^ ((-25:ℝ)/1000) ≤ X ^ ((-1:ℝ)/1000) := by
  have hX : 0 < X := by linarith
  have hl := log_nonneg hx
  have hn : (n X : ℝ) ≤ (17/1000)*log X := Nat.floor_le (by positivity)
  have hp : (4:ℝ) ^ n X = exp ((n X : ℝ)*log 4) := by
    rw [Real.exp_nat_mul, Real.exp_log (by norm_num : (0:ℝ) < 4)]
  rw [hp, Real.rpow_def_of_pos hX, Real.rpow_def_of_pos hX, ← Real.exp_add, Real.exp_le_exp]
  linarith only [hn, hl, mul_le_mul_of_nonneg_left log_four.le (Nat.cast_nonneg (α:=ℝ) (n X))]

theorem tilt : log 4 / 4 - 3/4 < -(2/5:ℝ) := by linarith [log_four]

/-- The floor costs a constant factor in the estimate for few hits. -/
theorem few_hits {X : ℝ} (hx : 0 < X) :
    exp (-(n X : ℝ)*(2/5)/A₀) ≤ exp ((2/5)/A₀) * X ^ ((-165:ℝ)/10^14) := by
  rw [Real.rpow_def_of_pos hx, ← Real.exp_add, Real.exp_le_exp]
  unfold n A₀
  linarith only [Nat.lt_floor_add_one ((17/1000)*log X)]

/-- The slower of the two exponents still beats the density bound. -/
theorem density :
    (8:ℝ)*(2/10^13) < 165/10^14 ∧ (165:ℝ)/10^14 < 1/1000 := by norm_num

/-- A loss of at most one part in ten billion at each of three stages
    suffices once the losses tend to zero. -/
theorem retained {m m' σ ξ : ℝ}
    (h : 65/1000000000 < m) (h₁ : m-m' ≤ 1/10000000000)
    (h₂ : m'-σ ≤ 1/10000000000) (h₃ : σ-ξ ≤ 1/10000000000) :
    648/10000000000 < m' ∧ 645/10000000000 < σ ∧ 64/1000000000 < ξ := by
  constructor
  · linarith
  constructor <;> linarith

theorem many_hits {X : ℝ} (hx : 10000 ≤ log X) :
    (11/10)*log X/A₀^2 < (64/1000000000)*(n X : ℝ)/(4*A₀) := by
  unfold n A₀
  linarith only [hx, Nat.lt_floor_add_one ((17/1000)*log X)]

theorem good_steps {L H : ℝ} (hl : 0 ≤ L) (hh : H ≤ 63/1000*L) :
    (2/5)*4*(1001/1000)^2*π^2/A₀^2*H ≤ L/A₀^2 := by
  have hp : π^2 < 987/100 := by nlinarith [Real.pi_pos, Real.pi_lt_d20]
  refine (mul_le_mul_of_nonneg_left hh (by unfold A₀; positivity :
    0 ≤ (2/5)*4*(1001/1000)^2*π^2/A₀^2)).trans ?_
  unfold A₀
  linarith only [hl, mul_le_mul_of_nonneg_right hp.le hl]

/-- The analytic inputs cannot all hold under the small exceptional
    set hypothesis. Here H is the harmonic sum and ξ the retained mass. -/
theorem contradiction {X H ξ bad good : ℝ}
    (hx : 10000 ≤ log X) (hξ : 64/1000000000 ≤ ξ)
    (hl : ξ*((n X : ℝ)/(4*A₀)) ≤ bad + good)
    (hb : bad ≤ (1/20)*log X/A₀^2)
    (hg : good ≤ (2/5)*4*(1001/1000)^2*π^2/A₀^2*H) (hh : H ≤ 63/1000*log X) : False := by
  have hu := hg.trans (good_steps (by linarith : 0 ≤ log X) hh)
  have hn := mul_le_mul_of_nonneg_right hξ
    (by unfold A₀; positivity : 0 ≤ (n X : ℝ)/(4*A₀))
  have h := many_hits hx
  unfold A₀ at hb hu h hn hl
  linarith only [h, hn, hl, hb, hu, hx]

end
end DigitTest

#print axioms DigitTest.tilt
#print axioms DigitTest.log_four
#print axioms DigitTest.overshoot
#print axioms DigitTest.few_hits
#print axioms DigitTest.density
#print axioms DigitTest.retained
#print axioms DigitTest.many_hits
#print axioms DigitTest.good_steps
#print axioms DigitTest.contradiction
