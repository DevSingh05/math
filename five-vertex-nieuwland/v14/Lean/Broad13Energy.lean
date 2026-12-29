import Passage12

/-! A signed mixed-term estimate for the oblique affine contraction.
Keeping the two cross terms together permits a step of 49/100. -/
noncomputable section
namespace Five.Wide13
open Tetra Real Swivel
set_option maxHeartbeats 3600000
set_option maxRecDepth 20000

def factor (m : ℝ) := 1 + m^2/615

lemma energy_step {η γ u : ℝ} (pos : 0 ≤ u) (hi : u ≤ 0.49*η) (x y : ℝ) :
    (1 + 0.735*γ^2*η)*x^2+(1-0.98*η)*y^2 ≤
      ((1+0.49*γ^2*η)*x-u*γ*y)^2+(0.49*γ*η*x+(1-u)*y)^2 := by
  have cross := mul_nonneg (sub_nonneg.mpr hi) (sq_nonneg (γ*x+2*y))
  have extra := mul_nonneg pos (sq_nonneg (γ*x))
  have a := sq_nonneg (0.49*γ^2*η*x-u*γ*y)
  have b := sq_nonneg (0.49*γ*η*x-u*y)
  linarith only [cross,extra,a,b]

theorem estimate {m k γ u : ℝ} (pm : 0<m) (sm : m ≤ 1/500)
    (big : m^2/4 ≤ k) (eq : γ^2*(k/(1+k)) = (m/15)^2)
    (lo : 0 ≤ u) (hi : u ≤ 0.49*(k/(1+k)))
    {x y : ℝ} (ne : x≠0 ∨ y≠0) :
    factor m ^ 2 * ((1+k)*x^2 + y^2) <
    (1+k)*(((1+0.49*γ^2*(k/(1+k)))*x-u*γ*y)^2+(0.49*γ*(k/(1+k))*x+(1-u)*y)^2) := by
  have pk : 0 < k := lt_of_lt_of_le (by positivity) big
  let η := k/(1+k)
  have ek : η*(1+k)=k := div_mul_cancel₀ _ (by positivity)
  have fk : factor m ^ 2 < 1+0.735*(m/15)^2 := by
    have b := pow_le_pow_left₀ pm.le sm 2
    unfold factor
    linarith only [mul_le_mul_of_nonneg_left b (sq_nonneg m),sq_pos_of_pos pm]
  have f : factor m ^ 2 < 1+0.735*γ^2*η := by unfold η;rw [mul_assoc,eq];exact fk
  have g : factor m ^ 2 < (1+k)*(1-0.98*η) := by linarith only [big,ek,fk,sq_nonneg m]
  have t := energy_step (γ:=γ) lo hi x y
  refine lt_of_lt_of_le ?_ (mul_le_mul_of_nonneg_left t (by positivity))
  change _ < (1+k)*((1+0.735*γ^2*η)*x^2+(1-0.98*η)*y^2)
  rcases ne with i|i
  · linarith only [mul_lt_mul_of_pos_right f (show 0 < (1+k)*x^2 by positivity),
      mul_le_mul_of_nonneg_right g.le (sq_nonneg y)]
  · linarith only [mul_le_mul_of_nonneg_right f.le (show 0 ≤ (1+k)*x^2 by positivity),
      mul_lt_mul_of_pos_right g (sq_pos_of_ne_zero i)]
#print axioms estimate
end Five.Wide13
