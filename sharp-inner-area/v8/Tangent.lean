import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/- Lemma 16.3. Given the supporting tangent to the stationary
   radius, the bound on its slope and the angular estimate, deduce
   the open upper bound on the radius. -/
namespace StationaryRadius

theorem strip (J R ρ t N M u : ℝ) (ht : t ≤ 1/4) (hn : 0 < N)
    (hj : R < J) (gap : (J - ρ)*N = t^2)
    (tangent : R - ρ ≤ M*(J-u)) (hm : 0 < M)
    (slope : 4*M ≤ (1-2*t)*(1/2-2*t))
    (angle : (1-2*t)*(J-u) < 4*(J-R)) :
    R < J - t^2 / ((3/2-2*t)*N) := by
  have hp : 0 < 1-2*t := by linarith
  have bound : R - ρ < (1/2-2*t)*(J-R) := by
    apply lt_of_mul_lt_mul_left _ hp.le
    nlinarith only [mul_le_mul_of_nonneg_left tangent hp.le,
      mul_lt_mul_of_pos_left angle hm, mul_le_mul_of_nonneg_right slope (sub_pos.mpr hj).le]
  have final : t^2 / ((3/2-2*t)*N) < J - R := by
    apply (div_lt_iff₀ (mul_pos (by linarith : 0 < 3/2-2*t) hn)).2
    nlinarith only [gap, mul_lt_mul_of_pos_right bound hn]
  linarith

#print axioms strip
end StationaryRadius
