import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/- Lemma 16.1. The input bounds and differentiated identities
   concern the branch H(u,X)=0. The variables x, k, h, e and r
   stand for X/Z₀, c+Bc²X, H_X, X'' and (R/q)'' respectively. -/
namespace StationaryRadius

theorem curvature (L B Q C P x k h A e r : ℝ)
    (hl : L < -(3/8)) (hb : 1/6 < B) (hq : 3/4 < Q)
    (hc : -1 < C) (hp : 0 < P) (hp' : P < 64/100)
    (hx : x < 1) (hk : 0 < k) (ha : 0 < A)
    (first : h = 1 - x + k)
    (second : h * e = -L + B*Q + C*P^2 - A)
    (radius : r = (x-1)*e - A) : r < 0 := by
  have pq : 1/8 < B * Q := by
    nlinarith only [mul_pos (sub_pos.mpr hb) (sub_pos.mpr hq), hb, hq]
  have cp : -(64/100)^2 < C * P^2 := by
    nlinarith only [mul_pos (sub_pos.mpr hp') (show 0 < 64/100 + P by linarith),
      mul_nonneg (show 0 ≤ C + 1 by linarith) (sq_nonneg P)]
  have hv : 0 < -L + B*Q + C*P^2 := by linarith
  have hh : 0 < h := by linarith
  have id : -h * r = (1-x)*(-L+B*Q+C*P^2) + k*A := by
    rw [radius]
    have aux := congrArg (fun t : ℝ => (1-x)*t) second
    nlinarith only [aux, congrArg (fun t : ℝ => t*A) first]
  have neg : 0 < -h * r := by
    rw [id]
    exact add_pos (mul_pos (sub_pos.mpr hx) hv) (mul_pos hk ha)
  by_contra hr
  have hn : 0 ≤ r := le_of_not_gt hr
  nlinarith only [neg, mul_nonneg hh.le hn]

#print axioms curvature
end StationaryRadius
