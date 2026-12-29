import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Two strict comparisons for the inner perimeter

For the contact estimate, s is the positive square root of 1 − 4r².
For the transition, a is the half-base of the isosceles triangle.
In the second argument d stands for the perimeter derivative. We assume
the differentiated identity and prove its explicit solution and bounds.
-/

namespace PerimeterDiagram

/-- A homogeneous certificate in the nonnegative variables r and 4 − 15r. -/
theorem contact_polynomial {r : ℝ} (hr : 0 < r) (hu : r ≤ 4 / 15) :
    (1 - r)^2 < (1 + r)^2 * (1 - 4*r^2)^3 := by
  let t := 4 - 15*r
  have ht : 0 ≤ t := by unfold t; linarith
  have e : 4096 * ((1 + r)^2 * (1 - 4*r^2)^3 - (1 - r)^2) =
      r*t^7 + 93*r^2*t^6 + 3549*r^3*t^5 + 71001*r^4*t^4 +
      786579*r^5*t^3 + 4644359*r^6*t^2 + 12428623*r^7*t + 8018051*r^8 := by
    unfold t
    ring
  have pos : 0 < 4096 * ((1 + r)^2 * (1 - 4*r^2)^3 - (1 - r)^2) := by
    rw [e]
    positivity
  linarith only [pos]

/-- Positivity of the lower bound on the second derivative of G. -/
theorem contact_sign {r s : ℝ} (hr : 0 < r) (hu : r ≤ 4 / 15)
    (hs : 0 < s) (hsq : s^2 = 1 - 4*r^2) :
    0 < 2 / (1 - r) - 1 - 1 / s^3 := by
  have h : (1 - r)^2 < ((1 + r) * s^3)^2 := by
    calc
      (1 - r)^2 < (1 + r)^2 * (1 - 4*r^2)^3 := contact_polynomial hr hu
      _ = ((1 + r) * s^3)^2 := by rw [← hsq]; ring
  have h1 : 0 < 1 - r := by linarith
  have hi : 1 - r < (1 + r) * s^3 := by
    have ha : 0 < (1 + r) * s^3 := by positivity
    by_contra! he
    nlinarith only [h, mul_nonneg (sub_nonneg.mpr he) (add_pos h1 ha).le]
  have he : 2 / (1 - r) - 1 = (1 + r) / (1 - r) := by
    rw [sub_eq_iff_eq_add, div_eq_iff h1.ne', add_mul,
      div_mul_cancel₀ _ h1.ne']
    ring
  rw [he, sub_pos, div_lt_div_iff₀ (by positivity) h1]
  simpa using hi

/-- The transition radius bracket fixes a narrow interval for the half-base. -/
theorem transition_halfbase {a r : ℝ}
    (ha : 0 < a) (ha' : a ≤ 1/2)
    (hr : 263555 / 1000000 < r) (hr' : r < 263556 / 1000000)
    (hb : r^2 * (1 + a) = a^2 * (1 - a)) :
    404 / 1000 < a ∧ a < 406 / 1000 := by
  have hr0 : 0 < r := by linarith
  have hlow : (263555/1000000 : ℝ)^2 < r^2 := by nlinarith
  have hupp : r^2 < (263556/1000000 : ℝ)^2 := by nlinarith
  have ha2 : a^2 ≤ a/2 := by nlinarith
  have scale (b : ℝ) : (r^2*(1+b) - b^2*(1-b))*(1+a) =
      (a-b)*(a+b-a^2-b^2-a^2*b-a*b^2) := by
    linarith only [congrArg (fun x => x * (1+b)) hb]
  constructor
  · let b : ℝ := 404/1000
    have hp : 0 < a+b-a^2-b^2-a^2*b-a*b^2 := by unfold b; linarith
    have h : 0 < r^2*(1+b) - b^2*(1-b) := by unfold b; linarith
    have pos := mul_pos h (show 0 < 1+a by linarith)
    rw [scale b] at pos
    exact sub_pos.mp (pos_of_mul_pos_left pos hp.le)
  · let b : ℝ := 406/1000
    have hp : 0 < a+b-a^2-b^2-a^2*b-a*b^2 := by unfold b; linarith
    have h : r^2*(1+b) - b^2*(1-b) < 0 := by unfold b; linarith
    have neg := mul_neg_of_neg_of_pos h (show 0 < 1+a by linarith)
    rw [scale b] at neg
    exact sub_neg.mp (neg_of_mul_neg_left neg hp.le)

/-- The radius relation is r²(1+a) = a²(1−a).
Its differential with respect to r uses d = 2 da/dr. -/
theorem transition_slope {a r d : ℝ}
    (hl : 404 / 1000 < a) (hu : a < 406 / 1000)
    (hr : 0 < r) (hr' : r < 264 / 1000)
    (hb : r^2 * (1 + a) = a^2 * (1 - a))
    (hd : 4*r*(1 + a) + r^2*d = (2*a - 3*a^2)*d) :
    d = 2*a*(1 - a^2) / (r*(1 - a - a^2)) ∧
    29 / 5 < d ∧ 9/10*d - (2 + 2*a)/10 > 9/2 := by
  have ha : 0 < a := by linarith
  have hlow : (404/1000 : ℝ)^2 < a^2 := by nlinarith
  have hupp : a^2 < (406/1000 : ℝ)^2 := by nlinarith
  have hp : 0 < 1 - a - a^2 := by linarith
  have hden := mul_pos hr hp
  have h1 : 2*r*(1+a)^2 = a*(1-a-a^2)*d := by
    linarith only [congrArg (fun x => x * (1+a)) hd,
      congrArg (fun x => x * d) hb]
  have he : d = 2*a*(1-a^2) / (r*(1-a-a^2)) := by
    apply (eq_div_iff hden.ne').mpr
    apply mul_left_cancel₀ ha.ne'
    linarith only [congrArg (fun x => x * r) h1,
      congrArg (fun x => x * (1+a)) hb]
  have hnum : 2*(404/1000)*(1-(406/1000 : ℝ)^2) < 2*a*(1-a^2) := by
    nlinarith [mul_pos (sub_pos.mpr hl) (show 0 < 1-a^2 by linarith)]
  have htop : r*(1-a-a^2) < (264/1000)*(1-404/1000-(404/1000 : ℝ)^2) := by
    nlinarith [mul_pos (sub_pos.mpr hr') hp]
  have hs : 29/5 < d := by
    rw [he, lt_div_iff₀ hden]
    linarith only [hnum, htop]
  exact ⟨he, hs, by linarith⟩

end PerimeterDiagram

#print axioms PerimeterDiagram.contact_polynomial
#print axioms PerimeterDiagram.contact_sign
#print axioms PerimeterDiagram.transition_halfbase
#print axioms PerimeterDiagram.transition_slope
