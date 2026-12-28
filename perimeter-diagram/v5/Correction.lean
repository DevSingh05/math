import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The coefficient of the linear term in the inner perimeter

Here s = sin β and p = tan (β / 2). The half-angle relations are
stated algebraically. The coefficient K is reduced to a polynomial
sign test in a. The final lemma solves the two equations supplied
by the Taylor expansion at the moving tie.
-/

namespace PerimeterDiagram

/-- Express the coefficient K using the difference of two positive terms. -/
theorem correction_identity {r a s p Z K : ℝ}
    (hs : 0 < s) (hp : 0 < p) (hr : a^2 = 1 - 2*r)
    (hsq : s^2 = a^2*(2-a^2)) (ht : p*s = a^2)
    (hk : K = 16*a^2*(1/2-r*p-p*Z/(2*s^2)) - 4*p*(Z+s^2-s)) :
    (2-a^2)*K/(4*p) =
      3*s*(2-a^2) - ((4*a^2-3*a^4)*(2-a^2) + (4-a^2)*Z) := by
  have hc : 2*s^2*(p*Z/(2*s^2)) = p*Z :=
    mul_div_cancel₀ _ (by positivity)
  have hm : (2-a^2)*K = 8*a^2*(2-a^2) - 16*a^2*(2-a^2)*r*p - 8*p*Z -
      4*p*(2-a^2)*(Z+s^2-s) := by
    rw [hk]
    rw [hsq] at hc
    rw [hsq]
    linarith only [hc]
  rw [div_eq_iff (by positivity : (4:ℝ)*p ≠ 0), hm, hsq,
    show r = (1-a^2)/2 by linarith only [hr],
    show 8*a^2 = 8*(p*s) by rw [ht]]
  ring

/-- The polynomial Q is a strictly positive multiple of K, so all
three signs, including zero, are preserved. -/
theorem correction_sign {r a s p Z K : ℝ}
    (ha : 0 < a) (hu : a < 1) (hs : 0 < s) (hp : 0 < p)
    (hr : a^2 = 1 - 2*r) (hsq : s^2 = a^2*(2-a^2)) (ht : p*s = a^2)
    (hz : Z = a^2+(1-a)^2)
    (hk : K = 16*a^2*(1/2-r*p-p*Z/(2*s^2)) - 4*p*(Z+s^2-s)) :
    ∃ c : ℝ, 0 < c ∧ 9*a^2*(2-a^2)^3 -
      ((4*a^2-3*a^4)*(2-a^2) + (4-a^2)*Z)^2 = c*K := by
  let Y := (4*a^2-3*a^4)*(2-a^2) + (4-a^2)*Z
  have hsq' : a^2 < 1 := by nlinarith
  have hd : 0 < 2-a^2 := by linarith
  have hz' : 0 < Z := by rw [hz]; positivity
  have hy : 0 < Y := by
    have h : 0 < 4-3*a^2 := by linarith
    have i : 0 < 4-a^2 := by linarith
    unfold Y
    rw [show 4*a^2-3*a^4 = a^2*(4-3*a^2) by ring]
    positivity
  refine ⟨(3*s*(2-a^2)+Y)*(2-a^2)/(4*p), by positivity, ?_⟩
  calc
    _ = (3*s*(2-a^2)+Y)*(3*s*(2-a^2)-Y) := by
      change 9*a^2*(2-a^2)^3 - Y^2 = _
      rw [show 9*a^2*(2-a^2)^3 = 9*(a^2*(2-a^2))*(2-a^2)^2 by ring, ← hsq]
      ring
    _ = _ := by
      have h : (2-a^2)*K/(4*p) = 3*s*(2-a^2)-Y :=
        correction_identity hs hp hr hsq ht hk
      rw [← h]
      ring

/-- If the first two coefficients of the difference of the competing
profiles vanish along r = r_c − h√q + j q, the slopes determine h and j. -/
theorem tie_coefficients {G₁ G₂ C C₁ D K h j : ℝ}
    (hg : 0 < G₁) (h₁ : C - h*G₁ = 0)
    (h₂ : j*G₁ + h^2*G₂/2 - h*C₁ - (D+K) = 0) :
    h = C/G₁ ∧ j = (D+K+h*C₁-h^2*G₂/2)/G₁ := by
  rw [eq_div_iff hg.ne', eq_div_iff hg.ne']
  constructor <;> linarith

end PerimeterDiagram

#print axioms PerimeterDiagram.correction_identity
#print axioms PerimeterDiagram.correction_sign
#print axioms PerimeterDiagram.tie_coefficients
