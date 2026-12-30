import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Algebra of the support comparison below the tie. -/

namespace PerimeterDiagram

/-- Monotonicity of the rationalized secant slope with the upper end
fixed. The three heights are on a common level of x² - y². -/
theorem capSecant {p q r a b c : ℝ}
    (hqr : r ≤ q) (ha : a ≤ p) (hb : b ≤ q) (hc : c ≤ r)
    (hab : 0 < a + b) (hac : 0 < a + c) (hbc : 0 < b + c)
    (hcurve : q^2 - b^2 = r^2 - c^2) :
    (p + q) / (a + b) ≤ (p + r) / (a + c) := by
  have h₁ : q - r ≤ b - c := by
    apply le_of_mul_le_mul_right _ hbc
    linarith only [hcurve, mul_le_mul_of_nonneg_left (add_le_add hb hc)
      (sub_nonneg.mpr hqr)]
  have h₂ : 0 ≤ p + r := by linarith only [hac, ha, hc]
  apply (div_le_div_iff₀ hab hac).mpr
  linarith only [mul_le_mul_of_nonneg_left h₁ h₂,
    mul_le_mul_of_nonneg_left (add_le_add ha hc) (sub_nonneg.mpr hqr)]

/-- The side angle changes by an amount with half-angle tangent t.
The variables c and s are the cosine and sine of the original offset. -/
theorem capSupport {h r t c s v w k : ℝ}
    (hh : 0 ≤ h) (hr : 0 ≤ r) (ht : 0 ≤ t)
    (h₁ : c ≤ 1) (h₂ : t ≤ v) (h₃ : -s ≤ w) (hw : 0 ≤ w)
    (h₄ : r ≤ k*h) :
    (h + r*t)*c - r*s ≤ h*(1 + k*(v+w)) := by
  have hn := add_nonneg hh (mul_nonneg hr ht)
  have hp := add_nonneg (ht.trans h₂) hw
  linarith only [mul_le_mul_of_nonneg_left h₁ hn,
    mul_le_mul_of_nonneg_left (add_le_add h₂ h₃) hr,
    mul_le_mul_of_nonneg_right h₄ hp]

/-- A lower bound on the mass paired against width translates into
a strict loss using the intercept and curvature inequalities. -/
theorem capTransport {y h k f d w v l g : ℝ}
    (hy : 0 < y) (hh : 0 < h) (hk : 0 ≤ k)
    (hv : v ≤ f) (hl : l ≤ v + h*k*(v-w))
    (hg : f + h*d + 5/2*h^2 ≤ g)
    (hi : f - y*d < 1539/1000)
    (hm : (k*y - 1)*(f-w) < w - 1540/1000) :
    1/1000/y*h + 5/2*h^2 < g - l := by
  have h₁ : 1/1000/y < d - k*(f-w) := by
    apply (div_lt_iff₀ hy).mpr
    linarith only [hi, hm]
  linarith only [mul_lt_mul_of_pos_left h₁ hh,
    mul_le_mul_of_nonneg_left hv (mul_nonneg hh.le hk), hl, hg, hv]

end PerimeterDiagram

#print axioms PerimeterDiagram.capSecant
#print axioms PerimeterDiagram.capSupport
#print axioms PerimeterDiagram.capTransport
