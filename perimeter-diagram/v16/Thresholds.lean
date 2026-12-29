import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# The transition polynomial near ratio eight

The inputs are the displayed polynomial terms of the normalized
perimeter on the top boundary. The variable t scales the perturbation,
with κ = 8 + t*a, e = t*b and the two slacks equal to t*x and t*y.
The exact polynomial identity keeps all terms of degree at least three.
The resulting quadratic problem has a unique maximizer in the quadrant.
These lemmas do not assert a Taylor bound for the geometric perimeter.
-/

namespace PerimeterDiagram

noncomputable def cutValue (u : ℝ) : ℝ := 4*u^2 - u^3/3

/-- The constant and linear terms in e of the boundary objective. -/
noncomputable def edgePolynomial (κ e s₁ s₂ : ℝ) : ℝ :=
  let u := κ - (s₁+s₂)/2
  let v := (s₁-s₂)/2
  cutValue u - 4*v^2 + e * (2*κ*(8*u-u^2) +
    12*(1-κ)*(u^2-v^2) + 4*κ*(κ-2+v)^2)

/-- The quadratic gain relative to zero slacks. -/
noncomputable def edgeGain (a b x y : ℝ) : ℝ :=
  (4*a+928*b)*x + (4*a+544*b)*y - 2*(x^2+y^2)

noncomputable def edgeTail (a b x y t : ℝ) : ℝ :=
  let h := a - (x+y)/2
  let v := (x-y)/2
  (-h^3/3) + b*(-100*h^2 - 208*a*h + 84*v^2 +
    32*(a+v)^2 + 48*a*(a+v) + t*(-14*a*h^2 + 12*a*v^2 + 4*a*(a+v)^2))

/-- The two linear coefficients and the diagonal quadratic form
are computed directly from the supplied boundary polynomial. -/
theorem edge_expansion (a b x y t : ℝ) :
    edgePolynomial (8+t*a) (t*b) (t*x) (t*y) -
      edgePolynomial (8+t*a) (t*b) 0 0 =
    t^2 * edgeGain a b x y + t^3 * (edgeTail a b x y t - edgeTail a b 0 0 t) := by
  unfold edgePolynomial cutValue edgeGain edgeTail
  ring

private theorem projected_coordinate {x : ℝ} (u : ℝ) (hx : 0 ≤ x) :
    4*u*x - 2*x^2 + 2*(x-max u 0)^2 ≤ 4*u*max u 0 - 2*(max u 0)^2 := by
  rcases le_total u 0 with hu | hu
  · rw [max_eq_right hu]
    linarith only [mul_nonpos_of_nonpos_of_nonneg hu hx]
  · rw [max_eq_left hu]
    exact le_of_eq (by ring)

/-- Sharp quadratic loss about the maximizer, including the cases
where either or both coordinates are constrained to vanish. -/
theorem edge_loss {x y : ℝ} (a b : ℝ) (hx : 0 ≤ x) (hy : 0 ≤ y) :
    let X := max (a+232*b) 0
    let Y := max (a+136*b) 0
    edgeGain a b x y + 2*((x-X)^2+(y-Y)^2) ≤ edgeGain a b X Y := by
  dsimp only [edgeGain]
  linarith only [projected_coordinate (a+232*b) hx, projected_coordinate (a+136*b) hy]

theorem edge_unique {x y : ℝ} (a b : ℝ) (hx : 0 ≤ x) (hy : 0 ≤ y) :
    let X := max (a+232*b) 0
    let Y := max (a+136*b) 0
    edgeGain a b X Y ≤ edgeGain a b x y → x = X ∧ y = Y := by
  let X := max (a+232*b) 0
  let Y := max (a+136*b) 0
  have h := edge_loss a b hx hy
  change edgeGain a b x y + 2*((x-X)^2+(y-Y)^2) ≤ edgeGain a b X Y at h
  dsimp only
  intro hg
  change edgeGain a b X Y ≤ edgeGain a b x y at hg
  have ex : (x-X)^2 = 0 := by linarith only [h,hg,sq_nonneg (y-Y),sq_nonneg (x-X)]
  have ey : (y-Y)^2 = 0 := by linarith only [h,hg,sq_nonneg (x-X),sq_nonneg (y-Y)]
  exact ⟨sub_eq_zero.mp (sq_eq_zero_iff.mp ex), sub_eq_zero.mp (sq_eq_zero_iff.mp ey)⟩

/-- The middle interval of the quadratic problem has length 96*b
for b > 0. The right coordinate is zero exactly up to its upper end. -/
theorem edge_middle {a b : ℝ} (hb : 0 < b) :
    ((0 < max (a+232*b) 0 ∧ max (a+136*b) 0 = 0) ↔
     (-232*b < a ∧ a ≤ -136*b)) ∧
    ((-136*b)-(-232*b) = 96*b ∧ 0 < 96*b) := by
  constructor
  · constructor
    · rintro ⟨h₁, h₂⟩
      constructor
      · by_contra! h
        rw [max_eq_right (show a+232*b ≤ 0 by linarith)] at h₁
        exact (lt_irrefl _) h₁
      · have h := le_max_left (a+136*b) (0 : ℝ)
        linarith
    · rintro ⟨h₁, h₂⟩
      constructor
      · exact lt_of_lt_of_le (show 0 < a+232*b by linarith) (le_max_left _ _)
      · exact max_eq_right (by linarith)
  · exact ⟨by ring, by linarith only [hb]⟩

theorem cut_increase {u v : ℝ} (hu : 0 ≤ u) (h : u < v) (hv : v ≤ 8) :
    cutValue u < cutValue v := by
  have ha : 0 ≤ (u+v)*(8-v) :=
    mul_nonneg (by linarith) (sub_nonneg.mpr hv)
  have hb : 0 ≤ u*(8-u) := mul_nonneg hu (by linarith)
  have hc : 0 < 12*(u+v) - (u^2 + u*v + v^2) := by linarith only [ha,hb,h]
  unfold cutValue
  linarith only [mul_pos (sub_pos.mpr h) hc]

theorem cut_peak (u : ℝ) :
    cutValue 8 - cutValue u = (u-8)^2*(u+4)/3 := by
  unfold cutValue
  ring

/-- The fourth coefficient from the symmetric tilt plus the leading
integrated gain agrees with the four-arc formula. -/
theorem four_arc_quartic (k : ℝ) :
    -2*(6*k^4-36*k^3+96*k^2+27*k-14)/3 + 4*k*(k-2)^2 =
    -2*(6*k^4-42*k^3+120*k^2+3*k-14)/3 := by
  ring

end PerimeterDiagram

#print axioms PerimeterDiagram.edge_expansion
#print axioms PerimeterDiagram.edge_loss
#print axioms PerimeterDiagram.edge_unique
#print axioms PerimeterDiagram.edge_middle
#print axioms PerimeterDiagram.cut_increase
#print axioms PerimeterDiagram.cut_peak
#print axioms PerimeterDiagram.four_arc_quartic
