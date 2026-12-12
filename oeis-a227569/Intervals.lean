import Mathlib

/-! Interval geometry for complementary Engel sums, A227569.
At step n the products have reciprocals u ≥ v > 0, and m = n+1.
Endpoints are relative to the current partial sum. -/
namespace ComplementaryEngel

theorem split {n m u v : ℝ} (hn : 1 ≤ n) (hm : m = n+1)
    (huv : v ≤ u) (hv : 0 < v) :
    let leftEnd := v / m + (u + v / m) / m
    let rightEnd := u / m + (v + u / m) / m
    v / m ≤ u / m ∧ u / m ≤ leftEnd ∧ leftEnd ≤ rightEnd ∧
      rightEnd ≤ (u+v)/n ∧
      v/m + ((u+v)/n - rightEnd) = u/(n*m^2) + v/n ∧
      leftEnd - u/m = v*(m+1)/m^2 := by
  have hn' : 0 < n := by linarith
  have hm' : 0 < m := by linarith
  have hu : 0 < u := by linarith
  dsimp only
  have gap : (u+v)/n - (u/m + (v+u/m)/m) = u/(n*m^2) + v/(n*m) := by
    subst m
    field_simp
    ring
  have diff : u/m + (v+u/m)/m - (v/m + (u+v/m)/m) = (u-v)/m^2 := by
    field_simp
    ring
  have overlap : v/m + (u+v/m)/m - u/m = v*(m+1)/m^2 := by
    field_simp
    ring
  refine ⟨div_le_div_of_nonneg_right huv hm'.le, sub_nonneg.mp ?_, sub_nonneg.mp ?_,
    sub_nonneg.mp ?_, ?_, overlap⟩
  · rw [overlap]
    positivity
  · rw [diff]
    exact div_nonneg (sub_nonneg.mpr huv) (by positivity)
  · rw [gap]
    positivity
  · rw [gap]
    subst m
    field_simp
    ring

/-- A strictly increasing tail whose first digit is d must use d as
the unique integer determined by this rescaled residual. -/
theorem digit_bounds {d r : ℝ} (hd : 1 < d)
    (lo : 1/d ≤ r) (hi : r ≤ 1/d + 1/d^2) :
    1/d ≤ r ∧ r < 1/(d-1) := by
  have hp : 0 < d := by linarith
  have hm : 0 < d-1 := by linarith
  refine ⟨lo,lt_of_le_of_lt hi ?_⟩
  field_simp
  nlinarith

/-- The normalized sum of cylinder lengths telescopes. -/
theorem mass {n u v : ℝ} (hn : 0 < n) :
    ((u/(n+1)+v) + (u+v/(n+1)))/(n+2) = (u+v)/(n+1) := by
  field_simp
  ring

#print axioms split
#print axioms digit_bounds
#print axioms mass
end ComplementaryEngel
