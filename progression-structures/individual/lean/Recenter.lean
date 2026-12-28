import Mathlib.Tactic

/-! Algebra for the delayed quotient, the change of frame, and the
two passes through blocks in the lifting argument of Dyadic.tex. -/
namespace Recenter

variable {K : Type*} [Field K]

/-- Reciprocals change the determinant delay to a linear term. Here x,y
are the two successive centering monomials. -/
theorem delay (a b c d x y z : K) (ha : a ≠ 0) (hy : y ≠ 0)
    (h : a+b*x*z ≠ 0) :
    (c+d*x*z)/(y*(a+b*x*z)) =
    c/(y*a) - ((b*c-a*d)*x/(y*a^2))*z/(1+(b*x/a)*z) := by
  have h₁ : 1+b*x/a*z = (a+b*x*z)/a := by
    field_simp
  rw [h₁]
  generalize hr : a+b*x*z = r at *
  field_simp [h]
  rw [← hr]
  ring

/-- Difference of the inverse updates. The nonvanishing denominators
are supplied by the degree bounds in the proof. -/
theorem inverse_sub (a b u v : K) (h : a-b*u ≠ 0) (h' : a-b*v ≠ 0) :
    u/(a-b*u)-v/(a-b*v) = a*(u-v)/((a-b*u)*(a-b*v)) := by
  rw [div_sub_div _ _ h h']
  congr 1
  ring

/-- Conjugation of a near-identity matrix by an affine map. -/
theorem frame (s t a b d : K) :
    (s + (1+b)*t) - t*(1+d+a*t) = s+(b-d)*t-a*t^2 := by ring

/-- Two rational maps with a common value at a point have a vanishing
cross product of degree at most two. -/
theorem compare (a b c d u v w h z k : K)
    (h₁ : a*z+b=(c*z+d)*k) (h₂ : u*z+v=(w*z+h)*k) :
    (a*w-c*u)*z^2+(a*h+b*w-c*v-d*u)*z+(b*h-d*v)=0 := by
  calc
    _ = (a*z+b)*(w*z+h) - (u*z+v)*(c*z+d) := by ring
    _ = 0 := by rw [h₁,h₂]; ring

/-- Away from the two boundaries, a bounded shift can reach a given
coefficient only from its own block. -/
theorem interior {r t j x M h : ℤ}
    (hm : 0 < M) (ht : h ≤ t) (ht' : t < M-h)
    (hx : -h ≤ x) (hx' : x < M+h) (he : r*M+t = j*M+x) :
    r=j := by
  rcases lt_trichotomy r j with hr|hr|hr
  · nlinarith [mul_le_mul_of_nonneg_right (show r+1 ≤ j by omega) hm.le]
  · exact hr
  · nlinarith [mul_le_mul_of_nonneg_right (show j+1 ≤ r by omega) hm.le]

/-- The second pass, using centred support in every block. -/
theorem centered {r t j x M h : ℤ}
    (hm : 2*h < M) (ht : |t| ≤ h) (hx : |x| ≤ h) (he : r*M+t = j*M+x) :
    r=j := by
  obtain ⟨ht₁,ht₂⟩ := abs_le.mp ht
  obtain ⟨hx₁,hx₂⟩ := abs_le.mp hx
  have hp : 0 < M := by omega
  rcases lt_trichotomy r j with hr|hr|hr
  · nlinarith [mul_le_mul_of_nonneg_right (show r+1 ≤ j by omega) hp.le]
  · exact hr
  · nlinarith [mul_le_mul_of_nonneg_right (show j+1 ≤ r by omega) hp.le]

end Recenter

#print axioms Recenter.delay
#print axioms Recenter.inverse_sub
#print axioms Recenter.frame
#print axioms Recenter.compare
#print axioms Recenter.interior
#print axioms Recenter.centered
