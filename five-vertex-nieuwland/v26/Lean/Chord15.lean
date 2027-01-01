import Chord15Altitude
/-! A second dimensionless estimate in coordinates with a longest
edge of the equator normalized to length one. Only the intersection
with the equatorial plane is required to lie in the triangle. -/
noncomputable section
namespace Five.Chord15
open Tetra FourVertex Tetra.Expansion Real Oblique14
open scoped RealInnerProductSpace
set_option maxHeartbeats 6200000
set_option maxRecDepth 33000
variable {a h x y u p q v r t : ℝ}

structure Cross (a h x y u p q v : ℝ) : Prop where
  ph : 0<h
  pu : 0<u
  pv : 0<v
  pos : 0≤a ∧ a≤1
  l : a^2+h^2≤1
  b : (1-a)^2+h^2≤1
  meet : Meets (family a h x y u p q v)

lemma meeting (ph : 0<h) (pt : 0<u+v)
    (k : reach a h ((v*x+u*p)/(u+v)) ((v*y+u*q)/(u+v))) :
    Meets (family a h x y u p q v) := by
  let Q := family a h x y u p q v
  let X := (v*x+u*p)/(u+v)
  let Y := (v*y+u*q)/(u+v)
  let z : Fin 3 → Space := ![Q 0,Q 1,Q 2]
  let w : Fin 3 → ℝ := ![(h-h*X-(1-a)*Y)/h,(h*X-a*Y)/h,Y/h]
  change reach a h X Y at k
  have nn : ∀ i ∈ Finset.univ, 0 ≤ w i := by
    intro i _
    fin_cases i
    · exact div_nonneg (by linarith only [k.2.2.2] : 0 ≤ h-h*X-(1-a)*Y) ph.le
    · exact div_nonneg (sub_nonneg.mpr k.2.2.1) ph.le
    · exact div_nonneg k.1 ph.le
  have total : ∑ i, w i=1 := by simp [w,Fin.sum_univ_three];field_simp;ring
  have eq : Q 3 + (u/(u+v)) • (Q 4-Q 3) = ∑ i, w i • z i := by
    ext i;fin_cases i <;> simp [w,z,Q,X,Y,family,Fin.sum_univ_three] <;> field_simp <;> ring
  refine ⟨u/(u+v),?_⟩
  change Q 3 + (u/(u+v)) • (Q 4-Q 3) ∈ convexHull ℝ (Q '' (↑base : Set Vertex))
  rw [eq]
  apply (convex_convexHull ℝ _).sum_mem nn total
  intro i _
  apply subset_convexHull
  fin_cases i
  · exact ⟨0,by decide,rfl⟩
  · exact ⟨1,by decide,rfl⟩
  · exact ⟨2,by decide,rfl⟩

lemma size_one (m : Cross a h x y u p q v) :
    Size (family a h x y u p q v) 1 := by
  intro i hi j hj
  apply le_of_sq_le_sq _ zero_le_one
  rw [EuclideanSpace.dist_sq_eq,Fin.sum_univ_three]
  simp only [base,Finset.mem_insert,Finset.mem_singleton] at hi hj
  rcases hi with rfl|rfl|rfl <;> rcases hj with rfl|rfl|rfl <;>
    norm_num [family,Real.dist_eq,sq_abs] <;> linarith only [m.l,m.b]

def chord (x y u p q v : ℝ) := √((p-x)^2+(q-y)^2+(u+v)^2)
lemma length_eq (a h x y u p q v : ℝ) :
    dist (family a h x y u p q v 4) (family a h x y u p q v 3)=chord x y u p q v := by
  unfold chord
  rw [EuclideanSpace.dist_eq,Fin.sum_univ_three]
  simp [family,Real.dist_eq,sq_abs,add_comm]

lemma chord_pos (m : Cross a h x y u p q v) : 0<chord x y u p q v :=
  Real.sqrt_pos.mpr (add_pos_of_nonneg_of_pos (by positivity)
    (sq_pos_of_pos (add_pos m.pu m.pv)))

lemma determinant (m : Cross a h x y u p q v) :
    volume (family a h x y u p q v)=h*(u+v) := by
  simp [volume,Shadow9.vec,Shadow9.dot,Shadow9.wedge,family]
  rw [abs_of_pos (add_pos m.pv m.pu),abs_of_pos m.ph];ring

theorem tilted (m : Cross a h x y u p q v) :
    chord x y u p q v/(1+(u+v)/h) ≤ number (hull (family a h x y u p q v)) := by
  let Q := family a h x y u p q v
  let D := chord x y u p q v
  let s := D/(1+(u+v)/h)
  have pd : 0<D := chord_pos m
  have ph := m.ph
  have pt := add_pos m.pu m.pv
  have pos : 0<s := by unfold s;positivity
  have full : Meter.Full Q := Oblique14.full m.ph m.pu
  have eq : dist (Q 4) (Q 3)=D := length_eq _ _ _ _ _ _ _ _
  obtain ⟨n,g,ax⟩ := axis (eq.symm ▸ pd : 0<dist (Q 4) (Q 3))
  rw [eq] at ax
  obtain ⟨c,w,i,j,L,Z,f⟩ := chart full m.meet g ax
  have low := min_alt f ph m.pos m.l m.b
  have high := size_one m i f.first j f.last
  have bill : s*(1+(u+v)/h)=D := div_mul_cancel₀ _ (by positivity)
  have yb : s*(h*(u+v)+h^2) = D*h^2 := by
    rw [←bill];field_simp;ring
  have ok : s ≤ D := by linarith only [bill,mul_pos pos (div_pos pt ph)]
  apply Five.lower full pos (projected f m.meet ax pd pos ?_)
  rw [determinant m]
  linarith only [yb,mul_nonneg (sub_nonneg.mpr ok)
    (sub_nonneg.mpr (pow_le_pow_left₀ ph.le low 2)),
    mul_le_mul_of_nonneg_left high (mul_nonneg pos.le (sq_nonneg L))]
#print axioms tilted
#print axioms meeting
end Five.Chord15
