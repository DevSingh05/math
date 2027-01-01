import Oblique14Reach

/-! A criterion for any five-vertex hull with both projected feet in
an arbitrary triangular equator, even on its edges. -/
noncomputable section
namespace Five.Oblique14
open Tetra FourVertex Tetra.Expansion Real
set_option maxHeartbeats 4300000
set_option maxRecDepth 31000

def family (a h x y u p q v : ℝ) : Solid :=
  ![!₂[0,0,0],!₂[1,0,0],!₂[a,h,0],!₂[x,y,-u],!₂[p,q,v]]

variable {a h x y u p q v : ℝ}
structure Admissible (a h x y u p q v : ℝ) : Prop where
  altitude : 0<h
  base : 0 ≤ a ∧ a ≤ 1
  left : a^2+h^2 ≤ 1
  right : (1-a)^2+h^2 ≤ 1
  ph : 0<u
  pv : 0<v
  lower : reach a h x y
  upper : reach a h p q

theorem full (ph : 0<h) (pu : 0<u) :
    Meter.Full (family a h x y u p q v) := by
  let Q : I → Space := ![!₂[0,0,0],!₂[1,0,0],!₂[a,h,0],!₂[x,y,-u]]
  have ind : AffineIndependent ℝ Q := by
    rw [affineIndependent_iff_of_fintype]
    intro w s0 test
    rw [Finset.weightedVSub_eq_linear_combination _ s0,Fin.sum_univ_four] at test
    rw [Fin.sum_univ_four] at s0
    have d0 := congrArg (fun z : Space => z 0) test
    have d1 := congrArg (fun z : Space => z 1) test
    have d2 := congrArg (fun z : Space => z 2) test
    have z : w 3*(-u)=0 := by simpa [Q] using d2
    have last := (mul_eq_zero.mp z).resolve_right (neg_ne_zero.mpr pu.ne')
    have t : w 2*h=0 := by simpa [Q,last] using d1
    have prev := (mul_eq_zero.mp t).resolve_right ph.ne'
    have one : w 1=0 := by simpa [Q,last,prev] using d0
    intro i;fin_cases i <;> simp <;> linarith only [last,prev,one,s0]
  let f : I → Vertex := ![0,1,2,3]
  have row (i) : Q i = family a h x y u p q v (f i) := by fin_cases i <;> rfl
  have sub : Set.range Q ⊆ Set.range (family a h x y u p q v) :=
    Set.range_subset_iff.mpr fun i => ⟨f i,(row i).symm⟩
  apply interior_convexHull_nonempty_iff_affineSpan_eq_top.mpr
  exact top_unique ((Tetra.full ind).ge.trans (affineSpan_mono ℝ sub))

theorem estimate (m : Admissible a h x y u p q v)
    (size : 3 ≤ max u v) {s : ℝ} (ps : 1 ≤ s)
    (budget : s*(0.5*max u v+0.8661*(max u v)^2) ≤ (max u v)^2+0.3365) :
    s ≤ number (hull (family a h x y u p q v)) := by
  have hi : h ≤ 0.8661 := by nlinarith only [m.left,m.right,sq_nonneg (a-1/2)]
  apply bound (a:=a) (h:=h) (full m.altitude m.ph) rfl rfl m.base m.altitude hi _ _ size ps budget
  · intro i
    fin_cases i
    · norm_num [family,reach]; exact m.altitude.le
    · norm_num [family,reach]; exact m.altitude.le
    · change reach a h a h
      unfold reach
      refine ⟨m.altitude.le,le_rfl,le_of_eq (by ring),le_of_eq (by ring)⟩
    · exact m.lower
    exact m.upper
  rcases le_total u v with c|c
  · exact ⟨4,by simp [family,max_eq_right c,abs_of_pos m.pv]⟩
  exact ⟨3,by simp [family,max_eq_left c,abs_of_pos m.ph]⟩

theorem tall (m : Admissible a h x y u p q v)
    (size : 3.1 ≤ max u v) :
    1.0073 ≤ number (hull (family a h x y u p q v)) ∧
    passes (hull (family a h x y u p q v)) Origin.scale := by
  have z : 1.0073 ≤ number (hull (family a h x y u p q v)) :=
    estimate m (by linarith) (by norm_num) (by nlinarith only [size,sq_nonneg (max u v-3.1)])
  exact ⟨z,Uniform.passes_below (full m.altitude m.ph) (by linarith only [Origin.scale_interval.1])
    (by linarith only [z,Origin.scale_interval.2])⟩

theorem higher (m : Admissible a h x y u p q v)
    (size : 4 ≤ max u v) :
    1.03 ≤ number (hull (family a h x y u p q v)) :=
  estimate m (by linarith) (by norm_num) (by nlinarith only [size,sq_nonneg (max u v-4)])
#print axioms tall
#print axioms higher
#print axioms estimate
end Five.Oblique14
