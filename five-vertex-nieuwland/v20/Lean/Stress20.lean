import Apart20
/-! A family of false positives for checking only pairwise distances.
No uniform contraction of a valid lift by a positive factor below one
can pass the depth test in the same direction at the same scale. -/
noncomputable section
namespace Five.Lift20
open Tetra FourVertex Tetra.Expansion Real Oblique14
open scoped RealInnerProductSpace
set_option maxHeartbeats 5800000
set_option maxRecDepth 38000
variable {P W : Solid} {n : Space} {s a h x y u p q v r : ℝ}

def contract (W : Solid) (r : ℝ) (Z : Space) : Solid :=
  fun i => r • W i+(1-r) • Z

lemma formula (P W : Solid) (s r : ℝ) (n Z : Space) (i j : Vertex) :
    gap P (contract W r Z) s n i j =
      r^2*gap P W s n i j + (1-r^2)*‖n‖^2*s^2*‖P i-P j‖^2 := by
  have e : contract W r Z i-contract W r Z j=r • (W i-W j) := by unfold contract;module
  rw [gap,gap,e,norm_smul,mul_pow,Real.norm_eq_abs,sq_abs,real_inner_smul_right]
  ring

lemma incompatible (h0 : 0<h) {b : ℝ} (p0 : 0<b) {g : Line20.Array5}
    {z : Vertex → ℝ}
    (e : ∀ i j,g i j=(z i-z j)^2+b*‖family a h x y u p q v i-family a h x y u p q v j‖^2) :
    ¬Line20.along g := by
  intro line
  obtain ⟨l,k⟩ := (Line20.exact_test _).mp line
  have bad : 4*g 0 1*g 0 2=(g 0 1+g 0 2-g 1 2)^2 := by simp only [k];ring
  simp only [e,←real_inner_self_eq_norm_sq,Shadow9.dot] at bad
  norm_num [family] at bad
  have pos : 0 < 4*b*((a*(z 0-z 1)-(z 0-z 2))^2+h^2*(z 0-z 1)^2+b*h^2) := by positivity
  linarith only [pos,bad]

theorem stress (h0 : 0<h) (ps : 0<s) (pr : 0<r) (hr : r<1)
    (g : Valid (family a h x y u p q v) W s n)
    {Z : Space} (hz : Z∈hull (family a h x y u p q v)) :
    let P := family a h x y u p q v
    let Y := contract W r Z
    (∀ i,Y i∈hull P) ∧ (∀ i j,0≤gap P Y s n i j) ∧
      (∀ i j,separation Y n i j=r^2*separation W n i j) ∧
      ¬Line20.along (gap P Y s n) := by
  intro P Y
  obtain ⟨z,k⟩ := (Line20.exact_test _).mp g.2.2
  have b : 0 < (1-r^2)*‖n‖^2*s^2 := by
    have u : 0<1-r^2 := by nlinarith
    have pn := norm_pos_iff.mpr g.2.1
    positivity
  have e (i j) : gap P Y s n i j =
      (r*z i-r*z j)^2+(1-r^2)*‖n‖^2*s^2*‖P i-P j‖^2 := by
    rw [formula,k];ring
  refine ⟨fun i => (convex_convexHull ℝ _) (g.1 i) hz pr.le (by linarith) (by ring),?_,?_,?_⟩
  · intro i j;rw [e];exact add_nonneg (sq_nonneg _) (mul_nonneg b.le (sq_nonneg _))
  · intro i j
    have f : Y i-Y j=r • (W i-W j) := by unfold Y contract;module
    rw [separation,separation,f,norm_smul,mul_pow,Real.norm_eq_abs,sq_abs,real_inner_smul_right]
    ring
  exact incompatible (a:=a) (x:=x) (y:=y) (u:=u) (p:=p) (q:=q) (v:=v)
    (z:=fun i => r*z i) h0 b e
#print axioms incompatible
#print axioms stress
end Five.Lift20
