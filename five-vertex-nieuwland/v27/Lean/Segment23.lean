import Passage22
/-! The Minkowski sum of a scaled equator and a scaled pole segment
is a movable opening in the projected host. Each point has its own
coefficient on the segment. -/
noncomputable section
namespace Five.Segment23
open Tetra FourVertex Real Oblique14 Tetra.Expansion
open scoped RealInnerProductSpace
set_option maxHeartbeats 3900000
set_option maxRecDepth 26000

def onPlane (Z : Plane) : Space := !₂[Z.1,Z.2,0]
def flatten (U : Plane) (Z : Space) : Plane :=
  (Z 0+U.1*Z 2,Z 1+U.2*Z 2)

structure View where
  a : Space
  b : Space
  c : Space
  d : Space
  U : Plane
  X : Plane
  p : Plane
  q : Plane
  host : Ortho2 a b
  plug : Ortho2 c d
  project : ∀ Z, shot a b Z=shot a b (onPlane (flatten U Z))
  moving : ∀ Z, Grid16.trial • shot c d Z =
    shot a b (onPlane (Z 0 • X+Z 1 • p+Z 2 • q))

def aperture (a h l : ℝ) (D : Plane) :=
  {Z : Plane | ∃ t : ℝ, 0≤t ∧ t≤l ∧
    let y := Z-t • D
    0≤y.2 ∧ a*y.2≤h*y.1 ∧ h*y.1+(1-a)*y.2≤h*(1-l)}

variable {a h x y u p q v l t : ℝ}

lemma blend (ph : 0<h) (ht : 0≤t) (lt : t≤l)
    {X Y : ℝ} (lo : 0≤Y) (left : a*Y≤h*X) (right : h*X+(1-a)*Y≤h*(1-l)) :
    let P := family a h x y u p q v
    onPlane (X,Y)+l • P 3+t • (P 4-P 3) ∈ hull P := by
  intro P
  let w : Vertex → ℝ := ![(h*(1-l)-h*X-(1-a)*Y)/h,(h*X-a*Y)/h,Y/h,l-t,t]
  have nn : ∀ i∈Finset.univ,0≤w i := by
    intro i _
    fin_cases i
    · exact div_nonneg (by linarith only [right]) ph.le
    · exact div_nonneg (sub_nonneg.mpr left) ph.le
    · exact div_nonneg lo ph.le
    · exact sub_nonneg.mpr lt
    exact ht
  have total : ∑ i,w i=1 := by simp [w,Fin.sum_univ_five];field_simp;ring
  have d : ∑ i,w i • P i=onPlane (X,Y)+l • P 3+t • (P 4-P 3) := by
    ext j;fin_cases j <;> simp [w,P,family,onPlane,Fin.sum_univ_five] <;> field_simp <;> ring
  rw [←d]
  exact (convex_convexHull ℝ _).sum_mem nn total
    (fun i _ => subset_convexHull ℝ _ (Set.mem_range_self i))

lemma linear (X Y : Plane) (A B : Space) :
    shot A B (onPlane (X+Y))=shot A B (onPlane X)+shot A B (onPlane Y) := by
  ext <;> simp [onPlane,shot,Shadow9.dot] <;> ring

def drift (V : View) (d e T : ℝ) : Plane := (d+V.U.1*T,e+V.U.2*T)

theorem inside (V : View) (ph : 0<h) {Z : Plane}
    (z : Z∈aperture a h l (drift V (p-x) (q-y) (u+v))) :
    let P := family a h x y u p q v
    shot V.a V.b (onPlane Z)+l • shot V.a V.b (P 3) ∈ panel P V.a V.b := by
  intro P
  let D := drift V (p-x) (q-y) (u+v)
  obtain ⟨t,t0,t1,g⟩ := z
  let Y := Z-t • D
  have u1 : onPlane Y + l • P 3 + t • (P 4-P 3) ∈ hull P :=
    blend (x:=x) (y:=y) (p:=p) (q:=q) (v:=v) (u:=u) (l:=l)
      (a:=a) (X:=Y.1) (Y:=Y.2) ph t0 t1 g.1 g.2.1 g.2.2
  let L := Lift20.shadow V.a V.b
  have h1 : L (P 4-P 3)=L (onPlane D) := by
    change shot V.a V.b (P 4-P 3)=shot V.a V.b (onPlane D)
    rw [V.project (P 4-P 3)]
    have k : flatten V.U (P 4-P 3)=D := by ext <;> simp [P,family,flatten,D,drift,add_comm]
    rw [k]
  have m : onPlane Y=onPlane Z-t • onPlane D := by ext i;fin_cases i <;> simp [Y,onPlane]
  have e : L (onPlane Y+l • P 3+t • (P 4-P 3)) = L (onPlane Z)+l • L (P 3) := by
    rw [m,map_add,map_add,map_smul,map_smul,map_sub,map_smul,h1];abel
  change L (onPlane Z) + l • L (P 3) ∈ _
  rw [←e]
  exact Swivel.shot_hull P _ _ _ u1
#print axioms blend
#print axioms inside
end Five.Segment23
