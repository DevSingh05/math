import Panel22
/-! Every horizontal host row sees the full shadow as a quadrilateral
with crossing diagonals. The equatorial diagonal may be shortened to
any certified width without moving the point of intersection. -/
noncomputable section
namespace Five.Height22
open Tetra FourVertex Tetra.Expansion Real Oblique14 Chord15 Fold22
open Select21 (width row up)
open scoped RealInnerProductSpace
set_option maxHeartbeats 4200000
set_option maxRecDepth 27000
variable {a h x y u p q v R S W : ℝ}

open Opening22
variable {K : Set Plane} {L w g T X r : ℝ}

def fixed (K : Set Plane) (w g T r : ℝ) :=
  ∃ L i j X : ℝ, i^2=1 ∧ j^2=1 ∧ 0≤X ∧ X≤1/2 ∧ 0≤r ∧ r≤1/2 ∧
    Diamond22.contains (shadow K L w g T i j) X r

theorem fold (k : Diamond22.contains (shadow K L w g T 1 1) X r)
    (a : 0≤X) (b : X≤1) (c : 0≤r) (d : r≤1) : fixed K w g T (min r (1-r)) := by
  rcases le_total X (1/2) with x|x <;> rcases le_total r (1/2) with y|y
  · rw [min_eq_left (by linarith : r≤1-r)]
    exact ⟨_,_,_,_,by norm_num,by norm_num,a,x,c,y,k⟩
  · rw [min_eq_right (by linarith : 1-r≤r)]
    exact ⟨_,_,_,_,by norm_num,by norm_num,a,x,by linarith,by linarith,vert k⟩
  · rw [min_eq_left (by linarith : r≤1-r)]
    exact ⟨_,_,_,_,by norm_num,by norm_num,by linarith,by linarith,c,y,horiz k⟩
  rw [min_eq_right (by linarith : 1-r≤r)]
  exact ⟨_,_,_,_,by norm_num,by norm_num,by linarith,by linarith,by linarith,by linarith,vert (horiz k)⟩


def height (u v : ℝ) := min (u/(u+v)) (1-u/(u+v))
lemma limits (pu : 0<u) (pv : 0<v) : 0≤height u v ∧ height u v≤1/2 := by
  have w := (div_pos pu (add_pos pu pv)).le
  have t : u/(u+v)≤1 := (div_le_one (add_pos pu pv)).mpr (by linarith)
  unfold height
  refine ⟨le_min w (sub_nonneg.mpr t),?_⟩
  rcases le_total (u/(u+v)) (1/2) with h|h
  · exact (min_le_left _ _).trans h
  exact (min_le_right _ _).trans (by linarith)

theorem pinned (m : Cross a h x y u p q v)
    (pw : 0<W) (kw : W≤width a h R S) :
    fixed (host (family a h x y u p q v) R S) W (R*(p-x)+S*(q-y)) (u+v) (height u v) := by
  let P := family a h x y u p q v
  let K := host P R S
  let t := u+v
  let r := u/t
  let g := R*(p-x)+S*(q-y)
  let z := R*x+S*y+r*g
  have pt := add_pos m.pu m.pv
  have pr : 0≤r := (div_pos m.pu pt).le
  have hr : r≤1 := (div_le_one pt).mpr (by linarith only [m.pv])
  have cv : Convex ℝ K := convex_convexHull ℝ _
  have left : (R*x+S*y,-u)∈K := by
    simpa [K,host,coords,P,family] using Five.corner (P:=P) (a:=row R S) (b:=up) 3
  have right : (R*p+S*q,v)∈K := by
    simpa [K,host,coords,P,family] using Five.corner (P:=P) (a:=row R S) (b:=up) 4
  have rt : r*(u+v)=u := div_mul_cancel₀ _ pt.ne'
  have center : (z,0)∈K := by
    have c := cv left right (sub_nonneg.mpr hr) pr (sub_add_cancel 1 r)
    have e : ((z,0):Plane)=(1-r) • (R*x+S*y,-u)+r • (R*p+S*q,v) := by
      ext <;> simp [z,g] <;> linarith only [rt]
    rw [e];exact c
  obtain ⟨A,B,f,h1,n⟩ := room x y u p q v kw
  obtain ⟨L,X,Y,k,j⟩ := cross_section cv f h1 center pw n
  let a0 := (z-L)/W
  have az : 0≤a0 := div_nonneg (sub_nonneg.mpr k) pw.le
  have aw : a0≤1 := (div_le_one pw).mpr (by linarith only [j])
  have ae : W*a0=z-L := mul_div_cancel₀ _ pw.ne'
  refine fold (L:=L) ?_ az aw pr hr
  refine ⟨?_,?_,?_,?_⟩
  · change Fold22.map L W g (u+v) 1 1 (0,0) ∈ K
    simpa [Fold22.map] using X
  · change Fold22.map L W g (u+v) 1 1 (1,0) ∈ K
    simpa [Fold22.map] using Y
  · have l : Fold22.map L W g (u+v) 1 1 (a0,-r)=(R*x+S*y,-u) := by
      ext <;> simp only [Fold22.map] <;> linarith only [ae,rt,show z=R*x+S*y+r*g from rfl]
    exact show Fold22.map L W g (u+v) 1 1 (a0,-r) ∈ K by rw [l];exact left
  have l : Fold22.map L W g (u+v) 1 1 (a0,1-r)=(R*p+S*q,v) := by
    ext <;> simp only [Fold22.map] <;>
      linarith only [ae,rt,show z=R*x+S*y+r*g from rfl,show g=R*(p-x)+S*(q-y) from rfl]
  exact show Fold22.map L W g (u+v) 1 1 (a0,1-r) ∈ K by rw [l];exact right

open Stencil22 (Tile admissible test)
variable {b : Bulk20.Box}
def scan (b : Bulk20.Box) (w R S z : ℝ) :=
  ∀ s : ℝ, s^2=1 → ∀ X : ℝ, 0≤X → X≤1/2 →
    ∃ m, admissible m X z ∧ test b w R S s m

theorem pose (c : Cross a h x y u p q v) (o : R^2+S^2=1)
    (loc : Bulk20.contains b a h (p-x) (q-y) (u+v))
    (pw : 0<w) (kw : w≤width a h R S) (ok : scan b w R S (height u v)) :
    Lift19.opens (family a h x y u p q v) Grid16.trial := by
  obtain ⟨L,i,j,X,hi,hj,l,k,t,f,ins⟩ := pinned c pw kw
  obtain ⟨m,g,cert⟩ := ok (i*j) (by rw [mul_pow,hi,hj,mul_one]) X l k
  have cv : Convex ℝ (Opening22.host (family a h x y u p q v) R S) := convex_convexHull ℝ _
  obtain ⟨Z,mem⟩ := Stencil22.corners (Fold22.convex cv) ins l k t f g
  exact Panel22.placement (L:=L) (m:=m) (Z:=Z) (w:=w) c o loc mem hi hj cert

#print axioms pose
#print axioms pinned
end Five.Height22
