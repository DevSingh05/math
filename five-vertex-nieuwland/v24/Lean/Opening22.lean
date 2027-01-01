import Fold22
/-! Every horizontal host row sees the full shadow as a quadrilateral
with crossing diagonals. The equatorial diagonal may be shortened to
any certified width without moving the point of intersection. -/
noncomputable section
namespace Five.Opening22
open Tetra FourVertex Tetra.Expansion Real Oblique14 Chord15 Fold22
open Select21 (width row up)
open scoped RealInnerProductSpace
set_option maxHeartbeats 4200000
set_option maxRecDepth 27000
variable {a h x y u p q v R S W : ℝ}

def host (P : Solid) (R S : ℝ) := panel P (row R S) up

lemma frame (g : R^2+S^2=1) : Ortho2 (row R S) up := by
  simp only [Ortho2,row,up,Five.triple];norm_num;linarith only [g]

lemma coords (X : Space) (R S : ℝ) :
    shot (row R S) up X = (R*X 0+S*X 1,X 2) := by
  simp [shot,row,up,Shadow9.dot]

lemma interval {K : Set Plane} {X Y : ℝ} (l : (X,0)∈K) (r : (Y,0)∈K) (k : W≤|X-Y|) :
    ∃ A B : ℝ, (A,0)∈K ∧ (B,0)∈K ∧ W≤B-A := by
  rcases le_total Y X with e|e
  · rw [abs_of_nonneg (sub_nonneg.mpr e)] at k
    exact ⟨Y,X,r,l,k⟩
  rw [abs_of_nonpos (sub_nonpos.mpr e)] at k
  exact ⟨X,Y,l,r,by linarith⟩

lemma room (x y u p q v : ℝ) (k : W≤width a h R S) :
    let K := host (family a h x y u p q v) R S
    ∃ A B : ℝ, (A,0)∈K ∧ (B,0)∈K ∧ W≤B-A := by
  intro K
  have w (i) := Five.corner (P:=family a h x y u p q v) (a:=row R S) (b:=up) i
  have g : ((0,0):Plane)∈K := by simpa [K,host,coords,family] using w 0
  have f : (R,0)∈K := by simpa [K,host,coords,family] using w 1
  have t : (R*a+S*h,0)∈K := by simpa [K,host,coords,family] using w 2
  rcases le_max_iff.mp k with i|j
  · exact interval f g (by simpa only [sub_zero] using i)
  rcases le_max_iff.mp j with i|j
  · exact interval t g (by simpa only [sub_zero,mul_comm] using i)
  exact interval t f (by rwa [show R*a+S*h-R=(a-1)*R+h*S by ring])

theorem opening (m : Cross a h x y u p q v)
    (pw : 0<W) (kw : W≤width a h R S) :
    folded (host (family a h x y u p q v) R S) W (R*(p-x)+S*(q-y)) (u+v) := by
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
  refine reduce (L:=L) ?_ az aw pr hr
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
#print axioms opening
end Five.Opening22
