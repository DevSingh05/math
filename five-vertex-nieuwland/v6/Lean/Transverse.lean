import GlobalFive

/-! The diameter triangle contains a rectangle large enough for the
transverse view whenever all absolute third coordinates are small. -/
noncomputable section
namespace Five.Radial
open Tetra Tetra.Expansion FourVertex Real Rod
open scoped RealInnerProductSpace
set_option maxHeartbeats 2000000

lemma rectangle {S : Set Plane} (cv : Convex ℝ S) (x h α : ℝ)
    (o : ((0,0):Plane) ∈ S) (r : ((1,0):Plane) ∈ S) (top : (x,h) ∈ S)
    (hx : 0 ≤ x) (ux : x ≤ 1) (ph : 0 < h)
    (X Y : ℝ) (l : 0 ≤ X) (u : X ≤ 1-α)
    (v : 0 ≤ Y) (a : Y ≤ α*h) :
    (x*α+X,Y) ∈ S := by
  apply triangle cv _ _ _ o r top
  · norm_num [area];exact ph
  · norm_num [area];exact v
  · simp only [area]
    have c := mul_le_mul_of_nonneg_left a (show 0 ≤ 1-x by linarith)
    linarith only [c,mul_le_mul_of_nonneg_left u ph.le]
  · simp only [area]
    linarith only [mul_le_mul_of_nonneg_left a hx,mul_nonneg ph.le l]

lemma height_room {h : ℝ} (lo : 1/260 ≤ h) (hi : h ≤ 260/530) :
    1.0073 * (2/530) ≤ (1-2*1.0073*h)*h := by
  have q := mul_nonneg (sub_nonneg.mpr lo) (sub_nonneg.mpr hi)
  linarith only [q,lo]

theorem transverse {X Y Z : Data} (m : Meter.Standard X Y Z) (lo : 1/260 ≤ Y 2)
    (hi : Y 2 ≤ 260/530) (slab : ∀ i, |Z i| ≤ 1/530) :
    Witness (Flat.geom X Y Z) 1.0073 := by
  obtain ⟨x0,x1,y0,y1,_,_,_,bounds,disk,_⟩ := m
  let h := Y 2
  let α := 1-2*1.0073*h
  let a : Space := !₂[1,0,0]
  let b : Space := !₂[0,1,0]
  let c : Space := !₂[0,0,1]
  let t : Plane := (X 2*α+1.0073*h,1.0073/530)
  have ph : 0 < h := by unfold h;linarith
  refine ⟨a,b,b,c,t,?_,?_,?_⟩
  · simp only [Ortho2,a,b,Five.triple];norm_num
  · simp only [Ortho2,b,c,Five.triple];norm_num
  intro n
  have member (i : Vertex) : (X i,Y i) ∈ panel (Flat.geom X Y Z) a b := by
    have e : shot a b (Flat.geom X Y Z i) = (X i,Y i) := by
      norm_num [shot,Flat.geom,a,b,Five.triple]
    rw [← e]
    exact corner i
  have o := member 0
  have r := member 1
  rw [x0,y0] at o
  rw [x1,y1] at r
  have ht : |Y n| ≤ h := by
    apply le_of_sq_le_sq _ ph.le
    rw [sq_abs];unfold h;linarith only [disk n,sq_nonneg (Z n)]
  have e : (1.0073:ℝ) • shot b c (Flat.geom X Y Z n)+t =
      (X 2*α+1.0073*(Y n+h),1.0073*(Z n+1/530)) := by
    ext <;> norm_num [shot,Flat.geom,b,c,t,Five.triple] <;> ring
  rw [e]
  apply rectangle (convex_convexHull ℝ _) (X 2) h α o r (member 2)
    (bounds 2).1 (bounds 2).2 ph
  · linarith only [abs_le.mp ht]
  · unfold α;linarith only [abs_le.mp ht]
  · linarith only [abs_le.mp (slab n)]
  · unfold α h;linarith only [abs_le.mp (slab n),height_room lo hi]

theorem thickness {X Y Z : Data} (m : Meter.Standard X Y Z) (h : 1/260 < Y 2)
    (zz : ∃ i, Y 2 /260 < |Z i|) (full : Meter.Full (Flat.geom X Y Z))
    (low : number (hull (Flat.geom X Y Z)) < 1.0073) :
    ∃ i, (1:ℝ)/530 ≤ |Z i| := by
  by_contra! thin
  obtain ⟨j,u⟩ := zz
  have hi : Y 2 ≤ 260/530 := by linarith only [thin j,u]
  exact low.not_ge (lower full (by norm_num) (transverse m h.le hi (fun i => (thin i).le)))
#print axioms thickness
end Five.Radial
