import Axis20Tilt
/-! Uniform improvements for independent pole displacement. The moving
pole images stay apart near equality in the ordered chamber. -/
noncomputable section
namespace Five.Axis20
open Tetra FourVertex Real Chord15 Tetra.Expansion Oblique14 Add18
open Passage17 (dev)
open scoped RealInnerProductSpace
set_option maxHeartbeats 5800000
set_option maxRecDepth 36000
variable {a h x y u p q v s : ℝ} {c d : Space}

theorem separated (al : 0.498≤a) (ah : a≤0.5) (hl : 0.864≤h) (b : (1-a)^2+h^2≤1)
    (k : dev x y u p q v ≤ 0.00005) (ps : 1.007≤s)
    (f : fits (family a h x y u p q v) s c d) :
    0.23^2 < sq c d (family a h x y u p q v 4 - family a h x y u p q v 3) := by
  have devs := k
  simp only [dev,Trial16.deviation,max_le_iff,abs_le] at k
  have m : Chamber a h x y u p q v := by
    refine ⟨al,ah,hl,b,?_,?_⟩ <;> constructor <;> linarith only [k]
  have hd := abs_bound (a:=p-x) (b:=0.0001) (by linarith only [k]) (by linarith only [k])
  have he := abs_bound (a:=q-y) (b:=0.0001) (by linarith only [k]) (by linarith only [k])
  have hT := pow_le_pow_left₀ (by norm_num : (0:ℝ)≤1.29) (show 1.29≤u+v by linarith only [k]) 2
  let X : Space := !₂[p-x,q-y,0]
  let Y : Space := family a h x y u p q v 4 - family a h x y u p q v 3
  have eq : Y-X=(u+v) • vertical := by
    ext i;fin_cases i <;> simp [Y,X,family,vertical,add_comm]
  have w := tilt m devs ps f
  have z := mul_lt_mul_of_pos_right w (sq_pos_of_pos (add_pos m.low.ul m.up.ul))
  obtain ⟨n,t,_⟩ := pythag f.1
  have r := t X
  rw [←real_inner_self_eq_norm_sq,Shadow9.dot X X] at r
  have z1 : sq c d X ≤ (p-x)^2+(q-y)^2 := by
    change sq c d X+_=(p-x)*(p-x)+(q-y)*(q-y)+0*0 at r
    linarith only [r,sq_nonneg ⟪n,X⟫]
  have b : sq c d (Y-X) ≤ 1.002*sq c d Y+501*sq c d X := by
    simp only [Add18.sq,inner_sub_right]
    linarith only [sq_nonneg (⟪c,Y⟫+500*⟪c,X⟫),sq_nonneg (⟪d,Y⟫+500*⟪d,X⟫)]
  have step : sq c d (Y-X)=sq c d vertical*(u+v)^2 := by
    rw [eq];simp only [Add18.sq,real_inner_smul_right];ring
  change _ < sq c d Y
  linarith only [z,b,z1,step,hd,he,hT]

theorem departure (m : Passage15.Window a h x y u p q v)
    (f : ¬Passage13.sufficient (family a h x y u p q v)) :
    radius h < dev x y u p q v ∧ 0.00005 < dev x y u p q v := by
  have k : radius h < dev x y u p q v := lt_of_not_ge (fun h => f (window_test m h))
  exact ⟨k,(le_max_left _ _).trans_lt k⟩

theorem target_iff : Passage5.Target ↔ ∀ i a h x y u p q v,
    Passage16.Remaining i a h x y u p q v → radius h < dev x y u p q v →
      Passage13.sufficient (family a h x y u p q v) := by
  rw [Passage16.target_iff]
  constructor
  · exact fun t i a h x y u p q v g _ => t i a h x y u p q v g
  intro t i a h x y u p q v g
  rcases le_or_gt (dev x y u p q v) (radius h) with l|l
  · exact window_test g.domain l
  exact t i a h x y u p q v g l
#print axioms comparison
#print axioms window_test
#print axioms departure
#print axioms target_iff
#print axioms separated
#print axioms gain
end Five.Axis20
