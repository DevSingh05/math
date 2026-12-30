import Add18Chamber
/-! Express the forbidden cone as a disk constraint and as a
quantitative separation of the moving pole images. -/
noncomputable section
namespace Five.Add18
open Tetra FourVertex Real Chord15 Tetra.Expansion Oblique14
open Disk13 (Disk U V sign Q H)
open Panel13 Vertex13
open scoped RealInnerProductSpace
set_option maxHeartbeats 5600000
set_option maxRecDepth 35000

lemma vertical_disk (d : Disk) :
    sq (U d) (V d) vertical = d.val.1^2+d.val.2^2 := by
  have h : ‖Disk13.axis d‖=‖Disk13.ez‖ := by
    apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    rw [←real_inner_self_eq_norm_sq,←real_inner_self_eq_norm_sq]
    simp only [Disk13.axis,Disk13.ez,Five.triple]
    have k := Real.sq_sqrt (sub_nonneg.mpr d.property)
    linarith only [k]
  have g : Disk13.flip d (Disk13.axis d)=Disk13.ez := Submodule.reflection_sub h
  have t : Disk13.flip d vertical=Disk13.axis d := by
    change Disk13.flip d Disk13.ez=_
    rw [←g]
    exact Submodule.reflection_reflection _ _
  rw [sq,←(Disk13.flip d).inner_map_map (U d),←(Disk13.flip d).inner_map_map (V d),t,
    U,V,LinearIsometryEquiv.apply_symm_apply,LinearIsometryEquiv.apply_symm_apply]
  simp [Shadow9.dot,Disk13.ex,Disk13.ey,Disk13.axis]

lemma restore {P : Solid} {h d : Disk} {b : Bool} {z : Vec}
    (g : Panel13.fits (H P h) (Q P d b) z) (pos : 0 < sqr z) :
    ∃ C D, fits P (√(sqr z)) C D ∧ ∀ x, sq C D x=sq (U d) (V d) x := by
  let r := Real.sqrt (sqr z)
  let a := z 0/r
  let l := z 1/r
  let u := U d
  let v := sign b • V d
  have pr : 0 < r := Real.sqrt_pos.mpr pos
  have m : a^2+l^2=1 := by
    unfold a l
    rw [div_pow,div_pow,←add_div]
    change sqr z / (Real.sqrt (sqr z))^2 = 1
    rw [Real.sq_sqrt pos.le,div_self pos.ne']
  have t := Disk13.turn (Disk13.right d b) m (show (1:ℝ)^2=1 by norm_num)
  rw [one_smul] at t
  refine ⟨a • u+l • v,a • v-l • u,⟨t,_,_,(z 2,z 3),Disk13.plane h,?_⟩,?_⟩
  · intro i
    have e : r • shot (a • u+l • v) (a • v-l • u) (P i) + (z 2,z 3) =
        send z (Q P d b i) := by
      ext <;> simp [Q,u,v,a,l,Panel13.image,send,shot,inner_add_left,inner_sub_left,
        real_inner_smul_left] <;> field_simp
    change r • _ + (z 2,z 3) ∈ _
    rw [e];exact g i
  intro x
  simp only [sq,inner_add_left,inner_sub_left,real_inner_smul_left,u,v]
  linear_combination (⟪U d,x⟫^2+⟪V d,x⟫^2)*m +
    (a^2+l^2)*⟪V d,x⟫^2*(Disk13.sign_sq b)

variable {a h x y u p q v s : ℝ} {c d : Space}

lemma opposite (m : Chamber a h x y u p q v)
    (ps : 1.007≤s) (f : fits (family a h x y u p q v) s c d) :
    0.008*(u+v)^2 <
      2*sq c d (family a h x y u p q v 4 - family a h x y u p q v 3) +
      2*((p-x)^2+(q-y)^2) := by
  let X : Space := !₂[p-x,q-y,0]
  let Y : Space := family a h x y u p q v 4 - family a h x y u p q v 3
  have eq : Y-X=(u+v) • vertical := by
    ext i;fin_cases i <;> simp [Y,X,family,vertical,add_comm]
  have w := obstruction m ps f
  have z := mul_lt_mul_of_pos_right w (sq_pos_of_pos (add_pos m.low.ul m.up.ul))
  obtain ⟨n,t,_⟩ := pythag f.1
  have r := t X
  rw [←real_inner_self_eq_norm_sq,Shadow9.dot X X] at r
  have z1 : sq c d X ≤ (p-x)^2+(q-y)^2 := by
    change sq c d X+_=(p-x)*(p-x)+(q-y)*(q-y)+0*0 at r
    linarith only [r,sq_nonneg ⟪n,X⟫]
  have b : sq c d (Y-X) ≤ 2*sq c d Y+2*sq c d X := by
    simp only [sq,inner_sub_right]
    linarith only [sq_nonneg (⟪c,Y⟫+⟪c,X⟫),sq_nonneg (⟪d,Y⟫+⟪d,X⟫)]
  have step : sq c d (Y-X)=sq c d vertical*(u+v)^2 := by
    rw [eq];simp only [sq,real_inner_smul_right];ring
  change _ < 2*sq c d Y+_
  linarith only [z,b,z1,step]

theorem disk (m : Chamber a h x y u p q v)
    {w b : Disk} {g : Bool} {z : Vec}
    (f : Panel13.fits (H (family a h x y u p q v) w) (Q (family a h x y u p q v) b g) z)
    (price : 1.007^2 ≤ sqr z) :
    0.008 < b.val.1^2+b.val.2^2 := by
  obtain ⟨c,d,v,r⟩ := restore f (by linarith only [price])
  have t := obstruction m (le_sqrt_of_sq_le price) v
  rwa [r,vertical_disk] at t
#print axioms disk
#print axioms opposite
end Five.Add18
