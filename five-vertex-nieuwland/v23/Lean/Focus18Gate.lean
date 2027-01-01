import Focus18Frame
/-! A barycentric test for an ordered edge. The three equatorial
vertices can occur in any order. -/
noncomputable section
namespace Five.Focus18
open Tetra FourVertex Real Tetra.Expansion
open scoped RealInnerProductSpace
set_option maxHeartbeats 4600000
set_option maxRecDepth 30000

def zrow (t : ℝ) : Space := !₂[0,0,t]
structure Host (P : Solid) (i j m : Vertex) (F G : Space) (a b h : ℝ) : Prop where
  cost : Edge a b h
  ff : ⟪F,F⟫=a+b
  gg : ⟪G,G⟫=a+b
  fg : ⟪F,G⟫=0
  fz : F 2=0
  gz : G 2=0
  o : P i 2=0
  l : P j 2=0
  r : P m 2=0
  left : raw F (P i) (P j)=a+b
  base : raw G (P i) (P j)=0
  right : raw F (P i) (P m)=a
  top : raw G (P i) (P m)=h

structure At (X : Space) (O F G : Space) (a b h A B C : ℝ) : Prop where
  hgt : raw G O X=C
  side1 : h*raw F O X-a*C=(a+b)*B
  side2 : h*(a+b)-h*raw F O X-b*C=(a+b)*A

variable {P : Solid} {i j m n o : Vertex} {F G : Space} {a b h t A B C I J K : ℝ}
lemma launch (host : Host P i j m F G a b h) (sg : t^2=1)
    (ids : ∀ v : Vertex, v=i ∨ v=j ∨ v=m ∨ v=n ∨ v=o)
    (dn : At (P n) (P i) F G a b h A B C) (up0 : At (P o) (P i) F G a b h I J K)
    (lz : t*P n 2≤0) (hz : 0≤t*P o 2)
    (nonneg : 0≤A ∧ 0≤B ∧ 0≤C)
    (room : 0.47634*(-(t*P n 2))≤C)
    (recip : Receiver I J K (t*P o 2)) : Witness P s := by
  let r := √(a+b)
  have ew := host.cost
  have low : 0<a+b := by linarith only [ew.w]
  have p : 0<r := sqrt_pos.mpr low
  have r1 : r^2=a+b := sq_sqrt low.le
  have t1 : r≤1 := le_of_sq_le_sq (by rw [r1,one_pow];exact ew.top) zero_le_one
  have ff : ⟪r⁻¹ • F,r⁻¹ • F⟫=1 := by
    rw [real_inner_smul_left,real_inner_smul_right,host.ff,←r1];field_simp
  have gg : ⟪r⁻¹ • G,r⁻¹ • G⟫=1 := by
    rw [real_inner_smul_left,real_inner_smul_right,host.gg,←r1];field_simp
  have ff0 : Ortho2 (r⁻¹ • F) (r⁻¹ • G) :=
    ⟨ff,gg,by simp [real_inner_smul_left,real_inner_smul_right,host.fg]⟩
  have zz : Ortho2 (r⁻¹ • F) (zrow t) := by
    refine ⟨ff,?_,?_⟩
    · rw [Shadow9.dot];simp [zrow,←sq,sg]
    rw [real_inner_smul_left,Shadow9.dot];simp [zrow,host.fz]
  have gz : ⟪r⁻¹ • G,zrow t⟫=0 := by rw [real_inner_smul_left,Shadow9.dot];simp [zrow,host.gz]
  have h0 : 0<h := by linarith only [ew.lo]
  apply put ew p ff0 zz gz i j m rfl host.left host.base host.right host.top
  intro v
  rw [show ⟪zrow t,P v⟫=t*P v 2 by rw [Shadow9.dot];simp [zrow]]
  rcases ids v with rfl|rfl|rfl|rfl|rfl
  · rw [host.o,mul_zero,mul_zero]
    have d (Q : Space) : raw Q (P v) (P v) = 0 := by simp [raw]
    rw [d,d]
    exact down ew le_rfl (by simp) (by simpa using (mul_pos h0 low).le) le_rfl (by norm_num)
  · rw [host.l,mul_zero,mul_zero,host.left,host.base]
    exact down ew le_rfl (by simpa using (mul_pos h0 low).le) (by simp) le_rfl (by norm_num)
  · rw [host.r,mul_zero,mul_zero,host.right,host.top]
    exact down ew h0.le (by linarith) (by linarith) le_rfl (by linarith)
  · rw [dn.hgt]
    refine down ew nonneg.2.2 ?_ ?_ (mul_nonpos_of_nonneg_of_nonpos p.le lz) ?_
    · rw [dn.side1];exact mul_nonneg low.le nonneg.2.1
    · linarith only [dn.side2,mul_nonneg low.le nonneg.1]
    linarith only [room,mul_le_mul_of_nonpos_right t1 lz]
  rw [up0.hgt]
  exact up ew recip up0.side1 up0.side2 (mul_nonneg p.le hz) (mul_le_of_le_one_left hz t1)

lemma revF (host : Host P i j m F G a b h) (X : Space) :
    raw (-F) (P j) X = a+b-raw F (P i) X := by
  have t := host.left
  simp only [raw,inner_sub_right,inner_neg_left] at t ⊢
  linarith
lemma revG (host : Host P i j m F G a b h) (X : Space) :
    raw G (P j) X = raw G (P i) X := by
  have t := host.base
  simp only [raw,inner_sub_right] at t ⊢
  linarith

lemma Host.reverse (v : Host P i j m F G a b h) : Host P j i m (-F) G b a h := by
  have e := v.cost
  have f : Edge b a h := ⟨e.b0,e.b1,e.a0,e.a1,e.lo,e.hi,by linarith [e.w],by linarith [e.top]⟩
  refine ⟨f,?_,?_,?_,?_,v.gz,v.l,v.o,v.r,?_,?_,?_,?_⟩
  · rw [inner_neg_left,inner_neg_right,v.ff];ring
  · rw [v.gg,add_comm]
  · rw [inner_neg_left,v.fg,neg_zero]
  · simp [v.fz]
  · rw [revF v];simp [raw,add_comm]
  · rw [revG v];simp [raw]
  · rw [revF v,v.right];ring
  rw [revG v,v.top]

lemma At.reverse {X : Space} (host : Host P i j m F G a b h) (v : At X (P i) F G a b h A B C) :
    At X (P j) (-F) G b a h B A C := by
  constructor
  · rw [revG host,v.hgt]
  · rw [revF host];linarith only [v.side2]
  rw [revF host];linarith only [v.side1]
#print axioms launch
#print axioms Host.reverse
end Five.Focus18
