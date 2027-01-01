import Tri16Prism
/-! The signs of the two horizontal differences determine which of
the two support bounds requires a correction. -/
noncomputable section
namespace Five.Tri16
open Tetra FourVertex Real Oblique14 Chord15
open Grid16 (Cell)
set_option maxRecDepth 34000
set_option maxHeartbeats 5700000
variable {a h x y u p q v r t s d e w k l : ℝ} {c : Cell}

lemma paid (m : Cross a h x y u p q v) (g : slopes x y u p q v r t)
    (w1 : W r t≤w) (k1 : K t≤k) (l1 : loss r t ≤ l)
    (w2 : s*w≤1) (k2 : s*k≤1) (ps : 0<s)
    (b : (r*t≤0 ∧ s*(a*w+(1-a)*k+h*l)≤1) ∨
         (0≤r*t ∧ s*(a*k+(1-a)*w+h*l)≤1)) :
    s ≤ number (hull (family a h x y u p q v)) := by
  have ew := (mul_le_mul_of_nonneg_left w1 ps.le).trans w2
  have ek := (mul_le_mul_of_nonneg_left k1 ps.le).trans k2
  have y0 := sub_nonneg.mpr m.pos.2
  let z := h*r*t/(M t*Dn r t)
  have z1 : |z|≤h*l := by
    unfold z
    rw [mul_assoc h r t,abs_div,abs_mul,abs_of_pos m.ph,abs_of_pos (mul_pos (mp t) (dp r t)),mul_div_assoc]
    exact mul_le_mul_of_nonneg_left l1 m.ph.le
  have b1 : a*W r t+(1-a)*K t ≤ a*w+(1-a)*k :=
    add_le_add (mul_le_mul_of_nonneg_left w1 m.pos.1) (mul_le_mul_of_nonneg_left k1 y0)
  have b2 : (1-a)*W r t+a*K t ≤ (1-a)*w+a*k :=
    add_le_add (mul_le_mul_of_nonneg_left w1 y0) (mul_le_mul_of_nonneg_left k1 m.pos.1)
  apply align m g ps
  refine ⟨ew,ek,?_⟩
  change s*(a*W r t-z+(1-a)*K t)≤1 ∧ s*(W r t-(a*W r t-z)+a*K t)≤1
  rcases b with ⟨j,y⟩|⟨j,y⟩
  · have zn : z ≤ 0 := div_nonpos_of_nonpos_of_nonneg (by rw [mul_assoc];exact mul_nonpos_of_nonneg_of_nonpos m.ph.le j) (mul_pos (mp t) (dp r t)).le
    constructor
    · linarith only [y,mul_le_mul_of_nonneg_left b1 ps.le,mul_le_mul_of_nonneg_left (abs_le.mp z1).1 ps.le]
    linarith only [mul_le_mul_of_nonneg_left ew y0,mul_le_mul_of_nonneg_left ek m.pos.1,
      mul_nonpos_of_nonneg_of_nonpos ps.le zn]
  have zp : 0 ≤ z := div_nonneg (by rw [mul_assoc];exact mul_nonneg m.ph.le j)
    (mul_pos (mp t) (dp r t)).le
  constructor
  · linarith only [mul_le_mul_of_nonneg_left ew m.pos.1,mul_le_mul_of_nonneg_left ek y0,mul_nonneg ps.le zp]
  linarith only [y,mul_le_mul_of_nonneg_left b2 ps.le,mul_le_mul_of_nonneg_left (abs_le.mp z1).2 ps.le]

theorem cell_fit (m : Cross a h x y u p q v) (j : c.contains a h (p-x) (q-y) (u+v))
    (ps : 0<s) (f : Priced c w k l s) : s ≤ number (hull (family a h x y u p q v)) := by
  obtain ⟨z,w2,k2,side⟩ := f
  have pt := add_pos m.pu m.pv
  obtain ⟨w1,k1,l1⟩ := limits j pt z
  have g : slopes x y u p q v ((p-x)/(u+v)) ((q-y)/(u+v)) := by
    unfold slopes;constructor <;> field_simp
  apply paid m g w1 k1 l1 w2 k2 ps
  obtain ⟨a0,ht,xx,yy,_⟩ := j
  have loss_le := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right ht.2 z.2.2.1) ps.le
  rw [div_mul_div_comm]
  rcases side with ⟨sg,b⟩|⟨sg,b⟩
  · left;refine ⟨div_nonpos_of_nonpos_of_nonneg ?_ (by positivity),?_⟩
    · rcases sg with u|u
      · exact mul_nonpos_of_nonpos_of_nonneg (xx.2.trans u.1) (u.2.trans yy.1)
      exact mul_nonpos_of_nonneg_of_nonpos (u.1.trans xx.1) (yy.2.trans u.2)
    linarith only [loss_le,interpolate a0 b]
  right;refine ⟨div_nonneg ?_ (by positivity),?_⟩
  · rcases sg with u|u
    · exact mul_nonneg_of_nonpos_of_nonpos (xx.2.trans u.1) (yy.2.trans u.2)
    exact mul_nonneg (u.1.trans xx.1) (u.2.trans yy.1)
  linarith only [loss_le,interpolate a0 b]

def opened (c : Cell) := ∃ w k l, Priced c w k l 1.008

theorem cleared (m : Cross a h x y u p q v) (j : c.contains a h (p-x) (q-y) (u+v))
    (f : opened c) : 1.008 ≤ number (hull (family a h x y u p q v)) := by
  obtain ⟨w,k,l,r⟩ := f
  exact cell_fit m j (by norm_num) r
#print axioms cell_fit
#print axioms cleared
end Five.Tri16
