import Passage14
/-! Reflect the first projection row so the other pole is tested by
the less restrictive of the two oblique sides of the triangle. -/
noncomputable section
namespace Five.Drift15.Reflect
open Tetra Tetra.Expansion FourVertex Ana12
open scoped RealInnerProductSpace
set_option maxHeartbeats 4800000
set_option maxRecDepth 27000

lemma above_right {x y r h : ℝ} (r0 : 0 ≤ r) (rad : x^2+y^2≤r^2) (xp : 0≤x)
    (r1 : r≤0.36475) (h0 : 0 ≤ h) (hi : h≤1.11765) :
    admissible x y h := by
  have y0 := abs_le.mp (le_of_sq_le_sq (a:=|y|) (by rw [sq_abs];linarith [sq_nonneg x]) r0)
  obtain ⟨a0,a,b0,b,_,d0,_,e0⟩ := bounds
  have hi1 : T^2+l1^2 ≤ (2:ℝ)^2 := by nlinarith only [t_sq,a0,a]
  have p := cauchy r0 (by norm_num) rad hi1
  have e := mul_le_mul_of_nonneg_right e0 h0
  have d := mul_le_mul_of_nonneg_right d0 h0
  have q := mul_le_mul_of_nonneg_left (show y ≤ 0.36475 by linarith only [y0,r1]) b0
  have z := mul_nonneg (by linarith only [tlo] : 0≤T) xp
  refine ⟨?_,?_,?_⟩
  · norm_num [Y,L,M,Ana12.S,s,c]
    linarith only [y0,h0,r1]
  · unfold l1 at a p;unfold m1 at d;unfold X Y
    linarith only [a,p,d,hi,r1]
  unfold l2 at b q;unfold m2 at e;unfold X Y
  linarith only [z,q,e,b,hi]

lemma sign_tri {t : ℝ} (f : t=1 ∨ t= -1) {z : Plane} (k : tri z) :
    admissible (t*z.1) z.2 0 := by
  apply equator (t:=(t*z.1,z.2))
  rcases f with rfl|rfl <;> rcases k with rfl|rfl|rfl <;> simp [tri,a0,a1,a2,neg_div]

lemma swing {t p q e : ℝ} (f : t^2=1) (w : Ana12.allowed p q) (sgn : e^2=1) :
    Ortho2 (left (t • Ana12.E p q) (F p q) (Ana12.G e)) (up (F p q) (Ana12.G e)) := by
  have m {v : Space} (a : Ortho2 (Ana12.E p q) v) : Ortho2 (t • Ana12.E p q) v := by
    refine ⟨?_,a.2.1,?_⟩
    · rw [real_inner_smul_left,real_inner_smul_right,a.1,mul_one,←sq,f]
    rw [real_inner_smul_left,a.2.2,mul_zero]
  apply camera (m (host w))
  · apply m
    simp only [Ana12.E,Ana12.G,Ortho2,Five.triple]
    refine ⟨?_,?_,?_⟩ <;> nlinarith only [unit w,sgn]
  simp [F,Ana12.G,Five.triple]

lemma pose_sign (t p q e : ℝ) (v : Space) :
    Ana12.S • shot (left (t • Ana12.E p q) (F p q) (Ana12.G e)) (up (F p q) (Ana12.G e)) v + delta =
    mark (t*(shot (Ana12.E p q) (F p q) v).1) (shot (Ana12.E p q) (F p q) v).2 ⟪Ana12.G e,v⟫ := by
  rw [projection]
  ext <;> simp [delta,shot,mark,X,Y,real_inner_smul_left] <;> ring

variable {e x y h u v b r t : ℝ}

lemma passage (sgn : e^2=1) (ph : 0<h) (pb : 0≤b)
    (r0 : 0≤r) (r1 : r≤1/2) (rad : x^2+y^2=r^2)
    (t0 : 0≤t) (t1 : t≤0.36475) (off : u^2+v^2 ≤ t^2)
    (h1 : h ≤ 1.0595*(1+r))
    (hi : b≤1.11765) :
    Witness (model e x y h u v b) Ana12.S := by
  obtain ⟨p,q,w,l⟩ := choose_side rad
  let P := model e x y h u v b
  let test (z : Space) := shot (Ana12.E p q) (F p q) z
  have f0 : test A ∈ wall P p q := Five.corner (P:=P) (a:=Ana12.E p q) (b:=F p q) 0
  have f1 : test B ∈ wall P p q := Five.corner (P:=P) (a:=Ana12.E p q) (b:=F p q) 1
  have f2 : test Ana12.C ∈ wall P p q := Five.corner (P:=P) (a:=Ana12.E p q) (b:=F p q) 2
  have h0 : (a0 ∈ wall P p q ∧ a1 ∈ wall P p q ∧ a2 ∈ wall P p q) ∧
      tri (test A) ∧ tri (test B) ∧ tri (test Ana12.C) := by
    unfold tri test at *
    rcases base w with ⟨j,k,r⟩|⟨j,k,r⟩|⟨j,k,r⟩ <;> rw [j] at f0 <;>
      rw [k] at f1 <;> rw [r] at f2 <;> simp only [j,k,r] <;> tauto
  obtain ⟨z,sz,ds⟩ : ∃ z : ℝ, (z=1 ∨ z= -1) ∧ 0≤z*(p*u-q*v) := by
    rcases le_total 0 (p*u-q*v) with l|l
    · exact ⟨1,Or.inl rfl,by linarith⟩
    exact ⟨-1,Or.inr rfl,by linarith⟩
  have ss : z^2=1 := by rcases sz with rfl|rfl <;> norm_num
  refine ⟨Ana12.E p q,F p q,left (z • Ana12.E p q) (F p q) (Ana12.G e),up (F p q) (Ana12.G e),delta,host w,swing ss w sgn,?_⟩
  intro i
  rw [pose_sign]
  apply panel_mem h0.1
  have m : (p*x-q*y)^2+(q*x+p*y)^2 ≤ r^2 := by rw [polar w,rad]
  have n : (p*u-q*v)^2+(q*u+p*v)^2 ≤ t^2 := by rw [polar w];exact off
  have m0 : (z*(p*x-q*y))^2+(q*x+p*y)^2 ≤ r^2 := by rw [mul_pow,ss,one_mul];exact m
  have n0 : (z*(p*u-q*v))^2+(q*u+p*v)^2 ≤ t^2 := by rw [mul_pow,ss,one_mul];exact n
  fin_cases i
  · have ge : ⟪Ana12.G e,A⟫=0 := by simp [Ana12.G,A,Five.triple]
    change admissible (z*(test A).1) (test A).2 ⟪Ana12.G e,A⟫
    rw [ge]
    exact sign_tri sz h0.2.1
  · have ge : ⟪Ana12.G e,B⟫=0 := by simp [Ana12.G,B,Five.triple]
    change admissible (z*(test B).1) (test B).2 ⟪Ana12.G e,B⟫
    rw [ge]
    exact sign_tri sz h0.2.2.1
  · have ge : ⟪Ana12.G e,Ana12.C⟫=0 := by simp [Ana12.G,Ana12.C,Five.triple]
    change admissible (z*(test Ana12.C).1) (test Ana12.C).2 ⟪Ana12.G e,Ana12.C⟫
    rw [ge]
    exact sign_tri sz h0.2.2.2
  · simpa [model,shot,Ana12.E,F,Ana12.G,Five.triple,sub_eq_add_neg,← mul_assoc,← sq,sgn]
      using down r0 m0 r1 ph.le h1 l
  simpa [model,shot,Ana12.E,F,Ana12.G,Five.triple,sub_eq_add_neg,← mul_assoc,← sq,sgn]
    using above_right t0 n0 ds t1 pb hi

theorem lower (sgn : e^2=1) (ph : 0<h) (pb : 0≤b)
    (r0 : 0≤r) (r1 : r≤1/2) (rad : x^2+y^2=r^2)
    (t0 : 0≤t) (t1 : t≤0.36475) (off : u^2+v^2 ≤ t^2)
    (h1 : h ≤ 1.0595*(1+r)) (hi : b≤1.11765) :
    2509/2491 ≤ number (hull (model e x y h u v b)) :=
  Five.lower (full sgn ph) (by norm_num [Ana12.S]) (passage sgn ph pb r0 r1 rad t0 t1 off h1 hi)

#print axioms lower
end Five.Drift15.Reflect
