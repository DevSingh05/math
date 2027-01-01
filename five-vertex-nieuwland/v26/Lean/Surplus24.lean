import Force24
/-! Even with a strictly larger scale feasible in the same views,
every proposed cap below one fails on some example. -/
noncomputable section
namespace Five.Turn24
open Tetra FourVertex Tetra.Expansion Real Stack23 Triple22 Retain24
set_option maxHeartbeats 4900000
set_option maxRecDepth 30000
variable {s b r : ℝ}

theorem penalty (p : 1<s) (m : band (1/2) (1/(10*s^2)) (W s) (D s) (Y s) r b) :
    23*r ≤ (17+6*b)*s := by
  obtain ⟨L,u,v,t,k⟩ := m
  have box (i) : let Z := r • Y s i+t
                 L/5 ≤ Z.1 ∧ Z.1 ≤ 1-L/5 ∧ -2*(L+b) ≤ 5*s*Z.2 ∧ 5*s*Z.2 ≤ 1+(L+b) := by
    obtain ⟨l,h,g,f⟩ := k i
    have e := limits p (u.trans h) f
    split_ands <;> linarith only [h,g,e]
  have x := (box 3).2.1
  have y := (box 4).1
  have a := congrArg Prod.fst (turned p 3)
  have d := congrArg Prod.fst (turned p 4)
  norm_num [H,vertices] at x y a d
  have w : r*((Y s 3).1-(Y s 4).1)≤1-2*L/5 := by linarith only [x,y]
  have e : s*((Y s 3).1-(Y s 4).1)=1 := by linarith only [a,d]
  have ps : 0<s := by linarith
  have f := (box 0).2.2.1
  have g := (box 1).2.2.2
  have q := congrArg Prod.snd (turned p 0)
  have j := congrArg Prod.snd (turned p 1)
  norm_num [H,vertices,W,D] at f g q j
  field_simp at q j
  have dy : 5*s*(r*(Y s 1).2-r*(Y s 0).2) ≤ 1+3*(L+b) := by linarith only [f,g]
  have xy : 5*s*s*((Y s 1).2-(Y s 0).2)=4 := by linarith only [q,j]
  linarith only [congrArg (r*·) e,congrArg (r*·) xy,
    mul_le_mul_of_nonneg_left w ps.le,mul_le_mul_of_nonneg_left dy ps.le]

theorem surplus (p : 1<r) (v : b<1) :
    ∃ s, r<s ∧ Meter.Full (P s) ∧ Passage5.Extreme (P s) ∧
      Ortho2 A B ∧ Ortho2 (U s) (V s) ∧
      IsGreatest {z | fit (panel (P s) A B) (Y s) z} s ∧
      ¬ band (1/2) (1/(10*s^2)) (W s) (D s) (Y s) r b := by
  let s := r+(1-b)/5
  have l : r<s := by unfold s;linarith
  have ps := p.trans l
  obtain ⟨f,j,a,d,h,_⟩ := any_scale ps
  refine ⟨s,l,f,j,a,d,h,fun m => ?_⟩
  have t := penalty ps m
  unfold s at t
  linarith only [t,mul_pos (sub_pos.mpr p) (sub_pos.mpr v),v,sq_nonneg (1-b)]
#print axioms penalty
#print axioms surplus
end Five.Turn24
