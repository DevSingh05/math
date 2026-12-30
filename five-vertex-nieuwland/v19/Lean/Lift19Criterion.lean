import Lift19Direction
/-! Exact characterization of strict improvement using a moving
view parallel to the pole chord. Host planes remain unrestricted. -/
noncomputable section
namespace Five.Lift19
open Tetra FourVertex Tetra.Expansion Real Oblique14
open Chord15 (Cross)
open Gram18 (Tri axis ray project good)
open Grid16 (length2)
open scoped RealInnerProductSpace
set_option maxHeartbeats 5500000
set_option maxRecDepth 39000
variable {a h d e t k s x y u p q v : ℝ}

lemma lift {A B c f : Space} {z : Plane} (o : Ortho2 A B)
    (W : Target) (r i j a h : ℝ)
    (g : ∀ n, shot A B (W n)=r • shot c f (Gram18.basepoint a h n)+z) :
    r^2*Add18.sq c f (i • F+j • ray a h) ≤
      ‖i • (W 1-W 0)+j • (W 2-W 0)‖^2 := by
  let X := i • (W 1-W 0)+j • (W 2-W 0)
  let Y := i • F+j • ray a h
  have k (U V : Space) (w : ℝ)
      (s : ∀ n, ⟪U,W n⟫=r*⟪V,Gram18.basepoint a h n⟫+w) : ⟪U,X⟫=r*⟪V,Y⟫ := by
    have q : Gram18.basepoint a h 0=0 := by ext j;fin_cases j <;> rfl
    have v : Gram18.basepoint a h 1=F := rfl
    have u : Gram18.basepoint a h 2=ray a h := rfl
    simp only [X,Y,inner_add_right,real_inner_smul_right,inner_sub_right,s,q,v,u,inner_zero_right]
    ring
  have b := k A c z.1 (fun n => congrArg Prod.fst (g n))
  have m := k B f z.2 (fun n => congrArg Prod.snd (g n))
  obtain ⟨n,l,_⟩ := Add18.pythag o
  change r^2*Add18.sq c f Y ≤ ‖X‖^2
  rw [←l,Add18.sq,Add18.sq,b,m]
  linarith only [sq_nonneg ⟪n,X⟫]

def possible (a h x y u p q v s : ℝ) :=
  ∃ W : Target, (∀ i, W i ∈ hull (family a h x y u p q v)) ∧
    good (difference a h (p-x) (q-y) (u+v) (s^2) (sides W))

theorem criterion (m : Cross a h x y u p q v) (ps : 0<s) :
    opens (family a h x y u p q v) s ↔ possible a h x y u p q v s := by
  constructor
  · let P := family a h x y u p q v
    rintro ⟨r,c,f,l,⟨o,A,B,z,host,fit⟩,c0,f0⟩
    have t := add_pos m.pu m.pv
    have pair (i : Fin 3) : ∃ w∈hull P,
        shot A B w=r • shot c f (Gram18.basepoint a h i)+z := by
      have atP : Gram18.basepoint a h i=P i.castSucc.castSucc := by fin_cases i <;> rfl
      rw [atP]
      exact Contact13.lift_point P A B (fit _)
    choose W hw support using pair
    refine ⟨W,hw,gram ?_⟩
    intro i j ne
    rw [evaluate W t]
    have pos : 0<length2 (p-x) (q-y) (u+v) := by unfold length2;positivity
    apply mul_pos pos
    apply sub_pos.mpr
    have z' := lift host W r i j a h support
    have ax : P 4-P 3=axis (p-x) (q-y) (u+v) := Tilt18.pole_eq _ _ _ _ _ _ _ _
    change ⟪c,P 4-P 3⟫=0 at c0
    change ⟪f,P 4-P 3⟫=0 at f0
    rw [ax] at c0 f0
    rw [split_norm o t c0 f0,projected] at z'
    exact lt_of_lt_of_le (mul_lt_mul_of_pos_right ((sq_lt_sq₀ ps.le (ps.trans l).le).mpr l)
      (independent m.ph t _ _ _ ne)) z'
  rintro ⟨W,w,g⟩
  exact expand m ps w g
#print axioms criterion
end Five.Lift19
