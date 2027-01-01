import Gram18Map
/-! The three squared lengths in the moving plane and the three
target lengths before the choice of a host projection. -/
noncomputable section
namespace Five.Gram18
open Tetra FourVertex Tetra.Expansion Real Oblique14
open Grid16 (length2)
open scoped RealInnerProductSpace
set_option maxHeartbeats 5200000
set_option maxRecDepth 34000
variable {a h d e t : ℝ}

def project (d e t : ℝ) (x : Space) :=
  x-(⟪axis d e t,x⟫/length2 d e t) • axis d e t

lemma subtract (d e t : ℝ) (x y : Space) :
    project d e t x - project d e t y=project d e t (x-y) := by
  simp only [project,inner_sub_right,sub_div,sub_smul]
  abel

lemma length (d e : ℝ) (pt : 0<t) (x : Space) :
    length2 d e t*‖project d e t x‖^2=length2 d e t*‖x‖^2-⟪axis d e t,x⟫^2 := by
  have g : 0<length2 d e t := by unfold length2;positivity
  have u : ⟪axis d e t,axis d e t⟫=length2 d e t := by
    rw [Shadow9.dot];simp [axis,length2];ring
  rw [←real_inner_self_eq_norm_sq,←real_inner_self_eq_norm_sq]
  simp only [project,inner_sub_left,inner_sub_right,real_inner_smul_left,real_inner_smul_right,
    u,real_inner_comm (axis d e t) x]
  field_simp
  ring

lemma marked {d e a h : ℝ} (pt : 0<t) :
    let X := project d e t F
    let Y := project d e t (ray a h)
    let S := length2 d e t
    let r := edge a h
    let w := dot a h d e
    S*‖X‖^2=S*r 2-w 2^2 ∧ S*‖Y‖^2=S*r 1-w 1^2 ∧
      S*‖Y-X‖^2=S*r 0-w 0^2 := by
  dsimp only
  rw [subtract,length d e pt,length d e pt,length d e pt]
  simp only [←real_inner_self_eq_norm_sq,Shadow9.dot]
  norm_num [axis,F,ray,dot,edge]
  constructor <;> ring

lemma side (a h : ℝ) (i j k : Fin 3) (ij : i≠j) (ik : i≠k) (jk : j≠k) :
    ‖basepoint a h j-basepoint a h i‖^2=edge a h k := by
  rw [←real_inner_self_eq_norm_sq,Shadow9.dot]
  fin_cases i <;> fin_cases j <;> fin_cases k
  all_goals first | contradiction | norm_num [basepoint,edge]
  all_goals ring

lemma back (a h : ℝ) (σ : Order) :
    let W := basepoint a h ∘ σ
    let X := W 1-W 0
    let Y := W 2-W 0
    ‖X‖^2=edge a h (σ 2) ∧ ‖Y‖^2=edge a h (σ 1) ∧
      ‖Y-X‖^2=edge a h (σ 0) := by
  dsimp only [Function.comp_apply]
  rw [sub_sub_sub_cancel_right]
  split_ands <;> apply side <;> exact σ.injective.ne (by decide)

lemma span (U V : Space) (x y : ℝ) :
    ‖x • U+y • V‖^2 = x^2*‖U‖^2+(‖U‖^2+‖V‖^2-‖V-U‖^2)*x*y+y^2*‖V‖^2 := by
  rw [norm_add_sq_real,norm_sub_sq_real]
  simp only [real_inner_smul_left,real_inner_smul_right,real_inner_comm V U,norm_smul,
    Real.norm_eq_abs,mul_pow,sq_abs]
  ring

lemma projection (M : End3) (k : M (axis d e t)=0) (v : Space) :
    M (project d e t v)=M v := by rw [project,map_sub,map_smul,k,smul_zero,sub_zero]
#print axioms marked
#print axioms back
#print axioms span
end Five.Gram18
