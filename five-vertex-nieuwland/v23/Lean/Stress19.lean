import Lift19Chords
/-! Exact rational stress case against testing only the corners of a
five-coordinate cell, even when the same assignment works at the center. -/
noncomputable section
namespace Five.Stress19
open Lift19 Gram18 Real
set_option maxHeartbeats 8200000
set_option maxRecDepth 40000

abbrev Side := Fin 3 → ℚ
def exactLength (a h : ℚ) : Side := ![(a-1)^2+h^2,a^2+h^2,1]
def exactDot (a h d e : ℚ) : Side := ![(a-1)*d+h*e,a*d+h*e,d]
def test (a h d e t : ℚ) (z : Side) (f : Fin 3 → Fin 3) : Prop :=
  let L := exactLength a h
  let g := exactDot a h d e
  let S := d^2+e^2+t^2
  let target (i : Fin 3) := (1-7/16)^2*L i+2*(1-7/16)*(7/16)*z i*g i+(7/16)^2*z i^2*S
  let w (i : Fin 3) := S*target (f i)-(697/692)^2*(S*L i-g i^2)
  0 < w 0+w 1+w 2 ∧ 2*(w 0^2+w 1^2+w 2^2) < (w 0+w 1+w 2)^2
instance (a h d e t : ℚ) (z : Side) (f : Fin 3 → Fin 3) :
    Decidable (test a h d e t z f) := by unfold test;infer_instance

lemma transfer (a h d e t : ℚ) (z : Side) (b : Choice) (σ : Order)
    (step_eq : ∀ i, step b i=(z i:ℝ)) :
    reaches (a:ℝ) h d e t Grid16.trial (7/16) b σ ↔ test a h d e t z σ := by
  have el (i : Fin 3) : edge a h i=(exactLength a h i:ℝ) := by
    fin_cases i <;> norm_num [edge,exactLength]
  have ed (i : Fin 3) : Gram18.dot a h d e i=(exactDot a h d e i:ℝ) := by
    fin_cases i <;> norm_num [Gram18.dot,exactDot]
  unfold reaches good form difference target source image Grid16.trial Grid16.length2 test
  simp only [Fin.sum_univ_three,Function.comp_apply,step_eq,el,ed,sub_pos]
  have transferLt (p q : ℚ) : p<q ↔ (p:ℝ)<q := (Rat.cast_lt (K:=ℝ)).symm
  simp only [transferLt]
  push_cast
  rfl

def b : Choice := ![false,false,true]
def z : Side := ![1,1,0]
def assign : Order := Equiv.swap 0 1

lemma q (i : Fin 3) : step b i=(z i:ℝ) := by
  fin_cases i <;> norm_num [step,z,b,val]

def hit (i j k l m : Bool) :=
    test ((90+if i then 2 else 0)/512) ((6+if j then 2 else 0)/512)
      ((384+if k then 32 else 0)/512) ((-32+if l then 32 else 0)/512)
      ((16+if m then 16 else 0)/512) z assign
instance (i j k l m : Bool) : Decidable (hit i j k l m) := by unfold hit;infer_instance

theorem corners : ∀ i j k l m, hit i j k l m := by decide +kernel
theorem middle : test (91/512) (7/512) (400/512) (-16/512) (24/512) z assign := by decide +kernel
#print axioms transfer
#print axioms corners
end Five.Stress19
