import Sector19Box
import Lift19Test
/-! The third vertex moves toward the upper pole. The first two
move toward the lower pole, all by the same fraction. -/
noncomputable section
namespace Five.Sector19
open Tetra FourVertex Real Gram18
open Chord15 (Cross)
open Oblique14 (family)
open Grid16 (length2 trial tpos)
set_option maxHeartbeats 6800000
set_option maxRecDepth 30000

def tips : Lift19.Choice := ![false,false,true]
def swap : Order := Equiv.swap 1 2

lemma identify (a h d e t l : ℝ) : Lift19.target a h d e t l tips ∘ swap = model a h d e t l := by
  funext i;fin_cases i <;>
    norm_num [swap,Equiv.swap_apply_def,tips,Lift19.target,Lift19.step,Lift19.val,
      Gram18.edge,Gram18.dot,model] <;> left <;> ring

def verified (R : Rule) := certified R ∧ 0≤R.l ∧ R.l≤1 ∧ 697/692 ≤ R.s
instance (R : Rule) : Decidable (verified R) := by unfold verified;infer_instance

def region (R : Rule) (a h d e t : ℝ) :=
  Domain R a (a^2+h^2) d (a*d+h*e) (length2 d e t)

variable {R : Rule} {a h x y u p q v d e t : ℝ}

theorem reaches (r : verified R) (pt : 0<t) (c : region R a h d e t) :
    Lift19.reaches a h d e t R.s R.l tips swap := by
  rw [Lift19.reaches,identify]
  exact sound pt (sq_nonneg _) (interpolate r.1 c)

theorem lower (m : Cross a h x y u p q v) (r : verified R)
    (c : region R a h (p-x) (q-y) (u+v)) :
    (R.s:ℝ)<number (hull (family a h x y u p q v)) := by
  have ps : 0<(R.s:ℝ) := by
    have a := r.2.2.2
    exact_mod_cast (show 0<R.s by linarith)
  have p : 0≤(R.l:ℝ) := by exact_mod_cast r.2.1
  have q : (R.l:ℝ)≤1 := by exact_mod_cast r.2.2.1
  exact Lift19.lower (Oblique14.full m.ph m.pu) ps
    (Lift19.realize m ps p q (reaches r (add_pos m.pu m.pv) c))

theorem trial_bound (m : Cross a h x y u p q v) (r : verified R)
    (c : region R a h (p-x) (q-y) (u+v)) :
    trial<number (hull (family a h x y u p q v)) :=
  lt_of_le_of_lt (by
    have o := (Rat.cast_le (K:=ℝ)).mpr r.2.2.2
    unfold trial;push_cast at o;exact o) (lower m r c)
#print axioms reaches
#print axioms lower
#print axioms trial_bound
end Five.Sector19
