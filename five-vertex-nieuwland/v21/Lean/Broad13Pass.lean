import Broad13Map

noncomputable section
namespace Five.Wide13
open Tetra Tetra.Expansion FourVertex Real
open Swivel (norm2 G X Y V cost coord_x coord_y first second energy
  nz lift flatten along slack)
open scoped RealInnerProductSpace
set_option maxHeartbeats 3500000
set_option maxRecDepth 22000

variable {P : Solid} {I : Finset Vertex} {c w z : Space} {a b m γ L H : ℝ}
lemma output (r : Regular P I c a b m) (p : Chord P I a b m γ w z L H) (x y : ℝ) :
    let xi := first a b x
    let yi := second a b y
    let v := cap a b γ L H w (lift a b x y)
    ⟪X a b,v⟫ = (1+0.49*γ^2*slack a b)*xi - step a b γ H*L*γ*yi ∧
    ⟪Y a b,v⟫ = 0.49*γ*slack a b*xi+(1-step a b γ H*L)*yi := by
  dsimp only
  rw [formula,along]
  simp only [inner_add_right,real_inner_smul_right,coord_x,coord_y,p.alongX,p.alongY]
  unfold moved
  have h := (controls r p).1
  constructor <;> linarith only [congrArg (fun u => first a b x*(γ*u)) h,
    congrArg (fun u => first a b x*u) h,congrArg (fun u => second a b y*(γ*u)) h]

theorem expanding (r : Regular P I c a b m) (p : Chord P I a b m γ w z L H)
    (x y : ℝ) (h : x≠0 ∨ y≠0) :
    (factor m)^2 * ‖x • X a b + y • V a b‖^2 <
      ‖cap a b γ L H w (x • X a b + y • V a b)‖^2 := by
  have k := kpos r
  let A := lift a b x y
  let B := cap a b γ L H w A
  obtain ⟨u,v⟩ := output r p x y
  obtain ⟨_,tp,s,_,_,g⟩ := controls r p
  have q := estimate r.mpositive r.msmall r.big g (mul_nonneg tp.le p.len.le) s (nz k h)
  generalize (factor m)^2 = T at q ⊢
  unfold slack at u v
  rw [←u,←v,←cost] at q
  have tot := q.trans_le (mul_le_mul_of_nonneg_left (energy a b B) (by positivity))
  apply lt_of_mul_lt_mul_left _
    (show 0 ≤ norm2 a b * (1+norm2 a b) by positivity)
  change norm2 a b * (1+norm2 a b) * (T * ‖A‖^2) <
      norm2 a b * (1+norm2 a b) * ‖B‖^2
  linarith only [tot]

theorem gain (f : Meter.Full P) (r : Regular P I c a b m) :
    1+m^2/615 < number (hull P) := by
  have hp : 0 < factor m := by unfold factor;positivity
  obtain ⟨γ,w,z,L,H,p⟩ := chooseChord r
  have d := Swivel.via_frames f _ _ _ _ (on_all r p) _ (sq_pos_of_pos hp) (expanding r p)
  rw [Real.sqrt_sq hp.le] at d
  exact d
#print axioms gain
end Five.Wide13
