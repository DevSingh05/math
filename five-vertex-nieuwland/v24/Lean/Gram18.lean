import Gram18Lengths
/-! A strict lower bound from a permutation of the equatorial triangle.
The corresponding two-plane test is uniform in the split of the pole
segment and the point at which it pierces the triangle. -/
noncomputable section
namespace Five.Gram18
open Tetra FourVertex Tetra.Expansion Real Oblique14 Chord15
open Grid16 (length2 trial tpos)
set_option maxHeartbeats 5900000
set_option maxRecDepth 39000

lemma energy_gap {L g X Y : Tri} {S k : ℝ} (p : 0<S) (σ : Order)
    (h : good (residual L g k S σ))
    (P : ∀ i, S*X i=S*L i-g i^2)
    (Q : ∀ i, Y i = L (σ i)) {x y : ℝ} (v : x≠0 ∨ y≠0) :
    k*(x^2*X 2+(X 2+X 1-X 0)*x*y+y^2*X 1) <
      x^2*Y 2+(Y 2+Y 1-Y 0)*x*y+y^2*Y 1 := by
  have q (i : Fin 3) : residual L g k S σ i = S*(Y i-k*X i) := by
    rw [residual,Q i]
    linarith only [congrArg (fun z => k*z) (P i)]
  have a := positive h v
  rw [q,q,q] at a
  apply lt_of_mul_lt_mul_left _ p.le
  linarith only [a]

def lengths (X Y : Space) : Tri := ![‖Y-X‖^2,‖Y‖^2,‖X‖^2]

lemma tilt {a h d e t k : ℝ} (ph : 0<h) (pt : 0<t) {σ : Order}
    (q : qualifies a h d e t k σ) :
    let W := basepoint a h ∘ σ
    let M := send a h d e t (W 1-W 0) (W 2-W 0)
    ∀ x y : ℝ, (x≠0 ∨ y≠0) →
      k*‖x • project d e t F+y • project d e t (ray a h)‖^2 <
      ‖M (x • project d e t F+y • project d e t (ray a h))‖^2 := by
  intro W M x y ne
  let E := project d e t F
  let G := project d e t (ray a h)
  have z : M (axis d e t)=0 := kernel _ _ _ _ pt _ _
  have e1 : M E=W 1-W 0 := (projection M z _).trans (mark _ _ _ _ _ _ _)
  have e2 : M G=W 2-W 0 := (projection M z _).trans (last _ _ _ _ ph _ _)
  have v := marked (d:=d) (e:=e) (a:=a) (h:=h) pt
  have b := back a h σ
  change k*‖x • E+y • G‖^2 < ‖M (x • E+y • G)‖^2
  rw [map_add,map_smul,map_smul,e1,e2,span,span]
  refine energy_gap (X:=lengths E G) (Y:=lengths (W 1-W 0) (W 2-W 0))
    (show 0<length2 d e t by unfold length2;positivity) σ (works pt q) ?_ ?_ ne
  · intro i;fin_cases i
    · exact v.2.2
    · exact v.2.1
    exact v.1
  intro i;fin_cases i
  · exact b.2.2
  · exact b.2.1
  exact b.1

variable {a h x y u p q v : ℝ}
theorem strict (m : Cross a h x y u p q v) {s : ℝ} (ps : 0<s) {σ : Order}
    (g : qualifies a h (p-x) (q-y) (u+v) (s^2) σ) :
    s < number (hull (family a h x y u p q v)) := by
  have r := Swivel.via_frames (Oblique14.full m.ph m.pu) _ _ _ _ (on_all m σ)
    _ (sq_pos_of_pos ps) (tilt m.ph (add_pos m.pu m.pv) g)
  rwa [Real.sqrt_sq ps.le] at r

def wins (a h d e t : ℝ) := ∃ σ : Order, qualifies a h d e t (trial^2) σ

theorem uniform (m : Cross a h x y u p q v) (ok : wins a h (p-x) (q-y) (u+v)) :
    trial < number (hull (family a h x y u p q v)) := by
  obtain ⟨σ,g⟩ := ok
  exact strict m tpos g
#print axioms tilt
#print axioms strict
#print axioms uniform
end Five.Gram18
