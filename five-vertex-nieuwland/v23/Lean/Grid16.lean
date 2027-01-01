import Grid16Examples
/-! A finite system of remaining prisms. The external enumeration of
indices is independent of the proof of this equivalence. -/
noncomputable section
namespace Five.Grid16
open Tetra FourVertex Real Chord15 Oblique14
set_option maxHeartbeats 4800000
set_option maxRecDepth 32000
variable {a h d e t x y u v p q α β r : ℝ}

def wins (a h d e t : ℝ) :=
    test (m2 a h d e t) (h*t) (length2 d e t) ∨
    (∃ b : Cell, b.contains a h d e t ∧ b.accepts) ∨
    (h≤0.6 ∧ t≤2 ∧ |d|≤4 ∧ 3≤|e| ∧ |e|≤4)

/-- A comparison uniform in the height split and crossing point. -/
theorem uniform (m : Cross a h x y u p q v) (ok : wins a h (p-x) (q-y) (u+v)) :
    trial ≤ number (hull (family a h x y u p q v)) := by
  rcases ok with z|⟨c,g,z⟩|⟨hh,tt,dx,j⟩
  · exact direct m z
  · exact Cell.accepted m g z
  exact prisms m hh tt dx j

theorem disk (m : Cross a h x y u p q v) (ok : wins a h (p-x) (q-y) (u+v)) :
    Passage13.sufficient (family a h x y u p q v) := by
  apply (Disk13.at_least (Oblique14.full m.ph m.pu) (show 0<Origin.scale by
    linarith only [Origin.scale_interval.1])).mp
  exact beats.le.trans (uniform m ok)

/-- Every possible failure has a representative in a pending prism.
No claim here assumes that the pending collection is empty. -/
theorem failure {n : ℕ} (pn : 0<n) (bad : ¬Passage5.Target) :
    ∃ i : Index n, (cell i).pending ∧
      ∃ a h d e t : ℝ, Domain a h d e t ∧ (cell i).contains a h d e t ∧
        |e|<3.417 ∧ (1.2^2≤length2 d e t → |e|<3.945*h) ∧ ¬wins a h d e t ∧
          ∃ α β r, unit α ∧ unit β ∧ 0<r ∧ r<1 ∧
            ¬ Passage13.sufficient (point a h d e t α β r) := by
  rw [Passage15.window_iff] at bad
  push Not at bad
  obtain ⟨a,h,x,y,u,p,q,v,w,z⟩ := bad
  have dm := window_domain w
  obtain ⟨i,g⟩ := cover pn dm
  have m := w.cross
  have full : Meter.Full (family a h x y u p q v) := Oblique14.full m.ph m.pu
  have low : number (hull (family a h x y u p q v)) < Origin.scale :=
    lt_of_not_ge (fun l => z ((Disk13.at_least full (by
      linarith only [Origin.scale_interval.1] : 0<Origin.scale)).mp l))
  obtain ⟨s,cond⟩ := transverse w low
  obtain ⟨α,β,r,k,j,l,f,eq⟩ := product m
  refine ⟨i,?_,a,h,p-x,q-y,u+v,dm,g,s,?_,fun ok => z (disk m ok),
    α,β,r,k,j,l,f,by rw [eq];exact z⟩
  · by_contra h
    exact low.not_ge (beats.le.trans (sound w g h))
  intro d
  apply cond
  rw [←sq] at d
  exact le_of_sq_le_sq d (chord_pos m).le

theorem target_iff : Passage5.Target ↔ Todo 256 := subdivision_iff (by decide)
#print axioms target_iff
#print axioms failure
#print axioms uniform
#print axioms disk
#print axioms transverse
#print axioms Cell.accepted
end Five.Grid16
