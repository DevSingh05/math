import Full23
import Gap23
import Intervals23
import Record23
import Example23
import Center23
import Pair23
import Altitude23
/-! The unrestricted obligation uses independent frames and independent
weights for the five moving points. The computed sweeps enter through
sufficient geometric conditions, without any external count as a premise. -/
noncomputable section
namespace Five.Passage23
open Tetra FourVertex Tetra.Expansion Real Oblique14
open Chord15 (Cross)
set_option maxHeartbeats 4700000
set_option maxRecDepth 37000

def inner (a h x y u p q v : ℝ) :=
  ∃ V : Segment23.View, Optimal23.offer a h (Segment23.drift V (p-x) (q-y) (u+v))
    (fun i => Opening23.image V (family a h x y u p q v i))

def covered (a h x y u p q v : ℝ) :=
  (∃ b, Bulk20.contains b a h (p-x) (q-y) (u+v) ∧
    (Passage22.accepts b ∨ Mesh23.wins b)) ∨ inner a h x y u p q v

structure Remaining (i : Orbit16.Index) (a h x y u p q v : ℝ) : Prop where
  prior : Passage22.Remaining i a h x y u p q v
  missed : ¬covered a h x y u p q v

variable {a h x y u p q v : ℝ} {i : Orbit16.Index}

theorem lower (m : Cross a h x y u p q v) (e : covered a h x y u p q v) :
    Grid16.trial ≤ number (hull (family a h x y u p q v)) := by
  rcases e with ⟨b,g,j|j⟩|⟨V,k⟩
  · exact (Passage22.lower m ⟨b,g,j⟩).le
  · exact Mesh23.lower j m g
  exact Five.lower (Oblique14.full m.ph m.pu) Grid16.tpos (Optimal23.real_fit V m.ph k)

theorem separated (m : Cross a h x y u p q v) (e : covered a h x y u p q v) :
    let P := family a h x y u p q v
    ∀ w, Radon5.Relation P w → Passage20.separated P w Origin.scale := by
  intro P w k
  exact Passage20.compress (Lift20.turn_all (Oblique14.full m.ph m.pu) k Passage20.pos
    (Grid16.beats.trans_le (lower m e)))

lemma full (g : Passage22.Remaining i a h x y u p q v) :
    Meter.Full (family a h x y u p q v) := by
  have z := g.prior.old.prior.prior.prior.domain.cross
  exact Oblique14.full z.ph z.pu

theorem failure : ¬Passage5.Target ↔ ∃ i a h x y u p q v,
    Remaining i a h x y u p q v ∧ ¬Full23.solution (family a h x y u p q v) Origin.scale := by
  rw [Passage22.failure]
  constructor
  · rintro ⟨i,a,h,x,y,u,p,q,v,g,k⟩
    have m := g.prior.old.prior.prior.prior.domain.cross
    have f := full g
    have low := fun z => k ((Triple22.bound f Passage20.pos).mp z)
    exact ⟨_,_,_,_,_,_,_,_,_,
      ⟨g,fun j => low (Grid16.beats.le.trans (lower m j))⟩,
      fun j => low ((Full23.at_least f Passage20.pos).mpr j)⟩
  rintro ⟨i,a,h,x,y,u,p,q,v,g,k⟩
  have f := full g.prior
  exact ⟨_,_,_,_,_,_,_,_,_,g.prior,fun j =>
    k ((Full23.at_least f Passage20.pos).mp ((Triple22.bound f Passage20.pos).mpr j))⟩

theorem target_iff : Passage5.Target ↔ ∀ i a h x y u p q v,
    Remaining i a h x y u p q v → Full23.solution (family a h x y u p q v) Origin.scale := by
  rw [←not_iff_not,failure];push Not;rfl

theorem sufficient (g : ∀ i a h x y u p q v, Remaining i a h x y u p q v →
    Full23.solution (family a h x y u p q v) Origin.scale) :
    ∀ Q : Nieuwland.Polyhedron, Five.Label.Eligible Q → Origin.scale ≤ Q.nieuwland :=
  target_iff.mpr g
#print axioms lower
#print axioms failure
#print axioms target_iff
#print axioms sufficient
#print axioms Mesh23.lower
#print axioms Pair23.counter
#print axioms Center23.stability
#print axioms Altitude23.blocked
#print axioms Record23.certified
#print axioms Example23.improved
#print axioms Gap23.contrast
#print axioms Optimal23.exact
#print axioms Full23.at_least
#print axioms Strong13.all_five
end Five.Passage23
