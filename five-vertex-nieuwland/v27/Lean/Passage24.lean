import Range24
import Sharp24
import In24
import Surplus24
import Mass24Limit
import Center24
import Mesh24
import Dir24Record
import Weights24Shape
/-! For each fixed pair of frames in the remaining problem,
the criterion uses finitely many inequalities after a change
of coordinates. Coverage by the frames is still required. -/
noncomputable section
namespace Five.Passage24
open Tetra FourVertex Real Oblique14
open Chord15 (Cross)
set_option maxHeartbeats 4200000
set_option maxRecDepth 32000

def covered (a h x y u p q v : ℝ) :=
  ∃ b, Bulk20.contains b a h (p-x) (q-y) (u+v) ∧ (Bands24.adaptive b ∨ Mesh24.wins b)

structure Remaining (i : Orbit16.Index) (a h x y u p q v : ℝ) : Prop where
  prior : Passage23.Remaining i a h x y u p q v
  missed : ¬covered a h x y u p q v

variable {a h x y u p q v : ℝ} {i : Orbit16.Index}
theorem lower (m : Cross a h x y u p q v) (ok : covered a h x y u p q v) :
    Grid16.trial ≤ number (hull (family a h x y u p q v)) := by
  obtain ⟨b,g,k|k⟩ := ok
  · exact (Bands24.lower m g k).le
  exact Mesh24.lower k m g

theorem failure : ¬ Passage5.Target ↔ ∃ i a h x y u p q v,
    Remaining i a h x y u p q v ∧ ¬Planes24.solution (family a h x y u p q v) Origin.scale := by
  rw [Passage23.failure]
  constructor
  · rintro ⟨i,a,h,x,y,u,p,q,v,g,k⟩
    have m := g.prior.prior.old.prior.prior.prior.domain.cross
    have f := Passage23.full g.prior
    have low := fun z => k ((Full23.at_least f Passage20.pos).mp z)
    exact ⟨_,_,_,_,_,_,_,_,_,⟨g,fun j => low (Grid16.beats.le.trans (lower m j))⟩,
      fun j => low ((Planes24.at_least f Passage20.pos).mpr j)⟩
  rintro ⟨i,a,h,x,y,u,p,q,v,g,k⟩
  have f := Passage23.full g.prior.prior
  exact ⟨_,_,_,_,_,_,_,_,_,g.prior,fun j =>
    k ((Planes24.at_least f Passage20.pos).mp ((Full23.at_least f Passage20.pos).mpr j))⟩

theorem target_iff : Passage5.Target ↔ ∀ i a h x y u p q v,
    Remaining i a h x y u p q v → Planes24.solution (family a h x y u p q v) Origin.scale := by
  rw [←not_iff_not,failure];push Not;rfl

theorem sufficient (g : ∀ i a h x y u p q v, Remaining i a h x y u p q v →
    Planes24.solution (family a h x y u p q v) Origin.scale) :
    ∀ Q : Nieuwland.Polyhedron, Five.Label.Eligible Q → Origin.scale ≤ Q.nieuwland :=
  target_iff.mpr g

theorem original_iff
    (upper : Nieuwland.Other.LowestNuTriangularBipyramid.polyhedron.nieuwland ≤ Origin.scale) :
    Passage5.OriginalClaim ↔ ∀ i a h x y u p q v,
    Remaining i a h x y u p q v → Planes24.solution (family a h x y u p q v) Origin.scale :=
  (Passage5.identifies_target upper).trans target_iff
#print axioms original_iff
#print axioms Mass24Limit.physical
#print axioms Turn24.surplus
#print axioms lower
#print axioms failure
#print axioms target_iff
#print axioms sufficient
#print axioms Planes24.at_least
#print axioms Range24.minimal
#print axioms Sharp24.sharp
#print axioms In24.sharp
#print axioms Turn24.any_scale
#print axioms Weights24.witness
#print axioms Center24.comparison
#print axioms Mesh24.lower
#print axioms Dir24Record.all_crossings
#print axioms Strong13.all_five
end Five.Passage24
