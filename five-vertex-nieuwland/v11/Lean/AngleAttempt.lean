import MovingCover
import DiamondExamples
import Cone9
import AxisEscape
import Frozen9Table
import SpinExampleCube

/-! A counterexample must survive the directional tests, all certified
moving-camera neighborhoods and the tubes at every positive height.
The outstanding coverage statement is retained as a hypothesis. -/
noncomputable section
namespace Five.Moving
open Tetra FourVertex Meter Cells Box7 Box7.Pack Atlas
set_option maxRecDepth 34000
set_option maxHeartbeats 3200000

def Pending (x : Cells.E) : Prop :=
  (∀ t : ℝ, 0 < t → Cone9.reach t < dist (geom x) (Cone9.center t)) ∧
  (∀ t ∈ Cam.samples, ¬ Cam.region t.block x) ∧
  ¬ Shadow9.BoxNear x

lemma necessary {x : Cells.E} (h : Full (geom x)) (bad : ¬ rigid (geom x)) :
    Pending x := by
  have exclude : number (hull (geom x)) ≤ Origin.scale := by
    by_contra! lt
    exact bad ⟨lt.le,fun q => (lt.not_ge q).elim⟩
  refine ⟨fun t p => lt_of_not_ge (fun d => bad (Cone9.solid p h d)),?_,?_⟩
  · intro t ht a
    have u := (Cam.sweep ht a).2.1
    linarith only [u,exclude]
  intro f
  linarith only [exclude,(Shadow9.works f).1,Origin.scale_interval.2]

theorem outstanding (p : Plan) (t : Scheme) :
    Sharp ↔ ∀ b ∈ refine p t, ∀ q, InBox q b → screenQ N q → order q →
      ∀ x, Atlas.Core x → close x q → Pending x → rigid (geom x) := by
  refine ⟨fun h _ _ _ _ _ _ _ c _ _ => h _ (Box7.genuine c.1.1),?_⟩
  intro h
  apply (remainder p t).mpr
  intro b mem q k s o x c d
  by_contra bad
  exact bad (h _ mem q k s o x c d (necessary (Box7.genuine c.1.1) bad))

theorem conditional {p : Plan} {t : Scheme} (h : refine p t = []) :
    Passage5.Target ∧ ∀ P : Solid, Full P →
      number (hull P) ≤ Origin.scale → Passage5.SameShape P :=
  sharp_iff.mp (complete h)

#print axioms outstanding
#print axioms conditional
#print axioms Five.Cam.sweep
#print axioms Five.Cam.Frozen.controls
#print axioms Five.SpinExample.no_common
#print axioms Five.Shadow9.forced
#print axioms Five.Cone9.uniform
#print axioms Five.UniformBound.all_five
end Five.Moving
