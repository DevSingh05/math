import Conclusion22
import Limit22
import Pair22
/-! The unrestricted test uses the complete projected host. The area
limit concerns the folded quadrilateral certificates only. -/
noncomputable section
namespace Five.Passage22
open Tetra FourVertex Real Oblique14 Chord15
set_option maxHeartbeats 3800000
set_option maxRecDepth 29000
variable {a h x y u p q v : ℝ}

theorem cutoff (m : Cross a h x y u p q v)
    (short : (p-x)^2+(q-y)^2+(u+v)^2 ≤ 4*Grid16.trial^4*h^2)
    {b : Bulk20.Box} (loc : Bulk20.contains b a h (p-x) (q-y) (u+v)) :
    ¬Band22.adaptive b ∧ ¬Band22.fixed b := by
  have t : ¬(Band22.adaptive b ∨ Band22.fixed b) := fun k =>
    short.not_gt (Cap22.barrier k loc (add_pos m.pu m.pv) m.l (by linarith only [m.b]))
  exact not_or.mp t

theorem complete (g : ∀ i a h x y u p q v, Remaining i a h x y u p q v →
    Triple22.full_test (family a h x y u p q v) Origin.scale) :
    ∀ Q : Nieuwland.Polyhedron, Five.Label.Eligible Q → Origin.scale ≤ Q.nieuwland :=
  target_iff.mpr g
#print axioms cutoff
#print axioms complete
#print axioms target_iff
#print axioms separated_iff
#print axioms center
#print axioms lower
#print axioms Band22.lower
#print axioms Sharp22.two
#print axioms Cap22.necessary
#print axioms Example22.all_crossings
#print axioms Example22.excess
#print axioms Stress22.failure
#print axioms Triple22.bound
#print axioms Pair22.contrast
#print axioms Pentagon22.witness
#print axioms Center22.graphic
#print axioms Center22.separated
#print axioms Strong13.all_five
end Five.Passage22
