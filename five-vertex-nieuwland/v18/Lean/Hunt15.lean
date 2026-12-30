import Hunt15Pierce
import Hunt15Sharp
/-! The unrestricted displacement inequality and two certified regions.
The formal checks are independent of the numerical search records. -/
noncomputable section
namespace Five.Hunt15
open Tetra FourVertex Cells
set_option maxHeartbeats 4200000
set_option maxRecDepth 24000

theorem outside {z : Cells.E} (m : Cam.region box z ∨ Cam.region Test.box z) :
    Twin11.success (geom z) := by
  rcases m with a|a
  · exact all z a
  exact Test.all z a

theorem exterior {x : Cells.E} (h : Bounded x) :
    Passage5.Extreme (geom x) ∧ Twin11.success (geom x) ∧ x 3 < 0 ∧ x 1 < x 6 ∧
    Search14.overInside (x 0) (x 1) (crossing x 2 5) (crossing x 3 6) :=
  ⟨exposed h,all x (intervals.mpr h),pierced h⟩
#print axioms outside
#print axioms exterior
#print axioms estimate
#print axioms shear
#print axioms Test.contrast
end Five.Hunt15
