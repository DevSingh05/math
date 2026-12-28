import TiltExpansion
import TiltBind

/-! A uniform explicit improvement from a three- or four-point waist.
The position of the other points is measured by the interior balls met
by lines parallel to the preferred direction. -/
noncomputable section
namespace Five.Tilt
open Tetra FourVertex Metric
set_option maxHeartbeats 1600000
set_option maxRecDepth 12000
set_option exponentiation.threshold 9000

lemma numeric : 1 < target := by unfold target;norm_num

attribute [local irreducible] target
theorem gain_strict (P : Solid) (A : Finset Vertex) (c g : Space) (full : Meter.Full P)
    (h : Setup P A c g (1/10^46) 0 ∨ Setup P A c g (1/10^6) (1/10^39)) :
    target < number (hull P) := by
  rcases h with h|h
  · obtain ⟨a,b,r⟩ := regularize h (by norm_num) (by norm_num) le_rfl (by norm_num [tip])
    exact regular_gain full r
  · obtain ⟨a,b,r⟩ := regularize h (by norm_num) (by norm_num) (by norm_num) (by norm_num [tip])
    exact regular_gain full r

theorem gain (P : Solid) (A : Finset Vertex) (c g : Space) (full : Meter.Full P)
    (h : Setup P A c g (1/10^46) 0 ∨ Setup P A c g (1/10^6) (1/10^39)) :
    target ≤ number (hull P) :=
  (gain_strict P A c g full h).le

#print axioms gain
#print axioms gain_strict
end Five.Tilt
