import SwivelExpansion
import SwivelBind

/-! Uniform explicit gain at an exact waist with a quantitative
ray clearance m. -/
noncomputable section
namespace Five.Swivel
open Tetra FourVertex Metric Real
set_option maxHeartbeats 2000000

theorem gain (P : Solid) (A : Finset Vertex) (g : Space) (m : ℝ) (full : Meter.Full P)
    (s : Setup P A g m) (p : 0<m) (u : m≤1/7000) :
    1 + m^2/3240000 < number (hull P) := by
  obtain ⟨c,a,b,r⟩ := regularize full s p u
  exact regular_gain full r

#print axioms gain
end Five.Swivel
