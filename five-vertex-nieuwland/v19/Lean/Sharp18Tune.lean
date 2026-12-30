import Sharp18Route
/-! A continuous half-angle schedule. The margin and the slope limit
reduce to cubic inequalities after clearing positive denominators. -/
noncomputable section
namespace Five.Sharp18
open Tetra FourVertex Real
open Core16.Slide (K D L E)
set_option maxHeartbeats 7500000
set_option maxRecDepth 37000

def angle (g : ℝ) := 0.226-4.3*g
def threshold (g : ℝ) := 0.47634-9.8*g
def clip (d : ℝ) := min |d| 0.006

theorem tune {g : ℝ} (lo : 0≤g) (hi : g≤0.006) : Step (angle g) g (threshold g) := by
  have sq := sq_nonneg g
  have cb : 0≤g^3 := by positivity
  have both := mul_nonneg lo (sub_nonneg.mpr hi)
  have d : 0 < 1 + angle g ^2 := by positivity
  constructor
  all_goals try simp only [K,D,L,Core16.Slide.E,Core16.Slide.C,Core16.Slide.S,Ana12.d,Ana12.S]
  all_goals first
    | solve | unfold threshold;linarith only [hi]
    | field_simp
  all_goals unfold angle
  all_goals first
    | solve | linarith only [lo,hi,sq,cb,both]
    | unfold threshold;linarith only [lo,hi,sq,cb,both]

theorem bound (a b : ℝ) : Supports a b (threshold (clip (b-a))) :=
  ⟨_,_,tune (le_min (abs_nonneg _) (by norm_num)) (min_le_right _ _),min_le_left _ _⟩
#print axioms tune
#print axioms bound
end Five.Sharp18
