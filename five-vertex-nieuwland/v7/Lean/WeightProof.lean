import WeightLocal
import WeightChecks
namespace Passage5
open Five Five.Eight FourVertex Nieuwland.Other.LowestNuTriangularBipyramid
set_option maxRecDepth 16000
set_option maxHeartbeats 1800000

theorem expanded_gain (X : Coord) (h : ‖X‖ ≤ 0.0006) :
    Origin.scale + ‖X‖/100000 ≤ number (hull (shape theta X)) :=
  Weighted.expanded Origin.verified Weighted.checks X h

theorem expanded_strict (X : Coord) (ne : X ≠ 0) (h : ‖X‖ ≤ 0.0006) :
    Origin.scale < number (hull (shape theta X)) :=
  lt_of_lt_of_le (lt_add_of_pos_right _ (div_pos (norm_pos_iff.mpr ne) (by norm_num)))
    (expanded_gain X h)

#print axioms expanded_gain
#print axioms expanded_strict
end Passage5
