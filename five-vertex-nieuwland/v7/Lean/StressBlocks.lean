import PackFit
import StressRegions

namespace Five.Stress
open Five.Box7
set_option maxHeartbeats 10000000
set_option maxRecDepth 38000

def block (q : Pack.Node) (k : ℤ) : Pack.Box :=
  ⟨fun i => q i - k,fun i => q i + k⟩

def fixedTile : RCard :=
  {fixedCard with offset := (1931424737971994/10000000000000000,-6380946890086119/10000000000000000)}

theorem fixed_region :
    Pack.fit 1000000000000 (block fixedQ 5229) (1.00722384:ℚ) fixedTile := by
  decide +kernel
#print axioms fixed_region

def freeTile : RCard :=
  {freeCard with offset := (-4507060429900875/10000000000000000,-3163312731321938/10000000000000000)}

theorem free_region :
    Pack.fit 1000000000000 (block freeQ 8867) (1.00722384:ℚ) freeTile := by
  decide +kernel
#print axioms free_region

theorem enclosed {q : Pack.Node} (h : Pack.InBox q (block fixedQ 5229) ∨
    Pack.InBox q (block freeQ 8867)) :
    Witness (Cells.geom (Cells.grid 1000000000000 q)) ((1.00722384:ℚ):ℝ) := by
  rcases h with l|r
  · exact of_card (Pack.fit_sound l fixed_region)
  · exact of_card (Pack.fit_sound r free_region)

/-- Negative controls for the same poses and the same interval checker.
Losing the certificate does not disprove passage. -/
theorem one_step :
    ¬ Pack.fit 1000000000000 (block fixedQ 5230) (1.00722384:ℚ) fixedTile ∧
    ¬ Pack.fit 1000000000000 (block freeQ 8868) (1.00722384:ℚ) freeTile := by
  decide +kernel

#print axioms enclosed
#print axioms one_step
end Five.Stress
