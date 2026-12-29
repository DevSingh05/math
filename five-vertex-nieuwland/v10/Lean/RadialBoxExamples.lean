import RadialBox
/-! A pair of difficult samples retained in the previous search.
Each success includes every rounded shape within the indicated block. -/
namespace Five.RadialBox
open Box7 Box7.Pack Cells Stress
set_option maxHeartbeats 10000000
set_option maxRecDepth 43000

theorem fixed : test 1000000000000 (block fixedQ 18482703) labeling := by decide +kernel
theorem free : test 1000000000000 (block freeQ 15019023) labeling := by decide +kernel

theorem controls :
    ¬ test 1000000000000 (block fixedQ 18482704) labeling ∧
    ¬ test 1000000000000 (block freeQ 15019024) labeling := by decide +kernel

theorem retained {q : Node} {P : Solid}
    (h : InBox q (block fixedQ 18482703) ∨ InBox q (block freeQ 15019023))
    (d : dist (geom (grid 1000000000000 q)) P < 0.87/(1000000000000:ℝ)) : rigid P := by
  rcases h with a|a
  · exact sound_any a fixed d
  · exact sound_any a free d
#print axioms retained
#print axioms controls
end Five.RadialBox
