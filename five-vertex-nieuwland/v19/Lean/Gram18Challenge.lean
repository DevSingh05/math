import Gram18Sector
/-! Two exact tests in the same prism. Changing the order of
projected sides between a center and a corner defeats a center test. -/
noncomputable section
namespace Five.Gram18.Example
open Grid16
set_option maxHeartbeats 5800000
set_option maxRecDepth 34000

def prism : Index 256 := ![35,106,169,114,41]

theorem same_cell :
    (cell prism).contains (71/512) (213/512) (1328/512) (-432/512) (664/512) ∧
    (cell prism).contains (70/512) (212/512) (1312/512) (-416/512) (672/512) := by
  norm_num [prism,cell,Cell.contains,bin,I.has]

theorem center : wins (71/512) (213/512) (1328/512) (-432/512) (664/512) := by
  refine ⟨Equiv.swap 0 1,?_⟩
  norm_num [qualifies,edge,dot,length2,trial,extra,Fin.sum_univ_three,Equiv.swap_apply_def]

theorem corner : ¬wins (70/512) (212/512) (1312/512) (-416/512) (672/512) := by
  intro ok
  obtain ⟨i,j,l,g⟩ := reversal ok
  fin_cases i <;> fin_cases j <;> norm_num [edge] at l
  all_goals norm_num [image,edge,dot,length2] at g
#print axioms same_cell
#print axioms center
#print axioms corner
end Five.Gram18.Example
