import Center24Triple
/-! A rational near-attainment witness for this restricted question. -/
noncomputable section
namespace Five.Center24
open Tetra FourVertex Real Tetra.Expansion Oblique14
open scoped RealInnerProductSpace
set_option maxHeartbeats 9700000
set_option maxRecDepth 45000

def exampleP : Solid := family 0.5 0.8660254 0.5 0.288675135 0.64525335 0.5 0.288675135 0.64525335
def R : Space := !₂[456406187014/999998960266,-837089688672/999998960266,301615924824/999998960266]
def S : Space := !₂[-790518846888/999998960266,-537068819584/999998960266,-294338166534/999998960266]

theorem witness : Center23.projected exampleP 0 1 2 1.006566 := by
  refine ⟨F,Y,R,S,?_,?_,(0.49999995,0.86602479),?_⟩
  · norm_num only [Ortho2,F,Y,Five.triple];norm_num
  · norm_num only [Ortho2,R,S,Five.triple];norm_num
  let H := fun i => shot F Y (exampleP i)
  let K := Center23.reduced exampleP F Y 0 1 2
  have g : Convex ℝ K := convex_convexHull ℝ _
  have m : H 0∈K := subset_convexHull ℝ _ (.inl rfl)
  have n : H 1∈K := subset_convexHull ℝ _ (.inr (.inl rfl))
  have q : H 2∈K := subset_convexHull ℝ _ (.inr (.inr rfl))
  intro i
  apply Five.triangle g _ _ _ m n q
  all_goals fin_cases i <;>norm_num [H,exampleP,F,Y,R,S,area,shot,Shadow9.dot,family]

theorem bracket : Center23.projected exampleP 0 1 2 1.006566 ∧
    ∀ s, Center23.projected exampleP 0 1 2 s → s<1.007 := by
  refine ⟨witness,fun _ z => equatorial ?_ z⟩
  constructor <;>norm_num [Passage17.dev,Trial16.deviation]
#print axioms bracket
end Five.Center24
