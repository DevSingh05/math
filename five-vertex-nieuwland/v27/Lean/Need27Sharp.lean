import Need27Geometry
/-! The width bound at the barycenter is exact. The scaled moving
shadow already fits the upper half of the quadrilateral. -/
noncomputable section
namespace Five.Need27
open Tetra FourVertex Tetra.Expansion Real Oblique14
set_option maxHeartbeats 3800000
set_option maxRecDepth 32000

theorem sharp : IsGreatest {s | Need26.fits (solid center) A B C D s}
    (99157000/99647157) := by
  refine ⟨⟨0,?_⟩,fun _ f => cap f⟩
  intro i
  let H := fun k => shot A B (solid center k)
  let p := (99157000/99647157:ℝ) • shot C D (solid center i) + (0:Plane)
  have b (k : Vertex) : H k ∈ panel (solid center) A B :=
    subset_convexHull ℝ _ (Set.mem_range_self k)
  have test : 0 < area (H 0) (H 1) (H 4) ∧ 0 ≤ area (H 0) (H 1) p ∧
      0 ≤ area (H 1) (H 4) p ∧ 0 ≤ area (H 4) (H 0) p := by
    fin_cases i <;> norm_num [H,p,area,A,B,C,D,solid,center,Need26.point,family,shot,Shadow9.dot]
  exact Five.triangle (convex_convexHull ℝ _) _ _ _ (b 0) (b 1) (b 4) p
    test.1 test.2.1 test.2.2.1 test.2.2.2
#print axioms sharp
end Five.Need27
