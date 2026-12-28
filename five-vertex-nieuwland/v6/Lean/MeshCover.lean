import MeshProof
import MeshBall
import MeshRadius

/-! A kernel-checked covering of the entire reduced mesh at denominator five
and an explicit neighborhood of every node in the larger test set. -/
noncomputable section
namespace Five.Mesh
open Tetra FourVertex Meter Cells Passage5
set_option maxHeartbeats 4000000
set_option maxRecDepth 35000

theorem covered {z : Fin 8 → ℤ} (hz : allowed 5 z) : shape z ∈ nodes := by
  rw [← exact_list]
  exact mem_all hz.1 (necessary hz)

theorem whole_grid {z : Fin 8 → ℤ} (hz : allowed 5 z) :
    1.2 < number (hull (geom (grid 5 z))) ∧ passes (hull (geom (grid 5 z))) 1.2 := by
  have h := strong _ (covered hz)
  rw [inverse] at h
  exact h

theorem safe_five : safe 5 Origin.scale := by
  intro z hz _
  exact ((below_cutoff.trans (by norm_num [PassageFive.cutoff] : PassageFive.cutoff < 1.2)).trans
    (whole_grid hz).1).le

theorem neighborhood {s : Shape} (h : s ∈ nodes) {x : Cells.E}
    (near : ∀ i, |x i - grid 5 (unshape s) i| ≤ 1/900) :
    Full (geom x) ∧ 1.0073 < number (hull (geom x)) ∧ passes (hull (geom x)) 1.0073 := by
  obtain ⟨c,b⟩ := center_large (z:=unshape s) (nodeConditions s h)
  exact tube b (strong s h).1 (chart_distance near)

theorem away {x : Cells.E} (bad : number (hull (geom x)) < Origin.scale) :
    ∀ s ∈ nodes, ∃ i, 1/900 < |x i - grid 5 (unshape s) i| := by
  intro s h
  by_contra! near
  exact (neighborhood h near).2.1.not_ge (bad.trans
    (below_cutoff.trans (by norm_num [PassageFive.cutoff] : PassageFive.cutoff < 1.0073))).le

#print axioms whole_grid
#print axioms safe_five
#print axioms neighborhood
#print axioms away
end Five.Mesh
