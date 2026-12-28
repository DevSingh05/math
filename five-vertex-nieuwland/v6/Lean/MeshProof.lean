import MeshTable
import MeshBridge

namespace Five.Mesh
open FourVertex PassageFive
set_option maxHeartbeats 2500000
set_option maxRecDepth 16000

/-- Every listed denominator-five point, including arbitrary affine ties. -/
theorem strong : ∀ q ∈ nodes, 1.2 < number (hull (Cells.geom (Cells.grid 5 (unshape q)))) ∧
    passes (hull (Cells.geom (Cells.grid 5 (unshape q)))) 1.2 := by
  intro q t
  rw [←matching,List.mem_map] at t
  obtain ⟨p,h,rfl⟩ := t
  exact transfer p (all_valid p h)

theorem passed : ∀ q ∈ nodes, cutoff < number (hull (Cells.geom (Cells.grid 5 (unshape q)))) ∧
    passes (hull (Cells.geom (Cells.grid 5 (unshape q)))) cutoff := by
  intro q t
  obtain ⟨a,b⟩ := strong q t
  have h : cutoff < 1.2 := by norm_num [cutoff]
  exact ⟨h.trans a,Five.Uniform.smaller (by norm_num [cutoff]) h b⟩
#print axioms strong
#print axioms passed
end Five.Mesh
