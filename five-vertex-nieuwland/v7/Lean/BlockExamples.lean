import StressBlocks
import BlockTree

/-! Local applications of the interval and continuous tests.
Coordinates in the integer blocks are not counted up to similarity. -/
namespace Five.Stress
open Box7 Tetra FourVertex Cells Meter
set_option maxHeartbeats 9000000
set_option maxRecDepth 43000

def central : Pack.Node := ![4350000,3892229,4350000,-1946114,3370769,4350000,-1946114,-3370769]
def labeling : Equiv.Perm Vertex :=
  ⟨![2,3,4,0,1],![3,4,0,1,2],by intro i;fin_cases i <;>rfl,
    by intro i;fin_cases i <;>rfl⟩
theorem central_ok : Pack.near 8700000 (block central 80) labeling := by decide +kernel
theorem control : ¬Pack.near 8700000 (block central 800) labeling := by decide +kernel

theorem central_nodes {q : Pack.Node} (h : Pack.InBox q (block central 80)) :
    localQ 8700000 q := Pack.near_sound h central_ok

theorem central_region {q : Pack.Node} (h : Pack.InBox q (block central 80))
    {W : Solid} (d : dist (geom (grid 8700000 q)) W < 0.0000001) : rigid W :=
  ring_stable _ _ d (localQ_to (central_nodes h))

theorem cubes {q : Pack.Node} (h : q = fixedQ ∨ q = freeQ) {x : Cells.E}
    (u : ∀ i, |x i - grid 1000000000000 q i| ≤ 0.00000000369) :
    Full (geom x) ∧ Origin.scale < number (hull (geom x)) := by
  apply regions h
  apply (dist_pi_le_iff (by norm_num : (0:ℝ) ≤ 0.0000000064)).mpr
  intro i
  have d (j : Fin 3) : |geom x i j-site q i j| ≤ 0.00000000369 := by
    norm_num at u
    fin_cases i <;> fin_cases j <;> norm_num [site,geom,data] <;> exact u _
  have v (j : Fin 3) : dist (geom x i j) (site q i j)^2 ≤ (0.00000000369:ℝ)^2 := by
    rw [Real.dist_eq]
    exact pow_le_pow_left₀ (abs_nonneg _) (d j) _
  apply le_of_sq_le_sq _ (by norm_num)
  rw [EuclideanSpace.dist_sq_eq,Fin.sum_univ_three]
  linarith only [v 0,v 1,v 2]

#print axioms central_ok
#print axioms control
#print axioms central_region
#print axioms cubes
end Five.Stress
