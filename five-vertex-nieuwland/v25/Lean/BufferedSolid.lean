import BufferedRecord
/-! Nondegeneracy throughout the entire box, with no fixed vertices. -/
noncomputable section
namespace Five.BufferedRecord
open Tetra FourVertex Halo
set_option maxHeartbeats 8000000
set_option maxRecDepth 38000
variable {Q : Solid}
theorem full (h : neighborhood (center q) Q (3/100000)) : Meter.Full Q := by
  let f : Tetra.I → Vertex := ![0,1,2,3]
  let P : Tetra.I → Space := Q ∘ f
  have ind : AffineIndependent ℝ P := by
    rw [affineIndependent_iff_of_fintype]
    intro w a k
    rw [Finset.weightedVSub_eq_linear_combination _ a,Fin.sum_univ_four] at k
    rw [Fin.sum_univ_four] at a
    obtain ⟨i,_,big⟩ := Finset.exists_max_image Finset.univ (fun i => |w i|) Finset.univ_nonempty
    let M := |w i|
    have d (j : Tetra.I) (t : Fin 3) :
        |w j*(P j t-center q (f j) t)|≤ M*(3/100000) := by
      rw [abs_mul]
      exact mul_le_mul (big j (Finset.mem_univ _)) (h (f j) t) (abs_nonneg _) (abs_nonneg _)
    have bound (t : Fin 3) :
        |w 0*center q 0 t+w 1*center q 1 t+w 2*center q 2 t+w 3*center q 3 t|≤M/5000 := by
      have e := congrArg (fun y : Space => y t) k
      have j0 := abs_le.mp (d 0 t)
      have j1 := abs_le.mp (d 1 t)
      have j2 := abs_le.mp (d 2 t)
      have j3 := abs_le.mp (d 3 t)
      simp [P,f] at j0 j1 j2 j3 e
      rw [abs_le]
      constructor <;> linarith only [j0,j1,j2,j3,e,show 0≤M from abs_nonneg _]
    have x := abs_le.mp (bound 0)
    have y := abs_le.mp (bound 1)
    have z := abs_le.mp (bound 2)
    norm_num [center,q,Cells.geom,Cells.data,Cells.grid] at x y z
    have b (j : Tetra.I) : |w j| ≤ M/4 := by
      rw [abs_le]
      fin_cases j <;> constructor <;> simp <;> linarith only [x,y,z,a,show 0≤M from abs_nonneg _]
    have eq : M=0 := by
      have v : M≤M/4 := b i
      linarith only [v,show 0≤M from abs_nonneg _]
    intro j
    have n := b j
    rw [eq,zero_div] at n
    simpa using n
  apply interior_convexHull_nonempty_iff_affineSpan_eq_top.mpr
  exact top_unique ((Tetra.full ind).ge.trans (affineSpan_mono ℝ (Set.range_comp_subset_range _ _)))
#print axioms full
end Five.BufferedRecord
