import MeshExact
noncomputable section
namespace Five.Mesh
open Cells Tetra FourVertex Meter Metric
set_option maxHeartbeats 3200000
set_option maxRecDepth 30000

theorem nodeConditions (s : Shape) (hs : s ∈ nodes) :
    conditions s.1 s.2.1 s.2.2.1 s.2.2.2 := by
  rw [← exact_list] at hs
  obtain ⟨a,ha,u⟩ := List.mem_flatMap.mp hs
  obtain ⟨h,hh,w⟩ := List.mem_flatMap.mp u
  obtain ⟨p,hp,v⟩ := List.mem_flatMap.mp w
  obtain ⟨q,hq,rfl⟩ := List.mem_map.mp v
  have l : 0 < a := by simp [pos] at ha; omega
  have m : 0 < h := by simp [pos] at hh; omega
  obtain ⟨k,d⟩ := List.mem_filter.mp hq
  exact ⟨l,m,of_decide_eq_true (List.mem_filter.mp hp).2,
    of_decide_eq_true (List.mem_filter.mp k).2,of_decide_eq_true d⟩

theorem chart_distance {x y : Cells.E} (e : ∀ i, |x i - y i| ≤ 1/900) :
    dist (geom x) (geom y) < 0.087*(1/45:ℝ) := by
  apply (dist_pi_lt_iff (by norm_num : 0 < 0.087*(1/45:ℝ))).mpr
  intro i
  have d (j : Fin 3) : |geom x i j-geom y i j| ≤ 1/900 := by
    fin_cases i <;> fin_cases j <;> norm_num [geom,data] <;> exact e _
  have b (j : Fin 3) : dist (geom x i j) (geom y i j)^2 ≤ (1/900:ℝ)^2 := by
    rw [Real.dist_eq]
    exact pow_le_pow_left₀ (abs_nonneg _) (d j) _
  apply lt_of_pow_lt_pow_left₀ 2 (by norm_num)
  rw [EuclideanSpace.dist_sq_eq,Fin.sum_univ_three]
  linarith only [b 0,b 1,b 2]

theorem tube {P Q : Solid} {c : Space}
    (b : closedBall c (1/45:ℝ) ⊆ hull P)
    (l : 1.2 < number (hull P)) (d : dist Q P < 0.087*(1/45:ℝ)) :
    Full Q ∧ 1.0073 < number (hull Q) ∧ passes (hull Q) 1.0073 := by
  have f : Full P := ⟨c,mem_interior_iff_mem_nhds.mpr (Filter.mem_of_superset
    (closedBall_mem_nhds c (by norm_num : (0:ℝ)<1/45)) b)⟩
  obtain ⟨j,k⟩ := Bracket.persist (by norm_num : (0:ℝ) < 0.087) (by norm_num)
    (ball_subset_closedBall.trans b) d
  have g := Bracket.inflate (by norm_num : (0:ℝ) < 1-0.087) f j
  have u := Bracket.nested f (by norm_num) (by norm_num) j k
    (by norm_num : (0:ℝ) < 1.0074) (by linarith only [l])
  have w : 1.0074 ≤ number (hull Q) := le_csSup (bdd g) u
  have ok : 1.0073 < number (hull Q) := by linarith only [w]
  exact ⟨g,ok,Uniform.passes_below g (by norm_num) ok⟩

#print axioms nodeConditions
#print axioms chart_distance
#print axioms tube
end Five.Mesh
