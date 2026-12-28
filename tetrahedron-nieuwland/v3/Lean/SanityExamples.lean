import Lower
noncomputable section
namespace Tetra.Sanity
open Real
set_option maxHeartbeats 2000000

/-- Alternating corners of a cube. -/
def regular : I → Space :=
  ![!₂[1,1,1], !₂[1,-1,-1], !₂[-1,1,-1], !₂[-1,-1,1]]

/-- A right tetrahedron with shortest edge 1 and longest edge 5. -/
def right : I → Space :=
  ![!₂[0,0,0], !₂[3,0,0], !₂[0,4,0], !₂[0,0,1]]

theorem regular_independent : AffineIndependent ℝ regular := by
  rw [affineIndependent_iff_of_fintype]
  intro w h0 h
  rw [Finset.weightedVSub_eq_linear_combination _ h0, Fin.sum_univ_four] at h
  rw [Fin.sum_univ_four] at h0
  have x := congrArg (fun v : Space => v 0) h
  have y := congrArg (fun v : Space => v 1) h
  have z := congrArg (fun v : Space => v 2) h
  norm_num [regular] at x y z
  have a : w 0 = 0 := by linarith
  have b : w 1 = 0 := by linarith
  have c : w 2 = 0 := by linarith
  have d : w 3 = 0 := by linarith
  intro i
  fin_cases i
  · exact a
  · exact b
  · exact c
  · exact d

theorem right_independent : AffineIndependent ℝ right := by
  rw [affineIndependent_iff_of_fintype]
  intro w h0 h
  rw [Finset.weightedVSub_eq_linear_combination _ h0, Fin.sum_univ_four] at h
  rw [Fin.sum_univ_four] at h0
  have x := congrArg (fun v : Space => v 0) h
  have y := congrArg (fun v : Space => v 1) h
  have z := congrArg (fun v : Space => v 2) h
  norm_num [right] at x y z
  have a : w 0 = 0 := by linarith
  have b : w 1 = 0 := by linarith
  have c : w 2 = 0 := by linarith
  have d : w 3 = 0 := by linarith
  intro i
  fin_cases i
  · exact a
  · exact b
  · exact c
  · exact d

theorem regular_side {i j : I} (h : i ≠ j) : dist (regular i) (regular j) ^ 2 = 8 := by
  rw [EuclideanSpace.dist_sq_eq,Fin.sum_univ_three]
  fin_cases i <;> fin_cases j <;> norm_num [regular,Real.dist_eq] at *

theorem right_sides {i j : I} (h : i ≠ j) :
    1 ≤ dist (right i) (right j) ^ 2 ∧ dist (right i) (right j)^2 ≤ 25 := by
  rw [EuclideanSpace.dist_sq_eq,Fin.sum_univ_three]
  fin_cases i <;> fin_cases j <;> norm_num [right,Real.dist_eq] at *

theorem regular_lengths : shortest regular = √8 ∧ longest regular = √8 := by
  obtain ⟨i,j,n,h⟩ := min_real regular
  obtain ⟨k,l,m,g⟩ := max_real regular
  constructor
  · rw [← h,← regular_side n, Real.sqrt_sq dist_nonneg]
  · rw [← g,← regular_side m, Real.sqrt_sq dist_nonneg]

theorem right_lengths : shortest right = 1 ∧ longest right = 5 := by
  obtain ⟨i,j,n,h⟩ := min_real right
  obtain ⟨k,l,m,g⟩ := max_real right
  have hs : dist (right 0) (right 3) ^ 2 = 1 := by
    norm_num [EuclideanSpace.dist_sq_eq,Fin.sum_univ_three,right,Real.dist_eq]
  have hl : dist (right 1) (right 2) ^ 2 = 25 := by
    norm_num [EuclideanSpace.dist_sq_eq,Fin.sum_univ_three,right,Real.dist_eq]
  have hlb := (lengths_bound (P:=right) (by decide : (0:I) ≠ 3)).1
  have hub := (lengths_bound (P:=right) (by decide : (1:I) ≠ 2)).2
  have hm := (right_sides n).1
  have hM := (right_sides m).2
  rw [h] at hm
  rw [g] at hM
  have hh := (lengths_pos right_independent).1
  constructor
  · nlinarith only [hh,hlb,hs,hm]
  · nlinarith only [hub,hl,hM,show 0 ≤ dist (right 1) (right 2) from dist_nonneg]

theorem regular_bound : bound regular = goal := by
  unfold bound Spike.target
  rw [regular_lengths.1,regular_lengths.2,div_self (by positivity)]
  ring

theorem right_bound : bound right = goal + Spike.C*(4/5) := by
  unfold bound Spike.target
  rw [right_lengths.1,right_lengths.2]
  ring

theorem regular_pass : PassageAt regular (1.0146) := by
  apply straight_passage _ regular_independent _ (by norm_num)
  change (1.0146:ℝ) < bound regular
  rw [regular_bound]
  have p : 1.73205 < √3 := by
    nlinarith [Real.sqrt_nonneg 3,Real.sq_sqrt (show (0:ℝ) ≤ 3 by norm_num)]
  have q : √6 < 2.44949 := by
    nlinarith [Real.sqrt_nonneg 6,Real.sq_sqrt (show (0:ℝ) ≤ 6 by norm_num)]
  unfold goal; linarith

theorem right_pass : PassageAt right (goal + 1/5000) := by
  apply straight_passage _ right_independent _ (by linarith [target_positive])
  change goal + 1/5000 < bound right
  rw [right_bound]; linarith [Spike.precise]

theorem right_strict : goal < nieuwland right := by
  have h : bound right ≤ nieuwland right := stability right right_independent
  rw [right_bound] at h
  linarith [Spike.precise]

theorem reject_zero (P : I → Space) (s : ℝ) (h : s ≤ 0) : ¬ PassageAt P s :=
  fun k => (not_lt_of_ge h) k.1

theorem reject_collapsed (s : ℝ) : ¬ PassageAt (fun _ => 0) s := by
  rintro ⟨_,f,g,t,_,_,h⟩
  have empty : interior (shadow (fun _ => 0) f) = ∅ := by
    rw [shadow_hull,Set.range_const,convexHull_singleton,interior_singleton]
  have mem : proj (g 0) ∈ shadow (fun _ => 0) g := by
    rw [shadow_hull,Set.range_const,convexHull_singleton]
    exact Set.mem_singleton _
  have bad := h _ mem
  rw [empty] at bad
  exact bad

#print axioms regular_pass
#print axioms right_pass
#print axioms right_strict
#print axioms reject_collapsed
end Tetra.Sanity
