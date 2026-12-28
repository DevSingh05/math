import Variance
import Reference
import Strict
noncomputable section
namespace Tetra
open Real Matrix Upper
set_option maxHeartbeats 4000000

theorem uniform_moment {x y z : Row} (h : View (regularEdges 8) x y z)
    (a b : ℝ) :
    variance (fun i => a*x i+b*y i) = 16*(a^2+b^2) := by
  have ortho := (mem_orthogonalGroup_iff _ _).mp (orthogonal h)
  have hx := congrArg (fun m : Rot => m 0 0) ortho
  have hy := congrArg (fun m : Rot => m 1 1) ortho
  have hxy := congrArg (fun m : Rot => m 0 1) ortho
  norm_num [Matrix.mul_apply, Fin.sum_univ_three, Matrix.one_apply, frame, coeff] at hx hy hxy
  simp only [variance,Fin.sum_univ_four]
  linarith only [congrArg (fun t => t*a^2) hx,congrArg (fun t => t*b^2) hy,
    congrArg (fun t => t*(a*b)) hxy]

theorem goal_square : goal^2 = 18-12*√2 := by
  have h3 := Real.sq_sqrt (show (0:ℝ) ≤ 3 by norm_num)
  have h6 := Real.sq_sqrt (show (0:ℝ) ≤ 6 by norm_num)
  have h36 : √3*√6 = 3*√2 := by
    rw [← Real.sqrt_mul (by norm_num : (0:ℝ) ≤ 3)]
    nlinarith [Real.sq_sqrt (show (0:ℝ) ≤ 3*6 by norm_num),
      Real.sq_sqrt (show (0:ℝ) ≤ 2 by norm_num),Real.sqrt_nonneg (3*6),Real.sqrt_nonneg 2]
  unfold goal; nlinarith

theorem growth_of_fit {s : ℝ} (h : Fits unitEdges s) (gt : goal < s) :
    ∃ W u v, stochastic W ∧ grows W u v := by
  obtain ⟨x,y,z,u,v,w,host,plug,incl⟩ := (fit_iff (by norm_num : (0:ℝ)<8) s).mpr h
  unfold Inside at incl
  choose W hw using incl
  refine ⟨W,x,y,fun i => (hw i).1,?_⟩
  intro a b nz
  dsimp only
  have eq : mv W (fun i => a*x i+b*y i) = fun i => (a*s)*u i+(b*s)*v i := by
    funext i
    unfold mv
    simp_rw [mul_add, mul_left_comm (W i _) a, mul_left_comm (W i _) b, Finset.sum_add_distrib,
      ← Finset.mul_sum,(hw i).2.1,(hw i).2.2]
    ring
  rw [eq,uniform_moment host,uniform_moment plug,← goal_square]
  have ss := (sq_lt_sq₀ (by linarith [target_positive] : 0 ≤ goal)
    (by linarith [target_positive] : 0 ≤ s)).mpr gt
  have ab : 0 < a^2+b^2 := by
    rcases nz with ha|hb
    · exact add_pos_of_pos_of_nonneg (sq_pos_of_ne_zero ha) (sq_nonneg _)
    · exact add_pos_of_nonneg_of_pos (sq_nonneg _) (sq_pos_of_ne_zero hb)
  linarith only [mul_lt_mul_of_pos_right ss ab]

theorem in_shadow_weights {P : I → Space} {f : Motion} {w : Plane}
    (h : w ∈ shadow P f) :
    ∃ a : Row, Bary a ∧ ∑ i, a i • proj (f (P i)) = w := by
  rw [shadow_hull,convexHull_range_eq_exists_affineCombination] at h
  obtain ⟨s,x,px,sx,comb⟩ := h
  rw [Finset.affineCombination_eq_linear_combination _ _ _ sx] at comb
  refine ⟨fun i => if i ∈ s then x i else 0,⟨?_,?_⟩,?_⟩
  · intro i; dsimp only; split <;> first | exact px _ (by assumption) | exact le_rfl
  · simpa [← Finset.sum_filter] using sx
  · simp only [ite_smul,zero_smul,← Finset.sum_filter, Finset.filter_mem_eq_inter,
      Finset.univ_inter]
    exact comb

theorem view_motion (P : I → Space) (f : Motion) (a b : ℝ) :
    View (eucl P) (fun i => f (P i) 0 + a) (fun i => f (P i) 1 + b)
      (fun i => f (P i) 2) := by
  intro i j
  have h := EuclideanSpace.dist_sq_eq (f (P i)) (f (P j))
  rw [f.isometry.dist_eq,Fin.sum_univ_three] at h
  simp only [Real.dist_eq,sq_abs] at h
  dsimp only [eucl]
  rw [h]
  ring

theorem fit_of_passage {P : I → Space} {s : ℝ} (h : PassageAt P s) : Fits (eucl P) s := by
  obtain ⟨_,f,g,t,_,_,inside⟩ := h
  refine ⟨_,_,_,_,_,_,view_motion P f (-t.1) (-t.2),view_motion P g 0 0,?_⟩
  intro i
  have mem : proj (g (P i)) ∈ shadow P g := by
    rw [shadow_hull]
    exact subset_convexHull ℝ _ (Set.mem_range_self i)
  obtain ⟨a,ba,eq⟩ := in_shadow_weights (interior_subset (inside _ mem))
  have e1 := congrArg Prod.fst eq
  have e2 := congrArg Prod.snd eq
  simp only [Prod.fst_sum,Prod.snd_sum,Prod.fst_add,Prod.snd_add,Prod.smul_fst,Prod.smul_snd,
    smul_eq_mul] at e1 e2
  refine ⟨a,ba,?_,?_⟩
  · change (∑ j,a j*((proj (f (P j))).1 + -t.1)) = s*((proj (g (P i))).1+0)
    simp only [mul_add, Finset.sum_add_distrib, ← Finset.sum_mul,ba.2,e1]
    ring
  · change (∑ j,a j*((proj (f (P j))).2 + -t.2)) = s*((proj (g (P i))).2+0)
    simp only [mul_add, Finset.sum_add_distrib, ← Finset.sum_mul,ba.2,e2]
    ring
end Tetra
