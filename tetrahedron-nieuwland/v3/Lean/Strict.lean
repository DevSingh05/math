import Proper
import Assemble
noncomputable section
namespace Tetra
open Real Module Metric
set_option maxHeartbeats 800000

theorem span_bound (P : I → Space) :
    ∃ d : ℝ, ∀ (f : Motion) (x y : Plane), x ∈ shadow P f → y ∈ shadow P f → dist x y ≤ d := by
  obtain ⟨d,hd⟩ := Metric.isBounded_iff.mp
    (((Set.finite_range P).isCompact_convexHull ℝ).isBounded)
  refine ⟨d,?_⟩
  rintro f _ _ ⟨_,⟨a,ha,rfl⟩,rfl⟩ ⟨_,⟨b,hb,rfl⟩,rfl⟩
  rw [dist_eq_norm, ← map_sub, Prod.norm_def]
  have h : ‖f a - f b‖ ≤ d := by rw [← dist_eq_norm, f.isometry.dist_eq]; exact hd ha hb
  exact max_le (((f a - f b).norm_apply_le 0).trans h) (((f a - f b).norm_apply_le 1).trans h)

theorem span_positive {P : I → Space} (ind : AffineIndependent ℝ P) :
    ∃ r : ℝ, 0 < r ∧ ∀ g : Motion, ∃ x y : Plane,
      x ∈ shadow P g ∧ y ∈ shadow P g ∧ dist x y = r := by
  obtain ⟨a,ha⟩ : (interior (body P)).Nonempty :=
    interior_convexHull_nonempty_iff_affineSpan_eq_top.mpr (full ind)
  obtain ⟨ε,pos,h⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp ha)
  let r := ε/2
  have hr : 0 < r := half_pos pos
  let b : Space := !₂[r,0,0]
  have bn : ‖b‖ = r := by
    rw [EuclideanSpace.norm_eq,Fin.sum_univ_three]
    simp [b,Real.norm_eq_abs,abs_of_pos hr,Real.sqrt_sq hr.le]
  have bproj : ‖proj b‖ = r := by
    change ‖(r,(0:ℝ))‖ = r
    simp [Prod.norm_def,abs_of_pos hr,hr.le]
  refine ⟨r,hr,?_⟩
  intro g
  have k : g a + b ∈ g '' body P := by
    apply Set.image_mono h
    rw [show g '' Metric.ball a ε = Metric.ball (g a) ε from g.toIsometryEquiv.image_ball a ε]
    rw [mem_ball, dist_eq_norm,add_sub_cancel_left,bn]
    exact half_lt_self pos
  refine ⟨proj (g a+b),proj (g a),⟨_,k,rfl⟩,
    ⟨_,⟨a,interior_subset ha,rfl⟩,rfl⟩,?_⟩
  rw [dist_eq_norm, ← map_sub,add_sub_cancel_left,bproj]

theorem bdd {P : I → Space} (ind : AffineIndependent ℝ P) :
    BddAbove {s | PassageAt P s} := by
  obtain ⟨d,h⟩ := span_bound P
  obtain ⟨r,p,w⟩ := span_positive ind
  refine ⟨d/r,?_⟩
  rintro s ⟨ps,f,g,t,_,_,hfit⟩
  obtain ⟨x,y,hx,hy,distxy⟩ := w g
  have m := h f _ _ (interior_subset (hfit x hx)) (interior_subset (hfit y hy))
  rw [dist_add_right,dist_smul₀,Real.norm_eq_abs,abs_of_pos ps,distxy] at m
  exact (le_div_iff₀ p).mpr m

theorem lower_from_weak {P : I → Space} (ind : AffineIndependent ℝ P)
    {s : ℝ} (ps : 0 < s) (weak : Weak P s) : s ≤ nieuwland P := by
  by_contra! small
  obtain ⟨r,pr,hr⟩ := exists_between (max_lt ps small)
  have mem := shrink ind weak (lt_of_le_of_lt (le_max_left _ _) pr) hr
  exact (not_le.mpr (lt_of_le_of_lt (le_max_right _ _) pr)) (le_csSup (bdd ind) mem)

theorem target_positive : 1 < goal := by
  have p : 1.732 < √3 := by
    nlinarith [Real.sqrt_nonneg 3,Real.sq_sqrt (show (0:ℝ) ≤ 3 by norm_num)]
  have q : √6 < 2.45 := by
    nlinarith [Real.sqrt_nonneg 6,Real.sq_sqrt (show (0:ℝ) ≤ 6 by norm_num)]
  unfold goal
  linarith

theorem from_cover (trees : ∀ c ∈ Far.roots, Far.Valid c) (P : I → Space)
    (ind : AffineIndependent ℝ P) :
    bound P ≤ nieuwland P ∧ ∀ r : ℝ, 0 < r → r < bound P → PassageAt P r := by
  obtain ⟨s,p,h,_⟩ := assemble trees P ind
  have pos := lt_of_lt_of_le (show 0 < goal by linarith [target_positive]) ((bound_ge ind).trans p)
  have w := weak_of_fit ind (e:=eucl P) (fun i j => rfl) h
  exact ⟨p.trans (lower_from_weak ind pos w),fun r pr h => shrink ind w pr (h.trans_le p)⟩

#print axioms from_cover
end Tetra
