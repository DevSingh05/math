import BumpPass
noncomputable section
namespace Five.Bump
open Tetra FourVertex Roof
open scoped RealInnerProductSpace
set_option maxHeartbeats 3000000

theorem uniform_lower {K : Set Space}
    (small : body Sanity.regular ⊆ K) (high : K ⊆ hull body5) :
    goal ≤ number K ∧ ∀ r, 0 < r → r < goal → passes K r := by
  rw [←inner_eq] at small
  have low := small
  have full : (interior (hull innerTet)).Nonempty := by
    rw [inner_eq]
    exact interior_convexHull_nonempty_iff_affineSpan_eq_top.mpr (Tetra.full Sanity.regular_independent)
  have ps : 0 < goal := zero_lt_one.trans target_positive
  have h := axes.1
  have k := axes.2
  have f := witness
  obtain ⟨H,hH,eq⟩ := frame h
  obtain ⟨G,hG,eq'⟩ := frame k
  have host := plane_hull innerTet H a b eq
  let m : Space →ᵃ[ℝ] Plane :=
    (goal • (proj.comp G.toLinearMap)).toAffineMap + AffineMap.const ℝ Space t
  have incl : hull body5 ⊆ m ⁻¹' panel innerTet a b := by
    refine convexHull_min ?_ (Convex.affine_preimage m (convex_convexHull ℝ _))
    rintro _ ⟨i,rfl⟩
    change goal • xy (G (body5 i))+t ∈ panel innerTet a b
    rw [eq']; exact f i
  have inh : (interior (panel innerTet a b)).Nonempty := by
    rw [← host]
    let L := (proj.comp H.toLinearMap)
    have op : IsOpenMap L := by
      apply (LinearMap.toContinuousLinearMap L).isOpenMap
      rintro ⟨x,y⟩
      refine ⟨H.symm !₂[x,y,0],?_⟩
      change proj (H (H.symm _)) = _
      rw [H.apply_symm_apply]; rfl
    obtain ⟨p,hp⟩ := full
    exact ⟨_,op.image_interior_subset _ ⟨_,hp,rfl⟩⟩
  obtain ⟨p,hp⟩ := inh
  have smaller (r : ℝ) (pr : 0 < r) (rs : r < goal) : passes K r := by
    refine ⟨pr,H,G,(r/goal) • t + (1-r/goal) • p,hH,hG,?_⟩
    rintro _ ⟨x,hx,rfl⟩
    apply interior_mono (Set.image_mono low)
    rw [host]
    have mem : goal • xy (G x)+t ∈ panel innerTet a b := incl (high hx)
    have w := (convex_convexHull ℝ _).combo_self_interior_mem_interior mem hp
      (div_pos pr ps).le (sub_pos.mpr ((div_lt_one ps).mpr rs)) (by ring)
    rw [smul_add,smul_smul,div_mul_cancel₀ _ ps.ne',add_assoc] at w
    exact w
  refine ⟨?_,smaller⟩
  by_contra! too_small
  obtain ⟨r,p0,pr⟩ := exists_between (max_lt ps too_small)
  have w := smaller r (lt_of_le_of_lt (le_max_left _ _) p0) pr
  exact (not_le.mpr (lt_of_le_of_lt (le_max_right _ _) p0)) (le_csSup (bounded high (full.mono (interior_mono low))) w)



#print axioms uniform_lower
end Five.Bump
