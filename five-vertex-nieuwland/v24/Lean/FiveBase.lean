import Hervay
/-! An explicit projected-hull certificate for a finite set in real Euclidean
three-space. The conclusion is a lower bound for the same strict-fit supremum
as in the four-vertex comparison. -/

noncomputable section
namespace Five
open Tetra FourVertex Tetra.Expansion Real Metric
open scoped RealInnerProductSpace

abbrev Vertex := Fin 5
abbrev Solid := Vertex → Space
def hull (P : Solid) := convexHull ℝ (Set.range P)
def shot (a b p : Space) : Plane := (⟪a,p⟫,⟪b,p⟫)
def panel (P : Solid) (a b : Space) := convexHull ℝ (Set.range (fun i => shot a b (P i)))

theorem corner {P : Solid} {a b : Space} (i : Vertex) : shot a b (P i) ∈ panel P a b :=
  subset_convexHull ℝ _ (Set.mem_range_self i)

theorem frame {a b : Space} (h : Ortho2 a b) :
    ∃ R : Rotation, LinearMap.det R.toLinearMap = 1 ∧ ∀ p, xy (R p) = shot a b p := by
  obtain ⟨B,f,g⟩ := Tetra.Expansion.extend h
  obtain ⟨F,p,e⟩ := properize B.repr.toAffineIsometryEquiv
  refine ⟨F.linearIsometryEquiv,unit_det _ p,?_⟩
  intro x
  have z : proj (F 0) = 0 := by
    rw [e]; change proj (B.repr 0) = _; simp
  have r := decompose F x
  rw [z,add_zero,e] at r
  rw [← r]
  change ((B.repr x) 0,(B.repr x) 1) = _
  rw [B.repr_apply_apply,B.repr_apply_apply,f,g]
  rfl

theorem plane_hull (P : Solid) (R : Rotation) (a b : Space)
    (eq : ∀ p, xy (R p) = shot a b p) :
    (fun x => xy (R x)) '' hull P = panel P a b := by
  let L := proj.comp R.toLinearMap
  change L '' (convexHull ℝ (Set.range P)) = _
  rw [L.image_convexHull, ← Set.range_comp]
  have h : L ∘ P = fun i => shot a b (P i) := funext (fun i => eq _)
  rw [h]; rfl

theorem bdd {P : Solid} (full : (interior (hull P)).Nonempty) :
    BddAbove {s | passes (hull P) s} := by
  obtain ⟨d,hd⟩ := Metric.isBounded_iff.mp
    (((Set.finite_range P).isCompact_convexHull ℝ).isBounded)
  obtain ⟨a,ha⟩ := full
  obtain ⟨ε,e,h⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp ha)
  let r := ε/2
  have hr : 0 < r := half_pos e
  let v : Space := !₂[r,0,0]
  have vnorm : ‖v‖ = r := by
    rw [EuclideanSpace.norm_eq,Fin.sum_univ_three]
    simp [v,Real.norm_eq_abs,abs_of_pos hr,Real.sqrt_sq hr.le]
  have w : ‖proj v‖ = r := by
    change ‖(r,(0:ℝ))‖ = r
    simp [Prod.norm_def,abs_of_pos hr,hr.le]
  refine ⟨d/r,?_⟩
  rintro s ⟨ps,H,G,t,_,_,fit⟩
  have k : G a + v ∈ G '' hull P := by
    apply Set.image_mono h
    rw [show G '' Metric.ball a ε = Metric.ball (G a) ε from G.toIsometryEquiv.image_ball a ε]
    rw [mem_ball, dist_eq_norm,add_sub_cancel_left,vnorm]
    exact half_lt_self e
  obtain ⟨z,hz,ez⟩ := k
  obtain ⟨x,hx,ex⟩ := interior_subset (fit ⟨z,hz,rfl⟩)
  obtain ⟨y,hy,ey⟩ := interior_subset (fit ⟨a,interior_subset ha,rfl⟩)
  change proj (H x)=s • proj (G z)+t at ex
  change proj (H y)=s • proj (G a)+t at ey
  have step : dist (proj (H x)) (proj (H y)) ≤ d := by
    rw [dist_eq_norm, ← map_sub, Prod.norm_def]
    have hh : ‖H x-H y‖ ≤ d := by rw [← dist_eq_norm,H.isometry.dist_eq]; exact hd hx hy
    exact max_le (((H x-H y).norm_apply_le 0).trans hh) (((H x-H y).norm_apply_le 1).trans hh)
  rw [ex,ey,dist_add_right,dist_smul₀,Real.norm_eq_abs,abs_of_pos ps,ez,dist_eq_norm,← map_sub,
    add_sub_cancel_left,w] at step
  exact (le_div_iff₀ hr).mpr step

def Witness (P : Solid) (s : ℝ) : Prop :=
  ∃ (a b c d : Space) (t : Plane), Ortho2 a b ∧ Ortho2 c d ∧
    ∀ i, s • shot c d (P i)+t ∈ panel P a b

theorem lower {P : Solid} (full : (interior (hull P)).Nonempty)
    {s : ℝ} (ps : 0 < s) (cert : Witness P s) : s ≤ number (hull P) := by
  obtain ⟨a,b,c,d,t,h,k,f⟩ := cert
  obtain ⟨H,hH,eq⟩ := frame h
  obtain ⟨G,hG,eq'⟩ := frame k
  have host := plane_hull P H a b eq
  let m : Space →ᵃ[ℝ] Plane :=
    (s • (proj.comp G.toLinearMap)).toAffineMap + AffineMap.const ℝ Space t
  have incl : hull P ⊆ m ⁻¹' panel P a b := by
    refine convexHull_min ?_ (Convex.affine_preimage m (convex_convexHull ℝ _))
    rintro _ ⟨i,rfl⟩
    change s • xy (G (P i))+t ∈ panel P a b
    rw [eq']; exact f i
  have inh : (interior (panel P a b)).Nonempty := by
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
  have smaller (r : ℝ) (pr : 0 < r) (rs : r < s) : passes (hull P) r := by
    refine ⟨pr,H,G,(r/s) • t + (1-r/s) • p,hH,hG,?_⟩
    rintro _ ⟨x,hx,rfl⟩
    rw [host]
    have mem : s • xy (G x)+t ∈ panel P a b := incl hx
    have w := (convex_convexHull ℝ _).combo_self_interior_mem_interior mem hp
      (div_pos pr ps).le (sub_pos.mpr ((div_lt_one ps).mpr rs)) (by ring)
    rw [smul_add,smul_smul,div_mul_cancel₀ _ ps.ne',add_assoc] at w
    exact w
  by_contra! too_small
  obtain ⟨r,p0,pr⟩ := exists_between (max_lt ps too_small)
  have w := smaller r (lt_of_le_of_lt (le_max_left _ _) p0) pr
  exact (not_le.mpr (lt_of_le_of_lt (le_max_right _ _) p0)) (le_csSup (bdd full) w)

end Five
