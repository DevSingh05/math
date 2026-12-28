import Rigid
import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional
noncomputable section
namespace Tetra
open Real Module Submodule
open scoped RealInnerProductSpace

def Proper (f : Motion) : Prop := 0 < LinearMap.det f.linearIsometryEquiv.toLinearMap

/-- An orientation reversal is always repairable in the discarded coordinate. -/
theorem properize (f : Motion) : ∃ g : Motion, Proper g ∧ ∀ p, proj (g p) = proj (f p) := by
  let k : Space := EuclideanSpace.single 2 1
  have kn : k ≠ 0 := by
    have q : k 2 = 1 := by simp [k]
    intro h
    rw [h] at q
    norm_num at q
  let S := (ℝ ∙ k)ᗮ
  let R := S.reflection
  have dt : LinearMap.det R.toLinearMap = -1 := by
    rw [show R = S.reflection from rfl,det_reflection]
    unfold S
    rw [orthogonal_orthogonal,finrank_span_singleton kn,pow_one]
  have keeps (x : Space) (i : Fin 3) (h : i ≠ 2) : R x i = x i := by
    let w : Space := EuclideanSpace.single i 1
    have mem : w ∈ S := by
      apply mem_orthogonal_singleton_iff_inner_right.mpr
      simp [k,w,EuclideanSpace.inner_single_left,h.symm]
    have fix : R w = w := reflection_mem_subspace_eq_self mem
    have eq := R.inner_map_map w x
    rw [fix] at eq
    simpa [w,EuclideanSpace.inner_single_left] using eq
  let M := f.linearIsometryEquiv.toLinearMap
  have nz : LinearMap.det M ≠ 0 := by
    exact f.linearIsometryEquiv.toLinearEquiv.isUnit_det'.ne_zero
  rcases lt_or_gt_of_ne nz with neg|pos
  · refine ⟨f.trans R.toAffineIsometryEquiv,?_,?_⟩
    · change 0 < LinearMap.det (R.toLinearMap.comp M)
      rw [LinearMap.det_comp,dt]; linarith
    · intro p
      exact Prod.ext (keeps (f p) 0 (by decide)) (keeps (f p) 1 (by decide))
  · exact ⟨f,pos,fun _ => rfl⟩

def Weak (P : I → Space) (s : ℝ) : Prop :=
  ∃ f g : Motion, Proper f ∧ Proper g ∧ ∀ x ∈ shadow P g, s • x ∈ shadow P f

/-- Strict containment in the actual interior of the outer convex shadow. -/
def PassageAt (P : I → Space) (s : ℝ) : Prop :=
  0 < s ∧ ∃ (f g : Motion) (t : Plane), Proper f ∧ Proper g ∧
    ∀ x ∈ shadow P g, s • x + t ∈ interior (shadow P f)

def nieuwland (P : I → Space) : ℝ := sSup {s | PassageAt P s}

theorem shadow_convex (P : I → Space) (f : Motion) : Convex ℝ (shadow P f) := by
  rw [shadow_hull]
  exact convex_convexHull _ _

theorem weak_of_fit {P : I → Space} {e : Edges} {s : ℝ}
    (ind : AffineIndependent ℝ P) (hp : Realizes e P) (cert : Fits e s) :
    Weak P s := by
  obtain ⟨x,y,z,u,v,w,aa,bb,m⟩ := cert
  obtain ⟨f,hf⟩ := rigid ind hp (actual aa)
  obtain ⟨g,hg⟩ := rigid ind hp (actual bb)
  obtain ⟨F,fp,fe⟩ := properize f
  obtain ⟨G,gp,ge⟩ := properize g
  have eq : shadow P F = shadow P f := by simp only [shadow_hull,fe]
  refine ⟨F,G,fp,gp,?_⟩
  rw [eq,shadow_hull P G]
  let L : Plane →ₗ[ℝ] Plane := s • LinearMap.id
  change convexHull ℝ _ ⊆ L ⁻¹' shadow P f
  refine convexHull_min ?_ ((shadow_convex P f).linear_preimage L)
  rintro _ ⟨i,rfl⟩
  dsimp only
  rw [ge,hg]
  exact bary_shadow hf (m i)

theorem interior_shadow {P : I → Space} (ind : AffineIndependent ℝ P)
    (f : Motion) : (interior (shadow P f)).Nonempty := by
  have a : (interior (body P)).Nonempty :=
    interior_convexHull_nonempty_iff_affineSpan_eq_top.mpr (full ind)
  have b := f.toHomeomorph.isOpenMap.image_interior_subset (body P)
  have c : IsOpenMap proj := by
    apply (LinearMap.toContinuousLinearMap proj).isOpenMap
    rintro ⟨x,y⟩
    exact ⟨!₂[x,y,0], rfl⟩
  obtain ⟨x,hx⟩ := a
  exact ⟨_,c.image_interior_subset _ ⟨f x,b ⟨x,hx,rfl⟩,rfl⟩⟩

theorem shrink {P : I → Space} (ind : AffineIndependent ℝ P)
    {s r : ℝ} (h : Weak P s) (pr : 0 < r) (hr : r < s) : PassageAt P r := by
  obtain ⟨f,g,p,q,k⟩ := h
  obtain ⟨z,hz⟩ := interior_shadow ind f
  have ps := pr.trans hr
  have b : 0 < 1-r/s := sub_pos.mpr ((div_lt_one ps).mpr hr)
  refine ⟨pr,f,g,(1-r/s) • z,p,q,?_⟩
  intro x hx
  have t := (shadow_convex P f).combo_self_interior_mem_interior (k x hx) hz
    (div_pos pr ps).le b (by ring)
  rwa [smul_smul, div_mul_cancel₀ _ ps.ne'] at t
end Tetra
