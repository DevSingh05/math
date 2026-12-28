import Affine
import Mathlib.Analysis.Normed.Affine.AddTorsorBases
import Mathlib.Analysis.Normed.Operator.Banach
import Mathlib.Analysis.Convex.Topology
noncomputable section
namespace Tetra
open Real Module Expansion
set_option maxHeartbeats 700000

abbrev Motion := Space ≃ᵃⁱ[ℝ] Space
abbrev Plane := ℝ × ℝ
def place3 (x y z : Row) (i : I) : Space := !₂[x i,y i,z i]

theorem actual {x y z : Row} {e : Edges} (h : View e x y z) :
    Realizes e (place3 x y z) := by
  intro i j
  rw [EuclideanSpace.dist_sq_eq,Fin.sum_univ_three]
  simp [Real.dist_eq,place3,sq_abs]
  exact h i j

theorem full {P : I → Space} (ind : AffineIndependent ℝ P) :
    affineSpan ℝ (Set.range P) = ⊤ := by
  apply ind.affineSpan_eq_top_iff_card_eq_finrank_add_one.mpr
  rw [finrank_euclideanSpace_fin]
  decide

theorem all_disp {P : I → Space} (ind : AffineIndependent ℝ P) (v : Space) :
    ∃ a : Row, (∑ i,a i) = 0 ∧ vect P a = v := by
  let b : AffineBasis I ℝ Space := ⟨P,ind,full ind⟩
  refine ⟨fun i => b.coord i v - b.coord i 0,?_,?_⟩
  · rw [Finset.sum_sub_distrib,b.sum_coord_apply_eq_one,b.sum_coord_apply_eq_one,sub_self]
  · simp only [vect,sub_smul,Finset.sum_sub_distrib]
    change (∑ i, b.coord i v • b i) - (∑ i, b.coord i 0 • b i) = v
    rw [b.linear_combination_coord_eq_self,b.linear_combination_coord_eq_self,sub_zero]

theorem rigid {P Q : I → Space} {e : Edges} (ind : AffineIndependent ℝ P)
    (hp : Realizes e P) (hq : Realizes e Q) :
    ∃ f : Motion, ∀ i, f (P i) = Q i := by
  obtain ⟨M,t,h⟩ := interpolate ind Q
  have preserves (v : Space) : ‖M v‖ = ‖v‖ := by
    obtain ⟨a,h0,rfl⟩ := all_disp ind v
    have hg : M (vect P a) = vect Q a := by
      simp only [vect, map_sum, map_smul, ← h, smul_add, Finset.sum_add_distrib,
        ← Finset.sum_smul, h0, zero_smul, add_zero]
    rw [hg]
    have eq := (energy_eq hq a h0).symm.trans (energy_eq hp a h0)
    exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp eq
  let f : Space →ₗᵢ[ℝ] Space := ⟨M,preserves⟩
  let g := (f.toLinearIsometryEquiv rfl).toAffineIsometryEquiv
  refine ⟨g.trans (AffineIsometryEquiv.constVAdd ℝ Space t),?_⟩
  intro i
  change t + M (P i) = Q i
  rw [add_comm, h]

def proj : Space →ₗ[ℝ] Plane :=
  (EuclideanSpace.proj (𝕜:=ℝ) (0 : Fin 3)).toLinearMap.prod
    (EuclideanSpace.proj (𝕜:=ℝ) (1 : Fin 3)).toLinearMap

def body (P : I → Space) := convexHull ℝ (Set.range P)
def shadow (P : I → Space) (f : Motion) := proj '' (f '' body P)

theorem shadow_hull (P : I → Space) (f : Motion) :
    shadow P f = convexHull ℝ (Set.range (fun i => proj (f (P i)))) := by
  unfold shadow body
  change proj '' (f.toAffineEquiv.toAffineMap '' (convexHull ℝ (Set.range P))) = _
  rw [AffineMap.image_convexHull,LinearMap.image_convexHull, ← Set.range_comp,← Set.range_comp]
  rfl

theorem bary_shadow {P : I → Space} {f : Motion} {x y z : Row}
    (h : ∀ i, f (P i) = place3 x y z i) {a b : ℝ} (m : Inside x y a b) :
    (a,b) ∈ shadow P f := by
  obtain ⟨w,⟨p,h1⟩,h2,h3⟩ := m
  rw [shadow_hull]
  let F := fun i => proj (f (P i))
  have eq : (∑ i, w i • F i) = (a,b) := by
    ext
    · simp only [F,h,Prod.fst_sum, Prod.smul_fst]
      exact h2
    · simp only [F,h,Prod.snd_sum, Prod.smul_snd]
      exact h3
  rw [← eq]
  exact (convex_convexHull ℝ (Set.range F)).sum_mem (fun i _ => p i) h1
    (fun i _ => subset_convexHull ℝ _ (Set.mem_range_self i))

end Tetra
