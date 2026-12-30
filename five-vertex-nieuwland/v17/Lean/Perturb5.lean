import Bracket5
noncomputable section
namespace Five.Bracket
open Tetra FourVertex Meter Metric
set_option maxHeartbeats 2000000

def inner (P Q : Solid) (z : Space) (t : ℝ) : Prop :=
  ∀ i, z + t⁻¹ • (P i-Q i) ∈ hull P

theorem lower {P Q : Solid} {z : Space} {t : ℝ} (p : 0 < t) (u : t < 1)
    (h : inner P Q z t) : dil z (1-t) (hull P) ⊆ hull Q := by
  rintro x ⟨y,hy,rfl⟩
  by_contra no
  obtain ⟨f,v,r,w⟩ := geometric_hahn_banach_closed_point (convex_convexHull ℝ (Set.range Q))
    ((Set.finite_range Q).isCompact_convexHull ℝ).isClosed no
  obtain ⟨i,_,k⟩ := Finset.exists_max_image Finset.univ (fun i => f (P i)) Finset.univ_nonempty
  have m : ∀ a ∈ hull P, f a ≤ f (P i) :=
    fun _ ha => convexHull_min (s:=Set.range P)
      (Set.range_subset_iff.mpr (fun j => k j (Finset.mem_univ _)))
      (convex_halfSpace_le f.toLinearMap.isLinear (f (P i))) ha
  have q := m _ (h i)
  rw [map_add,map_smul,map_sub,smul_eq_mul,←div_eq_inv_mul] at q
  have b := (div_le_iff₀ p).mp (show (f (P i) - f (Q i))/t ≤ f (P i) - f z by linarith)
  have l := r (Q i) (subset_convexHull _ _ (Set.mem_range_self i))
  rw [normal,map_add,map_smul,map_sub,smul_eq_mul] at w
  linarith only [b,l,w,mul_le_mul_of_nonneg_left (m _ hy) (sub_nonneg.mpr u.le)]

theorem upper {P Q : Solid} {z : Space} {t : ℝ} (p : 0 < t)
    (h : ∀ i, z + t⁻¹ • (Q i-P i) ∈ hull P) : hull Q ⊆ dil z (1+t) (hull P) := by
  rw [formula]
  apply convexHull_min _ ((convex_convexHull ℝ _).affinity _ _)
  rintro _ ⟨i,rfl⟩
  have a : 0 < 1+t := by linarith
  have v : P i ∈ hull P := subset_convexHull _ _ (Set.mem_range_self i)
  refine ⟨_,(convex_convexHull ℝ _ ) v (h i) (inv_pos.mpr a).le
    (div_pos p a).le (by field_simp),?_⟩
  dsimp only
  rw [smul_add (1+t) ((1+t)⁻¹ • P i),smul_smul,mul_inv_cancel₀ a.ne',one_smul,
    smul_smul,mul_div_cancel₀ _ a.ne',smul_add,smul_smul,mul_inv_cancel₀ p.ne',one_smul,
    add_smul,one_smul]
  abel

theorem shift_ball {z : Space} {r t : ℝ} (p : 0 < t) (P Q : Solid)
    (b : ball z r ⊆ hull P) (q : dist Q P < t*r) :
    dil z (1+t)⁻¹ (hull Q) ⊆ hull P ∧ inner P Q z t := by
  have w {x y : Space} (e : dist x y < t*r) : z+t⁻¹ • (x-y) ∈ hull P := by
    apply b
    rw [mem_ball,dist_eq_norm,add_sub_cancel_left,norm_smul,Real.norm_eq_abs,
      abs_of_pos (inv_pos.mpr p),←div_eq_inv_mul,div_lt_iff₀ p,←dist_eq_norm,mul_comm]
    exact e
  refine ⟨converse (by linarith : 0 < 1+t) (upper p fun i => w ((dist_le_pi_dist Q P i).trans_lt q)),?_⟩
  intro i
  apply w;rw [dist_comm];exact (dist_le_pi_dist Q P i).trans_lt q

theorem persist {P Q : Solid} {z : Space} {r t : ℝ} (p : 0 < t) (u : t < 1)
    (b : ball z r ⊆ hull P) (q : dist Q P < t*r) :
    dil z (1-t) (hull P) ⊆ hull Q ∧ hull Q ⊆ dil z (1+t) (hull P) := by
  obtain ⟨j,g⟩ := shift_ball p P Q b q
  have l := shrink (inv_pos.mpr (by linarith : 0 < 1+t)) j
  rw [inv_inv] at l
  exact ⟨lower p u g,l⟩

end Five.Bracket
