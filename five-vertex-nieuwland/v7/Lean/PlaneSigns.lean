import UniformBound
/-! A finite containment test in the plane. A ray from x to any
noncoincident host must see another host strictly to its left. -/
noncomputable section
namespace Five.Box7
open Tetra FourVertex Five.Open Set Metric
set_option maxHeartbeats 3000000

def area (u v : Plane) : ℝ := u.1*v.2-u.2*v.1
def signs (P : Panel) (x : Plane) : Prop :=
  ∀ i, P i = x ∨ ∃ j, 0 < area (P i-x) (P j-x)

theorem signs_of_positive {P : Panel} {x : Plane} (h : positive P x) : signs P x := by
  intro i
  by_cases e : P i=x
  · exact Or.inl e
  right
  let u := P i - x
  let f : Dual := u.1 • ContinuousLinearMap.snd ℝ ℝ ℝ - u.2 • ContinuousLinearMap.fst ℝ ℝ ℝ
  have fe (v : Plane) : f v = area u v := rfl
  have nz : f ≠ 0 := by
    intro k
    have a := fe (0,1)
    have b := fe (1,0)
    rw [k] at a b
    simp [area,u] at a b
    exact e (Prod.ext (by linarith) (by linarith))
  have m : ‖f‖⁻¹ • f ∈ sphere (0:Dual) 1 := by
    rw [mem_sphere,dist_zero_right,norm_smul,Real.norm_eq_abs,abs_of_nonneg (by positivity)]
    exact inv_mul_cancel₀ (norm_pos_iff.mpr nz).ne'
  obtain ⟨j,k⟩ := h _ m
  change ‖f‖⁻¹*f x < ‖f‖⁻¹*f (P j) at k
  refine ⟨j,?_⟩
  change 0 < area u (P j-x)
  rw [←fe,map_sub,sub_pos]
  exact lt_of_mul_lt_mul_left k (by positivity)

theorem inside_of_signs {P : Panel} {x : Plane} (h : signs P x) :
    x ∈ convexHull ℝ (range P) := by
  by_contra ne
  obtain ⟨f,t,u,l⟩ := geometric_hahn_banach_closed_point (convex_convexHull ℝ (range P))
    ((finite_range P).isCompact_convexHull ℝ).isClosed ne
  let v (i : Vertex) := P i-x
  have lim (i) : 0 < -f (v i) := by
    have k := (u _ (subset_convexHull _ _ (mem_range_self i))).trans l
    rw [show v i=P i-x from rfl,map_sub];linarith only [k]
  let a := f (1,0)
  let b := f (0,1)
  have form (z : Plane) : f z = a*z.1+b*z.2 := by
    calc
      _ = f (z.1 • ((1,0):Plane) + z.2 • ((0,1):Plane)) := by congr 1;ext <;> simp
      _ = _ := by rw [map_add,map_smul,map_smul];unfold a b;simp only [smul_eq_mul];ring
  have pos : 0 < a^2+b^2 := by
    have p := lim 0
    rw [form] at p
    by_contra! bad
    have c : a=0 := by nlinarith [sq_nonneg b]
    have d : b=0 := by nlinarith [sq_nonneg a]
    rw [c,d] at p;linarith
  let g i := b*(v i).1-a*(v i).2
  obtain ⟨i,_,k⟩ := Finset.exists_max_image Finset.univ (fun i => g i/(-f (v i))) Finset.univ_nonempty
  rcases h i with e|⟨j,c⟩
  · have w := lim i;simp [v,e] at w
  have z := (div_le_div_iff₀ (lim j) (lim i)).mp (k j (Finset.mem_univ _))
  have w := mul_pos pos (show 0 < area (v i) (v j) from c)
  rw [form,form] at z
  unfold g at z
  unfold area at w
  linarith only [z,w]
#print axioms inside_of_signs
#print axioms signs_of_positive
end Five.Box7
