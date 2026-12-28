import BumpSweep

/-! No projected regular plug can grow beyond q inside the capped host. -/
noncomputable section
namespace Five.Bump
open Tetra FourVertex
set_option maxHeartbeats 2600000

lemma reveal (F : Rotation) (k : Fin 3) (t : ℝ) (j : J) :
    look (fun i => F (Sanity.regular i) k + t) j = F (body5 j) k + t := by
  have eq : body5 4 = (1001/3000:ℝ) •
      (Sanity.regular 1+Sanity.regular 2+Sanity.regular 3) -
      (3/3000:ℝ) • Sanity.regular 0 := by
    ext l;fin_cases l <;> norm_num [body5,Sanity.regular]
  fin_cases j
  · rfl
  · rfl
  · rfl
  · rfl
  · change extra (fun i => F (Sanity.regular i) k + t) = F (body5 4) k+t
    rw [eq,map_sub,map_smul,map_smul,map_add,map_add]
    simp [extra];ring

lemma moment (F : Rotation) (x y : ℝ) :
    View (regularEdges 8) (fun i => F (Sanity.regular i) 0 + x)
      (fun i => F (Sanity.regular i) 1 + y) (fun i => F (Sanity.regular i) 2) := by
  have e : regularEdges 8 = eucl Sanity.regular := by
    funext i j
    by_cases h : i=j
    · subst i; simp [regularEdges,eucl]
    · rw [regularEdges,eucl,ite_eq_right h,Sanity.regular_side h]
  rw [e]
  exact view_motion _ F.toAffineIsometryEquiv _ _

lemma in_host {F : Rotation} {w : Plane}
    (h : w ∈ (fun p => xy (F p)) '' hull body5) :
    ∃ a : Weights, prob a ∧ ∑ i, a i • proj (F (body5 i)) = w := by
  change w ∈ (proj.comp F.toLinearMap) '' convexHull ℝ (Set.range body5) at h
  rw [LinearMap.image_convexHull,←Set.range_comp,convexHull_range_eq_exists_affineCombination] at h
  obtain ⟨s,x,px,sx,comb⟩ := h
  rw [Finset.affineCombination_eq_linear_combination _ _ _ sx] at comb
  refine ⟨fun i => if i ∈ s then x i else 0,⟨?_,?_⟩,?_⟩
  · intro i; dsimp only; split <;> first | exact px _ (by assumption) | exact le_rfl
  · simpa [← Finset.sum_filter] using sx
  · simp only [ite_smul,zero_smul,← Finset.sum_filter,Finset.filter_mem_eq_inter,
      Finset.univ_inter]
    exact comb

theorem obstruct {s : ℝ} {F G : Rotation} {t : Plane}
    (inc : ∀ i : I, s • xy (G (Sanity.regular i)) + t ∈ (fun p => xy (F p)) '' hull body5) :
    s ≤ goal := by
  by_contra! gt
  have b (i : I) := in_host (inc i)
  choose W hw using b
  let P := Sanity.regular
  let x : Row := fun i => F (P i) 0 + -t.1
  let y : Row := fun i => F (P i) 1 + -t.2
  let u : Row := fun i => G (P i) 0 + 0
  let v : Row := fun i => G (P i) 1 + 0
  have vals (i : I) :
      (∑ j, W i j*look x j) = s*u i ∧ (∑ j,W i j*look y j) = s*v i := by
    have e1 := congrArg Prod.fst (hw i).2
    have e2 := congrArg Prod.snd (hw i).2
    simp only [Prod.fst_sum,Prod.snd_sum,Prod.fst_add,Prod.snd_add,Prod.smul_fst,Prod.smul_snd,
      smul_eq_mul] at e1 e2
    change (∑ j, W i j * F (body5 j) 0)=s * G (P i) 0+t.1 at e1
    change (∑ j, W i j * F (body5 j) 1)=s * G (P i) 1+t.2 at e2
    unfold x y u v
    simp only [P,reveal,mul_add,Finset.sum_add_distrib,←Finset.sum_mul,(hw i).1.2,
      e1,e2,add_zero,one_mul]
    constructor <;> ring
  apply no_gain W x y (fun i => (hw i).1)
  intro a b nz
  dsimp only
  have eq : vec W (fun i => a*x i+b*y i) = fun i => (a*s)*u i+(b*s)*v i := by
    funext i
    rw [show (fun i => a*x i+b*y i) = Reduce.combo x y a b by rfl,Reduce.vec_lin]
    change a*(∑ j,W i j*look x j)+b*(∑ j,W i j*look y j)=_
    rw [(vals i).1,(vals i).2];ring
  rw [eq]
  have host := uniform_moment (moment F (-t.1) (-t.2)) a b
  have plug := uniform_moment (moment G 0 0) (a*s) (b*s)
  change variance (fun i => a*x i+b*y i) = _ at host
  change variance (fun i => a*s*u i+b*s*v i) = _ at plug
  rw [host,plug,←goal_square]
  have ss := (sq_lt_sq₀ (by linarith [target_positive] : 0 ≤ goal)
    (by linarith [target_positive] : 0 ≤ s)).mpr gt
  have ab : 0 < a^2+b^2 := by
    rcases nz with ha|hb
    · exact add_pos_of_pos_of_nonneg (sq_pos_of_ne_zero ha) (sq_nonneg _)
    · exact add_pos_of_nonneg_of_pos (sq_nonneg _) (sq_pos_of_ne_zero hb)
  linarith only [mul_lt_mul_of_pos_right ss ab]

theorem upper_general {K : Set Space} (small : body Sanity.regular ⊆ K) (big : K ⊆ hull body5)
    (ne : ∃ r, passes K r) : number K ≤ goal := by
  apply csSup_le (show {r | passes K r}.Nonempty from ne)
  rintro s ⟨_,F,G,t,_,_,h⟩
  apply obstruct (F:=F) (G:=G) (t:=t)
  intro i
  exact Set.image_mono big (interior_subset (h ⟨_,
    small (subset_convexHull _ _ (Set.mem_range_self i)),rfl⟩))

theorem upper : number (hull body5) ≤ goal := by
  by_cases ne : ∃ r,passes (hull body5) r
  · apply upper_general _ (Set.Subset.refl _) ne
    apply convexHull_mono
    rintro _ ⟨i,rfl⟩
    fin_cases i
    · exact ⟨0,rfl⟩
    · exact ⟨1,rfl⟩
    · exact ⟨2,rfl⟩
    · exact ⟨3,rfl⟩
  · push Not at ne
    have e : {r | passes (hull body5) r} = ∅ := Set.eq_empty_of_forall_notMem ne
    rw [number,e,Real.sSup_empty]
    linarith [target_positive]

#print axioms obstruct
#print axioms upper_general
#print axioms upper
end Five.Bump
