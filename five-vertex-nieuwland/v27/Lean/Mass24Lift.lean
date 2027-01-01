import Mass24Frame
/-! Every physical projection fit has weight data, including when the
projected equator is a segment or a weight is zero or one. -/
noncomputable section
namespace Five.Mass24Limit
open Tetra Real Oblique14
open Center23 (reduced)
set_option maxHeartbeats 8200000
set_option maxRecDepth 30000
variable {P : Solid} {A B C D : Space} {s : ℝ} {t : Plane}

lemma combine {S : Set Plane} {x y : Plane} {u v : ℝ}
    (cv : Convex ℝ S) (hx : x ∈ S) (hy : y ∈ S) (hu : 0≤u) (hv : 0≤v) :
    ∃ z∈S, (u+v) • z=u • x+v • y := by
  rcases (add_nonneg hu hv).eq_or_lt with z|z
  · have u0 : u=0 := by linarith
    have v0 : v=0 := by linarith
    exact ⟨x,hx,by simp [u0,v0]⟩
  refine ⟨_,cv hx hy (div_nonneg hu z.le : 0≤u/(u+v))
    (div_nonneg hv z.le : 0≤v/(u+v)) (by field_simp),?_⟩
  rw [smul_add,smul_smul,smul_smul,mul_div_cancel₀ _ z.ne',mul_div_cancel₀ _ z.ne']

def points (P : Solid) (A B : Space) : Set Plane :=
  {Z | ∃ l w : ℝ, 0≤w ∧ w≤l ∧ l≤1 ∧ ∃ Y∈reduced P A B 0 1 2,
    Z=(1-l) • Y+(l-w) • shot A B (P 3)+w • shot A B (P 4)}

lemma exactly (P : Solid) (A B : Space) : panel P A B = points P A B := by
  let T := reduced P A B 0 1 2
  have c : Convex ℝ T := convex_convexHull ℝ _
  have o : shot A B (P 0)∈T := subset_convexHull ℝ _ (by simp)
  apply Set.Subset.antisymm
  · apply convexHull_min
    · rintro _ ⟨i,rfl⟩
      fin_cases i
      · exact ⟨0,0,le_rfl,le_rfl,zero_le_one,_,o,by simp⟩
      · exact ⟨0,0,le_rfl,le_rfl,zero_le_one,shot A B (P 1),subset_convexHull ℝ _ (by simp),by simp⟩
      · exact ⟨0,0,le_rfl,le_rfl,zero_le_one,shot A B (P 2),subset_convexHull ℝ _ (by simp),by simp⟩
      · exact ⟨1,0,le_rfl,zero_le_one,le_rfl,_,o,by simp⟩
      exact ⟨1,1,zero_le_one,le_rfl,le_rfl,_,o,by simp⟩
    rintro _ ⟨l,w,a,b,d,x,hx,rfl⟩ _ ⟨m,r,e,f,g,y,hy,rfl⟩ u v hu hv sum
    obtain ⟨z,hz,eq⟩ := combine c hx hy (mul_nonneg hu (sub_nonneg.mpr d))
      (mul_nonneg hv (sub_nonneg.mpr g))
    refine ⟨u*l+v*m,u*w+v*r,add_nonneg (mul_nonneg hu a) (mul_nonneg hv e),
      add_le_add (mul_le_mul_of_nonneg_left b hu) (mul_le_mul_of_nonneg_left f hv),?_,z,hz,?_⟩
    · linarith only [sum,mul_le_mul_of_nonneg_left d hu,mul_le_mul_of_nonneg_left g hv]
    rw [show 1-(u*l+v*m)=u*(1-l)+v*(1-m) by linarith only [sum],eq]
    module
  rintro _ ⟨l,w,k,h,p,y,hy,rfl⟩
  have y0 : y∈panel P A B := by
    apply convexHull_mono _ hy
    rintro x hx
    simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at hx
    rcases hx with rfl|rfl|rfl
    · exact ⟨0,rfl⟩
    · exact ⟨1,rfl⟩
    exact ⟨2,rfl⟩
  let v : Fin 3 → Plane := ![y,shot A B (P 3),shot A B (P 4)]
  let u : Fin 3 → ℝ := ![1-l,l-w,w]
  have nn : ∀ i ∈ Finset.univ, 0 ≤ u i := by
    intro i _;fin_cases i
    · exact sub_nonneg.mpr p
    · exact sub_nonneg.mpr h
    exact k
  have total : ∑ i,u i=1 := by simp [Fin.sum_univ_three,u]
  have mem : ∀ i∈Finset.univ,v i∈panel P A B := by
    intro i _;fin_cases i
    · exact y0
    · exact Five.corner 3
    exact Five.corner 4
  simpa [Fin.sum_univ_three,u,v,panel] using (convex_convexHull ℝ _).sum_mem nn total mem

theorem equivalent :
    Triple22.fit (panel P A B) (shot C D ∘ P) s ↔ ∃ t l w, Fit P A B C D s t l w := by
  constructor
  · rintro ⟨t,h⟩
    rw [exactly] at h
    change ∀ i, ∃ l w : ℝ, _ at h
    choose l w g using h
    exact ⟨t,l,w,g⟩
  rintro ⟨t,l,w,h⟩
  refine ⟨t,fun i => ?_⟩
  rw [exactly]
  exact ⟨l i,w i,h i⟩
#print axioms equivalent
end Five.Mass24Limit
