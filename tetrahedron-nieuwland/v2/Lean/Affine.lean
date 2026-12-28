import Basic
import Mathlib.Analysis.InnerProductSpace.Positive
import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! The affine self-map criterion for tetrahedra in Euclidean three-space. -/
noncomputable section
open Real Module InnerProductSpace
open scoped RealInnerProductSpace
namespace Tetra
namespace Expansion
set_option maxHeartbeats 1000000

abbrev End3 := Space →ₗ[ℝ] Space

/-- Select a nonzero pair of coefficients so the expanded vector misses
the first left singular direction. -/
lemma avoid (M : End3) (u v e : Space) :
    ∃ a b : ℝ, (a ≠ 0 ∨ b ≠ 0) ∧ ⟪e,M (a • u + b • v)⟫ = 0 := by
  by_cases h : ⟪e,M u⟫ = 0
  · exact ⟨1,0,Or.inl one_ne_zero,by simp [h]⟩
  · refine ⟨-⟪e,M v⟫,⟪e,M u⟫,Or.inr h,?_⟩
    rw [map_add, map_smul, map_smul, inner_add_right, real_inner_smul_right,
      real_inner_smul_right]
    ring

lemma middle_bound (M : End3) (d : Fin 3 → ℝ) (b : OrthonormalBasis (Fin 3) ℝ Space)
    (eig : ∀ i, M (LinearMap.adjoint M (b i)) = d i • b i)
    (ord : d 2 ≤ d 1) (w : Space) (orth : ⟪b 0,w⟫ = 0) :
    ‖LinearMap.adjoint M w‖^2 ≤ d 1 * ‖w‖^2 := by
  have coeff : ∀ i, ⟪b i,M (LinearMap.adjoint M w)⟫ = d i * ⟪b i,w⟫ := by
    intro i
    rw [← LinearMap.adjoint_inner_left, LinearMap.adjoint_inner_right,
      eig, real_inner_smul_left]
  rw [← real_inner_self_eq_norm_sq, LinearMap.adjoint_inner_left,
    ← b.sum_inner_mul_inner, ← b.sum_sq_inner_right,
    Fin.sum_univ_three, Fin.sum_univ_three]
  simp only [coeff,orth,zero_pow (by decide : 2 ≠ 0), mul_zero,
    zero_add, real_inner_comm (b 1) w, real_inner_comm (b 2) w]
  linarith only [mul_le_mul_of_nonneg_right ord (sq_nonneg ⟪b 2,w⟫)]

lemma middle_large (M : End3) (d : Fin 3 → ℝ) (b : OrthonormalBasis (Fin 3) ℝ Space)
    (eig : ∀ i, M (LinearMap.adjoint M (b i)) = d i • b i)
    (ord : d 2 ≤ d 1) (u v : Space) (k : ℝ) (hk : 0 < k)
    (expand : ∀ x y : ℝ, (x ≠ 0 ∨ y ≠ 0) →
      k * ‖x • u + y • v‖^2 < ‖M (x • u + y • v)‖^2) :
    k < d 1 := by
  obtain ⟨x,y,ne,orth⟩ := avoid M u v (b 0)
  let p := x • u + y • v
  have h : k * ‖p‖^2 < ‖M p‖^2 := expand x y ne
  have hp : 0 < ‖M p‖^2 := lt_of_le_of_lt (by positivity) h
  have cs := real_inner_mul_inner_self_le p (LinearMap.adjoint M (M p))
  rw [LinearMap.adjoint_inner_right, real_inner_self_eq_norm_sq,
    real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq] at cs
  have bound := mul_le_mul_of_nonneg_left (middle_bound M d b eig ord (M p) orth)
    (sq_nonneg ‖p‖)
  by_contra! neg
  have hk' := mul_le_mul_of_nonneg_right neg (sq_nonneg ‖p‖)
  have ht := mul_lt_mul_of_pos_right (hk'.trans_lt h) hp
  linarith only [ht,cs,bound]

lemma mix {a b c : ℝ} (lo : c ≤ b) (hi : b ≤ a) :
    ∃ x y : ℝ, x^2+y^2=1 ∧ x^2*a+y^2*c=b := by
  rcases (lo.trans hi).eq_or_lt with e | lt
  · exact ⟨1,0,by norm_num,by simp; linarith⟩
  have pos : 0 < a-c := by linarith
  have u := Real.sq_sqrt (div_nonneg (sub_nonneg.mpr lo) pos.le)
  have v := Real.sq_sqrt (div_nonneg (sub_nonneg.mpr hi) pos.le)
  refine ⟨√((b-c)/(a-c)),√((a-b)/(a-c)),?_,?_⟩
  · rw [u,v]; field_simp; ring
  · rw [u,v]; field_simp; ring

def Ortho2 (a b : Space) : Prop := ⟪a,a⟫ = 1 ∧ ⟪b,b⟫ = 1 ∧ ⟪a,b⟫ = 0

/-- A row of the pullback, normalized so that the moving shadow has unit coordinates. -/
lemma normalize {M : End3} {a b : Space} {s : ℝ} (hs : 0 < s)
    (ha : ⟪LinearMap.adjoint M a,LinearMap.adjoint M a⟫ = s^2)
    (hb : ⟪LinearMap.adjoint M b,LinearMap.adjoint M b⟫ = s^2)
    (hc : ⟪LinearMap.adjoint M a,LinearMap.adjoint M b⟫ = 0) :
    ∃ c d : Space, Ortho2 c d ∧ (∀ z, s * ⟪c,z⟫ = ⟪a,M z⟫) ∧
      (∀ z, s * ⟪d,z⟫ = ⟪b,M z⟫) := by
  refine ⟨s⁻¹ • LinearMap.adjoint M a,s⁻¹ • LinearMap.adjoint M b, ⟨?_,?_,?_⟩,?_,?_⟩
  · rw [real_inner_smul_left,real_inner_smul_right,ha]; field_simp
  · rw [real_inner_smul_left,real_inner_smul_right,hb]; field_simp
  · rw [real_inner_smul_left,real_inner_smul_right,hc,mul_zero,mul_zero]
  · intro z
    rw [real_inner_smul_left,LinearMap.adjoint_inner_left]
    field_simp
  · intro z
    rw [real_inner_smul_left,LinearMap.adjoint_inner_left]
    field_simp

theorem frames (M : End3) (u v : Space) (k : ℝ) (hk : 0 < k)
    (expand : ∀ x y : ℝ, (x ≠ 0 ∨ y ≠ 0) →
      k * ‖x • u + y • v‖^2 < ‖M (x • u + y • v)‖^2) :
    ∃ (s : ℝ) (a b c d : Space), √k < s ∧ Ortho2 a b ∧ Ortho2 c d ∧
      (∀ z, s * ⟪c,z⟫ = ⟪a,M z⟫) ∧ (∀ z, s * ⟪d,z⟫ = ⟪b,M z⟫) := by
  have rank : finrank ℝ Space = 3 := finrank_euclideanSpace_fin
  have sym := M.isSymmetric_self_comp_adjoint
  let B := sym.eigenvectorBasis rank
  let D := sym.eigenvalues rank
  have ord : Antitone D := sym.eigenvalues_antitone rank
  have eig (i : Fin 3) : M (LinearMap.adjoint M (B i)) = D i • B i := by
    simpa only [LinearMap.comp_apply, RCLike.ofReal_real_eq_id, id_eq] using
      sym.apply_eigenvectorBasis rank i
  have lo : D 2 ≤ D 1 := ord (by decide : (1 : Fin 3) ≤ 2)
  have hi : D 1 ≤ D 0 := ord (by decide : (0 : Fin 3) ≤ 1)
  have hD := middle_large M D B eig lo u v k hk expand
  have hp := hk.trans hD
  obtain ⟨x,y,xy,equal⟩ := mix lo hi
  let w := x • B 0 + y • B 2
  have ee : M (LinearMap.adjoint M w) = x • (D 0 • B 0) + y • (D 2 • B 2) := by
    unfold w
    rw [map_add,map_smul,map_smul,map_add,map_smul,map_smul,eig,eig]
  have ha : ⟪LinearMap.adjoint M (B 1),LinearMap.adjoint M (B 1)⟫ = (√(D 1))^2 := by
    rw [LinearMap.adjoint_inner_left,eig,real_inner_smul_right,B.inner_eq_one,
      Real.sq_sqrt hp.le,mul_one]
  have hb : ⟪LinearMap.adjoint M w,LinearMap.adjoint M w⟫ = (√(D 1))^2 := by
    rw [LinearMap.adjoint_inner_left,ee,Real.sq_sqrt hp.le]
    simp [w,inner_add_left,inner_add_right,real_inner_smul_left,real_inner_smul_right,
      B.inner_eq_ite]
    linarith only [equal]
  have hc : ⟪LinearMap.adjoint M (B 1),LinearMap.adjoint M w⟫ = 0 := by
    rw [LinearMap.adjoint_inner_left,ee]
    simp [inner_add_right,real_inner_smul_right,B.inner_eq_ite]
  obtain ⟨c,d,hcd,f,g⟩ := normalize (Real.sqrt_pos_of_pos hp) ha hb hc
  refine ⟨√(D 1), B 1, w, c, d, Real.sqrt_lt_sqrt hk.le hD, ⟨B.inner_eq_one _,?_,?_⟩, hcd,f,g⟩
  · unfold w
    rw [inner_add_left]
    simp [inner_add_right,real_inner_smul_left,real_inner_smul_right,
      B.inner_eq_ite,norm_smul,Real.norm_eq_abs,sq_abs]
    linarith only [xy]
  · simp [w,inner_add_right,real_inner_smul_right,B.inner_eq_ite]

lemma extend {a b : Space} (ortho : Ortho2 a b) :
    ∃ B : OrthonormalBasis (Fin 3) ℝ Space, B 0 = a ∧ B 1 = b := by
  let v : Fin 3 → Space := fun i => if i = 0 then a else b
  let set : Set (Fin 3) := {0,1}
  obtain ⟨ha,hb,hc⟩ := ortho
  rw [real_inner_self_eq_norm_sq] at ha hb
  have ha' : ‖a‖ = 1 := by nlinarith [norm_nonneg a]
  have hb' : ‖b‖ = 1 := by nlinarith [norm_nonneg b]
  have o : Orthonormal ℝ (set.domRestrict v) := by
    constructor
    · intro i
      simp only [Set.domRestrict_apply,v]
      split <;> assumption
    · intro i j ne
      have ini : i.val = 0 ∨ i.val = 1 := i.property
      have inj : j.val = 0 ∨ j.val = 1 := j.property
      have hne : i.val ≠ j.val := fun h => ne (Subtype.ext h)
      have rev : ⟪b,a⟫ = 0 := by rw [real_inner_comm,hc]
      rcases ini with e|e <;> rcases inj with f|f <;> simp_all [Set.domRestrict_apply,v]
  have card : finrank ℝ Space = Fintype.card (Fin 3) :=
    by rw [finrank_euclideanSpace_fin,Fintype.card_fin]
  obtain ⟨B,hB⟩ := Orthonormal.exists_orthonormalBasis_extension_of_card_eq card o
  exact ⟨B,by simpa [v] using hB 0 (by simp [set]),by simpa [v] using hB 1 (by simp [set])⟩

lemma coordinate_view {e : Edges} {P : I → Space} (realized : Realizes e P)
    {a b : Space} (ortho : Ortho2 a b) (t u : ℝ) :
    ∃ z : Row, View e (fun i => ⟪a,P i⟫ + t) (fun i => ⟪b,P i⟫ + u) z := by
  obtain ⟨B,h0,h1⟩ := extend ortho
  refine ⟨fun i => ⟪B 2,P i⟫,?_⟩
  intro i j
  have hh := B.sum_sq_inner_right (P i - P j)
  rw [Fin.sum_univ_three,h0,h1,inner_sub_right,inner_sub_right,inner_sub_right] at hh
  rw [← realized i j,dist_eq_norm, ← hh]
  ring

theorem shadows {e : Edges} {P : I → Space} (realized : Realizes e P)
    (T : I → Row) (stochastic : ∀ i, Bary (T i)) (M : End3) (t : Space)
    (image : ∀ i, M (P i) + t = ∑ j, T i j • P j)
    (u v : Space) (k : ℝ) (hk : 0 < k)
    (expand : ∀ x y : ℝ, (x ≠ 0 ∨ y ≠ 0) →
      k * ‖x • u + y • v‖^2 < ‖M (x • u + y • v)‖^2) :
    ∃ s : ℝ, √k < s ∧ Fits e s := by
  obtain ⟨s,a,b,c,d,hs,ab,cd,f,g⟩ := frames M u v k hk expand
  obtain ⟨z,hz⟩ := coordinate_view realized ab 0 0
  obtain ⟨w,hw⟩ := coordinate_view realized cd (⟪a,t⟫/s) (⟪b,t⟫/s)
  have pos : 0 < s := lt_trans (Real.sqrt_pos_of_pos hk) hs
  refine ⟨s,hs,_,_,z,_,_,w,hz,hw,?_⟩
  intro i
  have h (l r : Space) (proj : ∀ v, s * ⟪r,v⟫ = ⟪l,M v⟫) :
      (∑ j, T i j * (⟪l,P j⟫ + 0)) = s * (⟪r,P i⟫ + ⟪l,t⟫/s) := by
    rw [mul_add,proj,mul_div_cancel₀ _ pos.ne',← inner_add_right,image,inner_sum]
    simp only [real_inner_smul_right, add_zero]
  exact ⟨T i,stochastic i,h a c f,h b d g⟩

/-- Any four target positions determine a unique affine map on the vertices.
Here we only need its existence. -/
theorem interpolate {P : I → Space} (indep : AffineIndependent ℝ P)
    (Y : I → Space) :
    ∃ (M : End3) (t : Space), ∀ i, M (P i) + t = Y i := by
  let J := {i : I // i ≠ 0}
  have : Nonempty J := ⟨⟨1, by decide⟩⟩
  have n : Fintype.card J = finrank ℝ Space := by
    rw [finrank_euclideanSpace_fin]
    decide
  have li : LinearIndependent ℝ (fun i : J => P i.val - P 0) :=
    (affineIndependent_iff_linearIndependent_vsub ℝ P 0).mp indep
  let B := basisOfLinearIndependentOfCardEqFinrank li n
  let y : J → Space := fun i => Y i.val - Y 0
  let M := B.constr ℝ y
  refine ⟨M, Y 0 - M (P 0), ?_⟩
  intro i
  by_cases hi : i = 0
  · subst i; abel
  · have h := B.constr_basis ℝ y ⟨i,hi⟩
    rw [show (B : J → Space) = _ from coe_basisOfLinearIndependentOfCardEqFinrank li n] at h
    change M (P i - P 0) = Y i - Y 0 at h
    rw [map_sub] at h
    calc
      _ = (M (P i) - M (P 0)) + Y 0 := by abel
      _ = _ := by rw [h,sub_add_cancel]

def vect (P : I → Space) (z : Row) : Space := ∑ i, z i • P i

theorem energy_eq {e : Edges} {P : I → Space} (realized : Realizes e P)
    (a : Row) (zero : ∑ i, a i = 0) :
    energy e a = ‖vect P a‖^2 := by
  have eq (i j : I) : a i * a j * e i j =
      (a i*‖P i‖^2)*a j + a i*(a j*‖P j‖^2) - 2 * ⟪a i • P i,a j • P j⟫ := by
    rw [← realized i j, dist_eq_norm, norm_sub_sq_real,
      real_inner_smul_left,real_inner_smul_right]
    ring
  unfold energy vect
  simp only [eq,Finset.sum_sub_distrib,Finset.sum_add_distrib, ← Finset.mul_sum,
    ← Finset.sum_mul, zero, mul_zero, zero_mul, add_zero,
    ← inner_sum, ← sum_inner, real_inner_self_eq_norm_sq]
  ring

theorem push_zero (T : I → Row) (stochastic : ∀ i, Bary (T i)) (a : Row)
    (ha : ∑ i, a i = 0) : ∑ i, (push T a) i = 0 := by
  unfold push
  rw [Finset.sum_comm]
  simp only [← Finset.mul_sum,fun i => (stochastic i).2,mul_one,ha]

theorem push_image {P : I → Space} {T : I → Row} {M : End3} {t : Space}
    (image : ∀ i, M (P i) + t = vect P (T i))
    (a : Row) (ha : ∑ i, a i = 0) :
    vect P (push T a) = M (vect P a) := by
  have h : vect P (push T a) = ∑ i, a i • vect P (T i) := by
    unfold vect push
    simp only [Finset.sum_smul, Finset.smul_sum, smul_smul]
    rw [Finset.sum_comm]
  rw [h]
  simp only [← image,smul_add,Finset.sum_add_distrib,← Finset.sum_smul,ha,
    zero_smul,add_zero]
  unfold vect
  rw [map_sum]
  simp only [map_smul]

theorem vect_linear (P : I → Space) (p q : Row) (x y : ℝ) :
    vect P (fun i => x*p i+y*q i) = x • vect P p + y • vect P q := by
  simp only [vect,Finset.smul_sum,smul_smul,add_smul,Finset.sum_add_distrib]

end Expansion

/-- The edge energy of a zero-sum vector is nonnegative in any realization. -/
theorem possible {e : Edges} {P : I → Space} (realized : Realizes e P) : ¬ Impossible e := by
  rintro ⟨a,ha,bad⟩
  rw [Expansion.energy_eq realized a ha] at bad
  exact not_lt.mpr (sq_nonneg _) bad

/-- A stochastic vertex map expanding a two-plane gives a pair of shadow
frames and a weak fit at some scale strictly larger than the threshold.
The map may have rank two or three. -/
theorem affine_fit_strict {e : Edges} {P : I → Space} {k : ℝ}
    (realized : Realizes e P) (indep : AffineIndependent ℝ P)
    (hk : 0 < k) (exp : Expands e k) :
    ∃ s : ℝ, Real.sqrt k < s ∧ Fits e s := by
  obtain ⟨T,p,q,stochastic,hp,hq,cert⟩ := exp
  obtain ⟨M,t,image⟩ := Expansion.interpolate indep (fun i => Expansion.vect P (T i))
  apply Expansion.shadows realized T stochastic M t image
    (Expansion.vect P p) (Expansion.vect P q) k hk
  intro x y ne
  have zero : ∑ i, (x*p i + y*q i) = 0 := by
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, hp,hq]
    ring
  have h := cert x y ne
  dsimp only at h
  rw [Expansion.energy_eq realized _ zero,
      Expansion.energy_eq realized _ (Expansion.push_zero T stochastic _ zero),
      Expansion.push_image image _ zero, Expansion.vect_linear] at h
  exact h

theorem affine_fit {e : Edges} {P : I → Space} (realized : Realizes e P)
    (indep : AffineIndependent ℝ P) (exp : Expands e (103/100)) :
    ∃ s : ℝ, Real.sqrt (103/100) ≤ s ∧ Fits e s := by
  obtain ⟨s,h,fit⟩ := affine_fit_strict realized indep (by norm_num) exp
  exact ⟨s,h.le,fit⟩

#print axioms possible
#print axioms affine_fit_strict
#print axioms affine_fit
end Tetra
