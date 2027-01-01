import Mathlib.LinearAlgebra.Complex.FiniteDimensional
import Probe
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! Five complex slopes with two real input columns at each slope.
The response is only real linear. -/
noncomputable section
open Complex Matrix
namespace Weyl.Frame
abbrev V := Fin 5 → ℂ
variable {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]

def mix (A B : Fin 5 → W) : V →ₗ[ℝ] W where
  toFun x := ∑ i, (x i).re • A i + ∑ i, (x i).im • B i
  map_add' x y := by
    simp only [Pi.add_apply, add_re, add_im, add_smul, Finset.sum_add_distrib]
    abel
  map_smul' c x := by
    simp [Complex.real_smul, Finset.smul_sum, mul_smul]

theorem mix_bound (A B : Fin 5 → W) {D : ℝ} (hA : ∀ i, ‖A i‖ ≤ D)
    (hB : ∀ i, ‖B i‖ ≤ D) (x : V) :
    ‖mix A B x‖ ≤ 10 * D * ‖x‖ := by
  have step (f : Fin 5 → ℝ) (Z : Fin 5 → W) (hz : ∀ i, ‖Z i‖ ≤ D)
      (hf : ∀ i, |f i| ≤ ‖x i‖) : ‖∑ i, f i • Z i‖ ≤ 5 * (‖x‖ * D) := by
    refine (norm_sum_le _ _).trans ?_
    calc
      _ ≤ ∑ _i : Fin 5, ‖x‖ * D := by
        refine Finset.sum_le_sum fun i _ => ?_
        rw [norm_smul,Real.norm_eq_abs]
        exact mul_le_mul ((hf i).trans (norm_le_pi_norm _ i)) (hz i)
          (norm_nonneg _) (norm_nonneg _)
      _ = _ := by simp
  have h1 := step _ _ hA (fun i => abs_re_le_norm (x i))
  have h2 := step _ _ hB (fun i => abs_im_le_norm (x i))
  exact (norm_add_le _ _).trans ((add_le_add h1 h2).trans_eq (by ring))

def targets (a : V) (i : Fin 5) : V := fun j => (a i)^j.val

theorem ideal (a x : V) :
    mix (targets a) (fun i => I • targets a i) x = (vandermonde a)ᵀ.mulVec x := by
  funext j
  simp only [mix,LinearMap.coe_mk, AddHom.coe_mk, Pi.add_apply,Finset.sum_apply,
    Pi.smul_apply, Complex.real_smul, smul_eq_mul,targets, Matrix.mulVec,dotProduct,
    transpose_apply,vandermonde_apply,← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  conv_rhs => rw [← Complex.re_add_im (x i)]
  ring

theorem margin (a : V) (ha : Function.Injective a) :
    ∃ K : ℝ, 1 ≤ K ∧ ∀ x : V,
      ‖x‖ ≤ K * ‖mix (targets a) (fun i => I • targets a i) x‖ := by
  let T := (vandermonde a)ᵀ.mulVecLin
  have hin : Function.Injective T := by
    apply Matrix.mulVec_injective_of_isUnit
    rw [Matrix.isUnit_iff_isUnit_det,Matrix.det_transpose, isUnit_iff_ne_zero]
    exact det_vandermonde_ne_zero_iff.mpr ha
  let e := (LinearEquiv.ofBijective T ⟨hin,LinearMap.injective_iff_surjective.mp hin⟩).toContinuousLinearEquiv
  let S := e.symm.toContinuousLinearMap
  refine ⟨max 1 ‖S‖,le_max_left _ _,fun x => ?_⟩
  rw [ideal]
  have h := S.le_opNorm (e x)
  have he : S (e x) = x := e.symm_apply_apply _
  rw [he] at h
  exact h.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (norm_nonneg (e x)))

theorem mix_sub {A B Y Z : Fin 5 → W} (x : V) :
    mix (A-Y) (B-Z) x = mix A B x - mix Y Z x := by
  simp only [mix,LinearMap.coe_mk,AddHom.coe_mk,Pi.sub_apply,smul_sub,
    Finset.sum_sub_distrib]
  abel

theorem stable {A B Y Z : Fin 5 → V} {K : ℝ}
    (hk : 0 < K) (h : ∀ x, ‖x‖ ≤ K * ‖mix A B x‖)
    (ha : ∀ i, ‖Y i - A i‖ ≤ 1/(20*K)) (hb : ∀ i, ‖Z i - B i‖ ≤ 1/(20*K))
    (x : V) : ‖x‖ ≤ 2*K * ‖mix Y Z x‖ := by
  have hu := mix_bound (Y-A) (Z-B) (D := 1/(20*K)) ha hb x
  rw [mix_sub,norm_sub_rev] at hu
  have hh := (h x).trans (mul_le_mul_of_nonneg_left
    ((norm_le_norm_sub_add (mix A B x) (mix Y Z x)).trans
      (add_le_add_left hu _)) hk.le)
  rw [mul_add,← mul_assoc,show K * (10 * (1/(20*K))) = 1/2 by field_simp; ring] at hh
  linarith only [hh]

theorem inverse {a : V} (ha : Function.Injective a) :
    ∃ K : ℝ, 1 ≤ K ∧ ∀ Y Z : Fin 5 → V,
      (∀ i, ‖Y i - targets a i‖ ≤ 1/(20*K)) →
      (∀ i, ‖Z i - I • targets a i‖ ≤ 1/(20*K)) →
      ∃ J : V →ₗ[ℝ] V, ∀ y, mix Y Z (J y) = y ∧ ‖J y‖ ≤ 2*K*‖y‖ := by
  obtain ⟨K,hK,hk⟩ := margin a ha
  refine ⟨K,hK,fun Y Z hy hz => ?_⟩
  have lo := stable (zero_lt_one.trans_le hK) hk hy hz
  have inj : Function.Injective (mix Y Z) := by
    apply LinearMap.ker_eq_bot.mp
    apply LinearMap.ker_eq_bot'.mpr
    intro x hx
    have he := lo x
    rw [hx,norm_zero,mul_zero] at he
    exact norm_eq_zero.mp (le_antisymm he (norm_nonneg _))
  let e := LinearEquiv.ofBijective (mix Y Z) ⟨inj, LinearMap.injective_iff_surjective.mp inj⟩
  refine ⟨e.symm.toLinearMap,fun y => ?_⟩
  have h : mix Y Z (e.symm y) = y := e.apply_symm_apply y
  exact ⟨h,by simpa only [LinearEquiv.coe_coe,h] using lo (e.symm y)⟩

theorem control {a : V} (ha : Function.Injective a) :
    ∃ K : ℝ, 1 ≤ K ∧ ∀ (L : W →ₗ[ℝ] V) (A B : Fin 5 → W),
      (∀ i, ‖L (A i) - targets a i‖ ≤ 1/(20*K)) →
      (∀ i, ‖L (B i) - I • targets a i‖ ≤ 1/(20*K)) →
      ∃ J : V →ₗ[ℝ] V, ∀ y, L (mix A B (J y)) = y ∧
        ∀ D, (∀ i, ‖A i‖ ≤ D) → (∀ i, ‖B i‖ ≤ D) →
        ‖mix A B (J y)‖ ≤ 20*K*D*‖y‖ := by
  obtain ⟨K,hK,h⟩ := inverse ha
  refine ⟨K,hK,fun L A B hy hz => ?_⟩
  obtain ⟨J,hJ⟩ := h (L ∘ A) (L ∘ B) hy hz
  refine ⟨J,fun y => ⟨?_,?_⟩⟩
  · simpa [mix,map_sum] using (hJ y).1
  · intro D hA hB
    have hd := (norm_nonneg _).trans (hA 0)
    exact (mix_bound _ _ hA hB _).trans
      ((mul_le_mul_of_nonneg_left (hJ y).2 (by positivity : 0 ≤ 10*D)).trans_eq (by ring))

#print axioms mix_bound
#print axioms ideal
#print axioms margin
#print axioms mix_sub
#print axioms stable
#print axioms inverse
#print axioms control
end Weyl.Frame
