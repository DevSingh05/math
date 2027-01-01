import Frame
import Sharp
import Mathlib.Tactic.Positivity

/-! Inverting all jet orders together with both physical phases.
n denotes the number of derivative orders, including order zero. -/
noncomputable section
open Complex Weyl.Frame
namespace Weyl.Jets

variable {n : ℕ} {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
abbrev J (n : ℕ) := Fin n → V

def main (a : V) (i : Fin n) (l : Fin 5) : J n :=
  fun k => if i = k then targets a l else 0

def synth (A B : Fin n → Fin 5 → W) : J n →ₗ[ℝ] W where
  toFun x := ∑ i, mix (A i) (B i) (x i)
  map_add' x y := by simp [Finset.sum_add_distrib]
  map_smul' c x := by simp [Finset.smul_sum]

theorem action (a : V) (x : J n) (k : Fin n) :
    synth (main a) (fun i l => I • main a i l) x k =
      mix (targets a) (fun l => I • targets a l) (x k) := by
  change (∑ i, mix (main a i) (fun l => I • main a i l) (x i)) k = _
  rw [Finset.sum_apply, Finset.sum_eq_single k]
  · funext j
    simp [mix,main,Finset.sum_apply]
  · intro i _ hik
    simp [mix,main,Finset.sum_apply,hik]
  · simp

theorem ideal_bound (a : V) {K : ℝ} (hk : 1 ≤ K)
    (hm : ∀ x, ‖x‖ ≤ K * ‖mix (targets a) (fun i => I • targets a i) x‖)
    (x : J n) :
    ‖x‖ ≤ K * ‖synth (main a) (fun i l => I • main a i l) x‖ := by
  have hp := zero_le_one.trans hk
  refine (pi_norm_le_iff_of_nonneg (by positivity)).mpr fun i => ?_
  apply (hm (x i)).trans
  rw [← action]
  exact mul_le_mul_of_nonneg_left (norm_le_pi_norm _ _) hp

theorem size (A B : Fin n → Fin 5 → W) {D : ℝ} (hd : 0 ≤ D)
    (hA : ∀ i l, ‖A i l‖ ≤ D) (hB : ∀ i l, ‖B i l‖ ≤ D) (x : J n) :
    ‖synth A B x‖ ≤ (n : ℝ) * (10 * D * ‖x‖) := by
  change ‖∑ i, mix (A i) (B i) (x i)‖ ≤ _
  refine (norm_sum_le _ _).trans ?_
  calc
    _ ≤ ∑ _i : Fin n, 10 * D * ‖x‖ :=
      Finset.sum_le_sum fun i _ => (mix_bound _ _ (hA i) (hB i) _).trans
        (mul_le_mul_of_nonneg_left (norm_le_pi_norm _ i) (by positivity))
    _ = _ := by simp

theorem sub (Y Z A B : Fin n → Fin 5 → W) (x : J n) :
    synth (Y - A) (Z - B) x = synth Y Z x - synth A B x := by
  simp only [synth, LinearMap.coe_mk,AddHom.coe_mk,Pi.sub_apply, mix_sub,
    Finset.sum_sub_distrib]

theorem perturb {E : Type*} [NormedAddCommGroup E] {x u v : E} {N K : ℝ}
    (hk : 0 < K) (hn : 0 < N) (h : ‖x‖ ≤ K*‖u‖)
    (he : ‖v-u‖ ≤ N*(10*(1/(20*N*K))*‖x‖)) : ‖x‖ ≤ 2*K*‖v‖ := by
  rw [norm_sub_rev] at he
  have h' := h.trans (mul_le_mul_of_nonneg_left
    ((norm_le_norm_sub_add u v).trans (add_le_add_left he _)) hk.le)
  have e : K * (N * (10 * (1 / (20 * N * K)) * ‖x‖)) = ‖x‖ / 2 := by
    field_simp
    ring
  rw [mul_add,e] at h'
  linarith only [h']

theorem compare (Y Z A B : Fin n → Fin 5 → W) {D : ℝ} (hd : 0 ≤ D)
    (ha : ∀ i l, ‖Y i l - A i l‖ ≤ D) (hb : ∀ i l, ‖Z i l - B i l‖ ≤ D)
    (x : J n) :
    ‖synth Y Z x - synth A B x‖ ≤ (n : ℝ) * (10 * D * ‖x‖) := by
  rw [← sub]
  apply size _ _ hd _ _ x
  · intro i l
    rw [Pi.sub_apply, Pi.sub_apply]
    exact ha i l
  · intro i l
    rw [Pi.sub_apply, Pi.sub_apply]
    exact hb i l

theorem lower {a : V} {K : ℝ} (hk : 1 ≤ K) (hn : 0 < n)
    (hm : ∀ x, ‖x‖ ≤ K * ‖mix (targets a) (fun l => I • targets a l) x‖)
    {A B : Fin n → Fin 5 → J n}
    (ha : ∀ i l, ‖A i l - main a i l‖ ≤ 1/(20*n*K))
    (hb : ∀ i l, ‖B i l - I • main a i l‖ ≤ 1/(20*n*K))
    (x : J n) : ‖x‖ ≤ 2*K*‖synth A B x‖ := by
  have hp := zero_lt_one.trans_le hk
  refine perturb hp (by exact_mod_cast hn : 0 < (n:ℝ)) (ideal_bound a hk hm x) ?_
  exact compare A B (main a) (fun i l => I • main a i l) (by positivity) ha hb x

theorem right_inverse (a : V) (ha : Function.Injective a) (hn : 0 < n) :
    ∃ K : ℝ, 1 ≤ K ∧ ∀ (L : W →ₗ[ℝ] J n) (A B : Fin n → Fin 5 → W),
      (∀ i l, ‖L (A i l) - main a i l‖ ≤ 1/(20*n*K)) →
      (∀ i l, ‖L (B i l) - I • main a i l‖ ≤ 1/(20*n*K)) →
      ∃ H : J n →ₗ[ℝ] J n, ∀ y, L (synth A B (H y)) = y ∧
        ∀ D, 0 ≤ D → (∀ i l, ‖A i l‖ ≤ D) → (∀ i l, ‖B i l‖ ≤ D) →
        ‖synth A B (H y)‖ ≤ 20*n*K*D*‖y‖ := by
  obtain ⟨K,hk,hm⟩ := margin a ha
  refine ⟨K,hk,fun L A B hA hB => ?_⟩
  let Y := fun i l => L (A i l)
  let Z := fun i l => L (B i l)
  have h := lower hk hn hm (A := Y) (B := Z) hA hB
  have inj : Function.Injective (synth Y Z) := by
    apply LinearMap.ker_eq_bot.mp
    apply LinearMap.ker_eq_bot'.mpr
    intro x hx
    have he := h x
    rw [hx,norm_zero,mul_zero] at he
    exact norm_eq_zero.mp (le_antisymm he (norm_nonneg _))
  let e := LinearEquiv.ofBijective (synth Y Z)
    ⟨inj, LinearMap.injective_iff_surjective.mp inj⟩
  refine ⟨e.symm.toLinearMap,fun y => ?_⟩
  have eq : synth Y Z (e.symm y) = y := e.apply_symm_apply y
  constructor
  · simpa [synth,mix,Y,Z,map_sum] using eq
  intro D hd dA dB
  have hb := h (e.symm y)
  rw [eq] at hb
  apply (size _ _ hd dA dB (e.symm y)).trans
  calc
    _ ≤ (n:ℝ) * (10 * D * (2*K*‖y‖)) := by gcongr
    _ = _ := by ring

/-- The nonlinear statement for scaled jets, from the ten real columns
per order, the rough bound on their costs and a Lipschitz remainder. -/
theorem reachable (a : V) (ha : Function.Injective a) (hn : 0 < n) :
    ∃ K : ℝ, 1 ≤ K ∧ ∀ (L : W →ₗ[ℝ] J n) (F : W → J n)
      (A B : Fin n → Fin 5 → W) (band : W → Prop) (C q r ε : ℝ),
      0 < C → 0 < q → 0 ≤ r → 0 ≤ ε → ε*C ≤ q/2 →
      F 0 = 0 → (∀ x, band (synth A B x)) →
      (∀ i l, ‖L (A i l) - main a i l‖ ≤ 1/(20*n*K)) →
      (∀ i l, ‖L (B i l) - I • main a i l‖ ≤ 1/(20*n*K)) →
      (∀ i l, ‖A i l‖ ≤ C / q / (20*n*K)) →
      (∀ i l, ‖B i l‖ ≤ C / q / (20*n*K)) →
      (∀ x, ‖x‖ ≤ r → ‖L x‖ ≤ C * q * r) →
      (∀ x y, ‖x‖ ≤ r → ‖y‖ ≤ r → ‖(F x-L x)-(F y-L y)‖ ≤ ε*‖x-y‖) →
      (∀ v, ‖v‖ ≤ (r*q/C)/2 → ∃ w, band w ∧ ‖w‖ ≤ r ∧ F w = v) ∧
      (∀ w, ‖w‖ ≤ r → ‖F w‖ ≤ (C*q+ε)*r) := by
  obtain ⟨K,hk,h⟩ := right_inverse (W := W) a ha hn
  refine ⟨K,hk,?_⟩
  intro L F A B band C q r ε hc hq hr he hs hz hb hy hz' hA hB hu herr
  have hp : 0 < K := zero_lt_one.trans_le hk
  obtain ⟨H,hH⟩ := h L A B hy hz'
  let T := (synth A B).comp H
  have cost (x : J n) : ‖T x‖ ≤ C/q * ‖x‖ := by
    apply ((hH x).2 _ (by positivity) hA hB).trans
    rw [mul_div_cancel₀ _ (by positivity : 20*(n:ℝ)*K ≠ 0)]
  apply Sharp.response (fun w : W => ‖w‖) band L F T hc hr hq hs
    (fun x => hb (H x)) (by simp [hz]) cost (fun x => (hH x).1) _ hu
  · intro w hw
    have h' := herr w 0 hw (by simpa using hr)
    simp only [hz,map_zero,sub_zero] at h'
    exact h'.trans (mul_le_mul_of_nonneg_left hw he)
  · intro x y hx hy
    apply (herr _ _ hx hy).trans
    apply mul_le_mul_of_nonneg_left _ he
    rw [← map_sub]
    exact cost _

#print axioms action
#print axioms ideal_bound
#print axioms size
#print axioms sub
#print axioms perturb
#print axioms compare
#print axioms lower
#print axioms right_inverse
#print axioms reachable
end Weyl.Jets
