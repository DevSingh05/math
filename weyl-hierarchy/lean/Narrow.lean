import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Normed.Operator.Basic
import Mathlib.Tactic.Module
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
Narrowing the packets at fixed centres. The response G(x) already
includes the factor x^k in row k. Only the broad column and the
principal column need an a priori bound after angular scaling.
-/
noncomputable section
open Set
namespace Weyl.Narrow

open scoped Topology

/-- The four seed derivatives and k+2 cone derivatives sample the
plane integral at order k+6. A cutoff equal to one near zero is allowed. -/
theorem diagonal_seed (i k : ℕ) (F : ℝ → ℝ)
    (hf : F =ᶠ[𝓝 (0 : ℝ)] fun s => ((i+6).factorial : ℝ)⁻¹ * s^(i+6)) :
    iteratedDeriv (k+6) F 0 = if k = i then 1 else 0 := by
  have hn : ((i+6).factorial : ℝ) ≠ 0 := by exact_mod_cast (Nat.factorial_pos (i+6)).ne'
  rw [hf.iteratedDeriv_eq, iteratedDeriv_const_mul_field _ (fun s : ℝ => s^(i+6)),
    iteratedDeriv_fun_pow_zero]
  simp [mul_ite, hn]

variable {V W : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
  [NormedAddCommGroup W] [NormedSpace ℝ W]

/-- Keeping the same list of centres at every radius preserves the
expansion, with a single averaged slope and no loss in the constant. -/
theorem average_expansion {n : ℕ} (hn : 0 < n) (G : Fin n → ℝ → V)
    (P D : Fin n → V) {t e C : ℝ}
    (h : ∀ i x, x ∈ Ioc (0 : ℝ) e →
      ‖G i x - (P i + x • D i)‖ ≤ C * (x^2 + t*x)) :
    ∀ x ∈ Ioc (0 : ℝ) e,
      ‖(n : ℝ)⁻¹ • ∑ i, G i x -
        ((n : ℝ)⁻¹ • ∑ i, P i + x • ((n : ℝ)⁻¹ • ∑ i, D i))‖ ≤ C * (x^2 + t*x) := by
  intro x hx
  have hp : 0 < (n : ℝ) := by exact_mod_cast hn
  rw [smul_comm x, ← smul_add, ← smul_sub, Finset.smul_sum,
    ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib, norm_smul, Real.norm_eq_abs,
    abs_of_pos (inv_pos.mpr hp)]
  apply (inv_mul_le_iff₀ hp).mpr
  apply (norm_sum_le _ _).trans
  simpa using Finset.sum_le_sum (s := Finset.univ) (fun i _ => h i x hx)

/-- Interpolate the values at 0 and e. The affine part cancels even
when its angularly scaled slope is large. -/
theorem interpolate (G : ℝ → V) (P D : V) {t e C δ : ℝ}
    (he : 0 < e) (het : e ≤ t) (hC : 0 ≤ C) (hd : 0 < δ) (hu : δ ≤ 1)
    (h : ∀ x ∈ Ioc (0 : ℝ) e, ‖G x - (P + x • D)‖ ≤ C * (x^2 + t*x)) :
    ‖G (δ*e) - P - δ • (G e - P)‖ ≤ 4*C*δ*t^2 := by
  have ht := he.trans_le het
  let R := fun x : ℝ => G x - (P + x • D)
  have rem (d : ℝ) (hpos : 0 < d) (hle : d ≤ 1) :
      ‖R (d*e)‖ ≤ 2*C*d*t^2 := by
    have hde := mul_le_of_le_one_left he.le hle
    have hdt := mul_le_mul_of_nonneg_left het hpos.le
    apply (h (d*e) ⟨mul_pos hpos he,hde⟩).trans
    rw [sq (d*e)]
    have h₁ := mul_le_mul (hde.trans het) hdt (mul_pos hpos he).le ht.le
    have h₂ := mul_le_mul_of_nonneg_left hdt ht.le
    exact (mul_le_mul_of_nonneg_left (add_le_add h₁ h₂) hC).trans_eq (by ring)
  have hb : ‖R e‖ ≤ 2*C*t^2 := by simpa using rem 1 one_pos le_rfl
  have eq : G (δ*e) - P - δ • (G e - P) = R (δ*e) - δ • R e := by
    unfold R
    module
  rw [eq]
  apply (norm_sub_le _ _).trans
  rw [norm_smul, Real.norm_eq_abs, abs_of_pos hd]
  exact (add_le_add (rem δ hd hu) (mul_le_mul_of_nonneg_left hb hd.le)).trans_eq (by ring)

/-- A broad bound controls a single narrow response, uniformly in t.
The slope D requires no estimate. The scale map may vary with t. -/
theorem broad_to_narrow (S : V →L[ℝ] W) (G : ℝ → V) (P D : V) {t e C δ B A : ℝ}
    (he : 0 < e) (het : e ≤ t) (hC : 0 ≤ C) (hd : 0 < δ) (hu : δ ≤ 1)
    (hS : ‖S‖ ≤ 1 / t^2)
    (h : ∀ x ∈ Ioc (0 : ℝ) e, ‖G x - (P + x • D)‖ ≤ C * (x^2 + t*x))
    (hb : ‖S (G e)‖ ≤ B) (hp : ‖S P‖ ≤ A) :
    ‖S (G (δ*e)) - S P‖ ≤ δ * (B + A + 4*C) := by
  have ht := he.trans_le het
  have hrem := interpolate G P D he het hC hd hu h
  have hr : ‖S (G (δ*e) - P - δ • (G e - P))‖ ≤ 4*C*δ := by
    apply (S.le_opNorm _).trans
    apply (mul_le_mul hS hrem (norm_nonneg _) (by positivity)).trans
    rw [one_div, inv_mul_le_iff₀ (sq_pos_of_pos ht)]
    exact le_of_eq (mul_comm _ _)
  rw [map_sub, map_sub, map_smul, map_sub] at hr
  have hb' : ‖δ • (S (G e) - S P)‖ ≤ δ * (B + A) := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos hd]
    exact mul_le_mul_of_nonneg_left ((norm_sub_le _ _).trans (add_le_add hb hp)) hd.le
  exact (norm_le_norm_sub_add _ _).trans ((add_le_add hr hb').trans_eq (by ring))

/-- With h the square root of t, dividing component j by h^j
costs at most t^(-2) across all rows in the maximum norm. -/
theorem angular_cost {n : ℕ}
    (S : (Fin n → Fin 5 → V) →L[ℝ] (Fin n → Fin 5 → V))
    {h : ℝ} (hp : 0 < h) (hu : h ≤ 1)
    (hs : ∀ x k j, S x k j = (1 / h^j.val) • x k j) :
    ‖S‖ ≤ 1 / (h^2)^2 := by
  refine S.opNorm_le_bound (by positivity) fun x => ?_
  refine (pi_norm_le_iff_of_nonneg (by positivity)).mpr fun k => ?_
  refine (pi_norm_le_iff_of_nonneg (by positivity)).mpr fun j => ?_
  rw [hs, norm_smul, Real.norm_eq_abs, abs_of_pos (by positivity : 0 < 1 / h^j.val)]
  refine mul_le_mul ?_ ((norm_le_pi_norm _ j).trans (norm_le_pi_norm _ k))
    (norm_nonneg _) (by positivity)
  rw [← pow_mul]
  exact one_div_le_one_div_of_le (by positivity)
    (pow_le_pow_of_le_one hp.le hu (by omega))

/-- Changing the common width from t to c t rescales each jet row
by c^k. For a fixed jet order the two maximum norms are equivalent. -/
theorem row_weights {m : ℕ} (x : Fin (m+1) → V) {c t : ℝ}
    (hc : 0 < c) (hu : c ≤ 1) :
    c^m * ‖fun k => t^k.val • x k‖ ≤ ‖fun k => (c*t)^k.val • x k‖ ∧
      ‖fun k => (c*t)^k.val • x k‖ ≤ ‖fun k => t^k.val • x k‖ := by
  let y := fun k : Fin (m+1) => t^k.val • x k
  let z := fun k : Fin (m+1) => (c*t)^k.val • x k
  have hz (k : Fin (m+1)) : ‖z k‖ = c^k.val * ‖y k‖ := by
    unfold z y
    rw [mul_pow, mul_smul, norm_smul, Real.norm_eq_abs, abs_of_pos (pow_pos hc _)]
  change c^m * ‖y‖ ≤ ‖z‖ ∧ ‖z‖ ≤ ‖y‖
  constructor
  · rw [← le_div_iff₀' (pow_pos hc _)]
    refine (pi_norm_le_iff_of_nonneg (by positivity)).mpr fun k => ?_
    apply (le_div_iff₀' (pow_pos hc _)).mpr
    apply (mul_le_mul_of_nonneg_right
      (pow_le_pow_of_le_one hc.le hu (Nat.le_of_lt_succ k.isLt)) (norm_nonneg _)).trans
    rw [← hz]
    exact norm_le_pi_norm _ _
  · refine (pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr fun k => ?_
    rw [hz]
    exact (mul_le_of_le_one_left (norm_nonneg _) (pow_le_one₀ hc.le hu)).trans
      (norm_le_pi_norm _ _)

/-- Differentiating a change of frame l times can shift a component
by at most l places. Exponents here are measured in half powers. -/
theorem frame_budget {a k l i j : ℕ} (ha : k+40 ≤ a) (hl : l ≤ k)
    (hij : j ≤ i+l) (hj : j ≤ 4) :
    2*(a-3-k)+j ≤ 2*(a-3-(k-l))+i ∧ 2*(a-3-k)+j ≤ 2*(a-1-l) := by
  omega

/-- After width weighting, the highest cone orders have exponents
zero for the velocity and one for the displacement. -/
theorem kernel_powers {k j : ℕ} (hj : j ≤ k+2) :
    (k+2-j = 0 ↔ j = k+2) ∧ k+4-(j+1) = (k+2-j)+1 := by
  omega

/-- Squared repair estimate. The residual has size e^3 on volume
e^3. Taking k+2 spatial derivatives and weighting by e^k leaves e^5. -/
theorem repair_power (k : ℕ) {e : ℝ} (he : 0 < e) :
    (e^k)^2 * ((e^3)^2 * e^3) / (e^(k+2))^2 = e^5 := by
  rw [div_eq_iff (pow_pos (pow_pos he _) _).ne', pow_add]
  ring

/-- The squared cost of one input has exponent 5−2a. The factor t
in the packing count converts it to the squared inverse scale. -/
theorem packing_power {a : ℕ} (ha : 3 ≤ a) (t : ℝ) :
    t * (t^(a-3))^2 = t^(2*a-5) := by
  rw [← pow_mul, ← pow_succ']
  congr 1
  omega

/-- Both factors in the nonlinear remainder use level k+12.
The largest angular cost is t^(-2), and the time row contributes t^k. -/
theorem nonlinear_powers {a m k : ℕ} (ha : m+40 ≤ a) (hk : k ≤ m)
    {t : ℝ} (ht : 0 < t) :
    t^k * (t^(a-(k+12)))^2 / t^2 = t^(2*a-k-26) ∧
    t^(2*a-k-26) / t^(a-3) = t^(a-k-23) ∧ 17 ≤ a-k-23 := by
  refine ⟨?_,?_,by omega⟩
  · rw [← pow_mul, ← pow_add, div_eq_iff (pow_pos ht _).ne', ← pow_add]
    congr 1
    omega
  · rw [div_eq_iff (pow_pos ht _).ne', ← pow_add]
    congr 1
    omega

#print axioms diagonal_seed
#print axioms average_expansion
#print axioms interpolate
#print axioms broad_to_narrow
#print axioms angular_cost
#print axioms row_weights
#print axioms frame_budget
#print axioms kernel_powers
#print axioms repair_power
#print axioms packing_power
#print axioms nonlinear_powers
end Weyl.Narrow
