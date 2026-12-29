import Mathlib.Tactic
import Mathlib.Analysis.SpecialFunctions.Integrability.LogMeromorphic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog

/-! Finite weighted estimates in the proof of the entropy bound. -/
namespace HorizonPrice
open Finset Real

/-- Here K already includes the two reciprocal step factors. -/
theorem schur {I : Type*} (s : Finset I) (K : I → I → ℝ) (u B : I → ℝ)
    (hk : ∀ i ∈ s, ∀ j ∈ s, K i j = K j i)
    (hp : ∀ i ∈ s, ∀ j ∈ s, 0 ≤ K i j)
    (hb : ∀ i ∈ s, ∑ j ∈ s, K i j ≤ B i) :
    ∑ i ∈ s, ∑ j ∈ s, |u i * u j| * K i j ≤ ∑ i ∈ s, u i ^ 2 * B i := by
  have eq : ∑ i ∈ s, ∑ j ∈ s, u j ^ 2 * K i j =
        ∑ i ∈ s, ∑ j ∈ s, u i ^ 2 * K i j := by
    rw [sum_comm]
    exact sum_congr rfl fun i hi => sum_congr rfl fun j hj => by rw [hk i hi j hj]
  have h : ∑ i ∈ s, ∑ j ∈ s, |u i * u j| * K i j ≤
      ∑ i ∈ s, ∑ j ∈ s, (u i ^ 2 * K i j + u j ^ 2 * K i j) / 2 := by
    refine sum_le_sum fun i hi => sum_le_sum fun j hj => ?_
    rw [abs_mul]
    have hsq := sq_nonneg (|u i| - |u j|)
    rw [sub_sq,sq_abs,sq_abs] at hsq
    linarith only [mul_le_mul_of_nonneg_right hsq (hp i hi j hj)]
  simp_rw [← sum_div, sum_add_distrib] at h
  rw [eq] at h
  have h₁ : ∑ i ∈ s, ∑ j ∈ s, u i ^ 2 * K i j ≤ ∑ i ∈ s, u i ^ 2 * B i := by
    refine sum_le_sum fun i hi => ?_
    rw [← mul_sum]
    exact mul_le_mul_of_nonneg_left (hb i hi) (sq_nonneg _)
  linarith only [h,h₁]

/-- Apply the weighted Gram estimate to an arbitrary projection test.
The weight here is B_d / d; a_d is the response error divided by d. -/
theorem dual {I : Type*} (s : Finset I) (a B : I → ℝ) (R : ℝ)
    (hp : ∀ i ∈ s, 0 < B i)
    (h : ∀ u : I → ℝ, (∑ i ∈ s, u i * a i)^2 ≤ R * ∑ i ∈ s, u i ^ 2 * B i)
    (hr : 0 ≤ R) :
    ∑ i ∈ s, a i ^ 2 / B i ≤ R := by
  have hn := h (fun i => a i/B i)
  have he : ∑ i ∈ s, a i / B i * a i = ∑ i ∈ s, a i ^ 2 / B i :=
      sum_congr rfl fun i _ => by ring
  have he' : ∑ i ∈ s, (a i / B i)^2 * B i = ∑ i ∈ s, a i ^ 2 / B i :=
      sum_congr rfl fun i hi => by have := hp i hi; field_simp
  rw [he,he'] at hn
  by_contra! bad
  have hh := mul_lt_mul_of_pos_right bad (lt_of_le_of_lt hr bad)
  linarith only [hn,hh]

/-- Two Cauchy estimates imply the third-power weight estimate. -/
theorem weight {A S Q H : ℝ} (hs : 0 ≤ S) (hA : 0 ≤ A)
    (h₁ : S^2 ≤ Q*H) (h₂ : Q^2 ≤ A*S) : S^3 ≤ A*H^2 := by
  rcases hs.eq_or_lt with hz|hp
  · rw [← hz]
    norm_num
    positivity
  apply le_of_mul_le_mul_right _ hp
  have h := pow_le_pow_left₀ (sq_nonneg S) h₁ 2
  rw [mul_pow] at h
  linarith only [h,mul_le_mul_of_nonneg_right h₂ (sq_nonneg H)]

theorem exponent : 2*√(2:ℝ) < 3 := by nlinarith [sq_sqrt (by norm_num : (0:ℝ) ≤ 2)]

noncomputable def entropy (p : ℝ) := negMulLog p + negMulLog (1-p)

theorem continuous : Continuous entropy := by
  unfold entropy
  fun_prop

theorem endpoints : entropy 0 = 0 ∧ entropy 1 = 0 := by simp [entropy]

/-- The two-sided uniform score integrates to binary entropy. -/
theorem score {p : ℝ} (h : 0 < p) (h' : p < 1) :
    HasDerivAt entropy (log ((1-p)/p)) p := by
  have ht : 0 < 1-p := by linarith
  have h₁ := hasDerivAt_negMulLog h.ne'
  have h₂ : HasDerivAt (fun x : ℝ => 1 - x) (-1) p := by
    simpa using (hasDerivAt_id' p).const_sub (1:ℝ)
  have h₃ := (hasDerivAt_negMulLog ht.ne').comp p h₂
  rw [Real.log_div ht.ne' h.ne', show log (1-p)-log p =
    (-log p - 1) + (-log (1-p)-1)*(-1) by ring]
  exact h₁.add h₃

open scoped Interval
/-- The exact integral identity for the continuous score, including
both degenerate probabilities. -/
theorem recovered {p : ℝ} (hp : 0 ≤ p) (hu : p ≤ 1) :
    (∫ u in (0:ℝ)..p, log ((1-u)/u)) = entropy p := by
  have hf : MeromorphicOn (fun u : ℝ => (1-u)/u) (Set.uIcc 0 p) := by
    intro x _
    exact ((analyticAt_const.sub analyticAt_id).meromorphicAt).div analyticAt_id.meromorphicAt
  have hint := hf.intervalIntegrable_log
  have he := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hp continuous.continuousOn
    (f' := fun u => log ((1-u)/u)) (fun x hx => score hx.1 (lt_of_lt_of_le hx.2 hu)) hint
  rwa [endpoints.1, sub_zero] at he

end HorizonPrice
#print axioms HorizonPrice.schur
#print axioms HorizonPrice.dual
#print axioms HorizonPrice.weight
#print axioms HorizonPrice.exponent
#print axioms HorizonPrice.continuous
#print axioms HorizonPrice.endpoints
#print axioms HorizonPrice.score
#print axioms HorizonPrice.recovered
