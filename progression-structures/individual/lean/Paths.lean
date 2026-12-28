import Mathlib.Tactic
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
Selected estimates in the simultaneous-scale construction for Gaussian
interpolation. The recurrence and spectral decomposition are inputs.
-/
namespace AngularPaths
open Finset

/-- Positive velocity margin for every Hölder exponent below 1/18.
The free parameter θ permits a small relative error on the logarithmic lag. -/
theorem parameters (α : ℝ) (h : α < 1/18) :
    ∃ γ θ : ℝ, 1/2 + α < γ ∧ γ < 5/9 ∧
       0 < θ ∧ 3+4*θ < 4 ∧ γ < 1/3 + 2/(3*(3+4*θ)) := by
  let ε := min ((1:ℝ)/18-α) (1/2)
  have he : 0 < ε := lt_min (sub_pos.mpr h) (by norm_num)
  have hu : ε ≤ 1/2 := min_le_right _ _
  have hv : ε ≤ 1/18-α := min_le_left _ _
  refine ⟨5/9-ε/2, ε/8, by linarith, by linarith, by linarith, by linarith, ?_⟩
  rw [← sub_lt_iff_lt_add',lt_div_iff₀ (by positivity)]
  nlinarith [sq_nonneg ε]

/-- Lower bound for close-pair squared differences at a fine level.
Here p represents the mass times the conditional standard deviation.
The bound uses only nonnegative variances below one. -/
theorem subcells {I : Type*} (s : Finset I) (p v : I → ℝ)
    (hv : ∀ i ∈ s, 0 ≤ v i ∧ v i ≤ 1) :
    (∑ i ∈ s, p i * v i)^2 ≤
      (s.card : ℝ) * ∑ i ∈ s, (p i)^2 * v i := by
  have h := sum_mul_sq_le_sq_mul_sq s (fun _ => (1:ℝ)) (fun i => p i * v i)
  simp only [one_pow, one_mul, sum_const, nsmul_eq_mul, mul_one] at h
  refine h.trans (mul_le_mul_of_nonneg_left (sum_le_sum ?_) (by positivity))
  intro i hi
  rw [mul_pow]
  apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
  simpa [sq] using mul_le_mul_of_nonneg_left (hv i hi).2 (hv i hi).1

/-- A sum of independent indicators has variance at most its
mean. For mean b ≥ 8 this implies a lower bound on the fractional moment.
Only the variance bound itself is needed here. -/
theorem fractional {I : Type*} (s : Finset I) (p L : I → ℝ) (b γ : ℝ)
    (hp : ∀ i ∈ s, 0 ≤ p i) (hL : ∀ i ∈ s, 0 ≤ L i)
    (h1 : ∑ i ∈ s, p i = 1) (hb : 8 ≤ b) (hg : 0 < γ)
    (hvar : ∑ i ∈ s, p i * (L i - b)^2 ≤ b) :
    (1:ℝ)/2 * ((b/2)^γ) ≤ ∑ i ∈ s, p i * (L i)^γ := by
  classical
  have hb0 : 0 < b := by linarith
  let large (i : I) := b/2 ≤ L i
  have cost : (∑ i ∈ s.filter (fun i => ¬ large i), p i) * (b/2)^2 ≤ b := by
    rw [sum_mul]
    apply le_trans _ hvar
    rw [sum_filter]
    refine sum_le_sum fun i hi => ?_
    split
    next h =>
      have hlt : L i < b/2 := lt_of_not_ge h
      apply mul_le_mul_of_nonneg_left _ (hp i hi)
      have hh := pow_le_pow_left₀ (by positivity : 0 ≤ b/2)
        (show b/2 ≤ -(L i-b) by linarith) 2
      simpa only [neg_sq] using hh
    next => exact mul_nonneg (hp i hi) (sq_nonneg _)
  have small : ∑ i ∈ s.filter (fun i => ¬ large i), p i ≤ 1/2 := by
    apply le_of_mul_le_mul_right _ (by positivity : 0 < (b/2)^2)
    apply cost.trans
    nlinarith [mul_nonneg (sub_nonneg.mpr hb) hb0.le]
  have big : 1/2 ≤ ∑ i ∈ s.filter large, p i := by
    have hs := sum_filter_add_sum_filter_not s large p
    linarith
  refine le_trans (mul_le_mul_of_nonneg_right big (by positivity : 0 ≤ (b/2)^γ)) ?_
  rw [sum_mul,sum_filter]
  refine sum_le_sum fun i hi => ?_
  split
  next h =>
    exact mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow (by positivity : 0 ≤ b/2) h hg.le) (hp i hi)
  next => exact mul_nonneg (hp i hi) (Real.rpow_nonneg (hL i hi) _)

/-- A stationary sequence with a one at time zero can be tested on
several scales at once. Failure at one lag is charged to a bad window. -/
theorem simultaneously {I J : Type*} [Fintype J]
    (s : Finset I) (a : ℝ) (mass good : I → ℝ) (bad : J → I → ℝ)
    (hit : ∀ i ∈ s, mass i ≤ good i + ∑ j, bad j i)
    (ht : a ≤ ∑ i ∈ s, mass i)
    (cost : ∀ j, Fintype.card J * ∑ i ∈ s, bad j i ≤ a/2)
    [Nonempty J] :
    a/2 ≤ ∑ i ∈ s, good i := by
  have hs := sum_le_sum hit
  rw [sum_add_distrib,sum_comm (f := fun i j => bad j i)] at hs
  have hj : ∑ j, ∑ i ∈ s, bad j i ≤ a/2 := by
    have hp : 0 < (Fintype.card J : ℝ) := by positivity
    apply le_of_mul_le_mul_left _ hp
    rw [mul_sum]
    have h := sum_le_sum (s := (@univ J _)) (fun j _ => cost j)
    simpa only [sum_const, card_univ, nsmul_eq_mul] using h
  linarith

end AngularPaths

#print axioms AngularPaths.parameters
#print axioms AngularPaths.subcells
#print axioms AngularPaths.fractional
#print axioms AngularPaths.simultaneously
