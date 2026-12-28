import AllProducts
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
From the logarithmic comparison and the splitting inequality to a fourth
root at every large cutoff. The logarithmic estimate is an input here.
-/
open Finset Real
noncomputable section
namespace ProductShadow

/-- Choosing U = 1 + J makes the error in the comparison bounded. -/
lemma linear_excess {C Y J : ℝ} (hC : 0 ≤ C) (hJ : 0 ≤ J)
    (hcomp : ∀ U : ℝ, 1 ≤ U → U ≤ Y → log (Y/U) ≤ C*(1+J/U)) :
    Y ≤ exp (2*C) * (1+J) := by
  have hpos : 0 < 1 + J := by positivity
  by_cases h : 1+J ≤ Y
  · have hy : 0 < Y := hpos.trans_le h
    have hratio : J/(1+J) ≤ 1 := (div_le_one hpos).mpr (by linarith)
    have hlog : log (Y/(1+J)) ≤ 2*C := by
      refine (hcomp (1+J) (by linarith) h).trans ?_
      linarith only [mul_le_mul_of_nonneg_left hratio hC]
    exact (div_le_iff₀ hpos).mp ((Real.log_le_iff_le_exp (by positivity)).mp hlog)
  · exact (le_of_not_ge h).trans (le_mul_of_one_le_left hpos.le
      (Real.one_le_exp (by positivity)))

/-- A convenient explicit threshold for absorbing the empty exceptional set. -/
def countConstant (C B : ℝ) : ℝ :=
  2 * exp (2*C) * (1 + 384 * (1+4*B^2))

theorem fourth_power {S E : Finset ℕ} {C B X Y : ℝ}
    (hC : 0 ≤ C) (hXY : X = 2*((E.card:ℝ)+1)*Y)
    (hS : ∀ q ∈ S, 0 < q) (hsub : S ⊆ E) (R : ℕ → ℝ)
    (hsplit : ∀ q ∈ S, ∀ i : ℕ, 1 ≤ i → i ≤ E.card+1 → q*i ∉ E →
      (R q)^2 ≤ 4*B^2*(i:ℝ)^3)
    (hcomp : ∀ U : ℝ, 1 ≤ U → U ≤ Y →
      log (Y/U) ≤ C*(1+(∑ q ∈ S, (1+(R q)^2))/U)) :
    X ≤ countConstant C B * ((E.card:ℝ)+1)^4 := by
  let F : ℝ := E.card
  let J := ∑ q ∈ S, (1+(R q)^2)
  let D := 384 * (1+4*B^2)
  have hF : 0 ≤ F := by unfold F; positivity
  have hD : 0 ≤ D := by unfold D; positivity
  have hJ : 0 ≤ J := sum_nonneg (fun q _ => by positivity)
  have hupper : J ≤ D * F^3 := split_excess hS hsub R B hsplit
  have hcost : 1+J ≤ (1+D)*(F+1)^3 := by
    rw [add_mul,one_mul]
    exact add_le_add (one_le_pow₀ (by linarith))
      (hupper.trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hF (by linarith) 3) hD))
  calc
    _ = 2*(F+1)*Y := hXY
    _ ≤ 2*(F+1)*(exp (2*C)*(1+J)) :=
      mul_le_mul_of_nonneg_left (linear_excess hC hJ hcomp) (by positivity)
    _ ≤ 2*(F+1)*(exp (2*C)*((1+D)*(F+1)^3)) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hcost (by positivity)) (by positivity)
    _ = _ := by unfold countConstant D F; ring

/-- The constant is independent of the finite set, its size, and the cutoff. -/
theorem fourth_root {S E : Finset ℕ} {C B X Y : ℝ}
    (hC : 0 ≤ C) (hXY : X = 2*((E.card:ℝ)+1)*Y)
    (hX : countConstant C B < X)
    (hS : ∀ q ∈ S, 0 < q) (hsub : S ⊆ E) (R : ℕ → ℝ)
    (hsplit : ∀ q ∈ S, ∀ i : ℕ, 1 ≤ i → i ≤ E.card+1 → q*i ∉ E →
      (R q)^2 ≤ 4*B^2*(i:ℝ)^3)
    (hcomp : ∀ U : ℝ, 1 ≤ U → U ≤ Y →
      log (Y/U) ≤ C*(1+(∑ q ∈ S, (1+(R q)^2))/U)) :
    (X/(16 * countConstant C B)) ^ ((1:ℝ)/4) ≤ (E.card:ℝ) := by
  have h := fourth_power hC hXY hS hsub R hsplit hcomp
  have hK : 0 < countConstant C B := by unfold countConstant; positivity
  have hx : 0 < X := hK.trans hX
  have hp : 1 ≤ E.card := by
    by_contra! hz
    have hn : E.card = 0 := by omega
    apply hX.not_ge
    simpa only [hn,Nat.cast_zero,zero_add,one_pow,mul_one] using h
  have hf : 1 ≤ (E.card:ℝ) := by exact_mod_cast hp
  have hdiv : X/(16 * countConstant C B) ≤ (E.card:ℝ)^4 := by
    apply (div_le_iff₀ (by positivity)).mpr
    refine h.trans ?_
    calc
      _ ≤ countConstant C B * (2*(E.card:ℝ))^4 :=
        mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) (by linarith) 4) hK.le
      _ = _ := by ring
  refine (Real.rpow_le_rpow (by positivity) hdiv (show (0:ℝ) ≤ 1/4 by norm_num)).trans_eq ?_
  rw [← Real.rpow_natCast_mul (by positivity)]
  norm_num

end ProductShadow
