import Category
import Inference

section NoiseCostPart

open Filter Topology MeasureTheory
open scoped NNReal
noncomputable section
namespace VacuumRate
open Tidal

theorem bounded_energy {v : Variances} {σ f g : Record}
    (hv : ∀ i, (v i : ℝ) = σ i ^ 2)
    (h : ∀ᶠ k in atTop, |f k - g k| ≤ time k * σ k) :
    Summable (energy v f g) := by
  apply Summable.of_norm_bounded_eventually
    (summable_geometric_of_lt_one (r := (1/2:ℝ)) (by norm_num) (by norm_num))
  rw [Nat.cofinite_eq_atTop]
  filter_upwards [h] with k hk
  have hs := pow_le_pow_left₀ (abs_nonneg _) hk 2
  rw [sq_abs,mul_pow] at hs
  have e : energy v f g k = (f k - g k)^2 / (σ k)^2 := by
    simp [energy,precision,hv,div_eq_mul_inv]
  rw [e,Real.norm_of_nonneg (by positivity)]
  apply le_trans _ (show time k ^ 2 ≤ time k by
    simpa using pow_le_pow_of_le_one (time_pos k).le (time_le_one k) (show 1 ≤ 2 by decide))
  rcases eq_or_ne (σ k) 0 with h0|h0
  · rw [h0]
    simp [sq_nonneg]
  exact (div_le_iff₀ (by positivity)).mpr hs

theorem below_threshold {v : Variances} {σ f g : Record}
    (hv : ∀ i, (v i : ℝ) = σ i ^ 2) (hpos : ∀ i, v i ≠ 0)
    (hσ : ¬ Beats σ) (hf : Flat (fun k => f k - g k)) :
    law v f ≪ law v g ∧ law v g ≪ law v f := by
  have hh : ∀ᶠ k in atTop, |f k - g k| ≤ time k * σ k := by
    unfold Beats at hσ
    push Not at hσ
    obtain ⟨d,N,hN⟩ := hσ
    filter_upwards [hf (d+1),eventually_ge_atTop N] with k hk hkn
    rw [pow_succ,mul_comm] at hk
    exact hk.trans (mul_le_mul_of_nonneg_left (hN k hkn) (time_pos k).le)
  exact equivalent hpos (bounded_energy hv hh)

#print axioms bounded_energy
#print axioms below_threshold
end VacuumRate

end
end NoiseCostPart
