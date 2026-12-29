import Mathlib.Tactic

/-! Polynomial identity and finite energy estimates for tapering a row. -/
namespace RowTaper
open Finset
variable {I : Type*}

theorem ratio (s : Finset I) (z x : ℂ) (a : I → ℂ) (ha : ∀ i ∈ s, z ≠ a i) :
    (∏ i ∈ s, (z * x - a i)) / (∏ i ∈ s, (z - a i)) =
    ∏ i ∈ s, (1 + z / (z - a i) * (x - 1)) := by
  rw [← prod_div_distrib]
  refine prod_congr rfl fun i hi => ?_
  have hn := sub_ne_zero.mpr (ha i hi)
  field_simp
  ring

theorem off_roots (z a : ℂ) (hz : ‖z‖ = 1) (s : ℝ) (hs : 0 < s)
    (h : s ≤ ‖z-a‖) : 1+‖a‖ ≤ (1+2/s)*‖z-a‖ := by
  have hy := norm_sub_le z (z-a)
  rw [sub_sub_cancel] at hy
  rw [add_mul, one_mul, div_mul_eq_mul_div]
  have hv : 2 ≤ 2 * ‖z-a‖ / s := (le_div_iff₀ hs).mpr (by linarith)
  linarith only [hy,hv,hz]

theorem product (s : Finset I) (z : ℂ) (a : I → ℂ) (d : ℝ) (hd : 0 < d)
    (hz : ‖z‖ = 1) (h : ∀ i ∈ s, d ≤ ‖z-a i‖) :
    (∏ i ∈ s, (1+‖a i‖)) ≤ (1+2/d)^s.card * ‖∏ i ∈ s, (z-a i)‖ := by
  have he := prod_le_prod (s:=s)
    (f:=fun i => 1+‖a i‖) (g:=fun i => (1+2/d)*‖z-a i‖)
    (fun i _ => by positivity) (fun i hi => off_roots z (a i) hz d hd (h i hi))
  simpa [prod_mul_distrib, norm_prod] using he

theorem reweight (s : Finset I) (a b : I → ℝ)
    (ha : ∀ i ∈ s, 0 ≤ a i) (hb : ∀ i ∈ s, 0 ≤ b i)
    (na : ∑ i ∈ s, a i ^ 2 = 1) (e : ℝ) (he : 0 ≤ e)
    (near : ∑ i ∈ s, (a i-b i)^2 ≤ e^2) :
    1-2*e ≤ ∑ i ∈ s, min (a i^2) (b i^2) := by
  have hs : ∑ i ∈ s, (a i^2 - min (a i^2) (b i^2)) ≤
        ∑ i ∈ s, 2 * (a i * |a i - b i|) := by
    refine sum_le_sum fun i hi => ?_
    rcases le_total (a i) (b i) with hu|hu
    · rw [min_eq_left (pow_le_pow_left₀ (ha i hi) hu 2), sub_self]
      exact mul_nonneg (by norm_num) (mul_nonneg (ha i hi) (abs_nonneg _))
    · rw [min_eq_right (pow_le_pow_left₀ (hb i hi) hu 2),abs_of_nonneg (sub_nonneg.mpr hu)]
      nlinarith [sq_nonneg (a i - b i)]
  have hh := sum_mul_sq_le_sq_mul_sq s a (fun i => |a i-b i|)
  simp only [sq_abs, na, one_mul] at hh
  rw [sum_sub_distrib,na,← mul_sum] at hs
  have he' := le_of_sq_le_sq (hh.trans near) he
  linarith only [he',hs]

end RowTaper
#print axioms RowTaper.ratio
#print axioms RowTaper.off_roots
#print axioms RowTaper.product
#print axioms RowTaper.reweight
