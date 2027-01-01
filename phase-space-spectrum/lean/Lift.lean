import BallRates
import Geometry
import Mathlib.Tactic.FieldSimp

/-!
# Matching product-cell estimates to all-radius dimensions

A count f of free positions, a sublinear overhead g and h transverse
coordinates give a common dimension pair for the two measures.
-/
open Filter MeasureTheory Topology Metric PhaseGeometry
noncomputable section
namespace PhaseDimension

private theorem dyadic_eq (n : ℕ) : side n = (2 : ℝ) ^ (-(n : ℝ)) := by
  rw [Real.rpow_neg (by norm_num), Real.rpow_natCast, side]

private theorem shift_exponents (r R : ℝ) (hr : 0 < r) (hR : 0 < R) :
    ∃ s : ℝ, 0 ≤ s ∧ (2:ℝ) ^ (-s) ≤ r ∧ R ≤ (2:ℝ) ^ s := by
  let s := |Real.logb 2 r| + |Real.logb 2 R|
  have hl : -s ≤ Real.logb 2 r := by
    unfold s
    linarith only [neg_le_abs (Real.logb 2 r),abs_nonneg (Real.logb 2 R)]
  have hu : Real.logb 2 R ≤ s :=
    (le_abs_self _).trans (le_add_of_nonneg_left (abs_nonneg _))
  refine ⟨s,add_nonneg (abs_nonneg _) (abs_nonneg _),?_,?_⟩
  · exact (Real.rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ)≤2) hl).trans_eq
      (Real.rpow_logb (by norm_num) (by norm_num) hr)
  · exact (Real.rpow_logb (by norm_num : (0:ℝ)<2) (by norm_num) hR).symm.trans_le
      (Real.rpow_le_rpow_of_exponent_le (by norm_num) hu)

theorem error_vanishes {g : ℕ → ℝ}
    (hg : Tendsto (fun n => g n / (n:ℝ)) atTop (𝓝 0)) :
    Tendsto (fun n : ℕ => (g n + 2*Real.logb 2 n) / n) atTop (𝓝 0) := by
  have hh := (Real.isLittleO_logb_id_atTop (b := 2)).tendsto_div_nhds_zero.comp
    (tendsto_natCast_atTop_atTop (R := ℝ))
  simpa only [Function.comp_def, id, add_div, mul_div_assoc, mul_zero,
    add_zero] using hg.add (hh.const_mul 2)

theorem lift {X : Type*} [PseudoMetricSpace X] [MeasurableSpace X]
    {small large : Measure X} [IsFiniteMeasure small] [IsFiniteMeasure large]
    {z : X} {h : ℕ} {r R a b : ℝ} {f g : ℕ → ℝ}
    (hdom : small ≤ large) (hr : 0 < r) (hR : 0 < R)
    (hf : Pair (fun n : ℕ => f n / n) a b)
    (hg : Tendsto (fun n : ℕ => g n / n) atTop (𝓝 0))
    (hgn : ∀ᶠ n in atTop, 0 ≤ g n)
    (hb : ∀ᶠ n : ℕ in atTop,
      (2:ℝ) ^ (-(f n + g n)) * side n ^ h ≤ small.real (ball z (R * side n)) ∧
      large.real (ball z (r * side n)) ≤ (n:ℝ)^2 * ((2:ℝ) ^ (-f n) * side n ^ h)) :
    localPair large z (h+a) (h+b) ∧ localPair small z (h+a) (h+b) := by
  obtain ⟨s,hs,hsr,hsR⟩ := shift_exponents r R hr hR
  apply simultaneous hdom hs hf (error_vanishes hg)
  filter_upwards [hb,hgn,eventually_ge_atTop (1:ℕ)] with n hn hgn' hn1
  have hn' : 1 ≤ (n:ℝ) := by exact_mod_cast hn1
  have hn0 : 0 < (n:ℝ) := by linarith
  have hlog := Real.logb_nonneg (by norm_num : (1:ℝ)<2) hn'
  have h2 : 0 < (2 : ℝ) := by norm_num
  constructor
  · have inc : R * side n ≤ (2:ℝ) ^ (-((n:ℝ)-s)) := by
      rw [dyadic_eq, show -((n:ℝ)-s) = s + -(n:ℝ) by ring, Real.rpow_add h2]
      exact mul_le_mul_of_nonneg_right hsR (Real.rpow_pos_of_pos h2 _).le
    apply le_trans _ (hn.1.trans (measureReal_mono (ball_subset_ball inc)))
    rw [dyadic_eq, ← Real.rpow_mul_natCast h2.le, ← Real.rpow_add h2]
    apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
    field_simp
    nlinarith
  · have inc : (2:ℝ) ^ (-((n:ℝ)+s)) ≤ r * side n := by
      rw [dyadic_eq, show -((n:ℝ)+s) = -s + -(n:ℝ) by ring, Real.rpow_add h2]
      exact mul_le_mul_of_nonneg_right hsr (Real.rpow_pos_of_pos h2 _).le
    apply le_trans (measureReal_mono (ball_subset_ball inc)) (hn.2.trans ?_)
    have sq : (n:ℝ)^2 = (2:ℝ) ^ (2*Real.logb 2 n) := by
      rw [two_mul, Real.rpow_add h2, Real.rpow_logb h2 (by norm_num) hn0, pow_two]
    rw [sq, dyadic_eq, ← Real.rpow_mul_natCast h2.le, ← Real.rpow_add h2, ← Real.rpow_add h2]
    apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
    field_simp
    nlinarith

#print axioms dyadic_eq
#print axioms shift_exponents
#print axioms error_vanishes
#print axioms lift

end PhaseDimension
