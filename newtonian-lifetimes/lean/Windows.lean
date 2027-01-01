import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.Tactic.Ring

/-!
The two-shift noncancellation argument, with a general translation-invariant
measure on the log-time axis. The nonzero integral hypothesis in particular
requires integrability, by the convention for the Bochner integral.
-/

open MeasureTheory Set Filter Topology

namespace EscapeWindows

private theorem tilt_shift (μ : Measure ℝ) [μ.IsAddRightInvariant]
    (C : ℝ → ℝ) (s h : ℝ) :
    (∫ x, Real.exp (-s * x) * C (x + h) ∂μ) =
    Real.exp (s * h) * ∫ x, Real.exp (-s * x) * C x ∂μ := by
  rw [← integral_add_right_eq_self (μ := μ) (fun x => Real.exp (-s * x) * C x) h,
    ← integral_const_mul]
  apply integral_congr_ae
  filter_upwards with x
  rw [← mul_assoc, ← Real.exp_add]
  ring_nf

/-- A nonzero exponential moment prevents a period, and analyticity
then makes coincident translates exceptional on each compact interval. -/
theorem finite_window_exceptions (μ : Measure ℝ) [μ.IsAddRightInvariant]
    (C : ℝ → ℝ) (hC : AnalyticOnNhd ℝ C univ)
    (s : ℝ) (hs : s ≠ 0)
    (hI : (∫ x, Real.exp (-s * x) * C x ∂μ) ≠ 0)
    (a b : ℝ) (hab : a ≠ b) {K : Set ℝ} (hK : IsCompact K) :
    {x ∈ K | C (x + a) = C (x + b)}.Finite := by
  have shift (h : ℝ) : AnalyticOnNhd ℝ (fun x => C (x + h)) univ := by
    intro x _
    exact (hC (x + h) (mem_univ _)).fun_comp (f := fun y : ℝ => y + h) (x := x)
      ((analyticAt_id (𝕜 := ℝ) (z := x)).add (analyticAt_const (v := h)))
  rcases (shift a).eqOn_or_eventually_ne_of_preconnected (shift b) isPreconnected_univ with h | h
  · have eq : (fun x => C (x + a)) = fun x => C (x + b) :=
      funext fun x => h (mem_univ x)
    have same := congrArg (fun f : ℝ → ℝ => ∫ x, Real.exp (-s * x) * f x ∂μ) eq
    change (∫ x, Real.exp (-s * x) * C (x + a) ∂μ) =
      ∫ x, Real.exp (-s * x) * C (x + b) ∂μ at same
    rw [tilt_shift, tilt_shift] at same
    exact (hab (mul_left_cancel₀ hs (Real.exp_injective (mul_right_cancel₀ hI same)))).elim
  · have mem : {x | C (x + a) ≠ C (x + b)} ∈ codiscreteWithin K :=
      (codiscreteWithin_mono (subset_univ K)) h
    exact (hK.finite_sdiff_of_mem_codiscreteWithin mem).subset
      fun _ hx => ⟨hx.1, fun hne => hne hx.2⟩

#print axioms EscapeWindows.finite_window_exceptions

end EscapeWindows
