import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

section CapPart

/-!
# Trace on a shallow cap

The lateral measure can be planar measure restricted to the projection of
the cap. The depth bound and the lateral area bound are geometric inputs.
The powers here come from integrating actual functions along vertical
lines and then over the lateral measure.
-/

open Set MeasureTheory Filter
open scoped ContDiff Topology
noncomputable section

namespace VacuumRate.Cap

variable {X : Type*} [MeasurableSpace X] {μ : Measure X} [IsFiniteMeasure μ]
  {D : ℝ}

/-- Cauchy–Schwarz against the constant function, with an upper bound on mass. -/
theorem integral_sq_bound {g : X → ℝ} (hD : 0 < D) (hm : μ.real univ ≤ D)
    (hg : Integrable g μ) (hg2 : Integrable (fun x => g x ^ 2) μ) :
    (∫ x, g x ∂μ) ^ 2 ≤ D * ∫ x, g x ^ 2 ∂μ := by
  let A := ∫ x, g x ∂μ
  have h := integral_mono (hg.const_mul (2 * D * A))
    ((hg2.const_mul (D ^ 2)).add (integrable_const (A ^ 2))) (by
      intro x
      change 2 * D * A * g x ≤ D ^ 2 * g x ^ 2 + A ^ 2
      nlinarith only [sq_nonneg (D * g x - A)])
  change (∫ x, 2 * D * A * g x ∂μ) ≤ ∫ x, D ^ 2 * g x ^ 2 + A ^ 2 ∂μ at h
  rw [integral_const_mul, integral_add (hg2.const_mul _) (integrable_const _),
    integral_const_mul, integral_const, smul_eq_mul] at h
  change 2 * D * A * A ≤ _ at h
  change A ^ 2 ≤ _
  apply le_of_mul_le_mul_left _ hD
  nlinarith only [h, mul_le_mul_of_nonneg_right hm (sq_nonneg A)]

private theorem length_Ioc {u : ℝ} (hu : 0 ≤ u) :
    (volume.restrict (Ioc 0 u)).real univ = u := by
  rw [measureReal_restrict_apply_univ, Real.volume_real_Ioc, sub_zero, max_eq_left hu]

/-- One application of the fundamental theorem followed by Cauchy–Schwarz. -/
theorem one_step {f : ℝ → ℝ} {u : ℝ} (hD : 0 < D) (hu : u ∈ Icc 0 D)
    (hf : ContDiff ℝ ∞ f) (hz : f 0 = 0) :
    f u ^ 2 ≤ D * ∫ y in Ioc 0 D, deriv f y ^ 2 := by
  obtain ⟨hd, hd'⟩ := contDiff_infty_iff_deriv.mp hf
  have hc := hd'.continuous
  have he := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun x _ => (hd x).hasDerivAt) (hc.intervalIntegrable 0 u)
  rw [intervalIntegral.integral_of_le hu.1, hz, sub_zero] at he
  have h := integral_sq_bound (μ := volume.restrict (Ioc 0 u)) (g := deriv f)
    hD ((length_Ioc hu.1).trans_le hu.2) hc.integrableOn_Ioc (hc.pow 2).integrableOn_Ioc
  rw [he] at h
  exact h.trans (mul_le_mul_of_nonneg_left
    (setIntegral_mono_set (hc.pow 2).integrableOn_Ioc
      (Eventually.of_forall fun y => sq_nonneg (deriv f y))
      (Eventually.of_forall fun _ hy => ⟨hy.1, hy.2.trans hu.2⟩)) hD.le)

/-- The squared vertical trace estimate for a function with vanishing jets. -/
theorem vertical {f : ℝ → ℝ} {u : ℝ} {m : ℕ} (hm : 1 ≤ m) (hD : 0 < D)
    (hu : u ∈ Icc 0 D) (hf : ContDiff ℝ ∞ f) (hz : ∀ j < m, iteratedDeriv j f 0 = 0) :
    f u ^ 2 ≤ D ^ (2 * m - 1) * ∫ y in Ioc 0 D, iteratedDeriv m f y ^ 2 := by
  induction m, hm using Nat.le_induction generalizing f u with
  | base =>
    have h0 : f 0 = 0 := by simpa only [iteratedDeriv_zero] using hz 0 (by decide)
    simpa only [show 2 * 1 - 1 = 1 by decide, pow_one, iteratedDeriv_one] using
      one_step hD hu hf h0
  | succ n hn ih =>
    have h0 : f 0 = 0 := by simpa only [iteratedDeriv_zero] using hz 0 (by omega)
    have hd := (contDiff_infty_iff_deriv.mp hf).2
    have hz' (j : ℕ) (hj : j < n) : iteratedDeriv j (deriv f) 0 = 0 := by
      rw [← iteratedDeriv_succ']
      exact hz (j + 1) (by omega)
    let B := D ^ (2 * n - 1) * ∫ y in Ioc 0 D, iteratedDeriv n (deriv f) y ^ 2
    have hs : (∫ x in Ioc 0 D, deriv f x ^ 2) ≤ ∫ _x in Ioc 0 D, B := by
      apply integral_mono_ae (hd.continuous.pow 2).integrableOn_Ioc (integrable_const _)
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with x hx
      exact ih ⟨hx.1.le, hx.2⟩ hd hz'
    rw [integral_const, length_Ioc hD.le, smul_eq_mul] at hs
    refine (one_step hD hu hf h0).trans
      ((mul_le_mul_of_nonneg_left hs hD.le).trans_eq ?_)
    dsimp [B]
    rw [iteratedDeriv_succ', show 2 * (n + 1) - 1 = (2 * n - 1) + 2 by omega, pow_add]
    ring

private theorem negative_jets {f : ℝ → ℝ} (hz : ∀ y < 0, f y = 0) (n : ℕ)
  : EqOn (iteratedDeriv n f) (fun _ => 0) (Iio 0) := by
  induction n with
  | zero => rw [iteratedDeriv_zero]; exact fun y hy => hz y hy
  | succ k ih =>
    rw [iteratedDeriv_succ]
    intro y hy
    have he : iteratedDeriv k f =ᶠ[𝓝 y] fun _ => 0 :=
      (isOpen_Iio.eventually_mem hy).mono fun _ hx => ih hx
    rw [he.deriv_eq, deriv_const]

/-- Smooth zero-side data have all their vertical jets zero on the face. -/
theorem zero_jets {f : ℝ → ℝ} (hf : ContDiff ℝ ∞ f)
    (hz : ∀ y < 0, f y = 0) (j : ℕ) : iteratedDeriv j f 0 = 0 := by
  have hc : Continuous (iteratedDeriv j f) := by
    rw [iteratedDeriv_eq_iterate]
    exact (hf.iterate_deriv j).continuous
  exact (negative_jets hz j).closure hc continuous_const (by simp [closure_Iio])

/-- Vertical energy at a single lateral coordinate, integrated up to the
uniform depth bound rather than the variable graph height. -/
def energy (m : ℕ) (D : ℝ) (f : ℝ → ℝ) : ℝ :=
  ∫ y in Ioc 0 D, iteratedDeriv m f y ^ 2

/-- Bounds for the squared L² norm and the L¹ norm. The measure is already restricted
to the lateral projection. A function may be a previously differentiated
slice field. In that case m is the number of derivatives still available. -/
theorem cap_trace {F : X → ℝ → ℝ} {u : X → ℝ} {m : ℕ} {M : ℝ}
    (hm : 1 ≤ m) (hD : 0 < D) (hM : 0 ≤ M)
    (hu : ∀ᵐ x ∂μ, u x ∈ Icc 0 D) (harea : μ.real univ ≤ D)
    (hf : ∀ᵐ x ∂μ, ContDiff ℝ ∞ (F x)) (hz : ∀ᵐ x ∂μ, ∀ y < 0, F x y = 0)
    (htr : Measurable (fun x => F x (u x)))
    (he : Integrable (fun x => energy m D (F x)) μ)
    (hbound : (∫ x, energy m D (F x) ∂μ) ≤ M ^ 2) :
    (∫ x, F x (u x) ^ 2 ∂μ) ≤ D ^ (2 * m - 1) * M ^ 2 ∧
    (∫ x, |F x (u x)| ∂μ) ≤ D ^ m * M := by
  have hv : ∀ᵐ x ∂μ, F x (u x) ^ 2 ≤ D ^ (2 * m - 1) * energy m D (F x) := by
    filter_upwards [hu, hf, hz] with x hx hs h0
    exact vertical hm hD hx hs (fun j _ => zero_jets hs h0 j)
  have hp := he.const_mul (D ^ (2 * m - 1))
  have hi : Integrable (fun x => F x (u x) ^ 2) μ := by
    refine hp.mono' (htr.pow_const 2).aestronglyMeasurable ?_
    filter_upwards [hv] with x hx
    rwa [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
  have h2 := integral_mono_ae hi hp hv
  rw [integral_const_mul] at h2
  have hl2 := h2.trans (mul_le_mul_of_nonneg_left hbound (by positivity))
  refine ⟨hl2, ?_⟩
  have ha : Integrable (fun x => |F x (u x)|) μ := by
    refine (hi.add (integrable_const (1 : ℝ))).mono' (continuous_abs.measurable.comp htr).aestronglyMeasurable ?_
    refine Eventually.of_forall fun x => ?_
    change ‖|F x (u x)|‖ ≤ F x (u x) ^ 2 + 1
    rw [Real.norm_eq_abs, abs_abs]
    nlinarith only [sq_nonneg (|F x (u x)| - 1), sq_abs (F x (u x)), sq_nonneg (F x (u x))]
  have hi' : Integrable (fun x => |F x (u x)| ^ 2) μ := by simpa only [sq_abs] using hi
  have h1 := integral_sq_bound hD harea ha hi'
  simp only [sq_abs] at h1
  apply le_of_sq_le_sq _ (by positivity)
  refine h1.trans ((mul_le_mul_of_nonneg_left hl2 hD.le).trans_eq ?_)
  rw [← mul_assoc, ← pow_succ', show 2 * m - 1 + 1 = 2 * m by omega,
      Nat.mul_comm 2 m, pow_mul, mul_pow]

/-- Explicit time powers for the trace of the ℓ-th vertical derivative.
The area and height constants may be enlarged to a common C. -/
theorem derivative_trace {F : X → ℝ → ℝ} {u : X → ℝ} {ℓ b : ℕ} {M C t : ℝ}
    (hℓ : ℓ < b) (hC : 0 < C) (ht : 0 < t) (hM : 0 ≤ M)
    (hu : ∀ᵐ x ∂μ, u x ∈ Icc 0 (C * t)) (harea : μ.real univ ≤ C * t)
    (hf : ∀ᵐ x ∂μ, ContDiff ℝ ∞ (F x)) (hz : ∀ᵐ x ∂μ, ∀ y < 0, F x y = 0)
    (htr : Measurable (fun x => iteratedDeriv ℓ (F x) (u x)))
    (he : Integrable (fun x => energy b (C * t) (F x)) μ)
    (hbound : (∫ x, energy b (C * t) (F x) ∂μ) ≤ M ^ 2) :
    (∫ x, iteratedDeriv ℓ (F x) (u x) ^ 2 ∂μ) ≤ (C * t) ^ (2 * (b - ℓ) - 1) * M ^ 2 ∧
    (∫ x, |iteratedDeriv ℓ (F x) (u x)| ∂μ) ≤ (C * t) ^ (b - ℓ) * M := by
  have henergy (x : X) :
      energy (b - ℓ) (C * t) (iteratedDeriv ℓ (F x)) = energy b (C * t) (F x) := by
    have hd : iteratedDeriv (b - ℓ) (iteratedDeriv ℓ (F x)) = iteratedDeriv b (F x) := by
      rw [iteratedDeriv_eq_iterate, iteratedDeriv_eq_iterate, iteratedDeriv_eq_iterate,
          ← Function.iterate_add_apply, Nat.sub_add_cancel hℓ.le]
    simp only [energy, hd]
  refine cap_trace (m := b - ℓ) (by omega) (mul_pos hC ht) hM hu harea ?_ ?_ htr ?_ ?_
  · filter_upwards [hf] with x hx
    rw [iteratedDeriv_eq_iterate]
    exact hx.iterate_deriv ℓ
  · filter_upwards [hz] with x hx
    exact fun _ hy => negative_jets hx ℓ hy
  · simpa only [henergy] using he
  · simpa only [henergy] using hbound

#print axioms integral_sq_bound
#print axioms length_Ioc
#print axioms one_step
#print axioms vertical
#print axioms negative_jets
#print axioms zero_jets
#print axioms cap_trace
#print axioms derivative_trace

end VacuumRate.Cap

end
end CapPart
