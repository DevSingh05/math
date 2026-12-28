import Mathlib.Tactic
import Mathlib.MeasureTheory.Integral.Lebesgue.Add
import Mathlib.MeasureTheory.Integral.Lebesgue.DominatedConvergence

/-!
The normalized-counting obstruction in Moving.tex. This file assumes the
almost-everywhere convergence supplied by the metric approximation theorem.
It proves the deduction from that input for arbitrary measurable events.
-/

namespace NormalizedCounting

open Finset MeasureTheory Filter Topology
open scoped ENNReal

variable {α : Type*} [MeasurableSpace α]

/-- Normalized counts of an arbitrary sequence of measurable events. -/
noncomputable def ratio (lam : Measure α) (E : ℕ → Set α) (n : ℕ) (x : α) : ℝ≥0∞ :=
  (∑ i ∈ range n, lam (E i))⁻¹ *
   ∑ i ∈ range n, (E i).indicator (1 : α → ℝ≥0∞) x

theorem mass_bound {lam μ ν : Measure α} {c : ℝ≥0∞}
    (hν : ν ≪ lam) (hle : ν ≤ μ)
    (E : ℕ → Set α) (he : ∀ i, MeasurableSet (E i))
    (hsmall : ∀ i, μ (E i) ≤ c * lam (E i))
    (hconv : ∀ᵐ x ∂lam, Tendsto (fun n => ratio lam E n x) atTop (𝓝 1)) :
    ν Set.univ ≤ c := by
  have hm (i : ℕ) : Measurable ((E i).indicator (1 : α → ℝ≥0∞)) :=
    measurable_const.indicator (he i)
  have hs (n : ℕ) : Measurable (fun x =>
      ∑ i ∈ range n, (E i).indicator (1 : α → ℝ≥0∞) x) :=
    (range n).measurable_fun_sum (fun i _ => hm i)
  have hr (n : ℕ) : Measurable (ratio lam E n) :=
    measurable_const.mul (hs n)
  have hi (n : ℕ) : (∫⁻ x, ratio lam E n x ∂ν) ≤ c := by
    unfold ratio
    rw [lintegral_const_mul _ (hs n),
        lintegral_finsetSum _ (fun i _ => hm i)]
    let a := ∑ i ∈ range n, lam (E i)
    calc
      _ ≤ a⁻¹ * ∑ i ∈ range n, c * lam (E i) := by
        apply mul_le_mul_right
        refine sum_le_sum fun i _ => ?_
        rw [lintegral_indicator_one (he i)]
        exact (Measure.le_iff.mp hle _ (he i)).trans (hsmall i)
      _ = (a⁻¹ * a) * c := by rw [← mul_sum]; dsimp [a]; ac_rfl
      _ ≤ c := by simpa using mul_le_mul_left (ENNReal.inv_mul_le_one a) c
  have hlim : (fun x => liminf (fun n => ratio lam E n x) atTop) =ᵐ[ν]
      (fun _ => (1 : ℝ≥0∞)) := by
    filter_upwards [hconv.filter_mono hν.ae_le] with x hx
    exact hx.liminf_eq
  have hfatou := lintegral_liminf_le (μ := ν) (u := atTop) hr
  rw [lintegral_congr_ae hlim, lintegral_one] at hfatou
  exact hfatou.trans (liminf_le_of_frequently_le (Eventually.of_forall hi).frequently)

/-- If the losses can be arbitrarily small, no nonzero absolutely
continuous measure can sit below μ. -/
theorem no_ac {lam μ ν : Measure α}
    (hν : ν ≪ lam) (hle : ν ≤ μ)
    (hs : ∀ c : ℝ≥0∞, 0 < c → ∃ E : ℕ → Set α,
      (∀ i, MeasurableSet (E i)) ∧ (∀ i, μ (E i) ≤ c * lam (E i)) ∧
      (∀ᵐ x ∂lam, Tendsto (fun n => ratio lam E n x) atTop (𝓝 1))) :
    ν = 0 := by
  rw [← Measure.measure_univ_eq_zero]
  by_contra h
  obtain ⟨c,hc,hlt⟩ := exists_between (pos_iff_ne_zero.mpr h)
  obtain ⟨E,he,hsmall,hconv⟩ := hs c hc
  exact (not_le_of_gt hlt) (mass_bound hν hle E he hsmall hconv)

/-- With u = η ρ/g², a quadratic spectral bound K g² u² is exactly
(K η/2) times the arc mass 2 u ρ. -/
theorem arc_cost (η ρ K g : ℝ) (hg : 0 < g) :
    let u := η * ρ / g^2
    K * g^2 * u^2 = (K*η/2)*(2*u*ρ) := by
  dsimp
  field_simp

end NormalizedCounting

#print axioms NormalizedCounting.mass_bound
#print axioms NormalizedCounting.no_ac
#print axioms NormalizedCounting.arc_cost
