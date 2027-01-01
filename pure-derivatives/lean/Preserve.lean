import Atomic
import Discrepancy

/-!
# Preservation of a law concentrated on finite alterations

A single indicator of disagreement is charged at each altered position.
The expected bound is simultaneous over all prefix lengths. The final
coding and the two laws on cylinders are supplied explicitly.
-/
open MeasureTheory Set Filter Topology PiNat Realization Discrepancy
open scoped ENNReal
noncomputable section
namespace Atomic

theorem preserve {P μ σ : Measure Bits} [IsProbabilityMeasure P] [IsProbabilityMeasure μ]
    [IsFiniteMeasure σ] {s : Data} {β : ℝ} {k : ℕ} {A : Bits} {η : ℝ≥0∞}
    (hη : η ≠ ∞) (herr : ∀ n, (∫⁻ y, (errors A y n : ℝ≥0∞) ∂P) ≤ η)
    {T : Bits → Bits} (hT : Measurable T)
    (hf : CylinderSplit.Fair μ) (hd : HasSum s.d β)
    (hb : β ≤ 1) (hp : ∀ n, 0 < β - ∑ i ∈ Finset.range n, s.d i)
    (hx : ∀ x ∈ T '' changes A, x ∉ test μ s k)
    (hw : ∀ x l, Tendsto (prediction s β x l) atTop (𝓝 ((P.map T).real (cylinder x l))))
    (hr : ∀ x l, Tendsto (ratio μ s β k (cylinder x l)) atTop (𝓝 (σ.real (cylinder x l))))
    (hm : σ univ = ENNReal.ofReal (scale k)) :
    σ = ENNReal.ofReal (scale k) • P.map T ∧
    σ {x | 0 < σ {x}}ᶜ = 0 ∧ {x | 0 < σ {x}} ⊆ T '' changes A ∧
    ENNReal.ofReal (scale k) * (1-η) ≤ σ {T A} := by
  obtain ⟨hc,hfull,_,_,hl⟩ := coded hη herr hT
  have : IsProbabilityMeasure (P.map T) := ⟨by rw [Measure.map_apply hT MeasurableSet.univ, preimage_univ, measure_univ]⟩
  have he : ENNReal.ofReal (scale k) • P.map T = σ :=
    no_loss hc hfull hm (fun x h => transfer hf hd hb hp (hx x h) (hw x) (hr x))
  have hz : σ (T '' changes A)ᶜ = 0 := by rw [← he]; simp [hfull]
  refine ⟨he.symm,atomic_of_countable hc hz,?_,?_⟩
  · intro x h
    by_contra hn
    exact (ne_of_gt h) (measure_mono_null (singleton_subset_iff.mpr hn) hz)
  · rw [← he, Measure.smul_apply, smul_eq_mul]
    exact mul_le_mul_of_nonneg_left hl zero_le

#print axioms preserve
end Atomic
