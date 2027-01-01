import Success

/-!
# One allocation preserves a countably supported forecast law

The allocated events are the same for all targets. The avoidance
hypothesis is at one fixed test level on a carrier of the law. All
cylinders have their stated input and output limits. Equality of the
total masses rules out loss to an additional continuous part.
-/

open MeasureTheory Set Filter Topology PiNat Realization
open scoped ENNReal
noncomputable section
namespace Atomic

variable {P σ μ : Measure Bits} [IsProbabilityMeasure P] [IsProbabilityMeasure μ]
    [IsFiniteMeasure σ] {s : Data} {β : ℝ} {k : ℕ} {x : Bits}

def prediction (s : Data) (β : ℝ) (x : Bits) (l j : ℕ) :=
  (∑' i, Forecast.agrees s x l (i+j)) / (β - ∑ i ∈ Finset.range j, s.d i)

theorem transfer (hf : CylinderSplit.Fair μ) (hd : HasSum s.d β)
    (hb : β ≤ 1) (hp : ∀ n, 0 < β - ∑ i ∈ Finset.range n, s.d i)
    (hx : x ∉ test μ s k)
    (hw : ∀ l, Tendsto (prediction s β x l) atTop (𝓝 (P.real (cylinder x l))))
    (hr : ∀ l, Tendsto (ratio μ s β k (cylinder x l)) atTop (𝓝 (σ.real (cylinder x l)))) :
    scale k * P.real {x} ≤ σ.real {x} := by
  have hs : 0 < scale k := by unfold scale; positivity
  rw [mul_comm, ← le_div_iff₀ hs]
  apply le_of_forall_lt
  intro p h
  obtain ⟨q,hq,hq'⟩ := exists_between h
  have hpred : Forecast.success s x β q := by
    intro l
    have hl : q < P.real (cylinder x l) := hq'.trans_le (measureReal_mono
      (singleton_subset_iff.mpr (self_mem_cylinder _ _)))
    exact ((hw l).eventually_const_lt hl).mono fun i hi =>
      ((lt_div_iff₀ (hp i)).mp hi).le
  have hlower (l : ℕ) : scale k * q ≤ σ.real (cylinder x l) :=
    ge_of_tendsto (hr l) (Forecast.eventual_bound hf hd hb hp hx hpred l)
  obtain ⟨hm,hi,he⟩ := Prefix.cylinder_basis x
  have ht := tendsto_measure_iInter_atTop (μ := σ) (s := cylinder x)
    (fun i => (hm i).nullMeasurableSet) hi ⟨0,measure_ne_top _ _⟩
  rw [he] at ht
  refine hq.trans_le ((le_div_iff₀ hs).mpr ?_)
  rw [mul_comm]
  exact ge_of_tendsto (ENNReal.tendsto_toReal (measure_ne_top _ _) |>.comp ht)
    (Eventually.of_forall hlower)

theorem countable_sum (ν : Measure Bits) {S : Set Bits} (hc : S.Countable) :
    ν S = ∑' y : S, ν {y.val} := by
  simpa using (tsum_measure_preimage_singleton (μ := ν) (f := id) hc
    (fun y _ => measurableSet_singleton y)).symm

theorem no_loss {S : Set Bits} (hc : S.Countable) (hfull : P Sᶜ = 0)
    (hm : σ univ = ENNReal.ofReal (scale k))
    (h : ∀ x ∈ S, scale k * P.real {x} ≤ σ.real {x}) :
    ENNReal.ofReal (scale k) • P = σ := by
  have hle : ENNReal.ofReal (scale k) • P ≤ σ := by
    apply Measure.le_iff.mpr
    intro A _
    have h₁ : P A ≤ P (A ∩ S) := by
      calc
        _ ≤ P ((A ∩ S) ∪ Sᶜ) := measure_mono (by grind)
        _ ≤ P (A ∩ S) + P Sᶜ := measure_union_le _ _
        _ = _ := by rw [hfull,add_zero]
    rw [Measure.smul_apply, smul_eq_mul]
    refine (mul_le_mul_of_nonneg_left h₁ (zero_le : (0 : ℝ≥0∞) ≤ ENNReal.ofReal (scale k))).trans (le_trans ?_ (measure_mono
      (show A ∩ S ⊆ A from inter_subset_left)))
    rw [countable_sum P (hc.mono inter_subset_right), countable_sum σ (hc.mono inter_subset_right),
      ← ENNReal.tsum_mul_left]
    apply ENNReal.tsum_le_tsum
    intro y
    have hh := ENNReal.ofReal_le_ofReal (h y.val y.property.2)
    rw [ENNReal.ofReal_mul (by unfold scale; positivity), measureReal_def, measureReal_def,
      ENNReal.ofReal_toReal (measure_ne_top _ _), ENNReal.ofReal_toReal (measure_ne_top _ _)] at hh
    exact hh
  have : IsFiniteMeasure (ENNReal.ofReal (scale k) • P) := ⟨by simp⟩
  exact Measure.eq_of_le_of_measure_univ_eq hle (by simp [hm])

#print axioms transfer
#print axioms countable_sum
#print axioms no_loss
end Atomic
