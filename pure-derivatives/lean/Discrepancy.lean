import Functional
import Mathlib.MeasureTheory.OuterMeasure.BorelCantelli
import Mathlib.MeasureTheory.Integral.Lebesgue.Add
import Mathlib.MeasureTheory.Measure.Typeclasses.Probability

/-!
# Atomicity from finite discrepancy estimates

A uniform bound on expected prefix disagreements bounds the sum of
the probabilities of all individual bit errors. Almost every tape then
differs from the reference tape in finitely many places. These tapes
form a countable set. The probability of the reference tape itself is
at least one minus the discrepancy budget. No independence is needed.
-/

open MeasureTheory Set TableForecast
open scoped ENNReal

namespace Discrepancy

noncomputable section

/-- Error at a specified bit. -/
def mismatch (A : Tape) (i : ℕ) : Set Tape := {y | y i ≠ A i}

/-- Number of disagreements below the specified prefix length. -/
def errors (A y : Tape) (n : ℕ) : ℕ :=
  ((Finset.range n).filter fun i => y i ≠ A i).card

/-- All finite modifications of the reference tape. -/
def changes (A : Tape) : Set Tape := {y | {i | y i ≠ A i}.Finite}

theorem mismatch_measurable (A : Tape) (i : ℕ) : MeasurableSet (mismatch A i) :=
  ((measurableSet_singleton (A i)).preimage (measurable_pi_apply i)).compl

theorem countable_changes (A : Tape) : (changes A).Countable := by
  let flip (s : Finset ℕ) : Tape := fun i => if i ∈ s then !(A i) else A i
  refine (countable_range flip).mono ?_
  intro y hy
  have h : {i | y i ≠ A i}.Finite := hy
  refine ⟨h.toFinset, ?_⟩
  funext i
  simp only [flip, h.mem_toFinset, mem_ofPred_eq]
  cases y i <;> cases A i <;> decide

theorem errors_eq (A y : Tape) (n : ℕ) :
    (errors A y n : ℝ≥0∞) =
      ∑ i ∈ Finset.range n, (mismatch A i).indicator (fun _ => (1 : ℝ≥0∞)) y := by
  simpa only [errors, indicator_apply, mismatch, mem_ofPred_eq] using
    (Finset.sum_boole (R := ℝ≥0∞) (fun i => y i ≠ A i) (Finset.range n)).symm

variable {μ : Measure Tape} {A : Tape} {η : ℝ≥0∞}

/-- The expectation is an actual integral of the number of errors. -/
theorem expected_errors (μ : Measure Tape) (A : Tape) (n : ℕ) :
    (∫⁻ y, (errors A y n : ℝ≥0∞) ∂μ) = ∑ i ∈ Finset.range n, μ (mismatch A i) := by
  simp_rw [errors_eq]
  rw [lintegral_finsetSum _ (fun i _ =>
    measurable_const.indicator (mismatch_measurable A i))]
  exact Finset.sum_congr rfl fun i _ => lintegral_indicator_one (mismatch_measurable A i)

theorem total_errors
    (h : ∀ n, (∫⁻ y, (errors A y n : ℝ≥0∞) ∂μ) ≤ η) :
    (∑' i, μ (mismatch A i)) ≤ η := by
  rw [ENNReal.tsum_eq_iSup_nat]
  exact iSup_le fun n => (expected_errors μ A n).symm.le.trans (h n)

/-- The first Borel--Cantelli lemma applied to the marginal error events. -/
theorem null_outside (hη : η ≠ ∞)
    (h : ∀ n, (∫⁻ y, (errors A y n : ℝ≥0∞) ∂μ) ≤ η) :
    μ (changes A)ᶜ = 0 :=
  ae_iff.mp (ae_finite_setOfPred_mem (s := mismatch A) (μ := μ)
    (ne_top_of_le_ne_top hη (total_errors h)))

theorem error_probability
    (h : ∀ n, (∫⁻ y, (errors A y n : ℝ≥0∞) ∂μ) ≤ η) :
    μ {A}ᶜ ≤ η := by
  have hsub : ({A} : Set Tape)ᶜ ⊆ ⋃ i, mismatch A i := by
    intro y hy
    by_contra hn
    exact hy (show y = A from funext fun i => by
      by_contra he
      exact hn (mem_iUnion.mpr ⟨i,he⟩))
  exact (measure_mono hsub).trans ((measure_iUnion_le _).trans (total_errors h))

theorem atom_lower [IsProbabilityMeasure μ]
    (h : ∀ n, (∫⁻ y, (errors A y n : ℝ≥0∞) ∂μ) ≤ η) :
    1 - η ≤ μ {A} := by
  have he := prob_compl_eq_one_sub (μ := μ) (measurableSet_singleton A).compl
  rw [compl_compl] at he
  exact (tsub_le_tsub_left (error_probability h) 1).trans he.symm.le

/-- Positive atoms must be finite modifications. -/
theorem atoms_subset (hη : η ≠ ∞)
    (h : ∀ n, (∫⁻ y, (errors A y n : ℝ≥0∞) ∂μ) ≤ η) :
    {y | 0 < μ {y}} ⊆ changes A := by
  intro y hy
  by_contra hn
  have hzero := measure_mono_null (singleton_subset_iff.mpr hn) (null_outside hη h)
  exact (ne_of_gt hy) hzero

/-- Removing null singletons from a countable carrier leaves full mass
on the positive singleton atoms. -/
theorem atomic_of_countable {C : Set Tape} (hc : C.Countable) (hn : μ Cᶜ = 0) :
    μ {y | 0 < μ {y}}ᶜ = 0 := by
  let D := {y ∈ C | μ {y} = 0}
  have hD : D.Countable := hc.mono fun _ hy => hy.1
  let : Countable D := hD
  have hz : μ (⋃ y : D, ({y.val} : Set Tape)) = 0 :=
    measure_iUnion_null fun y => y.property.2
  refine measure_mono_null ?_ (measure_union_null hn hz)
  intro y hy
  by_cases hm : y ∈ C
  · have hzero : μ {y} = 0 := nonpos_iff_eq_zero.mp (not_lt.mp hy)
    exact Or.inr (mem_iUnion.mpr ⟨⟨y,hm,hzero⟩,rfl⟩)
  · exact Or.inl hm

/-- The countable carrier, concentration on actual atoms and the
quantitative singleton estimate follow from one finite-prefix bound. -/
theorem concentration [IsProbabilityMeasure μ] (hη : η ≠ ∞)
    (h : ∀ n, (∫⁻ y, (errors A y n : ℝ≥0∞) ∂μ) ≤ η) :
    (changes A).Countable ∧ μ (changes A)ᶜ = 0 ∧
    {y | 0 < μ {y}} ⊆ changes A ∧ μ {y | 0 < μ {y}}ᶜ = 0 ∧ 1 - η ≤ μ {A} :=
  ⟨countable_changes A, null_outside hη h, atoms_subset hη h,
    atomic_of_countable (countable_changes A) (null_outside hη h), atom_lower h⟩

open Filter Topology

/-- The error-ratio law turns an eventual bound on the sum of the first
n bit-error fractions into a bound on the expected number of errors.
The starting stage is allowed to depend on n. -/
theorem expectation_of_ratios [IsFiniteMeasure μ] {r : ℕ → ℝ} {α p : ℝ} {Y : ℕ → Tape}
    (h0 : r 0 = 0) (hm : Monotone r) (ht : Tendsto r atTop (𝓝 α))
    (hlaw : ErrorRatio μ α r Y)
    (h : ∀ n, ∀ᶠ j in atTop,
      (∑ i ∈ Finset.range n, share (increment r) (fun l => α - r l)
        (fun s => Y s i ≠ A i) j) ≤ p) :
    ∀ n, (∫⁻ y, (errors A y n : ℝ≥0∞) ∂μ) ≤ ENNReal.ofReal p := by
  have hc (i : ℕ) : IsClopen (mismatch A i) :=
    (isClopen_discrete ({A i}ᶜ : Set Bool)).preimage (continuous_apply i)
  have hlim (i : ℕ) : Tendsto (share (increment r) (fun l => α - r l)
      (fun s => Y s i ≠ A i)) atTop (𝓝 (μ.real (mismatch A i))) :=
    law_of_error h0 hm ht hlaw _ (hc i)
  intro n
  have he : (∑ i ∈ Finset.range n, μ.real (mismatch A i)) ≤ p :=
    le_of_tendsto (tendsto_finsetSum (Finset.range n) (fun i _ => hlim i)) (h n)
  rw [expected_errors]
  apply le_trans _ (ENNReal.ofReal_le_ofReal he)
  rw [ENNReal.ofReal_sum_of_nonneg (fun _ _ => measureReal_nonneg)]
  exact le_of_eq (Finset.sum_congr rfl fun i _ =>
    (ofReal_measureReal (measure_ne_top μ (mismatch A i))).symm)

/-- The countable carrier and the large atom persist under any measurable
coding. In the application the coding is a continuous injection. -/
theorem coded [IsProbabilityMeasure μ] (hη : η ≠ ∞)
    (h : ∀ n, (∫⁻ y, (errors A y n : ℝ≥0∞) ∂μ) ≤ η)
    {T : Tape → Tape} (hT : Measurable T) :
    (T '' changes A).Countable ∧ μ.map T (T '' changes A)ᶜ = 0 ∧
    {y | 0 < μ.map T {y}} ⊆ T '' changes A ∧
    μ.map T {y | 0 < μ.map T {y}}ᶜ = 0 ∧ 1 - η ≤ μ.map T {T A} := by
  have hc := (countable_changes A).image T
  have hz : μ.map T (T '' changes A)ᶜ = 0 := by
    rw [Measure.map_apply hT hc.measurableSet.compl]
    exact measure_mono_null (fun y hy hmem => hy ⟨y,hmem,rfl⟩) (null_outside hη h)
  refine ⟨hc,hz,?_,atomic_of_countable hc hz,?_⟩
  · intro y hy
    by_contra hn
    exact (ne_of_gt hy) (measure_mono_null (singleton_subset_iff.mpr hn) hz)
  · rw [Measure.map_apply hT (measurableSet_singleton (T A))]
    exact (atom_lower h).trans (measure_mono (singleton_subset_iff.mpr rfl))

end
end Discrepancy

#print axioms Discrepancy.mismatch_measurable
#print axioms Discrepancy.countable_changes
#print axioms Discrepancy.errors_eq
#print axioms Discrepancy.expected_errors
#print axioms Discrepancy.total_errors
#print axioms Discrepancy.null_outside
#print axioms Discrepancy.error_probability
#print axioms Discrepancy.atom_lower
#print axioms Discrepancy.atoms_subset
#print axioms Discrepancy.atomic_of_countable
#print axioms Discrepancy.concentration
#print axioms Discrepancy.expectation_of_ratios
#print axioms Discrepancy.coded
