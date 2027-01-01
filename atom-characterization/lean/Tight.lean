import Mathlib.MeasureTheory.Measure.Continuity
import Mathlib.MeasureTheory.Measure.Typeclasses.Probability

/-!
# Infinitely many accurate rows in a complexity table

R n l is the event that a bit table has a one in row n, column l.
On valid tables the first one h(n) exists and is at most K(n).
The moving-interval estimate supplies the implication that if R n l
has probability greater than q, then K(n) ≤ l + a, uniformly in n,l.

For a fixed q, the set of valid tables with infinitely many rows accurate
within a has probability at least 1 − q. If there are such implications
for arbitrarily small q, almost every table admits some finite constant.
-/

open MeasureTheory Set Filter
open scoped ENNReal

noncomputable section

namespace TightTables

variable {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]

/-- A lower bound on the probabilities of individual events gives the
same bound on the probability of belonging to infinitely many of them. -/
theorem tail_bound (E : ℕ → Set Ω) (hE : ∀ n, MeasurableSet (E n))
    (p : ℝ≥0∞) (hp : ∀ n, p ≤ μ (E n)) :
    p ≤ μ (⋂ N, ⋃ n ≥ N, E n) := by
  let U (N : ℕ) := ⋃ n ≥ N, E n
  have hm (N : ℕ) : MeasurableSet (U N) :=
    MeasurableSet.iUnion fun n => MeasurableSet.iUnion fun _ => hE n
  have hanti : Antitone U := by
    intro i j hij y hy
    obtain ⟨n, hn, h⟩ := mem_iUnion₂.mp hy
    exact mem_iUnion₂.mpr ⟨n, hij.trans hn, h⟩
  have ht := tendsto_measure_iInter_atTop (μ := μ)
    (fun i => (hm i).nullMeasurableSet) hanti ⟨0, measure_ne_top μ _⟩
  apply ge_of_tendsto ht
  refine Eventually.of_forall fun n => (hp n).trans (measure_mono ?_)
  exact fun _ hy => mem_iUnion₂.mpr ⟨n, le_rfl, hy⟩

variable (R : ℕ → ℕ → Set Ω) (K : ℕ → ℕ)

/-- A row is monotone and has already switched to one by column K n. -/
def valid (y : Ω) : Prop :=
  ∀ n, y ∈ R n (K n) ∧ ∀ i j : ℕ, i ≤ j → y ∈ R n i → y ∈ R n j

def first (y : Ω) (n : ℕ) : ℕ := sInf {l : ℕ | y ∈ R n l}

omit [IsProbabilityMeasure μ] in
/-- Each individual forbidden bit pattern has zero probability. Countably
many rows and columns allow one common set of probability one. -/
theorem valid_ae (hfull : ∀ n, μ ((R n (K n))ᶜ) = 0)
    (hmono : ∀ n i j, i ≤ j → μ (R n i \ R n j) = 0) :
    ∀ᵐ y ∂μ, valid R K y := by
  refine ae_all_iff.mpr fun n => ?_
  have h : ∀ᵐ y ∂μ, y ∈ R n (K n) := ae_iff.mpr (hfull n)
  refine h.and (ae_all_iff.mpr fun i => ae_all_iff.mpr fun j => ?_)
  apply ae_iff.mpr
  by_cases hij : i ≤ j
  · refine measure_mono_null ?_ (hmono n i j hij)
    intro y hy
    exact ⟨by by_contra hn; exact hy (fun _ h' => (hn h').elim),
      fun h' => hy (fun _ _ => h')⟩
  · simp [hij]

omit [MeasurableSpace Ω] in
theorem first_spec {y : Ω} (hy : valid R K y) (n : ℕ) :
    first R y n ≤ K n ∧ ∀ l, y ∈ R n l ↔ first R y n ≤ l := by
  have h := (hy n).1
  have hmin : y ∈ R n (first R y n) :=
    Nat.sInf_mem (s := {l : ℕ | y ∈ R n l}) ⟨K n, h⟩
  exact ⟨Nat.sInf_le (s := {l : ℕ | y ∈ R n l}) h, fun l =>
    ⟨fun h' => Nat.sInf_le (s := {j : ℕ | y ∈ R n j}) h',
      fun h' => (hy n).2 _ l h' hmin⟩⟩

/-- The bound fails exactly when the table has a one strictly before
column K n − a. The separate small-K case avoids truncated subtraction. -/
def accurate (a n : ℕ) : Set Ω :=
  if a < K n then (R n (K n - a - 1))ᶜ else univ

omit [MeasurableSpace Ω] in
theorem accurate_iff {y : Ω} (hy : valid R K y) (a n : ℕ) :
    y ∈ accurate R K a n ↔ K n ≤ first R y n + a := by
  unfold accurate
  split
  · rw [mem_compl_iff, (first_spec R K hy n).2]
    omega
  · exact iff_of_true (mem_univ _) (by omega)

theorem accurate_bound (hm : ∀ n l, MeasurableSet (R n l))
    (q : ℝ≥0∞) (a : ℕ) (hh : ∀ n l, q < μ (R n l) → K n ≤ l + a) (n : ℕ) :
    MeasurableSet (accurate R K a n) ∧ 1 - q ≤ μ (accurate R K a n) := by
  unfold accurate
  split
  · refine ⟨(hm _ _).compl, ?_⟩
    rw [prob_compl_eq_one_sub (hm _ _)]
    apply tsub_le_tsub_left
    apply le_of_not_gt
    intro h
    have h' := hh n _ h
    omega
  · exact ⟨MeasurableSet.univ, by rw [measure_univ]; exact tsub_le_self⟩

def oftenAccurate (a : ℕ) : Set Ω :=
  ⋂ N, ⋃ n ≥ N, accurate R K a n

omit [MeasurableSpace Ω] in
theorem often_spec {y : Ω} (hy : valid R K y) (a : ℕ) :
    y ∈ oftenAccurate R K a ↔ ∀ N, ∃ n ≥ N, K n ≤ first R y n + a := by
  constructor
  · intro h N
    obtain ⟨n, hn, hmem⟩ := mem_iUnion₂.mp (mem_iInter.mp h N)
    exact ⟨n, hn, (accurate_iff R K hy a n).mp hmem⟩
  · intro h
    refine mem_iInter.mpr fun N => ?_
    obtain ⟨n, hn, hmem⟩ := h N
    exact mem_iUnion₂.mpr ⟨n, hn, (accurate_iff R K hy a n).mpr hmem⟩

theorem often_bound (hm : ∀ n l, MeasurableSet (R n l))
    (q : ℝ≥0∞) (a : ℕ) (hh : ∀ n l, q < μ (R n l) → K n ≤ l + a) :
    1 - q ≤ μ (oftenAccurate R K a) := by
  have h := accurate_bound μ R K hm q a hh
  exact tail_bound μ _ (fun n => (h n).1) _ (fun n => (h n).2)

/-- At the median threshold, at least half the tables have valid rows
and furnish infinitely many accurate lengths with the same constant. -/
theorem median (hm : ∀ n l, MeasurableSet (R n l))
    (hv : ∀ᵐ y ∂μ, valid R K y) (a : ℕ)
    (hh : ∀ n l, (2 : ℝ≥0∞)⁻¹ < μ (R n l) → K n ≤ l + a) :
    (2 : ℝ≥0∞)⁻¹ ≤ μ {y | valid R K y ∧
      (∀ n, first R y n ≤ K n) ∧ ∀ N, ∃ n ≥ N, K n ≤ first R y n + a} := by
  have h := often_bound μ R K hm _ a hh
  rw [ENNReal.one_sub_inv_two] at h
  refine h.trans (measure_mono_ae ?_)
  filter_upwards [hv] with y hy
  exact fun hmem => ⟨hy, fun n => (first_spec R K hy n).1, (often_spec R K hy a).mp hmem⟩

/-- Varying the threshold gives almost-sure accuracy for some constant,
which may depend on the table. -/
theorem almost_every (hm : ∀ n l, MeasurableSet (R n l))
    (hv : ∀ᵐ y ∂μ, valid R K y)
    (hh : ∀ k : ℕ, ∃ a : ℕ, ∀ n l, (2 : ℝ≥0∞)⁻¹ ^ k < μ (R n l) → K n ≤ l + a) :
    ∀ᵐ y ∂μ, valid R K y ∧ (∀ n, first R y n ≤ K n) ∧
      ∃ a : ℕ, ∀ N, ∃ n ≥ N, K n ≤ first R y n + a := by
  let U := ⋃ a, oftenAccurate R K a
  have hu : MeasurableSet U := by
    refine MeasurableSet.iUnion fun a => MeasurableSet.iInter fun N =>
      MeasurableSet.iUnion fun n => MeasurableSet.iUnion fun _ => ?_
    unfold accurate
    split
    · exact (hm _ _).compl
    · exact MeasurableSet.univ
  have hp : μ U = 1 := by
    apply le_antisymm prob_le_one
    refine ENNReal.le_of_forall_pos_le_add fun δ hδ _ => ?_
    have hzero := ENNReal.tendsto_pow_atTop_nhds_zero_of_lt_one
      (ENNReal.inv_lt_one.mpr ENNReal.one_lt_two)
    obtain ⟨k, hk⟩ := (hzero.eventually_lt_const (ENNReal.coe_pos.mpr hδ)).exists
    obtain ⟨a, ha⟩ := hh k
    apply tsub_le_iff_right.mp
    exact (tsub_le_tsub_left hk.le _).trans
      ((often_bound μ R K hm _ _ ha).trans (measure_mono (subset_iUnion _ a)))
  have hfull : ∀ᵐ y ∂μ, y ∈ U := (mem_ae_iff_prob_eq_one hu).mpr hp
  filter_upwards [hv, hfull] with y hy hy'
  obtain ⟨a, ha⟩ := mem_iUnion.mp hy'
  exact ⟨hy, fun n => (first_spec R K hy n).1, a, (often_spec R K hy a).mp ha⟩

#print axioms tail_bound
#print axioms valid_ae
#print axioms first_spec
#print axioms accurate_iff
#print axioms accurate_bound
#print axioms often_spec
#print axioms often_bound
#print axioms median
#print axioms almost_every

end TightTables
