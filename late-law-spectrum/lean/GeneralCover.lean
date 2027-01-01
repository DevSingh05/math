import Crossing
import Mathlib.MeasureTheory.Integral.Lebesgue.Markov
import Mathlib.MeasureTheory.Integral.Lebesgue.Countable
import Mathlib.Topology.Semicontinuity.Basic

/-!
# Weighted crossing counts

The record index is countable. The word type may vary with the record.
The pointwise Kraft bound on the record intervals is a hypothesis.
All crossing intervals are counted with multiplicity, even outside [0,1].
-/

open MeasureTheory Set Filter Topology
open scoped ENNReal

noncomputable section
namespace MovingIntervals

/-- Weighted count from one record. -/
def recordLoad {T : Type*} (r : ℕ → ℚ) (w : T → ℕ → ℚ) (a b q : ℚ)
    (p : ℝ≥0∞) (z : ℝ) : ℝ≥0∞ :=
  ∑' i, ∑' t, (window r (w t) a b q i).indicator (fun _ => p) z

theorem recordLoad_lsc {T : Type*} (r : ℕ → ℚ) (w : T → ℕ → ℚ) (a b q : ℚ)
    (p : ℝ≥0∞) : LowerSemicontinuous (recordLoad r w a b q p) := by
  unfold recordLoad
  refine lowerSemicontinuous_tsum fun i => lowerSemicontinuous_tsum fun t => ?_
  exact isOpen_Ioo.lowerSemicontinuous_indicator (zero_le (a := p))

/-- Integrating the count from one record multiplies its length bound
by the given program weight. -/
theorem record_integral {T : Type*} [Fintype T] {r : ℕ → ℚ} {w : T → ℕ → ℚ}
    {a b q : ℚ} (hq : 0 < q) (hab : a ≤ b) (hr : Monotone r)
    (hw : ∀ t i, 0 ≤ w t i) (hs : ∀ i, ∑ t, w t i = r (i+1) - r i) (p : ℝ≥0∞) :
    (∫⁻ z, recordLoad r w a b q p z) ≤
      ENNReal.ofReal (q : ℝ)⁻¹ * (p * volume (Ioo (a : ℝ) b)) := by
  have hm (i : ℕ) (t : T) :
      Measurable ((window r (w t) a b q i).indicator (fun _ => p)) :=
    measurable_const.indicator measurableSet_Ioo
  have hrow (i : ℕ) : (∫⁻ z, ∑' t, (window r (w t) a b q i).indicator (fun _ => p) z) =
      p * ENNReal.ofReal (∑ t, volume.real (window r (w t) a b q i)) := by
    rw [lintegral_tsum (fun t => (hm i t).aemeasurable), tsum_fintype,
      ENNReal.ofReal_sum_of_nonneg (f := fun t => volume.real (window r (w t) a b q i))
        (fun _ _ => ENNReal.toReal_nonneg), Finset.mul_sum]
    refine Finset.sum_congr rfl fun t _ => ?_
    rw [lintegral_indicator_const (show MeasurableSet (window r (w t) a b q i)
      from measurableSet_Ioo), Measure.real, window, ENNReal.ofReal_toReal measure_Ioo_lt_top.ne]
  obtain ⟨hsum, hlen⟩ := record_length hq hab hr hw hs
  unfold recordLoad
  rw [lintegral_tsum (fun i => (Measurable.tsum (hm i)).aemeasurable)]
  simp_rw [hrow]
  have hnonneg (i : ℕ) : 0 ≤ ∑ t, volume.real (window r (w t) a b q i) :=
    Finset.sum_nonneg fun _ _ => ENNReal.toReal_nonneg
  rw [ENNReal.tsum_mul_left, ← ENNReal.ofReal_tsum_of_nonneg hnonneg hsum]
  refine (mul_le_mul_of_nonneg_left (ENNReal.ofReal_le_ofReal hlen) (zero_le (a := p))).trans ?_
  have hpos : (0 : ℝ) < q := by exact_mod_cast hq
  rw [Real.volume_Ioo, ENNReal.ofReal_div_of_pos hpos, ENNReal.div_eq_inv_mul,
    ENNReal.ofReal_inv_of_pos hpos, mul_left_comm]

variable {ι : Type*} {T : ι → Type*} {a b : ι → ℚ} {p : ι → ℝ≥0∞}
    {r : ℕ → ℚ} {q : ι → ℚ} {w : ∀ j, T j → ℕ → ℚ}

/-- Weighted counts over all records. -/
def coverLoad (r : ℕ → ℚ) (w : ∀ j, T j → ℕ → ℚ) (a b : ι → ℚ) (q : ι → ℚ)
    (p : ι → ℝ≥0∞) (z : ℝ) : ℝ≥0∞ :=
  ∑' j, recordLoad r (w j) (a j) (b j) (q j) (p j) z

theorem coverLoad_lsc :
    LowerSemicontinuous (coverLoad r w a b q p) :=
  lowerSemicontinuous_tsum fun j => recordLoad_lsc r (w j) (a j) (b j) (q j) (p j)

/-- The Kraft bound is imposed on the original oracle records. It does
not have to hold pointwise for the moving intervals. -/
theorem kraft_length [Countable ι]
    (ha : ∀ j, 0 ≤ a j) (hb : ∀ j, b j ≤ 1)
    (hk : ∀ z : ℝ, (∑' j, (Ioo (a j : ℝ) (b j)).indicator (fun _ => p j) z) ≤ 1) :
    (∑' j, p j * volume (Ioo (a j : ℝ) (b j))) ≤ 1 := by
  have hm (j : ι) : Measurable ((Ioo (a j : ℝ) (b j)).indicator (fun _ => p j)) :=
    measurable_const.indicator measurableSet_Ioo
  have hzero (z : ℝ) (hz : z ∉ Icc (0 : ℝ) 1) :
      (∑' j, (Ioo (a j : ℝ) (b j)).indicator (fun _ => p j) z) = 0 := by
    apply ENNReal.tsum_eq_zero.mpr
    intro j
    apply indicator_of_notMem
    intro hj
    exact hz ⟨(show (0 : ℝ) ≤ a j by exact_mod_cast ha j).trans hj.1.le,
      hj.2.le.trans (show (b j : ℝ) ≤ 1 by exact_mod_cast hb j)⟩
  have h := lintegral_le_meas (μ := volume) (s := Icc (0 : ℝ) 1) hk hzero
  rw [lintegral_tsum (fun j => (hm j).aemeasurable), Real.volume_Icc, sub_zero,
    ENNReal.ofReal_one] at h
  simpa only [lintegral_indicator_const measurableSet_Ioo] using h

/-- Each record may have its own positive rational threshold q j.
Multiplying that record's weight by q j cancels its length enlargement.
Integration is over the whole line, including all overshoots. -/
theorem weighted_integral [Countable ι] [∀ j, Fintype (T j)]
    (hq : ∀ j, 0 < q j) (hr : Monotone r)
    (ha : ∀ j, 0 ≤ a j) (hb : ∀ j, b j ≤ 1) (hab : ∀ j, a j ≤ b j)
    (hw : ∀ j t i, 0 ≤ w j t i) (hs : ∀ j i, ∑ t, w j t i = r (i+1) - r i)
    (hk : ∀ z : ℝ, (∑' j, (Ioo (a j : ℝ) (b j)).indicator (fun _ => p j) z) ≤ 1) :
    (∫⁻ z, coverLoad r w a b q (fun j => p j * ENNReal.ofReal (q j : ℝ)) z) ≤ 1 := by
  unfold coverLoad
  rw [lintegral_tsum (fun j => (recordLoad_lsc r (w j) (a j) (b j) (q j)
    (p j * ENNReal.ofReal (q j : ℝ))).measurable.aemeasurable)]
  refine le_trans (ENNReal.tsum_le_tsum fun j => ?_) (kraft_length ha hb hk)
  refine (record_integral (hq j) (hab j) hr (hw j) (hs j)
    (p j * ENNReal.ofReal (q j : ℝ))).trans ?_
  have hpos : (0 : ℝ) < q j := by exact_mod_cast hq j
  rw [ENNReal.ofReal_inv_of_pos hpos, ← mul_assoc, mul_left_comm,
    ENNReal.inv_mul_cancel (ENNReal.ofReal_pos.mpr hpos).ne' ENNReal.ofReal_ne_top, mul_one]

/-- Open superlevel sets with dyadic measure bounds. The null-set
conclusion follows separately from integrability. -/
theorem superlevel_test {F : ℝ → ℝ≥0∞} {C : ℝ≥0∞}
    (hF : LowerSemicontinuous F) (h0 : C ≠ 0) (hfin : C ≠ ∞)
    (hint : (∫⁻ z, F z) ≤ C) :
    (∀ᵐ z ∂volume, F z < ∞) ∧
    ∀ k : ℕ, IsOpen {z | C * 2^k < F z} ∧
      volume {z | C * 2^k < F z} ≤ ((2 : ℝ≥0∞)^k)⁻¹ := by
  refine ⟨ae_lt_top hF.measurable (hint.trans_lt hfin.lt_top).ne, fun k => ?_⟩
  refine ⟨hF.isOpen_preimage _, ?_⟩
  have he : (2 : ℝ≥0∞)^k ≠ 0 := pow_ne_zero _ (by norm_num)
  have het : (2 : ℝ≥0∞)^k ≠ ∞ := ENNReal.pow_ne_top (by norm_num)
  have h := (mul_meas_ge_le_lintegral (μ := volume) hF.measurable (C * 2^k)).trans hint
  rw [mul_assoc] at h
  have h' : (2 : ℝ≥0∞)^k * volume {z | C * 2^k ≤ F z} ≤ 1 :=
    (ENNReal.mul_le_mul_iff_right h0 hfin).mp (by rwa [mul_one])
  refine (measure_mono (show {z | C * 2^k < F z} ⊆ {z | C * 2^k ≤ F z} from
    fun z hz => (show C * 2^k < F z from hz).le)).trans ?_
  exact (ENNReal.mul_le_mul_iff_right he het).mp (by rwa [ENNReal.mul_inv_cancel he het])

/-- Avoiding even one level gives a finite count at an individual point. -/
theorem finite_outside_level {F : ℝ → ℝ≥0∞} {C : ℝ≥0∞} (hfin : C ≠ ∞)
    {z : ℝ} {k : ℕ} (hz : z ∉ {y | C * 2^k < F y}) : F z < ∞ :=
  (le_of_not_gt hz).trans_lt
    (ENNReal.mul_ne_top hfin (ENNReal.pow_ne_top (by norm_num))).lt_top

/-- Index individual occurrences. Equal intervals in different records or
at different stages are still distinct occurrences. -/
abbrev Occurrence (T : ι → Type*) := Σ j, ℕ × T j

def occurrenceWindow (r : ℕ → ℚ) (w : ∀ j, T j → ℕ → ℚ) (a b : ι → ℚ) (q : ι → ℚ)
    (o : Occurrence T) : Set ℝ :=
  window r (w o.1 o.2.2) (a o.1) (b o.1) (q o.1) o.2.1

theorem coverLoad_occurrences (z : ℝ) :
    coverLoad r w a b q p z =
    ∑' o : Occurrence T, (occurrenceWindow r w a b q o).indicator (fun _ => p o.1) z := by
  rw [ENNReal.tsum_sigma']
  apply tsum_congr
  intro j
  rw [ENNReal.tsum_prod']
  rfl

/-- A strict superlevel has a finite witness consisting entirely of
intervals containing the point. No negative membership checks are needed. -/
theorem finite_certificate {C : ℝ≥0∞} {z : ℝ} :
    C < coverLoad r w a b q p z ↔
    ∃ s : Finset (Occurrence T), (∀ o ∈ s, z ∈ occurrenceWindow r w a b q o) ∧
      C < ∑ o ∈ s, p o.1 := by
  classical
  rw [coverLoad_occurrences, ENNReal.tsum_eq_iSup_sum, lt_iSup_iff]
  constructor
  · rintro ⟨s, hs⟩
    refine ⟨s.filter (fun o => z ∈ occurrenceWindow r w a b q o),
      fun _ h => (Finset.mem_filter.mp h).2, ?_⟩
    rw [Finset.sum_filter]
    simpa only [indicator_apply] using hs
  · rintro ⟨s, hmem, hs⟩
    refine ⟨s, ?_⟩
    convert hs using 1
    exact Finset.sum_congr rfl fun o ho => indicator_of_mem (hmem o ho) _

/-- If the total charge at z is finite, one fixed additive increase in
the requested description lengths puts all requests within Kraft budget. -/
theorem kraft_shift {z : ℝ} (length : ι → ℕ)
    (hfin : coverLoad r w a b q (fun j => ((2 : ℝ≥0∞) ^ length j)⁻¹) z < ∞) :
    ∃ c : ℕ, coverLoad r w a b q (fun j => ((2 : ℝ≥0∞) ^ (length j + c))⁻¹) z ≤ 1 := by
  let P := fun j => ((2 : ℝ≥0∞) ^ length j)⁻¹
  let F := coverLoad r w a b q P z
  obtain ⟨c, hc⟩ := pow_unbounded_of_one_lt F.toReal (show (1 : ℝ) < 2 by norm_num)
  have he : (2 : ℝ≥0∞)^c ≠ 0 := pow_ne_zero _ (by norm_num)
  have ht : (2 : ℝ≥0∞)^c ≠ ∞ := ENNReal.pow_ne_top (by norm_num)
  have hbound : F ≤ (2 : ℝ≥0∞)^c :=
    (ENNReal.toReal_le_toReal hfin.ne ht).mp (by simpa [F, P] using hc.le)
  refine ⟨c, ?_⟩
  calc
    _ = ((2 : ℝ≥0∞)^c)⁻¹ * coverLoad r w a b q P z := by
      rw [coverLoad_occurrences, coverLoad_occurrences, ← ENNReal.tsum_mul_left]
      refine tsum_congr fun o => ?_
      by_cases h : z ∈ occurrenceWindow r w a b q o
      · rw [indicator_of_mem h, indicator_of_mem h]
        unfold P
        rw [ENNReal.inv_pow, ENNReal.inv_pow, ENNReal.inv_pow, pow_add, mul_comm]
      · rw [indicator_of_notMem h, indicator_of_notMem h, mul_zero]
    _ ≤ ((2 : ℝ≥0∞)^c)⁻¹ * (2 : ℝ≥0∞)^c := mul_le_mul_of_nonneg_left hbound zero_le
    _ = 1 := ENNReal.inv_mul_cancel he ht

/-- Threshold used for a record whose program also specifies k. -/
def threshold (k : ℕ) : ℚ := ((2 : ℚ)^k)⁻¹

/-- The dyadic program weights and variable thresholds reduce the integral
bound to one single test for all accuracies. -/
theorem dyadic_integral [Countable ι] [∀ j, Fintype (T j)]
    (length k : ι → ℕ) (hr : Monotone r)
    (ha : ∀ j, 0 ≤ a j) (hb : ∀ j, b j ≤ 1) (hab : ∀ j, a j ≤ b j)
    (hw : ∀ j t i, 0 ≤ w j t i) (hs : ∀ j i, ∑ t, w j t i = r (i+1) - r i)
    (hk : ∀ z : ℝ, (∑' j, (Ioo (a j : ℝ) (b j)).indicator
      (fun _ => ((2 : ℝ≥0∞)^length j)⁻¹) z) ≤ 1) :
    (∫⁻ z, coverLoad r w a b (fun j => threshold (k j))
      (fun j => ((2 : ℝ≥0∞)^(length j + k j))⁻¹) z) ≤ 1 := by
  have hq (j : ι) : 0 < threshold (k j) := by unfold threshold; positivity
  have hweight : (fun j => ((2 : ℝ≥0∞)^(length j + k j))⁻¹) =
      (fun j => ((2 : ℝ≥0∞)^length j)⁻¹ * ENNReal.ofReal (threshold (k j) : ℝ)) := by
    funext j
    rw [threshold, Rat.cast_inv, Rat.cast_pow, Rat.cast_ofNat,
      ENNReal.ofReal_inv_of_pos (by positivity), ENNReal.ofReal_pow (by norm_num)]
    rw [ENNReal.inv_pow, pow_add]
    norm_num [ENNReal.inv_pow]
  rw [hweight]
  exact weighted_integral hq hr ha hb hab hw hs hk

/-- One test for all words and all thresholds. -/
def overload (r : ℕ → ℚ) (w : ∀ j, T j → ℕ → ℚ) (a b : ι → ℚ)
    (length k : ι → ℕ) (m : ℕ) : Set ℝ :=
  {z | 2^m < coverLoad r w a b (fun j => threshold (k j))
    (fun j => ((2 : ℝ≥0∞)^(length j + k j))⁻¹) z}

theorem dyadic_test [Countable ι] [∀ j, Fintype (T j)]
    (length k : ι → ℕ) (hr : Monotone r)
    (ha : ∀ j, 0 ≤ a j) (hb : ∀ j, b j ≤ 1) (hab : ∀ j, a j ≤ b j)
    (hw : ∀ j t i, 0 ≤ w j t i) (hs : ∀ j i, ∑ t, w j t i = r (i+1) - r i)
    (hk : ∀ z : ℝ, (∑' j, (Ioo (a j : ℝ) (b j)).indicator
      (fun _ => ((2 : ℝ≥0∞)^length j)⁻¹) z) ≤ 1) (m : ℕ) :
    IsOpen (overload r w a b length k m) ∧
    volume (overload r w a b length k m) ≤ ((2 : ℝ≥0∞)^m)⁻¹ := by
  have h := dyadic_integral length k hr ha hb hab hw hs hk
  simpa only [overload, one_mul] using
    (superlevel_test coverLoad_lsc one_ne_zero ENNReal.one_ne_top h).2 m

/-- Outside the test a common additive overhead fits all requests in
unit Kraft budget. Every word above its record's ratio threshold occurs. -/
theorem requests_of_avoidance (length k : ι → ℕ) {α : ℝ}
    (hα : ∀ v : ℚ, (v : ℝ) ≠ α) (hr : ∀ i, (r i : ℝ) < α)
    (hl : Tendsto (fun i => (r i : ℝ)) atTop (𝓝 α))
    (hmiss : α ∉ ⋂ m, overload r w a b length k m) :
    (∃ c : ℕ, coverLoad r w a b (fun j => threshold (k j))
      (fun j => ((2 : ℝ≥0∞)^(length j + k j + c))⁻¹) α ≤ 1) ∧
    ∀ j, α ∈ Ioo (a j : ℝ) (b j) → ∀ t : T j, ∀ R : ℝ,
      Summable (fun i => (w j t i : ℝ)) →
      Tendsto (fun s => (∑' i, (w j t (i+s) : ℝ)) / (α - (r s : ℝ))) atTop (𝓝 R) →
      (threshold (k j) : ℝ) < R →
      ∃ i, α ∈ window r (w j t) (a j) (b j) (threshold (k j)) i := by
  obtain ⟨m, hm⟩ := not_forall.mp (mt mem_iInter.mpr hmiss)
  constructor
  · apply kraft_shift (fun j => length j + k j)
    exact (le_of_not_gt hm).trans_lt
      (show (2 : ℝ≥0∞)^m < ∞ from (ENNReal.pow_ne_top (by norm_num)).lt_top)
  · intro j hj t R hd ht hR
    have hq : 0 < threshold (k j) := by unfold threshold; positivity
    obtain ⟨i, _, hi⟩ := crossing_of_ratio hq hj.1 hj.2 hα hr hl hd ht hR
    exact ⟨i, hi⟩

#print axioms MovingIntervals.dyadic_test
#print axioms MovingIntervals.requests_of_avoidance
#print axioms MovingIntervals.dyadic_integral
#print axioms MovingIntervals.coverLoad_occurrences
#print axioms MovingIntervals.finite_certificate
#print axioms MovingIntervals.kraft_shift
#print axioms MovingIntervals.recordLoad_lsc
#print axioms MovingIntervals.record_integral
#print axioms MovingIntervals.coverLoad_lsc
#print axioms MovingIntervals.kraft_length
#print axioms MovingIntervals.weighted_integral
#print axioms MovingIntervals.superlevel_test
#print axioms MovingIntervals.finite_outside_level

end MovingIntervals
