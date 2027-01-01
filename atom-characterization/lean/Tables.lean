import Mathlib.Algebra.BigOperators.Field
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.MeasureTheory.Integral.Lebesgue.Markov
import Mathlib.MeasureTheory.Integral.Lebesgue.Countable
import Mathlib.Topology.Semicontinuity.Basic

/-!
# A weighted test for approximate description lengths

The table supplies at each stage s a shortest observed length for each
output n. A missing entry has weight zero. The proof uses a Kraft bound
for every stage and a separate ratio limit for every pair (n,l).
The interval construction is the threshold-one-half case of the
moving-endpoint argument for heavy cylinders.
-/

open MeasureTheory Set Filter Topology
open scoped ENNReal

namespace TableBounds

abbrev Table := ℕ → ℕ → Option ℕ

/-- A program of length at most l has been found. -/
def seen (k : Option ℕ) (l : ℕ) : Bool :=
  k.any (fun j => decide (j ≤ l))

/-- At each stage only the mass of its increment matters. -/
def gain (d : ℕ → ℚ) (h : Table) (n l s : ℕ) : ℚ :=
  if seen (h s n) l then d s else 0

/-- The rational right endpoint, moved to the stage position if behind. -/
def endpoint (r w : ℕ → ℚ) : ℕ → ℚ
  | 0 => 0
  | s+1 => max (endpoint r w s) (r s) + 2 * w s

def window (r w : ℕ → ℚ) (s : ℕ) : Set ℝ :=
  Ioo (↑(max (endpoint r w s) (r s)) : ℝ) (endpoint r w (s+1) : ℝ)

noncomputable section

def dyad (l : ℕ) : ℝ≥0∞ := ((2 : ℝ≥0∞)^l)⁻¹

def weight : Option ℕ → ℝ≥0∞
  | none => 0
  | some j => dyad j

/-- The weight of all larger thresholds is twice the shortest-program weight. -/
theorem row_sum (k : Option ℕ) :
    (∑' l, if seen k l then dyad l else 0) = 2 * weight k := by
  cases k with
  | none => simp [seen, weight]
  | some j =>
    let f : ℕ → ℝ≥0∞ := fun l => if seen (some j) l then dyad l else 0
    have he (l : ℕ) : f (l+j) = (2 : ℝ≥0∞)⁻¹ ^ l * dyad j := by
      simp [f, seen, dyad, ENNReal.inv_pow, pow_add]
    change (∑' l, f l) = _
    have hsum : (∑' l, f l) = ∑' l : ℕ, (2 : ℝ≥0∞)⁻¹ ^ l * dyad j := by
      apply tsum_eq_tsum_of_ne_zero_bij (fun t => t.val + j)
      · intro a b heq
        exact Subtype.ext (Nat.add_right_cancel heq)
      · intro i hi
        have hji : j ≤ i := by
          by_contra hh
          exact hi (by simp [f, seen, hh])
        obtain ⟨m,rfl⟩ := Nat.exists_eq_add_of_le hji
        have hn : (2 : ℝ≥0∞)⁻¹ ^ m * dyad j ≠ 0 := by
          unfold dyad
          exact mul_ne_zero (pow_ne_zero _ (ENNReal.inv_ne_zero.mpr (by norm_num)))
            (ENNReal.inv_ne_zero.mpr (ENNReal.pow_ne_top (by norm_num)))
        exact ⟨⟨m,hn⟩, Nat.add_comm _ _⟩
      · exact fun t => he t.val
    rw [hsum, ENNReal.tsum_mul_right, ENNReal.tsum_geometric_two]
    rfl

variable {r d w : ℕ → ℚ} {h : Table} {β : ℝ}

theorem gain_bounds (hd : ∀ s, 0 ≤ d s) (h : Table) (n l s : ℕ) :
    0 ≤ gain d h n l s ∧ gain d h n l s ≤ d s := by
  unfold gain
  split <;> simp [hd s]

/-- Every table entry with limiting mass strictly above half gives a
strict crossing. A common convergence rate is unnecessary. -/
theorem crossing {R : ℝ} (hp : 0 < β) (hirr : ∀ a : ℚ, (a : ℝ) ≠ β)
    (hr : ∀ i, (r i : ℝ) < β) (hs : Summable fun i => (w i : ℝ))
    (ht : Tendsto (fun s => (∑' i, (w (i+s) : ℝ)) / (β - (r s : ℝ))) atTop (𝓝 R))
    (hR : 1/2 < R) : ∃ i, β ∈ window r w i := by
  obtain ⟨s, htail⟩ := (ht.eventually_const_lt hR).exists
  have hlarge := (lt_div_iff₀ (sub_pos.mpr (hr s))).mp htail
  by_contra hnone
  let L : ℕ → ℝ := fun i => (endpoint r w i : ℝ)
  let A : ℕ → ℝ := fun i => (↑(max (endpoint r w i) (r i)) : ℝ)
  have hL : ∀ i, L i < β := by
    intro i
    induction i with
    | zero => simpa [L, endpoint] using hp
    | succ i ih =>
      have ha : A i < β := by
        dsimp [A]
        rw [Rat.cast_max]
        exact max_lt ih (hr i)
      exact lt_of_le_of_ne (le_of_not_gt fun hb => hnone ⟨i, ha, hb⟩) (hirr _)
  have hA (i : ℕ) : A i < β := by
    dsimp [A]
    rw [Rat.cast_max]
    exact max_lt (hL i) (hr i)
  have step (i : ℕ) : A i + 2 * (w i : ℝ) ≤ A (i+1) := by
    calc
      _ = L (i+1) := by
        dsimp [A,L]
        rw [endpoint, Rat.cast_add, Rat.cast_mul, Rat.cast_ofNat]
      _ ≤ A (i+1) := by
        dsimp [L,A]
        rw [Rat.cast_max]
        exact le_max_left _ _
  have hsum (m : ℕ) : (r s : ℝ) + (∑ i ∈ Finset.range m, 2 * (w (i+s) : ℝ)) ≤ A (m+s) := by
    induction m with
    | zero => simp [A]
    | succ m ih =>
      rw [Finset.sum_range_succ, ← add_assoc, Nat.succ_add]
      exact (add_le_add_left ih _).trans (step _)
  have hw := ((summable_nat_add_iff s).2 hs).hasSum
  have hbound := le_of_tendsto ((hw.mul_left (2 : ℝ)).tendsto_sum_nat.const_add (r s : ℝ))
    (Eventually.of_forall fun m => (hsum m).trans (hA _).le)
  linarith

/-- Count every window, including repeated occurrences. The shift c is
zero in the test and is chosen later for the description requests. -/
def load (r d : ℕ → ℚ) (h : Table) (c : ℕ) (z : ℝ) : ℝ≥0∞ :=
  ∑' s, ∑' n, ∑' l, (window r (gain d h n l) s).indicator (fun _ => dyad (l+c)) z

theorem load_lsc (r d : ℕ → ℚ) (h : Table) (c : ℕ) :
    LowerSemicontinuous (load r d h c) := by
  unfold load
  exact lowerSemicontinuous_tsum fun _ => lowerSemicontinuous_tsum fun _ =>
    lowerSemicontinuous_tsum fun _ => isOpen_Ioo.lowerSemicontinuous_indicator zero_le

theorem window_volume (r d : ℕ → ℚ) (h : Table) (n l s : ℕ) :
    volume (window r (gain d h n l) s) =
      (if seen (h s n) l then (2 : ℝ≥0∞) * ENNReal.ofReal (d s : ℝ) else 0) := by
  rw [window, Real.volume_Ioo, endpoint, Rat.cast_add, add_sub_cancel_left,
    Rat.cast_mul, Rat.cast_ofNat, ENNReal.ofReal_mul (by norm_num)]
  unfold gain
  split <;> norm_num

theorem integral_stage (r d : ℕ → ℚ) (h : Table) (s : ℕ) :
    (∫⁻ z, ∑' n, ∑' l, (window r (gain d h n l) s).indicator
      (fun _ => dyad (l+0)) z) =
      (∑' n, 2 * weight (h s n)) * (2 * ENNReal.ofReal (d s : ℝ)) := by
  have hm (n l : ℕ) : Measurable ((window r (gain d h n l) s).indicator
      (fun _ => dyad (l+0))) := measurable_const.indicator measurableSet_Ioo
  rw [lintegral_tsum fun n => (Measurable.tsum (hm n)).aemeasurable, ← ENNReal.tsum_mul_right]
  refine tsum_congr fun n => ?_
  rw [lintegral_tsum fun l => (hm n l).aemeasurable, ← row_sum, ← ENNReal.tsum_mul_right]
  refine tsum_congr fun l => ?_
  rw [lintegral_indicator_const (show MeasurableSet (window r (gain d h n l) s)
    from measurableSet_Ioo), window_volume]
  split <;> simp

/-- Pointwise stage Kraft bounds imply the single integrated bound 4. -/
theorem table_integral (r : ℕ → ℚ) (hd : ∀ s, 0 ≤ d s)
    (hs : HasSum (fun i => (d i : ℝ)) β) (hb : β ≤ 1)
    (hk : ∀ s, (∑' n, weight (h s n)) ≤ 1) :
    (∫⁻ z, load r d h 0 z) ≤ 4 := by
  have hm (s n l : ℕ) : Measurable ((window r (gain d h n l) s).indicator
      (fun _ => dyad (l+0))) := measurable_const.indicator measurableSet_Ioo
  unfold load
  rw [lintegral_tsum fun s => (Measurable.tsum fun n => Measurable.tsum (hm s n)).aemeasurable]
  simp_rw [integral_stage, ENNReal.tsum_mul_left]
  have hnonneg i : (0 : ℝ) ≤ d i := by exact_mod_cast hd i
  calc
    _ ≤ ∑' s, 4 * ENNReal.ofReal (d s : ℝ) := by
      apply ENNReal.tsum_le_tsum
      intro s
      refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hk s) (zero_le (a := (2 : ℝ≥0∞))))
        zero_le).trans_eq ?_
      rw [mul_one, ← mul_assoc]
      norm_num
    _ = 4 * ENNReal.ofReal β := by
      rw [ENNReal.tsum_mul_left, ← ENNReal.ofReal_tsum_of_nonneg hnonneg hs.summable, hs.tsum_eq]
    _ ≤ 4 := by
      simpa using mul_le_mul_of_nonneg_left (ENNReal.ofReal_le_ofReal hb)
        (zero_le (a := (4 : ℝ≥0∞)))

/-- The open test derived from the integral bound. -/
theorem table_test (r : ℕ → ℚ) (hd : ∀ s, 0 ≤ d s)
    (hs : HasSum (fun i => (d i : ℝ)) β) (hb : β ≤ 1)
    (hk : ∀ s, (∑' n, weight (h s n)) ≤ 1) (k : ℕ) :
    IsOpen {z | 4 * 2^k < load r d h 0 z} ∧
      volume {z | 4 * 2^k < load r d h 0 z} ≤ dyad k := by
  let F := load r d h 0
  have hl : LowerSemicontinuous F := load_lsc _ _ _ _
  refine ⟨hl.isOpen_preimage _, ?_⟩
  have hint : (∫⁻ z, F z) ≤ 4 := table_integral r hd hs hb hk
  have h4 : (4 : ℝ≥0∞) ≠ 0 := by norm_num
  have hfin : (4 : ℝ≥0∞) ≠ ∞ := by norm_num
  have he : (2 : ℝ≥0∞)^k ≠ 0 := pow_ne_zero _ (by norm_num)
  have het : (2 : ℝ≥0∞)^k ≠ ∞ := ENNReal.pow_ne_top (by norm_num)
  have ht := (mul_meas_ge_le_lintegral (μ := volume) hl.measurable (4 * 2^k)).trans hint
  rw [mul_assoc] at ht
  have ht' : 2^k * volume {z | 4 * 2^k ≤ F z} ≤ 1 :=
    (ENNReal.mul_le_mul_iff_right h4 hfin).mp (by rwa [mul_one])
  refine (measure_mono (show {z | 4 * 2^k < F z} ⊆ {z | 4 * 2^k ≤ F z}
    from fun z hz => (show 4 * 2^k < F z from hz).le)).trans ?_
  exact (ENNReal.mul_le_mul_iff_right he het).mp
    (by rwa [dyad, ENNReal.mul_inv_cancel he het])

theorem load_shift (r d : ℕ → ℚ) (h : Table) (c : ℕ) (z : ℝ) :
    load r d h c z = dyad c * load r d h 0 z := by
  unfold load
  rw [← ENNReal.tsum_mul_left]
  refine tsum_congr fun s => ?_
  rw [← ENNReal.tsum_mul_left]
  refine tsum_congr fun n => ?_
  rw [← ENNReal.tsum_mul_left]
  refine tsum_congr fun l => ?_
  by_cases hw : z ∈ window r (gain d h n l) s
  · rw [indicator_of_mem hw, indicator_of_mem hw]
    simp only [dyad, ENNReal.inv_pow, Nat.add_zero]
    rw [pow_add, mul_comm]
  · rw [indicator_of_notMem hw, indicator_of_notMem hw, mul_zero]

/-- Missing one test level provides the same additive length shift for
all interval occurrences. Their total Kraft weight is then at most one. -/
theorem kraft_shift {k : ℕ} (hout : β ∉ {z | 4 * 2^k < load r d h 0 z}) :
    load r d h (k+2) β ≤ 1 := by
  have hle : load r d h 0 β ≤ 4 * 2^k := le_of_not_gt hout
  have he : (2 : ℝ≥0∞)^(k+2) ≠ 0 := pow_ne_zero _ (by norm_num)
  have het : (2 : ℝ≥0∞)^(k+2) ≠ ∞ := ENNReal.pow_ne_top (by norm_num)
  rw [load_shift]
  refine (mul_le_mul_of_nonneg_left hle zero_le).trans_eq ?_
  have hpow : (4 : ℝ≥0∞) * 2^k = 2^(k+2) := by rw [pow_add, mul_comm]; norm_num
  rw [hpow, dyad, ENNReal.inv_mul_cancel he het]

/-- Every majority event has a corresponding request. The single
Kraft bound counts all requests, even multiple ones for an output n. -/
theorem majority_requests {R : ℕ → ℕ → ℝ}
    (hp : 0 < β) (hirr : ∀ a : ℚ, (a : ℝ) ≠ β)
    (hr : ∀ i, (r i : ℝ) < β) (hd : ∀ s, 0 ≤ d s)
    (hs : HasSum (fun i => (d i : ℝ)) β)
    (ht : ∀ n l, Tendsto
      (fun j => (∑' i, (gain d h n l (i+j) : ℝ)) / (β - (r j : ℝ)))
      atTop (𝓝 (R n l)))
    {k : ℕ} (hout : β ∉ {z | 4 * 2^k < load r d h 0 z}) :
    load r d h (k+2) β ≤ 1 ∧
      ∀ n l, 1/2 < R n l → ∃ s, β ∈ window r (gain d h n l) s := by
  refine ⟨kraft_shift hout, fun n l hR => ?_⟩
  have hsum : Summable fun s => (gain d h n l s : ℝ) := by
    refine Summable.of_nonneg_of_le (fun s => ?_) (fun s => ?_) hs.summable
    · exact_mod_cast (gain_bounds hd h n l s).1
    · exact_mod_cast (gain_bounds hd h n l s).2
  exact crossing hp hirr hr hsum (ht n l) hR

/-- Stage, output, and proposed description length index each occurrence. -/
abbrev Occurrence := ℕ × ℕ × ℕ

def interval (r d : ℕ → ℚ) (h : Table) (o : Occurrence) : Set ℝ :=
  window r (gain d h o.2.1 o.2.2) o.1

theorem load_eq_requests (r d : ℕ → ℚ) (h : Table) (c : ℕ) (z : ℝ) :
    load r d h c z = ∑' o : Occurrence,
      (interval r d h o).indicator (fun _ => dyad (o.2.2 + c)) z := by
  rw [ENNReal.tsum_prod']
  apply tsum_congr
  intro s
  rw [ENNReal.tsum_prod']
  rfl

/-- Membership above a strict threshold has a finite positive witness.
Each witnessing window is given by two rational endpoints. -/
theorem finite_certificate (r d : ℕ → ℚ) (h : Table) (z : ℝ) (C : ℝ≥0∞) :
    C < load r d h 0 z ↔
      ∃ E : Finset Occurrence, (∀ o ∈ E, z ∈ interval r d h o) ∧
        C < ∑ o ∈ E, dyad o.2.2 := by
  classical
  rw [load_eq_requests, ENNReal.tsum_eq_iSup_sum, lt_iSup_iff]
  constructor
  · rintro ⟨E,hE⟩
    refine ⟨E.filter (fun o => z ∈ interval r d h o),
      fun _ ho => (Finset.mem_filter.mp ho).2, ?_⟩
    rw [Finset.sum_filter]
    simpa only [indicator_apply, Nat.add_zero] using hE
  · rintro ⟨E,hE,hc⟩
    refine ⟨E, ?_⟩
    convert hc using 1
    exact Finset.sum_congr rfl fun o ho => indicator_of_mem (hE o ho) _

end
end TableBounds
#print axioms TableBounds.row_sum
#print axioms TableBounds.gain_bounds
#print axioms TableBounds.crossing
#print axioms TableBounds.load_lsc
#print axioms TableBounds.window_volume
#print axioms TableBounds.integral_stage
#print axioms TableBounds.table_integral
#print axioms TableBounds.table_test
#print axioms TableBounds.load_shift
#print axioms TableBounds.kraft_shift
#print axioms TableBounds.majority_requests
#print axioms TableBounds.load_eq_requests
#print axioms TableBounds.finite_certificate
