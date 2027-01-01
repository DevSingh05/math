import Tables
import Functional
import Tight

/-!
# From interval coding to a median complexity bound

The table law is specified by the same clopen error ratios as the
forecasting argument. Rational stage positions fix the actual interval
requests. The separate coding assumption refers only to those requests
and to the output complexity, with no reference to the table law.
-/

open MeasureTheory Filter Set Topology TableBounds TableForecast TightTables
open scoped ENNReal

noncomputable section

namespace MedianCode

def delta (q : ℕ → ℚ) (s : ℕ) : ℚ := q (s+1) - q s

def bad (q : ℕ → ℚ) (h : Table) (k : ℕ) : Set ℝ :=
  {z | 4 * 2^k < load q (delta q) h 0 z}

/-- For the interval occurrences containing β, a request of length
l+c is placed for the output n. If their combined weight fits the
Kraft budget, a single machine overhead suffices for all requests. -/
def Codes (K : ℕ → ℕ) (q : ℕ → ℚ) (h : Table) (β : ℝ) : Prop :=
  ∀ c : ℕ, (∑' o : Occurrence, (interval q (delta q) h o).indicator
      (fun _ => dyad (o.2.2 + c)) β) ≤ 1 →
    ∃ b : ℕ, ∀ o : Occurrence, β ∈ interval q (delta q) h o →
      K o.2.1 ≤ o.2.2 + c + b

variable {q : ℕ → ℚ} {r : ℕ → ℝ} {β : ℝ} {h : Table}
    {μ : Measure Tape} {Y : ℕ → Tape} {R : ℕ → ℕ → Set Tape} {K : ℕ → ℕ}

theorem delta_eq (hq : ∀ i, (q i : ℝ) = r i) (i : ℕ) :
    (delta q i : ℝ) = increment r i := by
  rw [delta, Rat.cast_sub, hq, hq, increment]

theorem delta_nonneg (hq : ∀ i, (q i : ℝ) = r i) (hm : Monotone r) :
    ∀ i, 0 ≤ delta q i := by
  intro i
  have he : (0 : ℝ) ≤ delta q i := by
    rw [delta_eq hq]
    exact sub_nonneg.mpr (hm (Nat.le_succ i))
  exact_mod_cast he

theorem delta_sum (hq : ∀ i, (q i : ℝ) = r i) (h0 : r 0 = 0) (hm : Monotone r)
    (ht : Tendsto r atTop (𝓝 β)) : HasSum (fun i => (delta q i : ℝ)) β := by
  simp_rw [delta_eq hq]
  exact increment_sum h0 hm ht

/-- A Kraft bound at each stage yields the open test used below. -/
theorem test_bound (hq : ∀ i, (q i : ℝ) = r i) (h0 : r 0 = 0) (hm : Monotone r)
    (ht : Tendsto r atTop (𝓝 β)) (hb : β ≤ 1)
    (hk : ∀ s, (∑' n, weight (h s n)) ≤ 1) (k : ℕ) :
    IsOpen (bad q h k) ∧ volume (bad q h k) ≤ dyad k :=
  table_test q (delta_nonneg hq hm) (delta_sum hq h0 hm ht) hb hk k

/-- The clopen error ratio for each column is exactly the limit
required by the moving-interval argument, with the same stage weights. -/
theorem entry_limit (hq : ∀ i, (q i : ℝ) = r i) (h0 : r 0 = 0) (hm : Monotone r)
    (ht : Tendsto r atTop (𝓝 β)) (hlaw : ErrorRatio μ β r Y)
    (hc : ∀ n l, IsClopen (R n l))
    (he : ∀ s n l, Y s ∈ R n l ↔ seen (h s n) l = true) (n l : ℕ) :
    Tendsto (fun j => (∑' i, (gain (delta q) h n l (i+j) : ℝ)) / (β - (q j : ℝ)))
      atTop (𝓝 (μ.real (R n l))) := by
  let f := part (increment r) (fun s => Y s ∈ R n l) 0
  have hpart : ∀ s, f s = (gain (delta q) h n l s : ℝ) := by
    intro s
    simp only [f, part, gain, Nat.zero_le, true_and, he]
    split <;> simp [delta_eq hq]
  have hn (s : ℕ) : 0 ≤ increment r s := sub_nonneg.mpr (hm (Nat.le_succ _))
  have hs : Summable f := part_summable hn (increment_sum h0 hm ht).summable _ _
  apply (hlaw _ (hc n l)).congr'
  refine Eventually.of_forall fun j => ?_
  change ((∑' s, f s) - ∑ s ∈ Finset.range j, f s) / (β - r j) = _
  rw [← hs.sum_add_tsum_nat_add j, add_sub_cancel_left]
  simp only [hpart, hq]

/-- The output is the precise median implication used in the
bounded-list recovery argument. No bound on the coding overhead
or on the missing test level is needed in advance. -/
theorem median_code [IsProbabilityMeasure μ]
    (hq : ∀ i, (q i : ℝ) = r i) (h0 : r 0 = 0) (hm : Monotone r)
    (hbelow : ∀ i, r i < β) (ht : Tendsto r atTop (𝓝 β))
    (hirr : ∀ a : ℚ, (a : ℝ) ≠ β)
    (hlaw : ErrorRatio μ β r Y) (hc : ∀ n l, IsClopen (R n l))
    (he : ∀ s n l, Y s ∈ R n l ↔ seen (h s n) l = true)
    (hout : β ∉ ⋂ k, bad q h k) (hcode : Codes K q h β) :
    ∃ c : ℕ, ∀ n l, (2 : ℝ≥0∞)⁻¹ < μ (R n l) → K n ≤ l + c := by
  obtain ⟨k,hk⟩ := not_forall.mp (mt mem_iInter.mpr hout)
  have hp : 0 < β := h0 ▸ hbelow 0
  have hqβ (i : ℕ) : (q i : ℝ) < β := (hq i).trans_lt (hbelow i)
  obtain ⟨hb, hcross⟩ := majority_requests (h := h) (k := k) hp hirr hqβ
    (delta_nonneg hq hm) (delta_sum hq h0 hm ht)
    (entry_limit hq h0 hm ht hlaw hc he) hk
  rw [load_eq_requests] at hb
  obtain ⟨b,hb⟩ := hcode (k+2) hb
  refine ⟨k+2+b, fun n l hmass => ?_⟩
  have hreal : 1/2 < μ.real (R n l) := by
    have hh := (ENNReal.toReal_lt_toReal (by norm_num : (2 : ℝ≥0∞)⁻¹ ≠ ∞)
      (measure_ne_top μ (R n l))).mpr hmass
    simpa [Measure.real, ENNReal.toReal_inv, one_div] using hh
  obtain ⟨s,hs⟩ := hcross n l hreal
  simpa only [Nat.add_assoc] using hb (s,n,l) hs

/-- Recover a rational presentation directly from the same dyadic
increments that supply the allocation procedure. -/
def stages (u v : ℕ → ℕ) (s : ℕ) : ℚ :=
  ∑ i ∈ Finset.range s, (u i : ℚ) * (1/2 : ℚ)^(v i)

theorem stages_eq {u v : ℕ → ℕ} (h0 : r 0 = 0)
    (hdy : ∀ j, increment r j = (u j : ℝ) * (1/2 : ℝ)^(v j)) (s : ℕ) :
    (stages u v s : ℝ) = r s := by
  unfold stages
  push_cast
  simp_rw [← hdy]
  simp only [increment, Finset.sum_range_sub, h0, sub_zero]

/-- A clopen pattern eventually absent from the stage tables has zero
mass under the table law. -/
theorem absent_null [IsProbabilityMeasure μ]
    (h0 : r 0 = 0) (hm : Monotone r) (ht : Tendsto r atTop (𝓝 β))
    (hlaw : ErrorRatio μ β r Y) {C : Set Tape} (hc : IsClopen C)
    (hno : ∀ᶠ s in atTop, Y s ∉ C) : μ C = 0 := by
  obtain ⟨N,hN⟩ := eventually_atTop.mp hno
  apply (measureReal_eq_zero_iff (measure_ne_top μ C)).mp
  refine tendsto_nhds_unique_of_eventuallyEq (law_of_error h0 hm ht hlaw C hc)
    tendsto_const_nhds ?_
  filter_upwards [eventually_ge_atTop N] with j hj
  have hz : ∀ i : ℕ, part (increment r) (fun s => Y s ∈ C) j i = 0 := by
    intro i
    by_cases hij : j ≤ i
    · simp [part, hN i (hj.trans hij)]
    · simp [part, hij]
  simp [share, hz]

theorem seen_mono (k : Option ℕ) {i j : ℕ} (hij : i ≤ j)
    (hi : seen k i = true) : seen k j = true := by
  cases k with
  | none => simp [seen] at hi
  | some n =>
    simp [seen] at hi ⊢
    exact hi.trans hij

/-- Each fixed true description eventually reappears. Spurious
descriptions at the stage oracles are allowed. -/
theorem valid_tables [IsProbabilityMeasure μ]
    (h0 : r 0 = 0) (hm : Monotone r) (ht : Tendsto r atTop (𝓝 β))
    (hlaw : ErrorRatio μ β r Y) (hc : ∀ n l, IsClopen (R n l))
    (he : ∀ s n l, Y s ∈ R n l ↔ seen (h s n) l = true)
    (htrue : ∀ n, ∀ᶠ s in atTop, seen (h s n) (K n) = true) :
    ∀ᵐ y ∂μ, valid R K y := by
  apply valid_ae μ R K
  · intro n
    apply absent_null h0 hm ht hlaw (hc n _).compl
    filter_upwards [htrue n] with s hs
    exact fun hnot => hnot ((he s n _).mpr hs)
  · intro n i j hij
    apply absent_null h0 hm ht hlaw ((hc n i).diff (hc n j))
    exact Eventually.of_forall fun s hs =>
      hs.2 ((he s n j).mpr (seen_mono _ hij ((he s n i).mp hs.1)))

/-- The measured event and the tape that presents the finite table
at stage s use the same pairing of row and column indices. -/
def row (n l : ℕ) : Set Tape := {y | y (Nat.pair n l) = true}

def labels (h : Table) (s : ℕ) : Tape :=
  fun j => seen (h s (Nat.unpair j).1) (Nat.unpair j).2

theorem row_clopen (n l : ℕ) : IsClopen (row n l) :=
  (isClopen_discrete ({true} : Set Bool)).preimage (continuous_apply (Nat.pair n l))

theorem row_labels (h : Table) (s n l : ℕ) :
    labels h s ∈ row n l ↔ seen (h s n) l = true := by
  simp [row, labels]

/-- Obtain the three table inputs to the realization theorem. The
randomness premise concerns only the one indicated test when it has
the requisite openness and measure bounds. The coding premise concerns
only the discrete requests from that test. -/
theorem inputs [IsProbabilityMeasure μ] {u v : ℕ → ℕ}
    (h0 : r 0 = 0) (hm : Monotone r) (hbelow : ∀ i, r i < β)
    (ht : Tendsto r atTop (𝓝 β)) (hb : β ≤ 1)
    (hdy : ∀ j, increment r j = (u j : ℝ) * (1/2 : ℝ)^(v j))
    (hirr : ∀ a : ℚ, (a : ℝ) ≠ β)
    (hlaw : ErrorRatio μ β r Y) (hc : ∀ n l, IsClopen (R n l))
    (he : ∀ s n l, Y s ∈ R n l ↔ seen (h s n) l = true)
    (htrue : ∀ n, ∀ᶠ s in atTop, seen (h s n) (K n) = true)
    (hk : ∀ s, (∑' n, weight (h s n)) ≤ 1)
    (hrandom : (∀ k, IsOpen (bad (stages u v) h k) ∧
      volume (bad (stages u v) h k) ≤ dyad k) → β ∉ ⋂ k, bad (stages u v) h k)
    (hcode : Codes K (stages u v) h β) :
    (∀ n l, MeasurableSet (R n l)) ∧ (∀ᵐ y ∂μ, valid R K y) ∧
      ∃ c : ℕ, ∀ n l, (2 : ℝ≥0∞)⁻¹ < μ (R n l) → K n ≤ l + c := by
  have hq := stages_eq h0 hdy
  have hout := hrandom (test_bound hq h0 hm ht hb hk)
  exact ⟨fun n l => (hc n l).isOpen.measurableSet,
    valid_tables h0 hm ht hlaw hc he htrue,
    median_code hq h0 hm hbelow ht hirr hlaw hc he hout hcode⟩

end MedianCode
end

#print axioms MedianCode.delta_eq
#print axioms MedianCode.delta_nonneg
#print axioms MedianCode.delta_sum
#print axioms MedianCode.test_bound
#print axioms MedianCode.entry_limit
#print axioms MedianCode.median_code
#print axioms MedianCode.stages_eq
#print axioms MedianCode.absent_null
#print axioms MedianCode.seen_mono
#print axioms MedianCode.valid_tables
#print axioms MedianCode.row_clopen
#print axioms MedianCode.row_labels
#print axioms MedianCode.inputs
