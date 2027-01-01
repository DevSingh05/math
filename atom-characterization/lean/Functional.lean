import Mathlib.MeasureTheory.Measure.Continuity
import Mathlib.MeasureTheory.Measure.Real
import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic
import Mathlib.Data.List.OfFn
import Mathlib.Topology.MetricSpace.PiNat

/-!
# From positive success mass to finite predictions

The first tape is a fixed oracle with convergent approximations. The
second tape is sampled from a law given by late weighted stage labels.
A successful finite computation uses finitely many bits of each tape
and its answer persists with larger time bounds. These properties
suffice for the transfer argument.

The output at stage s is a word of length s with a zero in any position
where the bounded computation has no answer. A single positive success
bound works for every fixed output prefix, with a prefix-dependent
starting stage.
-/

open MeasureTheory Set Filter Topology PiNat
open scoped ENNReal

namespace TableForecast

noncomputable section

abbrev Tape := ℕ → Bool
abbrev Word := List Bool

def stem (x : Tape) (n : ℕ) : Word :=
  List.ofFn fun i : Fin n => x i

/-- A bounded simulation at time s, on bit i, with oracles b and y.
The remaining fixed oracle is suppressed. -/
structure Machine where
  run : ℕ → ℕ → Tape → Tape → Option Bool
  persists : ∀ {s t i b y a}, s ≤ t → run s i b y = some a → run t i b y = some a
  finiteUse : ∀ {s i b y a}, run s i b y = some a →
    ∃ k, ∀ b' ∈ cylinder b k, ∀ y' ∈ cylinder y k, run s i b' y' = some a

variable (M : Machine) (b x : Tape)

/-- All bits of x are eventually computed at the true first oracle. -/
def success : Set Tape :=
  {y | ∀ i, ∃ s, M.run s i b y = some (x i)}

/-- Certificates for the first n bits with both the time bound and
the two oracle uses bounded by k. -/
def region (n k : ℕ) : Set Tape :=
  {y | ∀ b' ∈ cylinder b k, ∀ y' ∈ cylinder y k, ∀ i < n,
    M.run k i b' y' = some (x i)}

theorem region_mono (n : ℕ) : Monotone (region M b x n) := by
  intro k l hkl y hy b' hb y' hy' i hi
  exact M.persists hkl (hy b' (cylinder_anti b hkl hb) y' (cylinder_anti y hkl hy') i hi)

theorem region_cylinder (n k : ℕ) {y z : Tape} (hz : z ∈ cylinder y k) :
    z ∈ region M b x n k ↔ y ∈ region M b x n k := by
  unfold region
  simp only [mem_ofPred_eq, mem_cylinder_iff_eq.mp hz]

theorem region_clopen (n k : ℕ) : IsClopen (region M b x n k) := by
  constructor
  · apply isOpen_compl_iff.mp
    apply isOpen_iff_forall_mem_open.mpr
    intro y hy
    exact ⟨cylinder y k, fun _ hz h => hy ((region_cylinder M b x n k hz).1 h),
      isOpen_cylinder _ _ _, self_mem_cylinder _ _⟩
  · apply isOpen_iff_forall_mem_open.mpr
    intro y hy
    exact ⟨cylinder y k, fun _ hz => (region_cylinder M b x n k hz).2 hy,
      isOpen_cylinder _ _ _, self_mem_cylinder _ _⟩

/-- Any finite batch of true answers has a common time and use bound. -/
theorem success_subset (n : ℕ) : success M b x ⊆ ⋃ k, region M b x n k := by
  intro y hy
  have hbit (i : ℕ) : ∀ᶠ k : ℕ in atTop,
      ∀ b' ∈ cylinder b k, ∀ y' ∈ cylinder y k, M.run k i b' y' = some (x i) := by
    obtain ⟨s, hs⟩ := hy i
    obtain ⟨l, hl⟩ := M.finiteUse hs
    filter_upwards [eventually_ge_atTop s, eventually_ge_atTop l] with k hk hk'
    intro b' hb y' hy'
    exact M.persists hk (hl b' (cylinder_anti b hk' hb) y' (cylinder_anti y hk' hy'))
  have h := (eventually_all_finset (Finset.range n)).mpr fun i _ => hbit i
  obtain ⟨k, hk⟩ := h.exists
  exact mem_iUnion.mpr ⟨k, fun b' hb y' hy' i hi =>
    hk i (Finset.mem_range.mpr hi) b' hb y' hy'⟩

theorem success_eq : success M b x = ⋂ n, ⋃ k, region M b x n k := by
  refine Subset.antisymm (subset_iInter (success_subset M b x)) ?_
  intro y hy i
  obtain ⟨k, hk⟩ := mem_iUnion.mp (mem_iInter.mp hy (i+1))
  exact ⟨k, hk b (self_mem_cylinder _ _) y (self_mem_cylinder _ _) i (Nat.lt_succ_self _)⟩

theorem success_measurable : MeasurableSet (success M b x) := by
  rw [success_eq]
  exact MeasurableSet.iInter fun n => MeasurableSet.iUnion fun k =>
    (region_clopen M b x n k).isOpen.measurableSet

variable {μ : Measure Tape} [IsFiniteMeasure μ] {p : ℝ}

theorem region_positive (hp : p < μ.real (success M b x)) (n : ℕ) :
    ∃ k, p < μ.real (region M b x n k) := by
  have hgt := hp.trans_le (measureReal_mono (success_subset M b x n))
  have ht := (ENNReal.tendsto_toReal (measure_ne_top μ _)).comp
    (tendsto_measure_iUnion_atTop (μ := μ) (region_mono M b x n))
  exact (ht.eventually_const_lt hgt).exists

/-- A concrete finite forecast with zeros on timeouts. -/
def forecast (a Y : ℕ → Tape) (s : ℕ) : Word :=
  List.ofFn fun i : Fin s => (M.run s i (a s) (Y s)).getD false

theorem forecast_length (a Y : ℕ → Tape) (s : ℕ) :
    (forecast M a Y s).length = s := List.length_ofFn

theorem forecast_match (a Y : ℕ → Tape) {n k s : ℕ} (hn : n ≤ s) (hk : k ≤ s)
    (ha : a s ∈ cylinder b k) (hy : Y s ∈ region M b x n k) :
    List.IsPrefix (stem x n) (forecast M a Y s) := by
  rw [List.prefix_iff_eq_take]
  apply List.ext_getElem
  · simp [stem, forecast, Nat.min_eq_left hn]
  intro i hi _
  have hil : i < n := by simpa only [stem, List.length_ofFn] using hi
  have h := M.persists hk (hy (a s) ha (Y s) (self_mem_cylinder _ _) i hil)
  simp only [stem, forecast, List.getElem_ofFn, List.getElem_take, h, Option.getD_some]

theorem eventual_match {a : ℕ → Tape} (ha : Tendsto a atTop (𝓝 b)) (Y : ℕ → Tape)
    (n k : ℕ) : ∀ᶠ s : ℕ in atTop, Y s ∈ region M b x n k →
      List.IsPrefix (stem x n) (forecast M a Y s) := by
  filter_upwards [eventually_ge_atTop n, eventually_ge_atTop k,
    ha.eventually ((isOpen_cylinder _ b k).mem_nhds (self_mem_cylinder _ _))] with s hn hk hs
  exact forecast_match M b x a Y hn hk hs


/-- A nonnegative summable stage budget restricted to late successes. -/
def part (d : ℕ → ℝ) (P : ℕ → Prop) (j s : ℕ) : ℝ := by
  classical
  exact if j ≤ s ∧ P s then d s else 0

def share (d bnd : ℕ → ℝ) (P : ℕ → Prop) (j : ℕ) : ℝ :=
  (∑' s, part d P j s) / bnd j

variable {d bnd : ℕ → ℝ}

theorem part_summable (hd : ∀ s, 0 ≤ d s) (hs : Summable d)
    (P : ℕ → Prop) (j : ℕ) : Summable (part d P j) := by
  apply Summable.of_nonneg_of_le _ _ hs
  · intro s
    unfold part
    split_ifs <;> simp [hd]
  · intro s
    unfold part
    split_ifs <;> simp [hd]

theorem share_mono (hd : ∀ s, 0 ≤ d s) (hs : Summable d) (hb : ∀ j, 0 < bnd j)
    {P Q : ℕ → Prop} (hpq : ∀ᶠ s in atTop, P s → Q s) :
    ∀ᶠ j in atTop, share d bnd P j ≤ share d bnd Q j := by
  obtain ⟨N, hN⟩ := eventually_atTop.mp hpq
  filter_upwards [eventually_ge_atTop N] with j hj
  unfold share
  apply div_le_div_of_nonneg_right _ (hb j).le
  refine (part_summable hd hs P j).tsum_le_tsum ?_ (part_summable hd hs Q j)
  intro s
  unfold part
  split_ifs with h h' h'
  · exact le_rfl
  · exact (h' ⟨h.1, hN s (hj.trans h.1) h.2⟩).elim
  · exact hd s
  · exact le_rfl

/-- Convergence of the weighted table-label frequencies is only
required for clopens. No computability of the limit or of a rate of
convergence is assumed. -/
def ClopenLaw (μ : Measure Tape) (d bnd : ℕ → ℝ) (Y : ℕ → Tape) :=
  ∀ C : Set Tape, IsClopen C →
    Tendsto (share d bnd (fun s => Y s ∈ C)) atTop (𝓝 (μ.real C))

/-- One positive success probability at the limiting oracle implies
an eventual lower bound at each finite prefix. The starting stage may
depend on the prefix. -/
theorem favorable (hp : p < μ.real (success M b x))
    {a Y : ℕ → Tape} (ha : Tendsto a atTop (𝓝 b))
    (hd : ∀ s, 0 ≤ d s) (hs : Summable d) (hb : ∀ j, 0 < bnd j)
    (hlaw : ClopenLaw μ d bnd Y) (n : ℕ) :
    ∀ᶠ j : ℕ in atTop, p < share d bnd
      (fun s => List.IsPrefix (stem x n) (forecast M a Y s)) j := by
  obtain ⟨k, hk⟩ := region_positive M b x hp n
  have hlim := hlaw _ (region_clopen M b x n k)
  have hmono := share_mono hd hs hb (eventual_match M b x ha Y n k)
  filter_upwards [hlim.eventually_const_lt hk, hmono] with j hj h
  exact hj.trans_le h

/-- If countably many machines compute x on sets whose union has
positive mass, one machine and one strictly positive bound suffice
for forecasts at all prefix lengths. -/
theorem fixed_machine (F : ℕ → Machine)
    (hpos : μ (⋃ i, success (F i) b x) ≠ 0)
    {a Y : ℕ → Tape} (ha : Tendsto a atTop (𝓝 b))
    (hd : ∀ s, 0 ≤ d s) (hs : Summable d) (hb : ∀ j, 0 < bnd j)
    (hlaw : ClopenLaw μ d bnd Y) :
    ∃ (i : ℕ) (p : ℝ), 0 < p ∧ p < μ.real (success (F i) b x) ∧
      ∀ n, ∀ᶠ j : ℕ in atTop, p < share d bnd
        (fun s => List.IsPrefix (stem x n) (forecast (F i) a Y s)) j := by
  have hex : ∃ i, μ (success (F i) b x) ≠ 0 := by
    by_contra! h
    exact hpos (measure_iUnion_null h)
  obtain ⟨i, hi⟩ := hex
  have hp : 0 < μ.real (success (F i) b x) := ENNReal.toReal_pos hi (measure_ne_top _ _)
  obtain ⟨q, hq, hq'⟩ := exists_between hp
  exact ⟨i, q, hq, hq', favorable (F i) b x hq' ha hd hs hb hlaw⟩

/-- A late mass is exactly the error of the finite-sum approximation. -/
theorem tail_eq_error (hd : ∀ s, 0 ≤ d s) (hs : Summable d)
    (P : ℕ → Prop) (j : ℕ) :
    (∑' s, part d P j s) = (∑' s, part d P 0 s) -
      ∑ s ∈ Finset.range j, part d P 0 s := by
  have ht := (part_summable hd hs P j).sum_add_tsum_nat_add j
  have hz : (∑ s ∈ Finset.range j, part d P j s) = 0 := by
    apply Finset.sum_eq_zero
    intro s h
    simp [part, not_le.mpr (Finset.mem_range.mp h)]
  rw [hz, zero_add] at ht
  rw [← ht, ← (part_summable hd hs P 0).sum_add_tsum_nat_add j, add_sub_cancel_left]
  apply tsum_congr
  intro s
  by_cases h : P (s+j) <;> simp [part, h]

def increment (r : ℕ → ℝ) (s : ℕ) : ℝ := r (s+1) - r s

theorem increment_sum {r : ℕ → ℝ} {β : ℝ} (h0 : r 0 = 0) (hm : Monotone r)
    (ht : Tendsto r atTop (𝓝 β)) : HasSum (increment r) β := by
  apply (hasSum_iff_tendsto_nat_of_nonneg (f := increment r)
    (fun i => sub_nonneg.mpr (hm (Nat.le_succ i))) β).mpr
  simpa only [increment, Finset.sum_range_sub, h0, sub_zero] using ht

/-- The ratio premise uses finite partial sums for each clopen table
event. The same limiting measure works for every machine. -/
def ErrorRatio (μ : Measure Tape) (β : ℝ) (r : ℕ → ℝ) (Y : ℕ → Tape) :=
  ∀ C : Set Tape, IsClopen C →
    let f := part (increment r) (fun s => Y s ∈ C) 0
    Tendsto (fun j => ((∑' s, f s) - ∑ s ∈ Finset.range j, f s) / (β - r j))
      atTop (𝓝 (μ.real C))

omit [IsFiniteMeasure μ] in
theorem law_of_error {r : ℕ → ℝ} {β : ℝ} {Y : ℕ → Tape}
    (h0 : r 0 = 0) (hm : Monotone r) (ht : Tendsto r atTop (𝓝 β))
    (hlaw : ErrorRatio μ β r Y) : ClopenLaw μ (increment r) (fun j => β - r j) Y := by
  intro C hC
  have hd : ∀ s, 0 ≤ increment r s := fun s => sub_nonneg.mpr (hm (Nat.le_succ s))
  have hs := (increment_sum h0 hm ht).summable
  refine (hlaw C hC).congr' (Eventually.of_forall fun j => ?_)
  rw [share, tail_eq_error hd hs _ j]

/-- From positive mass of a countable union of successful computations
and the clopen error ratios, choose one machine and a positive rational
lower fraction of all late increments for each fixed output prefix. -/
theorem fixed_machine_error (F : ℕ → Machine)
    (hpos : μ (⋃ i, success (F i) b x) ≠ 0)
    {a Y : ℕ → Tape} (ha : Tendsto a atTop (𝓝 b))
    {r : ℕ → ℝ} {β : ℝ}
    (h0 : r 0 = 0) (hm : Monotone r) (hb : ∀ j, r j < β)
    (ht : Tendsto r atTop (𝓝 β)) (hlaw : ErrorRatio μ β r Y) :
    ∃ (i : ℕ) (q : ℚ), 0 < q ∧ (q : ℝ) < μ.real (success (F i) b x) ∧
      ∀ n, ∀ᶠ j : ℕ in atTop,
        (q : ℝ) * (β - r j) <
          ∑' s, part (increment r)
            (fun t => List.IsPrefix (stem x n) (forecast (F i) a Y t)) j s := by
  have hd : ∀ s, 0 ≤ increment r s := fun s => sub_nonneg.mpr (hm (Nat.le_succ s))
  have hs := (increment_sum h0 hm ht).summable
  have hden : ∀ j, 0 < β - r j := fun j => sub_pos.mpr (hb j)
  obtain ⟨i, p, hp, hsucc, hf⟩ :=
    fixed_machine b x F hpos ha hd hs hden (law_of_error h0 hm ht hlaw)
  obtain ⟨q, hq, hqp⟩ := exists_rat_btwn hp
  refine ⟨i, q, Rat.cast_pos.mp hq, hqp.trans hsucc, ?_⟩
  intro n
  filter_upwards [hf n] with j hj
  exact (lt_div_iff₀ (hden j)).mp (hqp.trans hj)

end

end TableForecast

#print axioms TableForecast.region_mono
#print axioms TableForecast.region_cylinder
#print axioms TableForecast.region_clopen
#print axioms TableForecast.success_subset
#print axioms TableForecast.success_eq
#print axioms TableForecast.success_measurable
#print axioms TableForecast.region_positive
#print axioms TableForecast.forecast_length
#print axioms TableForecast.forecast_match
#print axioms TableForecast.eventual_match
#print axioms TableForecast.part_summable
#print axioms TableForecast.share_mono
#print axioms TableForecast.favorable
#print axioms TableForecast.fixed_machine
#print axioms TableForecast.tail_eq_error
#print axioms TableForecast.increment_sum
#print axioms TableForecast.law_of_error
#print axioms TableForecast.fixed_machine_error
