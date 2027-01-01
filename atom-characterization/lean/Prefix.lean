import Mathlib.Topology.MetricSpace.PiNat
import Mathlib.MeasureTheory.Measure.Real
import Mathlib.MeasureTheory.Measure.Restrict
import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic
import Mathlib.Tactic.Linarith


/-!
# Prefix selection on binary sequences

The load on a prefix at stage `j` is its overlap with the union of all
earlier events. A prefix violates the load bound if the mass at *some*
finite stage is too high. Taking the first such prefix along each branch gives
a countable disjoint cover, even though the witnessing stages need not be
bounded or increase along the tree.
-/

open MeasureTheory Set Filter Topology PiNat
open scoped ENNReal Function

noncomputable section
namespace Prefix
abbrev Bits := ℕ → Bool

/-- The measurable decreasing sets for a single branch shrink to its point. -/
theorem cylinder_basis (x : Bits) :
    (∀ n, MeasurableSet (cylinder x n)) ∧ Antitone (cylinder x) ∧
    (⋂ n, cylinder x n) = {x} := by
  refine ⟨fun n => (isOpen_cylinder _ x n).measurableSet,
    fun _ _ h => cylinder_anti x h, ?_⟩
  ext y
  rw [mem_iInter, mem_singleton_iff]
  exact ⟨fun h => funext fun i => h (i + 1) i (Nat.lt_succ_self _),
    fun h => h ▸ self_mem_cylinder x⟩

/-- A branch enters the open set as soon as one of its prefixes is marked. -/
def hit (P : Set Bits → Prop) : Set Bits := {x | ∃ n, P (cylinder x n)}

theorem isOpen_hit (P : Set Bits → Prop) : IsOpen (hit P) := by
  apply isOpen_iff_forall_mem_open.mpr
  rintro x ⟨n, hn⟩
  refine ⟨cylinder x n, ?_, isOpen_cylinder _ x n, self_mem_cylinder x n⟩
  exact fun _ hy => ⟨n, (mem_cylinder_iff_eq.mp hy).symm ▸ hn⟩

private def first (P : Set Bits → Prop) : Set (Set Bits) :=
  {I | ∃ (x : Bits) (n : ℕ), I = cylinder x n ∧ P I ∧ ∀ m < n, ¬P (cylinder x m)}

private theorem first_spec {P : Set Bits → Prop} (I : first P) :
    P I.val ∧ IsOpen I.val ∧ I.val.Nonempty := by
  obtain ⟨x, n, h, hp, -⟩ := I.property
  exact ⟨hp, h.symm ▸ isOpen_cylinder _ x n, ⟨x, h.symm ▸ self_mem_cylinder x n⟩⟩

private theorem first_cover (P : Set Bits → Prop) :
    hit P = ⋃ I : first P, I.val := by
  classical
  ext x
  rw [mem_iUnion]
  constructor
  · intro hx
    change ∃ n, P (cylinder x n) at hx
    let n := Nat.find hx
    exact ⟨⟨cylinder x n, x, n, rfl, Nat.find_spec hx, fun m h => Nat.find_min hx h⟩,
      self_mem_cylinder x n⟩
  · rintro ⟨I, hx⟩
    obtain ⟨y, n, h, hp, -⟩ := I.property
    rw [h] at hx hp
    exact ⟨n, (mem_cylinder_iff_eq.mp hx).symm ▸ hp⟩

private theorem first_disjoint (P : Set Bits → Prop) :
    Pairwise (Disjoint on (fun I : first P => I.val)) := by
  intro I J hne
  apply Set.disjoint_left.mpr
  intro z hz hz'
  obtain ⟨x, n, hx, hp, hmin⟩ := I.property
  obtain ⟨y, m, hy, hq, hmin'⟩ := J.property
  change z ∈ I.val at hz
  change z ∈ J.val at hz'
  rw [hx] at hz hp
  rw [hy] at hz' hq
  rcases lt_trichotomy n m with h | h | h
  · apply hmin' n h
    rwa [← mem_cylinder_iff_eq.mp (cylinder_anti y h.le hz'), mem_cylinder_iff_eq.mp hz]
  · apply hne
    apply Subtype.ext
    rw [hx, hy, ← mem_cylinder_iff_eq.mp hz, ← mem_cylinder_iff_eq.mp hz', h]
  · apply hmin m h
    rwa [← mem_cylinder_iff_eq.mp (cylinder_anti x h.le hz), mem_cylinder_iff_eq.mp hz']

/-- The maximal inequality for any marking rule with a local mass certificate. -/
theorem hit_bound (P : Set Bits → Prop) (μ ν : Measure Bits) (C : ℝ≥0∞)
    (h : ∀ I, IsOpen I → P I → C * μ I ≤ ν I) : C * μ (hit P) ≤ ν univ := by
  have ho (I : first P) := (first_spec I).2.1
  have hd := first_disjoint P
  have : Countable (first P) :=
    hd.countable_of_isOpen_disjoint ho fun I => (first_spec I).2.2
  apply le_trans _ (measure_mono (subset_univ (hit P)) : ν (hit P) ≤ ν univ)
  rw [first_cover, measure_iUnion hd (fun I => (ho I).measurableSet),
    measure_iUnion hd (fun I => (ho I).measurableSet), ← ENNReal.tsum_mul_left]
  exact ENNReal.tsum_le_tsum fun I => h I.val (ho I) (first_spec I).1

/-- The bits used by allocations strictly before stage `j`. -/
def prior (V : ℕ → Set Bits) (j : ℕ) : Set Bits := ⋃ i < j, V i

def load (μ : Measure Bits) (V : ℕ → Set Bits) (j : ℕ) (I : Set Bits) : ℝ :=
  μ.real (I ∩ prior V j)

def overloaded (μ : Measure Bits) (V : ℕ → Set Bits) (I : Set Bits) : Prop :=
  ∃ j, μ.real I / 2 < load μ V j I

def bad (μ : Measure Bits) (V : ℕ → Set Bits) : Set Bits := hit (overloaded μ V)

theorem isOpen_bad (μ : Measure Bits) (V : ℕ → Set Bits) :
    IsOpen (bad μ V) := isOpen_hit _

variable {μ : Measure Bits} {V : ℕ → Set Bits} {β : ℝ}
  {d : ℕ → ℝ} {a : ℕ → Bits} {x : Bits} {j : ℕ}

theorem prior_mono (V : ℕ → Set Bits) (j : ℕ) : prior V j ⊆ ⋃ i, V i :=
  iUnion₂_subset fun i _ => subset_iUnion V i

private theorem total_load [IsFiniteMeasure μ] (hd : HasSum d β)
    (hv : ∀ i, μ.real (V i) = d i) :
    (μ.restrict (⋃ i, V i)) univ ≤ ENNReal.ofReal β := by
  have hn (i : ℕ) : 0 ≤ d i := (hv i) ▸ measureReal_nonneg
  rw [Measure.restrict_apply MeasurableSet.univ, univ_inter, ← hd.tsum_eq,
    ENNReal.ofReal_tsum_of_nonneg hn hd.summable]
  simp_rw [← hv, ofReal_measureReal (μ := μ) (measure_ne_top μ _)]
  exact measure_iUnion_le _

/-- The first-hit bound applies to all finite witness stages simultaneously.
This estimate even allows the success events to overlap. -/
theorem bad_bound [IsFiniteMeasure μ] (hd : HasSum d β)
    (hv : ∀ i, μ.real (V i) = d i) : μ.real (bad μ V) ≤ 2 * β := by
  have hn (i : ℕ) : 0 ≤ d i := (hv i) ▸ measureReal_nonneg
  have hh : (1 / 2 : ℝ) * μ.real (bad μ V) ≤ β := by
    apply (ENNReal.ofReal_le_ofReal_iff (hd.nonneg hn)).mp
    rw [ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 1 / 2), ofReal_measureReal]
    refine le_trans ?_ (total_load hd hv)
    apply hit_bound
    rintro I ho ⟨j, hj⟩
    have aux : (1 / 2 : ℝ) * μ.real I ≤ μ.real (I ∩ prior V j) := by
      unfold load at hj
      linarith only [hj]
    have he := ENNReal.ofReal_le_ofReal aux
    rw [ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 1 / 2),
      ofReal_measureReal, ofReal_measureReal] at he
    rw [Measure.restrict_apply ho.measurableSet]
    exact he.trans (measure_mono (inter_subset_inter_right _ (prior_mono V j)))
  linarith only [hh]

theorem test_bound [IsFiniteMeasure μ] (hd : HasSum d β) {k : ℕ}
    (hb : β ≤ (1 / 2 : ℝ) ^ (k + 1)) (hv : ∀ i, μ.real (V i) = d i) :
    μ.real (bad μ V) ≤ (1 / 2 : ℝ) ^ k := by
  rw [pow_succ] at hb
  linarith only [hb, bad_bound hd hv]

/-- A depth qualifies at stage `j` if the cylinder is large enough and at
least half of it is unallocated. The input `U` is the occupied set. -/
def eligible (μ : Measure Bits) (U : Set Bits) (d : ℕ → ℝ)
    (a : ℕ → Bits) (j n : ℕ) : Prop :=
  2 * d j ≤ μ.real (cylinder (a j) n) ∧
    μ.real (cylinder (a j) n ∩ U) ≤ μ.real (cylinder (a j) n) / 2

open scoped Classical in
def depth (μ : Measure Bits) (U : Set Bits) (d : ℕ → ℝ)
    (a : ℕ → Bits) (j : ℕ) : ℕ := Nat.findGreatest (eligible μ U d a j) j

theorem depth_le (μ : Measure Bits) (U : Set Bits) (d : ℕ → ℝ)
    (a : ℕ → Bits) (j : ℕ) : depth μ U d a j ≤ j := by
  classical
  exact Nat.findGreatest_le _

theorem depth_max {U : Set Bits} {n : ℕ} (hn : n ≤ j) (he : eligible μ U d a j n) :
    n ≤ depth μ U d a j := by
  classical
  exact Nat.le_findGreatest hn he

def selected (μ : Measure Bits) (V : ℕ → Set Bits) (d : ℕ → ℝ)
    (a : ℕ → Bits) (j : ℕ) : Set Bits := cylinder (a j) (depth μ (prior V j) d a j)

def free (μ : Measure Bits) (V : ℕ → Set Bits) (d : ℕ → ℝ)
    (a : ℕ → Bits) (j : ℕ) : Set Bits := selected μ V d a j \ prior V j

theorem prior_eq (V : ℕ → Set Bits) (j : ℕ) :
    prior V j = ⋃ i ∈ Finset.range j, V i := by simp [prior]

private theorem prior_bound [IsFiniteMeasure μ] (hd : HasSum d β)
    (hv : ∀ i < j, μ.real (V i) = d i) (hn : ∀ i, 0 ≤ d i) : μ.real (prior V j) ≤ β := by
  rw [prior_eq]
  apply (measureReal_biUnion_finset_le (Finset.range j) V).trans
  rw [Finset.sum_congr (s₂ := Finset.range j) (g := d) rfl
    (fun i hi => hv i (Finset.mem_range.mp hi))]
  exact sum_le_hasSum _ (fun i _ => hn i) hd

/-- The empty prefix always qualifies. The longest eligible prefix uses
only the first `j` digits of the stage approximation. -/
theorem selected_spec [IsProbabilityMeasure μ] (hd : HasSum d β)
    (hb : β ≤ 1 / 2) (hv : ∀ i < j, μ.real (V i) = d i)
    (hn : ∀ i, 0 ≤ d i) (a : ℕ → Bits) :
    2 * d j ≤ μ.real (selected μ V d a j) ∧
    load μ V j (selected μ V d a j) ≤ μ.real (selected μ V d a j) / 2 := by
  classical
  have h0 : eligible μ (prior V j) d a j 0 := by
    simp only [eligible, cylinder_zero, univ_inter, probReal_univ]
    refine ⟨?_, (prior_bound hd hv hn).trans hb⟩
    linarith only [le_hasSum hd j (fun i _ => hn i), hb]
  exact Nat.findGreatest_spec (Nat.zero_le j) h0

theorem clopen_cylinder (x : Bits) (n : ℕ) : IsClopen (cylinder x n) := by
  refine ⟨?_, isOpen_cylinder _ x n⟩
  rw [cylinder_eq_pi]
  exact isClosed_set_pi fun _ _ => isClosed_singleton

/-- The available clopen remainder has room for the whole stage mass. -/
theorem free_spec [IsProbabilityMeasure μ] (hd : HasSum d β)
    (hb : β ≤ 1 / 2) (hv : ∀ i < j, μ.real (V i) = d i)
    (hn : ∀ i, 0 ≤ d i) (ho : ∀ i < j, IsClopen (V i)) (a : ℕ → Bits) :
    IsClopen (free μ V d a j) ∧ d j ≤ μ.real (free μ V d a j) := by
  have hI : IsClopen (selected μ V d a j) := clopen_cylinder _ _
  have hU : IsClopen (prior V j) := by
    rw [prior_eq]
    exact isClopen_biUnion_finset fun i hi => ho i (Finset.mem_range.mp hi)
  refine ⟨hI.diff hU, ?_⟩
  have heq : free μ V d a j = selected μ V d a j \ (selected μ V d a j ∩ prior V j) := by
    ext y
    simp only [free, Set.mem_sdiff, mem_inter_iff]
    tauto
  rw [heq, measureReal_sdiff inter_subset_left
    (hI.isOpen.measurableSet.inter hU.isOpen.measurableSet)]
  obtain ⟨h₁, h₂⟩ := selected_spec hd hb hv hn a
  unfold load at h₂
  linarith only [h₁, h₂]

/-- A branch avoiding all finite witnesses attracts every sufficiently
late allocation to each of its prefixes. -/
theorem capture (hd : HasSum d β) (ha : Tendsto a atTop (𝓝 x))
    (hpos : ∀ n, 0 < μ.real (cylinder x n)) (hx : x ∉ bad μ V)
    (hsub : ∀ j, V j ⊆ selected μ V d a j) (n : ℕ) :
    ∀ᶠ j in atTop, V j ⊆ cylinder x n := by
  have hopen := (isOpen_cylinder _ x n).mem_nhds (self_mem_cylinder x n)
  have hsmall := hd.summable.tendsto_atTop_zero.eventually
    (gt_mem_nhds (half_pos (hpos n)))
  filter_upwards [eventually_ge_atTop n, ha.eventually hopen, hsmall] with j hj hmem hlt
  have heq := mem_cylinder_iff_eq.mp hmem
  have he : eligible μ (prior V j) d a j n := by
    rw [eligible, heq]
    exact ⟨by linarith only [hlt], le_of_not_gt fun h => hx ⟨n, j, h⟩⟩
  exact (hsub j).trans ((cylinder_anti (a j) (depth_max hj he)).trans heq.subset)

theorem disjoint_of_free (hsub : ∀ j, V j ⊆ free μ V d a j) :
    Pairwise (Disjoint on V) := by
  have hu {i j : ℕ} (h : i < j) : Disjoint (V i) (V j) := by
    apply Set.disjoint_left.mpr
    intro y hi hj
    exact (hsub j hj).2 (mem_iUnion₂.mpr ⟨i, h, hi⟩)
  exact fun i j hij => (lt_or_gt_of_ne hij).elim hu fun h => (hu h).symm

/-- A split rule receives the index and the available clopen set. The
index specifies the requested mass. -/
private def step (μ : Measure Bits) (d : ℕ → ℝ) (a : ℕ → Bits)
    (split : ℕ → Set Bits → Set Bits) (j : ℕ) (U : Set Bits) : Set Bits :=
  split j (cylinder (a j) (depth μ U d a j) \ U)

private def occupied (μ : Measure Bits) (d : ℕ → ℝ) (a : ℕ → Bits)
    (split : ℕ → Set Bits → Set Bits) : ℕ → Set Bits
  | 0 => ∅
  | j + 1 =>
    let U := occupied μ d a split j
    step μ d a split j U ∪ U

def events (μ : Measure Bits) (d : ℕ → ℝ) (a : ℕ → Bits)
    (split : ℕ → Set Bits → Set Bits) (j : ℕ) : Set Bits :=
  step μ d a split j (occupied μ d a split j)

private theorem occupied_eq (μ : Measure Bits) (d : ℕ → ℝ) (a : ℕ → Bits)
    (split : ℕ → Set Bits → Set Bits) (j : ℕ) :
    occupied μ d a split j = prior (events μ d a split) j := by
  induction j with
  | zero => simp [occupied, prior]
  | succ j ih =>
    rw [prior_eq, Finset.range_add_one, Finset.set_biUnion_insert, ← prior_eq, ← ih]
    rfl

theorem events_eq (μ : Measure Bits) (d : ℕ → ℝ) (a : ℕ → Bits)
    (split : ℕ → Set Bits → Set Bits) (j : ℕ) :
    events μ d a split j = split j (free μ (events μ d a split) d a j) := by
  unfold free selected
  rw [← occupied_eq]
  rfl

/-- Starting with the empty set and iterating the split rule realizes the
prescribed mass at every stage. The result assumes a correct split rule
on the clopen sets and makes no effectiveness claim. -/
theorem events_spec [IsProbabilityMeasure μ] (hd : HasSum d β) (hb : β ≤ 1 / 2)
    (hn : ∀ i, 0 ≤ d i) (a : ℕ → Bits) (split : ℕ → Set Bits → Set Bits)
    (hsplit : ∀ j S, IsClopen S → d j ≤ μ.real S →
      IsClopen (split j S) ∧ split j S ⊆ S ∧ μ.real (split j S) = d j) (j : ℕ) :
    IsClopen (events μ d a split j) ∧ events μ d a split j ⊆ free μ (events μ d a split) d a j ∧
      μ.real (events μ d a split j) = d j := by
  induction j using Nat.strong_induction_on with
  | h j ih =>
    obtain ⟨ho, hm⟩ := free_spec hd hb (fun i hi => (ih i hi).2.2) hn
      (fun i hi => (ih i hi).1) a
    rw [events_eq μ d a split j]
    exact hsplit j _ ho hm

#print axioms cylinder_basis
#print axioms isOpen_hit
#print axioms first_spec
#print axioms first_cover
#print axioms first_disjoint
#print axioms hit_bound
#print axioms isOpen_bad
#print axioms prior_mono
#print axioms total_load
#print axioms bad_bound
#print axioms test_bound
#print axioms depth_le
#print axioms depth_max
#print axioms prior_eq
#print axioms prior_bound
#print axioms selected_spec
#print axioms clopen_cylinder
#print axioms free_spec
#print axioms capture
#print axioms disjoint_of_free
#print axioms occupied_eq
#print axioms events_eq
#print axioms events_spec

end Prefix
