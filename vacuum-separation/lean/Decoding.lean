import Category
import Inference
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.MeasureTheory.Constructions.Polish.Basic
import Mathlib.MeasureTheory.Measure.RegularityCompacts
import Mathlib.MeasureTheory.OuterMeasure.BorelCantelli
import Mathlib.Tactic.Linarith

section TaggedPart

/-!
# Simultaneous recovery at a known launch

The observation includes a noiseless launch coordinate. Compactness lets
us choose a measurable finite decoder on the product of the launch space
and a finite list of readings. All launches share the same event of errors.
-/

open Set Filter MeasureTheory Topology
open scoped ENNReal
noncomputable section

namespace VacuumRate.Tagged

abbrev Path := ℕ → ℝ

variable {X P C : Type*}

/-- The additive error is the same when testing different launches. -/
def record (m : ℕ → X → P → ℝ) (x : X) (p : P) (z : Path) : Path :=
  fun i => m i x p + z i

/-- A finite group of coordinates with individual noise bounds. -/
def fails (B : Finset ℕ) (r : ℕ → ℝ) : Set Path :=
  {z | ∃ i ∈ B, r i < |z i|}

/-- Only pairs at the same known launch enter the test. -/
def separates [MetricSpace C] (m : ℕ → X → P → ℝ) (b : P → C)
    (B : Finset ℕ) (r : ℕ → ℝ) (δ : ℝ) : Prop :=
  ∀ x p q, δ ≤ dist (b p) (b q) → ∃ i ∈ B, 2 * r i < |m i x p - m i x q|

section Finite

variable [MetricSpace X] [CompactSpace X] [MeasurableSpace X] [BorelSpace X]
    [TopologicalSpace P] [CompactSpace P] [MetricSpace C] [MeasurableSpace C] [Nonempty C]
    {m : ℕ → X → P → ℝ} {b : P → C} {B : Finset ℕ} {r : ℕ → ℝ} {δ : ℝ}

/-- A finite decoder outside the specified exceptional set. Its construction
uses open regions whose compatible answers are all close to one center. -/
theorem finite_decoder (hm : ∀ i, Continuous (fun y : X × P => m i y.1 y.2))
    (hb : Continuous b) (h : separates m b B r δ) :
    ∃ D : X × (B → ℝ) → C, Measurable D ∧
      ∀ z, z ∉ fails B r → ∀ x p, dist (D (x, fun i => record m x p z i)) (b p) < δ := by
  classical
  let K : Set (B → ℝ) := univ.pi (fun i : B => Icc (-r i) (r i))
  have hK : IsCompact K := isCompact_univ_pi fun _ => isCompact_Icc
  let S : Set ((X × P) × (B → ℝ)) := univ ×ˢ K
  have hS : IsCompact S := isCompact_univ.prod hK
  let f : ((X × P) × (B → ℝ)) → X × (B → ℝ) :=
    fun y => (y.1.1, fun i => m i y.1.1 y.1.2 + y.2 i)
  have hf : Continuous f := (continuous_fst.comp continuous_fst).prodMk
    (continuous_pi fun i => ((hm i).comp continuous_fst).add
      ((continuous_apply i).comp continuous_snd))
  let O (c : C) := (f '' (S ∩ {y | δ ≤ dist c (b y.1.2)}))ᶜ
  have ho (c : C) : IsOpen (O c) :=
    ((hS.inter_right (isClosed_le continuous_const (continuous_const.dist
      (hb.comp (continuous_snd.comp continuous_fst))))).image hf).isClosed.isOpen_compl
  have hsub : f '' S ⊆ ⋃ c, O c := by
    rintro _ ⟨⟨⟨x,p⟩,z⟩,hp,rfl⟩
    refine mem_iUnion.mpr ⟨b p,?_⟩
    rintro ⟨⟨⟨y,q⟩,w⟩,⟨hq,hbad⟩,he⟩
    have hy : y = x := congrArg Prod.fst he
    subst y
    obtain ⟨i,hi,hgap⟩ := h x p q hbad
    have heq : m i x q + w ⟨i,hi⟩ = m i x p + z ⟨i,hi⟩ :=
      congrFun (congrArg Prod.snd he) ⟨i,hi⟩
    have hz : -r i ≤ z ⟨i,hi⟩ ∧ z ⟨i,hi⟩ ≤ r i := hp.2 ⟨i,hi⟩ (mem_univ _)
    have hw : -r i ≤ w ⟨i,hi⟩ ∧ w ⟨i,hi⟩ ≤ r i := hq.2 ⟨i,hi⟩ (mem_univ _)
    apply hgap.not_ge
    rw [abs_le]
    constructor <;> linarith
  obtain ⟨t,ht⟩ := (hS.image hf).elim_finite_subcover O ho hsub
  have sel (s : Finset C) :
      ∃ D : X × (B → ℝ) → C, Measurable D ∧ ∀ y ∈ ⋃ c ∈ s, O c, y ∈ O (D y) := by
    induction s using Finset.induction_on with
    | empty => exact ⟨fun _ => Classical.arbitrary C,measurable_const,by simp⟩
    | @insert c s _ ih =>
      obtain ⟨D,hD,hsel⟩ := ih
      refine ⟨(O c).piecewise (fun _ => c) D,
        Measurable.piecewise (ho c).measurableSet measurable_const hD,?_⟩
      intro y hy
      by_cases hc : y ∈ O c
      · rw [piecewise_eq_of_mem _ _ _ hc]
        exact hc
      rw [piecewise_eq_of_notMem _ _ _ hc]
      apply hsel
      obtain ⟨d,hd,hy'⟩ := mem_iUnion₂.mp hy
      rcases Finset.mem_insert.mp hd with rfl | hmem
      · exact (hc hy').elim
      exact mem_iUnion₂.mpr ⟨d,hmem,hy'⟩
  obtain ⟨D,hD,hsel⟩ := sel t
  refine ⟨D,hD,?_⟩
  intro z hz x p
  let w : B → ℝ := fun i => z i
  have hw : w ∈ K := by
    intro i _
    exact abs_le.mp (le_of_not_gt fun h' => hz ⟨i,i.property,h'⟩)
  have hp : ((x,p),w) ∈ S := ⟨mem_univ _,hw⟩
  have ho' := hsel (f ((x,p),w)) (ht ⟨((x,p),w),hp,rfl⟩)
  by_contra! hbad
  exact ho' ⟨((x,p),w),⟨hp,hbad⟩,rfl⟩

end Finite

section Decoding

variable [MetricSpace C] [CompleteSpace C] [SecondCountableTopology C]
    [MeasurableSpace C] [BorelSpace C] [Nonempty C]

/-- A measurable limit with a common default off the convergence set. -/
theorem measurable_limit {Y : Type*} [MeasurableSpace Y] {f : ℕ → Y → C}
    (hf : ∀ i, Measurable (f i)) :
    ∃ D : Y → C, Measurable D ∧
      ∀ y c, Tendsto (fun j => f j y) atTop (𝓝 c) → D y = c := by
  classical
  let E := {y | ∃ c, Tendsto (fun j => f j y) atTop (𝓝 c)}
  have hE : MeasurableSet E := measurableSet_exists_tendsto hf
  let c₀ := Classical.arbitrary C
  let g (j : ℕ) := E.piecewise (f j) (fun _ => c₀)
  have hg (j : ℕ) : Measurable (g j) :=
    Measurable.piecewise hE (hf j) measurable_const
  let D : Y → C := E.piecewise (fun y => limUnder atTop (fun j => f j y)) (fun _ => c₀)
  have ht : Tendsto g atTop (𝓝 D) := by
    refine tendsto_pi_nhds.mpr fun y => ?_
    by_cases hy : y ∈ E
    · obtain ⟨c,hc⟩ := hy
      have hy' : y ∈ E := ⟨c,hc⟩
      simpa only [D, g, piecewise_eq_of_mem _ _ _ hy', hc.limUnder_eq] using
        (show Tendsto (fun j => f j y) atTop (𝓝 c) from hc)
    simpa only [D, g, piecewise_eq_of_notMem _ _ _ hy] using
      (tendsto_const_nhds (x := c₀) (f := (atTop : Filter ℕ)))
  refine ⟨D,measurable_of_tendsto_metrizable hg ht,?_⟩
  intro y c hc
  have hy : y ∈ E := ⟨c,hc⟩
  exact (piecewise_eq_of_mem _ _ _ hy).trans hc.limUnder_eq

variable [MetricSpace X] [CompactSpace X] [MeasurableSpace X] [BorelSpace X]
    [TopologicalSpace P] [CompactSpace P]
    {m : ℕ → X → P → ℝ} {b : P → C} {μ : Measure Path}

/-- One Borel decoder takes the known launch and the observed stream.
The probability-one event comes before both the launch and the parameter. -/
theorem exact_decoder (hm : ∀ i, Continuous (fun y : X × P => m i y.1 y.2))
    (hb : Continuous b) {B : ℕ → Finset ℕ} {r : ℕ → ℕ → ℝ} {δ : ℕ → ℝ}
    (hs : (∑' j, μ (fails (B j) (r j))) ≠ ∞) (hd : Tendsto δ atTop (𝓝 0))
    (h : ∀ j, separates m b (B j) (r j) (δ j)) :
    ∃ D : X × Path → C, Measurable D ∧
      ∀ᵐ z ∂μ, ∀ x p, D (x, record m x p z) = b p := by
  choose d hdmeas hdgood using fun j => finite_decoder hm hb (h j)
  let f (j : ℕ) (y : X × Path) := d j (y.1, fun i : B j => y.2 i)
  have hf (j : ℕ) : Measurable (f j) :=
    (hdmeas j).comp (measurable_fst.prodMk
      (Measurable.of_eval fun i => (measurable_pi_apply i.val).comp measurable_snd))
  obtain ⟨D,hD,hlim⟩ := measurable_limit hf
  refine ⟨D,hD,?_⟩
  filter_upwards [ae_eventually_notMem (μ := μ) (s := fun j => fails (B j) (r j)) hs] with z hz
  intro x p
  apply hlim
  refine Metric.tendsto_nhds.mpr fun ε he => ?_
  filter_upwards [hz,hd.eventually (gt_mem_nhds he)] with j hj hj'
  exact lt_trans (hdgood j z hj x p) hj'

/-- Countably many targets, such as all coordinates of a Hilbert cube, can
use different tests. The exceptional event still works simultaneously. -/
theorem countable_decoder (hm : ∀ i, Continuous (fun y : X × P => m i y.1 y.2))
    (a : ℕ → P → C) (ha : ∀ h, Continuous (a h))
    {B : ℕ → ℕ → Finset ℕ} {r : ℕ → ℕ → ℕ → ℝ} {δ : ℕ → ℕ → ℝ}
    (hs : ∀ h, (∑' j, μ (fails (B h j) (r h j))) ≠ ∞)
    (hd : ∀ h, Tendsto (δ h) atTop (𝓝 0))
    (ht : ∀ h j, separates m (a h) (B h j) (r h j) (δ h j)) :
    ∃ D : X × Path → ℕ → C, Measurable D ∧
      ∀ᵐ z ∂μ, ∀ x p h, D (x, record m x p z) h = a h p := by
  choose d hm' hd' using fun h => exact_decoder hm (ha h) (hs h) (hd h) (ht h)
  refine ⟨fun y h => d h y, Measurable.of_eval hm', ?_⟩
  filter_upwards [ae_all_iff.mpr hd'] with z hz
  exact fun x p h => hz h x p

end Decoding

#print axioms finite_decoder
#print axioms measurable_limit
#print axioms exact_decoder
#print axioms countable_decoder

end VacuumRate.Tagged

end
end TaggedPart

section TailsPart

/-!
# Summable noise failures on finite tests

A second moment bound at each coordinate gives summability at radii
(j+1) times its scale when the numbers of readings are bounded. The
argument allows dependent errors and repeated use of the same readings.
The last statements specialize to the centered Gaussian product.
-/

open MeasureTheory Filter Set Topology
open scoped ENNReal NNReal
noncomputable section

namespace VacuumRate.Tails

open Tagged

variable {μ : Measure Path} {σ : ℕ → ℝ}

/-- The radius at stage j and coordinate i. -/
def radius (σ : ℕ → ℝ) (j i : ℕ) : ℝ := ((j : ℝ) + 1) * σ i

/-- Markov's bound applied to a single squared error. -/
theorem single [IsFiniteMeasure μ] (i : ℕ) {s k : ℝ} (hs : 0 < s) (hk : 0 < k)
    (hi : Integrable (fun z : Path => z i ^ 2) μ)
    (hm : (∫ z : Path, z i ^ 2 ∂μ) ≤ s ^ 2) :
    μ {z | k * s < |z i|} ≤ ENNReal.ofReal (1 / k ^ 2) := by
  let A : Set Path := {z | (k * s) ^ 2 ≤ z i ^ 2}
  have sub : {z : Path | k * s < |z i|} ⊆ A := by
    intro z hz
    change k * s < |z i| at hz
    change (k * s) ^ 2 ≤ z i ^ 2
    simpa only [sq_abs] using pow_le_pow_left₀ (mul_pos hk hs).le hz.le 2
  have hmark : (k * s) ^ 2 * μ.real A ≤ s ^ 2 :=
    (mul_meas_ge_le_integral_of_nonneg (Eventually.of_forall fun _ => sq_nonneg _)
      hi ((k * s) ^ 2)).trans hm
  have bound : μ.real A ≤ 1 / k ^ 2 := by
    apply (le_div_iff₀ (sq_pos_of_pos hk)).mpr
    apply le_of_mul_le_mul_right _ (sq_pos_of_pos hs)
    calc
      μ.real A * k ^ 2 * s ^ 2 = (k * s) ^ 2 * μ.real A := by ring
      _ ≤ s ^ 2 := hmark
      _ = 1 * s ^ 2 := (one_mul _).symm
  calc
    _ ≤ μ A := measure_mono sub
    _ = ENNReal.ofReal (μ.real A) :=
      (ENNReal.ofReal_toReal (measure_ne_top μ A)).symm
    _ ≤ _ := ENNReal.ofReal_le_ofReal bound

/-- A union bound within one finite block. -/
theorem block [IsFiniteMeasure μ] (hσ : ∀ i, 0 < σ i)
    (hi : ∀ i, Integrable (fun z : Path => z i ^ 2) μ)
    (hm : ∀ i, (∫ z : Path, z i ^ 2 ∂μ) ≤ σ i ^ 2)
    (j : ℕ) (B : Finset ℕ) {L : ℕ} (hB : B.card ≤ L) :
    μ (fails B (radius σ j)) ≤
      ENNReal.ofReal ((L : ℝ) * (1 / ((j : ℝ) + 1) ^ 2)) := by
  let A (i : ℕ) : Set Path := {z | radius σ j i < |z i|}
  have eq : fails B (radius σ j) = ⋃ i ∈ B, A i := by
    ext z
    simp [fails, A]
  rw [eq]
  calc
    _ ≤ ∑ i ∈ B, μ (A i) := measure_biUnion_finset_le B A
    _ ≤ ∑ _i ∈ B, ENNReal.ofReal (1 / ((j : ℝ) + 1) ^ 2) :=
      Finset.sum_le_sum fun i _ => single i (hσ i) (by positivity) (hi i) (hm i)
    _ = ENNReal.ofReal ((B.card : ℝ) * (1 / ((j : ℝ) + 1) ^ 2)) := by
      rw [← ENNReal.ofReal_sum_of_nonneg (fun _ _ => by positivity),
        Finset.sum_const, nsmul_eq_mul]
    _ ≤ _ := ENNReal.ofReal_le_ofReal
      (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hB) (by positivity))

/-- The numbers of coordinates may vary up to any fixed bound L. -/
theorem summable_failures [IsFiniteMeasure μ] (hσ : ∀ i, 0 < σ i)
    (hi : ∀ i, Integrable (fun z : Path => z i ^ 2) μ)
    (hm : ∀ i, (∫ z : Path, z i ^ 2 ∂μ) ≤ σ i ^ 2)
    {B : ℕ → Finset ℕ} {L : ℕ} (hB : ∀ j, (B j).card ≤ L) :
    (∑' j, μ (fails (B j) (radius σ j))) ≠ ∞ := by
  have hs : Summable (fun j : ℕ => 1 / ((j : ℝ) + 1) ^ 2) := by
    have h := (summable_nat_add_iff 1).mpr
      (Real.summable_one_div_nat_pow.mpr (by decide : 1 < 2))
    simpa only [Nat.cast_add, Nat.cast_one] using h
  refine (lt_of_le_of_lt ?_ (hs.mul_left (L : ℝ)).tsum_ofReal_lt_top).ne
  exact ENNReal.tsum_le_tsum fun j => block hσ hi hm j (B j) (hB j)

/-- The Gaussian variance is supplied as a nonnegative real. -/
def scale (v : ℕ → ℝ≥0) (i : ℕ) : ℝ := Real.sqrt (v i : ℝ)

theorem gaussian_failures {v : ℕ → ℝ≥0} (hv : ∀ i, v i ≠ 0)
    {B : ℕ → Finset ℕ} {L : ℕ} (hB : ∀ j, (B j).card ≤ L) :
    (∑' j, GaussianNoise.centered v (fails (B j) (radius (scale v) j))) ≠ ∞ := by
  let : IsProbabilityMeasure (GaussianNoise.centered v) := by
    unfold GaussianNoise.centered
    infer_instance
  apply summable_failures _ _ _ hB
  · intro i
    exact Real.sqrt_pos.mpr (NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr (hv i)))
  · intro i
    simp only [sq]
    exact (GaussianNoise.lp v i).integrable_mul (GaussianNoise.lp v i)
  · intro i
    rw [scale, Real.sq_sqrt (v i).coe_nonneg]
    simpa only [sq] using (GaussianNoise.diagonal v i).le

variable {X P C : Type*} [MetricSpace X] [CompactSpace X] [MeasurableSpace X] [BorelSpace X]
    [TopologicalSpace P] [CompactSpace P] [MetricSpace C] [CompleteSpace C]
    [SecondCountableTopology C] [MeasurableSpace C] [BorelSpace C] [Nonempty C]
    {m : ℕ → X → P → ℝ} {b : P → C} {v : ℕ → ℝ≥0}

/-- The tag and the unknown parameter range freely on one Gaussian event. -/
theorem gaussian_decoder (hv : ∀ i, v i ≠ 0)
    (hm : ∀ i, Continuous (fun y : X × P => m i y.1 y.2)) (hb : Continuous b)
    {B : ℕ → Finset ℕ} (hB : ∀ j, (B j).card ≤ 64)
    {δ : ℕ → ℝ} (hd : Tendsto δ atTop (𝓝 0))
    (h : ∀ j, separates m b (B j) (radius (scale v) j) (δ j)) :
    ∃ D : X × Path → C, Measurable D ∧
      ∀ᵐ z ∂GaussianNoise.centered v, ∀ x p, D (x, record m x p z) = b p :=
  exact_decoder hm hb (gaussian_failures hv hB) hd h

/-- Countably many targets each have their own finite tests. -/
theorem gaussian_countable (hv : ∀ i, v i ≠ 0)
    (hm : ∀ i, Continuous (fun y : X × P => m i y.1 y.2))
    (a : ℕ → P → C) (ha : ∀ h, Continuous (a h))
    {B : ℕ → ℕ → Finset ℕ} (hB : ∀ h j, (B h j).card ≤ 64)
    {δ : ℕ → ℕ → ℝ} (hd : ∀ h, Tendsto (δ h) atTop (𝓝 0))
    (ht : ∀ h j, separates m (a h) (B h j) (radius (scale v) j) (δ h j)) :
    ∃ D : X × Path → ℕ → C, Measurable D ∧
      ∀ᵐ z ∂GaussianNoise.centered v, ∀ x p h, D (x, record m x p z) h = a h p :=
  countable_decoder hm a ha (fun h => gaussian_failures hv (hB h)) hd ht

#print axioms single
#print axioms block
#print axioms summable_failures
#print axioms gaussian_failures
#print axioms gaussian_decoder
#print axioms gaussian_countable

end VacuumRate.Tails

end
end TailsPart

section RecoverPart

/-!
# From large contrasts to simultaneous Gaussian recovery

Each contrast compares a pair of unknown parameters at a shared known
launch. The test uses actual observation indices, with no assumption of
independence between overlapping tests.
-/

open Filter Topology MeasureTheory Set
open scoped NNReal
noncomputable section

namespace VacuumRate.Recover

open Tagged Tails

variable {X P C Y : Type*} [MetricSpace C]

def resolution (j : ℕ) : ℝ := 1 / ((j : ℝ) + 1)

/-- A comparison includes one known launch and two unknown parameters. -/
abbrev Comparison (X : Type*) (b : P → C) (j : ℕ) :=
  {w : X × P × P // resolution j ≤ dist (b w.2.1) (b w.2.2)}

/-- Evaluate a difference at the i-th actual index of the block at k. -/
def contrast (I : ℕ → Fin 64 → ℕ) (m : Y → ℕ → X → P → ℝ)
    (b : P → C) (j : ℕ) (y : Y) (k : ℕ) (w : Comparison X b j) (i : Fin 64) : ℝ :=
  m y (I k i) w.val.1 w.val.2.1 - m y (I k i) w.val.1 w.val.2.2

/-- A set of indices is sufficient even when the list has duplicates. -/
def indices (I : ℕ → Fin 64 → ℕ) (k : ℕ) : Finset ℕ :=
  Finset.univ.image (I k)

theorem card_indices (I : ℕ → Fin 64 → ℕ) (k : ℕ) : (indices I k).card ≤ 64 := by
  exact Finset.card_image_le.trans (by simp)

variable {I : ℕ → Fin 64 → ℕ} {m : Y → ℕ → X → P → ℝ}
    {v : ℕ → ℝ≥0} {a : ℕ → P → C} {y : Y}

/-- A burst at multiplier 2(j+1) provides the required strict margin
at every selected coordinate's own error scale. -/
theorem test_of_bursts {σ : ℕ → ℝ} (hI : ∀ k i, k ≤ I k i) (hσ : Antitone σ)
    {b : P → C} {j : ℕ} (hb : Bursts (contrast I m b j) σ y) (N : ℕ) :
    ∃ k ≥ N, separates (m y) b (indices I k) (radius σ j) (resolution j) := by
  obtain ⟨k,hk,hl⟩ := hb (2*j+1) N
  refine ⟨k,hk,?_⟩
  intro x p q hpq
  obtain ⟨i,hi⟩ := hl ⟨(x,p,q),hpq⟩
  refine ⟨I k i, Finset.mem_image.mpr ⟨i,Finset.mem_univ _,rfl⟩, ?_⟩
  apply lt_of_le_of_lt _ hi
  calc
    2 * radius σ j (I k i) ≤ 2 * (((j : ℝ) + 1) * σ k) :=
      mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left (hσ (hI k i)) (by positivity)) (by norm_num)
    _ = (((2*j+1 : ℕ) : ℝ) + 1) * σ k := by push_cast; ring

section Decoding

variable [MetricSpace X] [CompactSpace X] [MeasurableSpace X] [BorelSpace X]
    [TopologicalSpace P] [CompactSpace P] [CompleteSpace C]
    [SecondCountableTopology C] [MeasurableSpace C] [BorelSpace C] [Nonempty C]

/-- One decoder for the whole list of target coordinates, with a common
Gaussian event for all launches and all unknown parameters. -/
theorem of_bursts (hv : ∀ i, v i ≠ 0) (hσ : Antitone (scale v))
    (hI : ∀ k i, k ≤ I k i)
    (hm : ∀ i, Continuous (fun w : X × P => m y i w.1 w.2))
    (ha : ∀ h, Continuous (a h))
    (hb : ∀ h j, Bursts (contrast I m (a h) j) (scale v) y) :
    ∃ D : X × Path → ℕ → C, Measurable D ∧
      ∀ᵐ z ∂GaussianNoise.centered v, ∀ x p h, D (x, record (m y) x p z) h = a h p := by
  choose k _ hk using fun h j => test_of_bursts hI hσ (hb h j) j
  exact gaussian_countable hv hm a ha (fun h j => card_indices I (k h j))
    (fun _ => tendsto_one_div_add_atTop_nhds_zero_nat) hk

/-- The consecutive blocks start at k and end at k+63. -/
theorem consecutive (hv : ∀ i, v i ≠ 0) (hσ : Antitone (scale v))
    (hm : ∀ i, Continuous (fun w : X × P => m y i w.1 w.2))
    (ha : ∀ h, Continuous (a h))
    (hb : ∀ h j, Bursts (contrast (fun k i => k + i.val) m (a h) j) (scale v) y) :
    ∃ D : X × Path → ℕ → C, Measurable D ∧
      ∀ᵐ z ∂GaussianNoise.centered v, ∀ x p h, D (x, record (m y) x p z) h = a h p :=
  of_bursts hv hσ (fun k i => Nat.le_add_right k i.val) hm ha hb

/-- When the observation maps vary continuously with the family, the
local power conditions for all coordinates and resolutions suffice on a
residual set of families. -/
theorem generic [TopologicalSpace Y]
    (hv : ∀ i, v i ≠ 0) (hσ : Antitone (scale v)) (hg : Beats (scale v))
    (hI : ∀ k i, k ≤ I k i)
    (hm : ∀ i, Continuous (fun w : Y × X × P => m w.1 i w.2.1 w.2.2))
    (ha : ∀ h, Continuous (a h))
    (hp : ∀ h j, LocalPower (contrast I m (a h) j)) :
    ∀ᶠ y in residual Y, ∃ D : X × Path → ℕ → C, Measurable D ∧
      ∀ᵐ z ∂GaussianNoise.centered v, ∀ x p h, D (x, record (m y) x p z) h = a h p := by
  have aux (h j : ℕ) :
      ∀ᶠ y in residual Y, Bursts (contrast I m (a h) j) (scale v) y := by
    have hc : IsClosed {w : X × P × P | resolution j ≤ dist (a h w.2.1) (a h w.2.2)} :=
      isClosed_le continuous_const (((ha h).comp (continuous_fst.comp continuous_snd)).dist
        ((ha h).comp (continuous_snd.comp continuous_snd)))
    let : CompactSpace (Comparison X (a h) j) := isCompact_iff_compactSpace.mp hc.isCompact
    apply generic_bursts hg _ (hp h j)
    intro k b
    apply loud_open
    intro i
    have ht : Continuous (fun z : Y × Comparison X (a h) j => z.2.val) :=
      continuous_subtype_val.comp continuous_snd
    exact ((hm (I k i)).comp (continuous_fst.prodMk
      (ht.fst.prodMk ht.snd.fst))).sub
      ((hm (I k i)).comp (continuous_fst.prodMk (ht.fst.prodMk ht.snd.snd)))
  have all : ∀ᶠ y in residual Y, ∀ h j, Bursts (contrast I m (a h) j) (scale v) y :=
    eventually_countable_forall.mpr fun h => eventually_countable_forall.mpr (aux h)
  filter_upwards [all] with u hu
  exact of_bursts hv hσ hI
    (fun i => (hm i).comp (continuous_const.prodMk continuous_id)) ha hu

end Decoding

#print axioms card_indices
#print axioms test_of_bursts
#print axioms of_bursts
#print axioms consecutive
#print axioms generic

end VacuumRate.Recover

end
end RecoverPart
