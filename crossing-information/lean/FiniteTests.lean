import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.MeasureTheory.Constructions.Polish.Basic
import Mathlib.MeasureTheory.Measure.RegularityCompacts
import Mathlib.MeasureTheory.OuterMeasure.BorelCantelli

section MenuPart

/-!
# Compact sets of errors and simultaneous decoding

One full-measure set of errors works simultaneously for every parameter.
The necessary finite tests have a uniform positive margin. For sufficiency
we need only exact separation of prefixes on compact sets of errors.
-/

open Set Filter MeasureTheory Topology
open scoped ENNReal
noncomputable section

namespace Menu

abbrev Path := ℕ → ℝ

variable {X C : Type*}

def record (m : ℕ → X → ℝ) (x : X) (z : Path) : Path := fun i => m i x + z i

def cut (n : ℕ) (y : Path) : Fin n → ℝ := fun i => y i

def Resolves [MetricSpace C] (m : ℕ → X → ℝ) (b : X → C)
    (K : Set Path) (δ : ℝ) (n : ℕ) : Prop :=
  ∀ x x' z z', z ∈ K → z' ∈ K →
    cut n (record m x z) = cut n (record m x' z') → dist (b x) (b x') < δ

def Margin [MetricSpace C] (m : ℕ → X → ℝ) (b : X → C)
    (K : Set Path) (δ : ℝ) (n : ℕ) (ε : ℝ) : Prop :=
  ∀ x x' z z', z ∈ K → z' ∈ K → δ ≤ dist (b x) (b x') →
    ∃ i < n, ε < dist (record m x z i) (record m x' z' i)

theorem Margin.resolves [MetricSpace C] {m : ℕ → X → ℝ} {b : X → C}
    {K : Set Path} {δ ε : ℝ} {n : ℕ} (h : Margin m b K δ n ε) (he : 0 < ε) :
    Resolves m b K δ n := by
  intro x x' z z' hz hz' hh
  by_contra! hdist
  obtain ⟨i,hi,hi'⟩ := h x x' z z' hz hz' hdist
  have heq : record m x z i = record m x' z' i := congrFun hh ⟨i,hi⟩
  rw [heq,dist_self] at hi'
  exact lt_asymm he hi'

section Compact

variable [TopologicalSpace X] [CompactSpace X] [MetricSpace C]
    {m : ℕ → X → ℝ} {b : X → C} {K : Set Path} {δ : ℝ} {n : ℕ}

/-- Compactness turns separation on entire streams into uniform finite separation. -/
theorem uniform_margin (hm : ∀ i, Continuous (m i)) (hb : Continuous b)
    (hK : IsCompact K) (hd : 0 < δ)
    (h : ∀ x x' z z', z ∈ K → z' ∈ K →
      record m x z = record m x' z' → b x = b x') :
    ∃ n ε, 0 < ε ∧ Margin m b K δ n ε := by
  let S : Set (X × Path) := univ ×ˢ K
  have hS : IsCompact S := isCompact_univ.prod hK
  let f := fun (p : X × Path) (i : ℕ) => record m p.1 p.2 i
  have hf (i : ℕ) : Continuous (fun p => f p i) :=
    ((hm i).comp continuous_fst).add ((continuous_apply i).comp continuous_snd)
  let bad := S ×ˢ S ∩ {p | δ ≤ dist (b p.1.1) (b p.2.1)}
  have hc : IsCompact bad := (hS.prod hS).inter_right
    (isClosed_le continuous_const ((hb.comp (continuous_fst.comp continuous_fst)).dist
      (hb.comp (continuous_fst.comp continuous_snd))))
  let r : ℕ → ℝ := fun k => 1 / ((k : ℝ) + 1)
  have hr : Tendsto r atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  let O (k : ℕ) : Set ((X × Path) × (X × Path)) :=
    ⋃ i ∈ Iio k, {p | r k < dist (f p.1 i) (f p.2 i)}
  have ho (k : ℕ) : IsOpen (O k) := isOpen_biUnion fun i _ =>
    isOpen_lt continuous_const (((hf i).comp continuous_fst).dist ((hf i).comp continuous_snd))
  have hsub : bad ⊆ ⋃ k, O k := by
    rintro ⟨⟨x,z⟩,⟨x',z'⟩⟩ ⟨⟨hx,hx'⟩,hbad⟩
    have hne : record m x z ≠ record m x' z' := by
      intro hh
      have he := h x x' z z' hx.2 hx'.2 hh
      change δ ≤ dist (b x) (b x') at hbad
      rw [he, dist_self] at hbad
      exact hd.not_ge hbad
    obtain ⟨i,hi⟩ := Function.ne_iff.mp hne
    obtain ⟨k,hk,hk'⟩ := ((eventually_gt_atTop i).and
      (hr.eventually (gt_mem_nhds (dist_pos.mpr hi)))).exists
    exact mem_iUnion.mpr ⟨k, mem_iUnion₂.mpr ⟨i,hk,hk'⟩⟩
  have hmono : Monotone O := by
    intro j k hjk p hp
    obtain ⟨i,hi,hi'⟩ := mem_iUnion₂.mp hp
    have hr' : r k ≤ r j := one_div_le_one_div_of_le (by positivity)
      (add_le_add_left (Nat.cast_le.mpr hjk) _)
    exact mem_iUnion₂.mpr ⟨i,lt_of_lt_of_le hi hjk,lt_of_le_of_lt hr' hi'⟩
  obtain ⟨k,hk⟩ := hc.elim_directed_cover O ho hsub hmono.directed_le
  refine ⟨k,r k,by unfold r; positivity,?_⟩
  intro x x' z z' hz hz' hbad
  have hp : ((x,z),(x',z')) ∈ bad := ⟨⟨⟨mem_univ _,hz⟩,⟨mem_univ _,hz'⟩⟩,hbad⟩
  obtain ⟨i,hi,hi'⟩ := mem_iUnion₂.mp (hk hp)
  exact ⟨i,hi,hi'⟩

variable [MeasurableSpace C] [Nonempty C]

/-- The decoder on a finite record uses a finite open cover by regions whose
compatible labels are all within the tolerance of a fixed center. -/
theorem finite_decoder (hm : ∀ i, Continuous (m i)) (hb : Continuous b)
    (hK : IsCompact K) (h : Resolves m b K δ n) :
    ∃ D : (Fin n → ℝ) → C, Measurable D ∧
      ∀ x z, z ∈ K → dist (D (cut n (record m x z))) (b x) < δ := by
  classical
  let S : Set (X × Path) := univ ×ˢ K
  have hS : IsCompact S := isCompact_univ.prod hK
  let f := fun (p : X × Path) => cut n (record m p.1 p.2)
  have hf : Continuous f := continuous_pi fun i =>
    ((hm i).comp continuous_fst).add ((continuous_apply i.val).comp continuous_snd)
  let O (c : C) := (f '' (S ∩ {p | δ ≤ dist c (b p.1)}))ᶜ
  have ho (c : C) : IsOpen (O c) :=
    ((hS.inter_right (isClosed_le continuous_const
      (continuous_const.dist (hb.comp continuous_fst)))).image hf).isClosed.isOpen_compl
  have hsub : f '' S ⊆ ⋃ c, O c := by
    rintro _ ⟨⟨x,z⟩,hp,rfl⟩
    refine mem_iUnion.mpr ⟨b x,?_⟩
    rintro ⟨⟨x',z'⟩,⟨hp',hbad⟩,he⟩
    exact (h x x' z z' hp.2 hp'.2 he.symm).not_ge hbad
  obtain ⟨t,ht⟩ := (hS.image hf).elim_finite_subcover O ho hsub
  have sel (s : Finset C) :
      ∃ D : (Fin n → ℝ) → C, Measurable D ∧ ∀ y ∈ ⋃ c ∈ s, O c, y ∈ O (D y) := by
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
  intro x z hz
  have hp : (x,z) ∈ S := ⟨mem_univ _,hz⟩
  have ho' := hsel (f (x,z)) (ht ⟨(x,z),hp,rfl⟩)
  by_contra! hbad
  exact ho' ⟨(x,z),⟨hp,hbad⟩,rfl⟩

end Compact

section Decoding

variable [MetricSpace C] [CompactSpace C] [MeasurableSpace C] [BorelSpace C] [Nonempty C]

/-- Extend the limit on convergent records by a common default. -/
theorem measurable_limit {f : ℕ → Path → C} (hf : ∀ i, Measurable (f i)) :
    ∃ D : Path → C, Measurable D ∧
      ∀ y c, Tendsto (fun j => f j y) atTop (𝓝 c) → D y = c := by
  classical
  let E := {y | ∃ c, Tendsto (fun j => f j y) atTop (𝓝 c)}
  have hE : MeasurableSet E := measurableSet_exists_tendsto hf
  let c₀ := Classical.arbitrary C
  let g (j : ℕ) := E.piecewise (f j) (fun _ => c₀)
  have hg (j : ℕ) : Measurable (g j) :=
    Measurable.piecewise hE (hf j) measurable_const
  let D : Path → C := E.piecewise (fun y => limUnder atTop (fun j => f j y)) (fun _ => c₀)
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

variable [TopologicalSpace X] [CompactSpace X]
    {m : ℕ → X → ℝ} {b : X → C} {μ : Measure Path}

/-- Summable exceptional probabilities suffice for one decoder on a common
full-measure set. Neither error independence nor a density is needed. -/
theorem exact_decoder (hm : ∀ i, Continuous (m i)) (hb : Continuous b)
    {K : ℕ → Set Path} {δ : ℕ → ℝ} {n : ℕ → ℕ}
    (hK : ∀ j, IsCompact (K j)) (hs : (∑' j, μ (K j)ᶜ) ≠ ∞)
    (hd : Tendsto δ atTop (𝓝 0)) (h : ∀ j, Resolves m b (K j) (δ j) (n j)) :
    ∃ D : Path → C, Measurable D ∧ ∀ᵐ z ∂μ, ∀ x, D (record m x z) = b x := by
  choose d hdmeas hdgood using fun j => finite_decoder hm hb (hK j) (h j)
  let f (j : ℕ) (y : Path) := d j (cut (n j) y)
  have hf (j : ℕ) : Measurable (f j) :=
    (hdmeas j).comp (Measurable.of_eval fun i => measurable_pi_apply i.val)
  obtain ⟨D,hD,hlim⟩ := measurable_limit hf
  refine ⟨D,hD,?_⟩
  filter_upwards [ae_eventually_notMem (μ := μ) (s := fun j => (K j)ᶜ) hs] with z hz
  intro x
  apply hlim
  refine Metric.tendsto_nhds.mpr fun ε he => ?_
  filter_upwards [hz,hd.eventually (gt_mem_nhds he)] with j hj hj'
  exact lt_trans (hdgood j x z (not_not.mp hj)) hj'

end Decoding

section Criterion

variable [TopologicalSpace X] [CompactSpace X] [MetricSpace C]
    {m : ℕ → X → ℝ} {b : X → C} {μ : Measure Path}

/-- Any simultaneous decoder forces a positive finite margin on compact
sets of arbitrarily large measure. Measurability of the decoder is not used. -/
theorem compact_margin [IsFiniteMeasure μ] (hm : ∀ i, Continuous (m i)) (hb : Continuous b)
    {D : Path → C} (h : ∀ᵐ z ∂μ, ∀ x, D (record m x z) = b x)
    {δ : ℝ} (hd : 0 < δ) {η : ℝ≥0∞} (he : 0 < η) :
    ∃ K : Set Path, IsCompact K ∧ μ Kᶜ < η ∧ ∃ n ε, 0 < ε ∧ Margin m b K δ n ε := by
  obtain ⟨E,hsub,hE,hzero⟩ := exists_measurable_superset_of_null (ae_iff.mp h)
  obtain ⟨K,hKE,hK,hsmall⟩ := hE.compl.exists_isCompact_sdiff_lt
    (measure_ne_top μ Eᶜ) he.ne'
  have hfail : μ Kᶜ < η := by
    have hle : Kᶜ ⊆ E ∪ (Eᶜ \ K) := by
      intro z hz
      by_cases hz' : z ∈ E
      · exact Or.inl hz'
      exact Or.inr ⟨hz',hz⟩
    apply lt_of_le_of_lt ((measure_mono hle).trans (measure_union_le _ _))
    rwa [hzero,zero_add]
  have hgood (z : Path) (hz : z ∈ K) : ∀ x, D (record m x z) = b x :=
    not_not.mp (fun hbad => hKE hz (hsub hbad))
  refine ⟨K,hK,hfail,uniform_margin hm hb hK hd ?_⟩
  intro x x' z z' hz hz' hy
  exact (hgood z hz x).symm.trans ((congrArg D hy).trans (hgood z' hz' x'))

variable [CompactSpace C] [MeasurableSpace C] [BorelSpace C] [Nonempty C]

/-- Compact prefix tests for every positive tolerance and exception bound
suffice for exact recovery on a single event of errors. -/
theorem from_tests (hm : ∀ i, Continuous (m i)) (hb : Continuous b)
    (h : ∀ δ : ℝ, 0 < δ → ∀ η : ℝ≥0∞, 0 < η →
      ∃ K : Set Path, IsCompact K ∧ μ Kᶜ < η ∧ ∃ n, Resolves m b K δ n) :
    ∃ D : Path → C, Measurable D ∧ ∀ᵐ z ∂μ, ∀ x, D (record m x z) = b x := by
  let δ : ℕ → ℝ := fun j => 1 / ((j : ℝ) + 1)
  let η : ℕ → ℝ≥0∞ := fun j => (2⁻¹ : ℝ≥0∞)^j
  have hd (j : ℕ) : 0 < δ j := by unfold δ; positivity
  have he (j : ℕ) : 0 < η j := pos_iff_ne_zero.mpr
    (pow_ne_zero _ (ENNReal.inv_pos.mpr (by norm_num : (2 : ℝ≥0∞) ≠ ∞)).ne')
  choose K hK hsmall hres using fun j => h (δ j) (hd j) (η j) (he j)
  choose n hn using hres
  have hs : (∑' j, μ (K j)ᶜ) ≠ ∞ := by
    have hle : (∑' j, μ (K j)ᶜ) ≤ ∑' j, η j :=
      ENNReal.tsum_le_tsum fun j => (hsmall j).le
    rw [show (∑' j, η j) = 2 from ENNReal.tsum_geometric_two] at hle
    exact (lt_of_le_of_lt hle (by norm_num : (2 : ℝ≥0∞) < ∞)).ne
  have ht : Tendsto δ atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  exact exact_decoder hm hb hK hs ht hn

/-- The finite tests with positive margins are necessary and sufficient. -/
theorem exact_iff_margins [IsFiniteMeasure μ] (hm : ∀ i, Continuous (m i))
    (hb : Continuous b) :
    (∃ D : Path → C, Measurable D ∧ ∀ᵐ z ∂μ, ∀ x, D (record m x z) = b x) ↔
    (∀ δ : ℝ, 0 < δ → ∀ η : ℝ≥0∞, 0 < η →
      ∃ K : Set Path, IsCompact K ∧ μ Kᶜ < η ∧ ∃ n ε, 0 < ε ∧ Margin m b K δ n ε) := by
  constructor
  · rintro ⟨D,_,hD⟩ δ hd η he
    exact compact_margin hm hb hD hd he
  intro h
  apply from_tests hm hb
  intro δ hd η he
  obtain ⟨K,hK,hsmall,n,ε,hε,hmargin⟩ := h δ hd η he
  exact ⟨K,hK,hsmall,n,hmargin.resolves hε⟩

/-- Even if the tests only exclude equal prefixes, the criterion is exact. -/
theorem exact_iff_tests [IsFiniteMeasure μ] (hm : ∀ i, Continuous (m i))
    (hb : Continuous b) :
    (∃ D : Path → C, Measurable D ∧ ∀ᵐ z ∂μ, ∀ x, D (record m x z) = b x) ↔
    (∀ δ : ℝ, 0 < δ → ∀ η : ℝ≥0∞, 0 < η →
      ∃ K : Set Path, IsCompact K ∧ μ Kᶜ < η ∧ ∃ n, Resolves m b K δ n) := by
  refine ⟨?_,from_tests hm hb⟩
  intro h δ hd η he
  obtain ⟨K,hK,hsmall,n,ε,hε,hmargin⟩ := (exact_iff_margins hm hb).mp h δ hd η he
  exact ⟨K,hK,hsmall,n,hmargin.resolves hε⟩

end Criterion

#print axioms Margin.resolves
#print axioms uniform_margin
#print axioms finite_decoder
#print axioms measurable_limit
#print axioms exact_decoder
#print axioms compact_margin
#print axioms from_tests
#print axioms exact_iff_margins
#print axioms exact_iff_tests

end Menu

end
end MenuPart

section MenuFinitePart

/-!
# Tests using only the finite-dimensional error law

For a chosen length the optimization ranges over compact sets of error
vectors in that finite dimension. No condition on the error tail is tested.
-/

open Set Filter MeasureTheory Topology
open scoped ENNReal
noncomputable section

namespace Menu

variable {X C : Type*}

def shifted (m : ℕ → X → ℝ) {n : ℕ} (x : X) (z : Fin n → ℝ) : Fin n → ℝ :=
  fun i => m i x + z i

def PrefixResolves [MetricSpace C] (m : ℕ → X → ℝ) (b : X → C)
    (δ : ℝ) (n : ℕ) (A : Set (Fin n → ℝ)) : Prop :=
  ∀ x x' z z', z ∈ A → z' ∈ A →
    shifted m x z = shifted m x' z' → dist (b x) (b x') < δ

def PrefixMargin [MetricSpace C] (m : ℕ → X → ℝ) (b : X → C)
    (δ : ℝ) (n : ℕ) (A : Set (Fin n → ℝ)) (ε : ℝ) : Prop :=
  ∀ x x' z z', z ∈ A → z' ∈ A → δ ≤ dist (b x) (b x') →
    ∃ i, ε < dist (shifted m x z i) (shifted m x' z' i)

theorem cut_continuous (n : ℕ) : Continuous (cut n) :=
  continuous_pi fun i => continuous_apply i.val

theorem cut_measurable (n : ℕ) : Measurable (cut n) := (cut_continuous n).measurable

variable [MetricSpace C] {m : ℕ → X → ℝ} {b : X → C} {μ : Measure Path}
    {K : Set Path} {δ ε : ℝ} {n : ℕ} {A : Set (Fin n → ℝ)}

theorem PrefixMargin.resolves (h : PrefixMargin m b δ n A ε) (he : 0 < ε) :
    PrefixResolves m b δ n A := by
  intro x x' z z' hz hz' hh
  by_contra! hdist
  obtain ⟨i,hi⟩ := h x x' z z' hz hz' hdist
  rw [hh,dist_self] at hi
  exact lt_asymm he hi

theorem Margin.project (h : Margin m b K δ n ε) :
    PrefixMargin m b δ n (cut n '' K) ε := by
  rintro x x' _ _ ⟨z,hz,rfl⟩ ⟨z',hz',rfl⟩ hd
  obtain ⟨i,hi,hi'⟩ := h x x' z z' hz hz' hd
  exact ⟨⟨i,hi⟩,hi'⟩

theorem PrefixResolves.lift (h : PrefixResolves m b δ n A) (hs : K ⊆ cut n ⁻¹' A) :
    Resolves m b K δ n := by
  intro x x' z z' hz hz' hh
  exact h x x' (cut n z) (cut n z') (hs hz) (hs hz') hh

/-- A large compact set of noise paths projects to a compact set of finite-dimensional vectors
of error vectors with at most the same failure probability. -/
theorem project_failure (μ : Measure Path) (n : ℕ) (hK : IsCompact K) :
    μ.map (cut n) (cut n '' K)ᶜ ≤ μ Kᶜ := by
  rw [Measure.map_apply (cut_measurable n) (hK.image (cut_continuous n)).isClosed.measurableSet.compl]
  exact measure_mono fun z hz h => hz ⟨z,h,rfl⟩

variable [TopologicalSpace X] [CompactSpace X] [IsFiniteMeasure μ]
    [CompactSpace C] [MeasurableSpace C] [BorelSpace C] [Nonempty C]

/-- Sufficient finite tests involve only a prefix law and an equality test. -/
theorem from_prefix_tests (hm : ∀ i, Continuous (m i)) (hb : Continuous b)
    (h : ∀ δ : ℝ, 0 < δ → ∀ η : ℝ≥0∞, 0 < η →
      ∃ n, ∃ A : Set (Fin n → ℝ), IsCompact A ∧ μ.map (cut n) Aᶜ < η ∧
        PrefixResolves m b δ n A) :
    ∃ D : Path → C, Measurable D ∧ ∀ᵐ z ∂μ, ∀ x, D (record m x z) = b x := by
  apply from_tests hm hb
  intro d hd η he
  have hhalf := ENNReal.half_pos he.ne'
  obtain ⟨k,S,hS,hfail,hres⟩ := h d hd (η/2) hhalf
  have hmeas := hS.isClosed.measurableSet
  rw [Measure.map_apply (cut_measurable k) hmeas.compl] at hfail
  let E := cut k ⁻¹' S
  have hE : MeasurableSet E := (cut_measurable k) hmeas
  obtain ⟨L,hle,hL,hsmall⟩ := hE.exists_isCompact_sdiff_lt (measure_ne_top μ E) hhalf.ne'
  refine ⟨L,hL,?_,k,hres.lift hle⟩
  have hsub : Lᶜ ⊆ (cut k ⁻¹' Sᶜ) ∪ (E \ L) := by
    intro y hy
    by_cases hy' : y ∈ E
    · exact Or.inr ⟨hy',hy⟩
    exact Or.inl hy'
  apply lt_of_le_of_lt ((measure_mono hsub).trans (measure_union_le _ _))
  exact (ENNReal.add_lt_add hfail hsmall).trans_eq (ENNReal.add_halves η)

/-- Necessary and sufficient prefix tests with a strictly positive margin. -/
theorem exact_iff_prefix_margins (hm : ∀ i, Continuous (m i)) (hb : Continuous b) :
    (∃ D : Path → C, Measurable D ∧ ∀ᵐ z ∂μ, ∀ x, D (record m x z) = b x) ↔
    (∀ δ : ℝ, 0 < δ → ∀ η : ℝ≥0∞, 0 < η →
      ∃ n, ∃ A : Set (Fin n → ℝ), IsCompact A ∧ μ.map (cut n) Aᶜ < η ∧
        ∃ ε, 0 < ε ∧ PrefixMargin m b δ n A ε) := by
  constructor
  · rintro ⟨D,_,hD⟩ d hd η he
    obtain ⟨L,hL,hfail,k,e,he',hmargin⟩ := compact_margin hm hb hD hd he
    exact ⟨k,cut k '' L,hL.image (cut_continuous k),
      (project_failure μ k hL).trans_lt hfail,e,he',hmargin.project⟩
  intro h
  apply from_prefix_tests hm hb
  intro d hd η he
  obtain ⟨k,S,hS,hfail,e,he',hmargin⟩ := h d hd η he
  exact ⟨k,S,hS,hfail,hmargin.resolves he'⟩

/-- Necessary and sufficient tests using only the finite-dimensional noise laws. -/
theorem exact_iff_prefix_tests (hm : ∀ i, Continuous (m i)) (hb : Continuous b) :
    (∃ D : Path → C, Measurable D ∧ ∀ᵐ z ∂μ, ∀ x, D (record m x z) = b x) ↔
    (∀ δ : ℝ, 0 < δ → ∀ η : ℝ≥0∞, 0 < η →
      ∃ n, ∃ A : Set (Fin n → ℝ), IsCompact A ∧ μ.map (cut n) Aᶜ < η ∧
        PrefixResolves m b δ n A) := by
  refine ⟨?_,from_prefix_tests hm hb⟩
  intro h d hd η he
  obtain ⟨k,S,hS,hfail,e,he',hmargin⟩ := (exact_iff_prefix_margins hm hb).mp h d hd η he
  exact ⟨k,S,hS,hfail,hmargin.resolves he'⟩

#print axioms cut_continuous
#print axioms cut_measurable
#print axioms PrefixMargin.resolves
#print axioms Margin.project
#print axioms PrefixResolves.lift
#print axioms project_failure
#print axioms from_prefix_tests
#print axioms exact_iff_prefix_margins
#print axioms exact_iff_prefix_tests

end Menu

end
end MenuFinitePart

section MenuBoxesPart

/-!
# Difference sets and finite unions of rational cubes

A common event on which every answer is correct exists exactly when the
forbidden differences can be avoided at each tolerance and error budget.
The finite noise sets may be finite unions of rational closed cubes.
-/
open Filter Set Metric MeasureTheory
open scoped ENNReal
noncomputable section
namespace Menu

variable {X C : Type*} {n : ℕ}

def differences (A : Set (Fin n → ℝ)) : Set (Fin n → ℝ) :=
  {d | ∃ z ∈ A, ∃ z' ∈ A, d = z' - z}

def forbidden [MetricSpace C] (m : ℕ → X → ℝ) (b : X → C) (δ : ℝ) (n : ℕ) :
    Set (Fin n → ℝ) :=
  {d | ∃ x x', δ ≤ dist (b x) (b x') ∧ d = fun i : Fin n => m i x - m i x'}

def center (q : Fin n → ℚ) : Fin n → ℝ := fun i => q i

def boxes (r : ℚ) (s : Finset (Fin n → ℚ)) : Set (Fin n → ℝ) :=
  ⋃ q ∈ s, closedBall (center q) (r:ℝ)

theorem compact_boxes (r : ℚ) (s : Finset (Fin n → ℚ)) : IsCompact (boxes r s) :=
  s.isCompact_biUnion fun _ _ => isCompact_closedBall _ _

variable [MetricSpace C] {m : ℕ → X → ℝ} {b : X → C} {δ ε : ℝ}
    {A : Set (Fin n → ℝ)}

theorem resolves_iff_disjoint :
    PrefixResolves m b δ n A ↔ Disjoint (differences A) (forbidden m b δ n) := by
  rw [Set.disjoint_left]
  constructor
  · rintro h _ ⟨z,hz,z',hz',rfl⟩ ⟨x,x',hd,he⟩
    apply (not_lt.mpr hd)
    apply h x x' z z' hz hz'
    funext i
    have hi : z' i - z i = m i x - m i x' := congrFun he i
    exact (sub_eq_sub_iff_add_eq_add.mp hi).symm.trans (add_comm _ _)
  intro h x x' z z' hz hz' he
  by_contra! hd
  apply h ⟨z,hz,z',hz',rfl⟩
  refine ⟨x,x',hd,?_⟩
  funext i
  have hi : m i x + z i = m i x' + z' i := congrFun he i
  exact sub_eq_sub_iff_add_eq_add.mpr ((add_comm _ _).trans hi.symm)

/-- Rational padding is valid even for singular noise distributions. -/
theorem PrefixMargin.boxes (hm : PrefixMargin m b δ n A ε) (he : 0 < ε)
    (hc : IsCompact A) :
    ∃ r : ℚ, 0 < r ∧ ∃ s : Finset (Fin n → ℚ), A ⊆ Menu.boxes r s ∧
      Disjoint (differences (Menu.boxes r s)) (forbidden m b δ n) := by
  obtain ⟨r,hr,hr'⟩ := exists_rat_btwn (show (0:ℝ) < ε/4 by positivity)
  let O (q : Fin n → ℚ) := ball (center q) (r:ℝ)
  let J := {q | ∃ z ∈ A, z ∈ O q}
  have hsub : A ⊆ ⋃ q ∈ J, O q := by
    intro z hz
    choose q hq using fun i => exists_rat_near (z i) hr
    have h : z ∈ O q := mem_ball.mpr ((dist_pi_lt_iff hr).mpr
      fun i => by rw [Real.dist_eq]; exact hq i)
    exact mem_iUnion₂.mpr ⟨q,⟨z,hz,h⟩,h⟩
  obtain ⟨t,ht,hfin,hcov⟩ := hc.elim_finite_subcover_image
    (c := O) (fun _ _ => isOpen_ball) hsub
  refine ⟨r,by exact_mod_cast hr,hfin.toFinset,?_,resolves_iff_disjoint.mp ?_⟩
  · intro z hz
    obtain ⟨q,hq,hq'⟩ := mem_iUnion₂.mp (hcov hz)
    exact mem_iUnion₂.mpr ⟨q,hfin.mem_toFinset.mpr hq,ball_subset_closedBall hq'⟩
  have near (y : Fin n → ℝ) (hy : y ∈ Menu.boxes r hfin.toFinset) :
      ∃ z ∈ A, dist z y < 2*(r:ℝ) := by
    obtain ⟨q,hq,hq'⟩ := mem_iUnion₂.mp hy
    obtain ⟨z,hz,hz'⟩ := ht (hfin.mem_toFinset.mp hq)
    refine ⟨z,hz,(dist_triangle z (center q) y).trans_lt ?_⟩
    rw [dist_comm (center q) y,two_mul]
    exact add_lt_add_of_lt_of_le (mem_ball.mp hz') (mem_closedBall.mp hq')
  intro x x' y y' hy hy' hxy
  by_contra! hd
  obtain ⟨z,hz,hyz⟩ := near y hy
  obtain ⟨z',hz',hyz'⟩ := near y' hy'
  obtain ⟨i,hi⟩ := hm x x' z z' hz hz' hd
  have heq : m i x + y i = m i x' + y' i := congrFun hxy i
  have bound := dist_triangle (m i x + z i) (m i x + y i) (m i x' + z' i)
  rw [dist_add_left,heq,dist_add_left,dist_comm (y' i) (z' i)] at bound
  have h1 := (dist_le_pi_dist z y i).trans_lt hyz
  have h2 := (dist_le_pi_dist z' y' i).trans_lt hyz'
  exact hi.not_ge (bound.trans (by linarith))

variable [TopologicalSpace X] [CompactSpace X] [CompactSpace C] [MeasurableSpace C]
    [BorelSpace C] [Nonempty C] {μ : Measure Path} [IsFiniteMeasure μ]

theorem exact_iff_boxes (hm : ∀ i, Continuous (m i)) (hb : Continuous b) :
    (∃ D : Path → C, Measurable D ∧ ∀ᵐ z ∂μ, ∀ x, D (record m x z) = b x) ↔
    (∀ δ : ℝ, 0 < δ → ∀ η : ℝ≥0∞, 0 < η → ∃ n, ∃ r : ℚ, 0 < r ∧
      ∃ s : Finset (Fin n → ℚ), μ.map (cut n) (boxes r s)ᶜ < η ∧
        Disjoint (differences (boxes r s)) (forbidden m b δ n)) := by
  constructor
  · intro h δ hd η he
    obtain ⟨k,A,hc,hfail,e,he',hsep⟩ := (exact_iff_prefix_margins hm hb).mp h δ hd η he
    obtain ⟨r,hr,s,hsub,hdis⟩ := hsep.boxes he' hc
    exact ⟨k,r,hr,s,(measure_mono (compl_subset_compl.mpr hsub)).trans_lt hfail,hdis⟩
  intro h
  apply from_prefix_tests hm hb
  intro δ hd η he
  obtain ⟨k,r,_,s,hfail,hdis⟩ := h δ hd η he
  exact ⟨k,boxes r s,compact_boxes r s,hfail,resolves_iff_disjoint.mpr hdis⟩

#print axioms compact_boxes
#print axioms resolves_iff_disjoint
#print axioms PrefixMargin.boxes
#print axioms exact_iff_boxes
end Menu

end
end MenuBoxesPart
