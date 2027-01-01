import Mathlib.MeasureTheory.Measure.Prod

/-!
# Projected tests for small transverse sections

The scalar law is ζ. The transverse measure τ is volume restricted to the
chosen bounded box. The measures θ i are carried into the coordinate spaces
of a finite family of charts. The measure m i in the marking rule can be
larger than θ i. The final product witness uses a different scalar measure ξ.

The results below concern ordinary measures. Effective enumerability of the
tests and the randomness argument that a point passes a test are separate.
-/

noncomputable section

open MeasureTheory Set
open scoped ENNReal

namespace ProjectedSections

variable {Z X Y ι : Type*} [MeasurableSpace Z] [MeasurableSpace X] [MeasurableSpace Y]

/-- Enumerate the cells by increasing depth. For dyadic cells in a bounded box,
each depth is finite. The hull can be the closure of the half-open cell. -/
structure Grid (Z : Type*) [MeasurableSpace Z] where
  cell : ℕ → Set Z
  hull : ℕ → Set Z
  measurable : ∀ n, MeasurableSet (cell n)
  inside : ∀ n, cell n ⊆ hull n
  nested : ∀ i j : ℕ, i < j → Disjoint (cell i) (cell j) ∨ cell j ⊆ cell i

/-- Mark cells whose enlarged set has too little mass. -/
def marked (G : Grid Z) (μ m : Measure Z) (ε : ℝ≥0∞) : Set Z :=
  ⋃ n, ⋃ (_ : m (G.hull n) < ε * μ (G.cell n)), G.cell n

theorem marked_measurable (G : Grid Z) (μ m : Measure Z) (ε : ℝ≥0∞) :
    MeasurableSet (marked G μ m ε) :=
  MeasurableSet.iUnion fun n => MeasurableSet.iUnion fun _ => G.measurable n

/-- The maximal marked cells are disjoint and cover the whole marked set.
Their existence requires no effective choice of a maximal list. -/
theorem marked_bound (G : Grid Z) (μ m θ : Measure Z) (ε : ℝ≥0∞) (hθ : θ ≤ m) :
    θ (marked G μ m ε) ≤ ε * μ univ := by
  classical
  let P (i : ℕ) := m (G.hull i) < ε * μ (G.cell i)
  let T := {i : ℕ | P i ∧ ∀ j < i, P j → Disjoint (G.cell j) (G.cell i)}
  let U := fun i : T => G.cell i.val
  have hu : marked G μ m ε ⊆ ⋃ i : T, U i := by
    intro z hz
    obtain ⟨n, hn⟩ := mem_iUnion.mp hz
    obtain ⟨hp, hzn⟩ := mem_iUnion.mp hn
    have hex : ∃ i, P i ∧ z ∈ G.cell i := ⟨n, hp, hzn⟩
    have hmin := Nat.find_spec hex
    have ht : Nat.find hex ∈ T := by
      refine ⟨hmin.1, ?_⟩
      intro j hj hpj
      rcases G.nested j _ hj with h | h
      · exact h
      · exact (Nat.find_min hex hj ⟨hpj, h hmin.2⟩).elim
    exact mem_iUnion.mpr ⟨⟨Nat.find hex, ht⟩, hmin.2⟩
  have hd : Pairwise (fun i j : T => Disjoint (U i) (U j)) := by
    intro i j hij
    rcases lt_or_gt_of_ne (show i.val ≠ j.val from fun h => hij (Subtype.ext h)) with h | h
    · exact j.property.2 _ h i.property.1
    · exact (i.property.2 _ h j.property.1).symm
  calc
    θ (marked G μ m ε) ≤ θ (⋃ i : T, U i) := measure_mono hu
    _ ≤ ∑' i : T, θ (U i) := measure_iUnion_le U
    _ ≤ ∑' i : T, ε * μ (U i) := by
      apply ENNReal.tsum_le_tsum
      intro i
      exact (hθ (U i)).trans ((measure_mono (G.inside i.val)).trans i.property.1.le)
    _ = ε * μ (⋃ i : T, U i) := by
      rw [ENNReal.tsum_mul_left, measure_iUnion hd (fun i => G.measurable i.val)]
    _ ≤ ε * μ univ := mul_le_mul_right (measure_mono (subset_univ _)) _

/-- A dyadic test uses the budget 2⁻ᵏ at level k. -/
def dyadic (k : ℕ) : ℝ≥0∞ := (1 / 2 : ℝ≥0∞) ^ k

/-- Absorb a finite constant by a single index shift. -/
theorem dyadic_shift {K d : ℝ≥0∞} (hK : K ≠ ∞) (hd : 0 < d) :
    ∃ r : ℕ, ∀ k : ℕ, K * dyadic (r + k) ≤ d * dyadic k := by
  have hlim := ENNReal.Tendsto.const_mul (a := K)
    (ENNReal.tendsto_pow_atTop_nhds_zero_of_lt_one
      (ENNReal.half_lt_self one_ne_zero ENNReal.one_ne_top)) (.inr hK)
  rw [mul_zero] at hlim
  obtain ⟨r, hr⟩ := (hlim.eventually_lt_const hd).exists
  refine ⟨r, fun k => ?_⟩
  unfold dyadic
  rw [pow_add, ← mul_assoc]
  exact mul_le_mul_left hr.le _

section Charts

variable [Fintype ι] (ζ : Measure X) (τ : Measure Y) (I : Set X)
    (D : ι → Set (X × Y)) (δ : ℝ≥0∞)

/-- The projected test is strict in the sum of the unmarked section volumes. -/
def adverse : Set X :=
  I ∩ {x | (∑ i, τ (Prod.mk x ⁻¹' (D i)ᶜ)) < δ}

theorem adverse_measurable [SFinite τ] (hI : MeasurableSet I)
    (hD : ∀ i, MeasurableSet (D i)) : MeasurableSet (adverse τ I D δ) := by
  refine hI.inter (measurableSet_lt ?_ measurable_const)
  exact Finset.measurable_fun_sum _ fun i _ => measurable_measure_prodMk_left (hD i).compl

omit [MeasurableSpace X] in
/-- Outside the test, at least one chart has a positive transverse section. -/
theorem positive_section {x : X} (hx : x ∈ I) (hδ : 0 < δ)
    (hpass : x ∉ adverse τ I D δ) : ∃ i, 0 < τ (Prod.mk x ⁻¹' (D i)ᶜ) := by
  have h : δ ≤ ∑ i, τ (Prod.mk x ⁻¹' (D i)ᶜ) :=
    le_of_not_gt fun h => hpass ⟨hx, h⟩
  obtain ⟨i, _, hi⟩ := Finset.exists_ne_zero_of_sum_ne_zero (hδ.trans_le h).ne'
  exact ⟨i, pos_iff_ne_zero.mpr hi⟩

/-- A finite cover over the test interval gives a sum of projected lower
bounds, even when several charts contain the same point of the carrier. -/
theorem cover_bound (θ : Measure Z) (f : Z → X) (ψ : ι → Z → X × Y)
    (L : Set Z) (Q : ι → Set Z) (c : ℝ≥0∞)
    (hf : Measurable f) (hψ : ∀ i, Measurable (ψ i))
    (hfst : ∀ i z, z ∈ Q i → (ψ i z).1 = f z)
    (hL : θ.restrict L = θ) (hcover : L ∩ f ⁻¹' I ⊆ ⋃ i, Q i)
    (hproj : c • ζ ≤ θ.map f) (A : Set X) (hAI : A ⊆ I) (hA : MeasurableSet A) :
    c * ζ A ≤ ∑ i, ((θ.restrict (Q i)).map (ψ i)) (A ×ˢ univ) := by
  let S (i : ι) := (ψ i ⁻¹' (A ×ˢ univ)) ∩ Q i
  have hsub : (f ⁻¹' A) ∩ L ⊆ ⋃ i, S i := by
    rintro z ⟨hz, hzL⟩
    obtain ⟨i, hi⟩ := mem_iUnion.mp (hcover ⟨hzL, hAI hz⟩)
    exact mem_iUnion.mpr ⟨i, ⟨by rw [hfst i z hi]; exact hz, mem_univ _⟩, hi⟩
  calc
    c * ζ A ≤ θ.map f A := hproj A
    _ = θ ((f ⁻¹' A) ∩ L) := by
      rw [Measure.map_apply hf hA, ← Measure.restrict_apply (hf hA), hL]
    _ ≤ θ (⋃ i, S i) := measure_mono hsub
    _ ≤ ∑ i, θ (S i) := measure_iUnion_fintype_le _ _
    _ = _ := by
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Measure.map_apply (hψ i) (hA.prod .univ),
        Measure.restrict_apply (hψ i (hA.prod .univ))]

variable [IsProbabilityMeasure ζ] [IsFiniteMeasure τ]

/-- The estimate uses the projected lower bound over I and the chartwise
product upper bounds. There is no disjointness assumption on charts. -/
theorem adverse_bound (θ : ι → Measure (X × Y)) (c C d B : ℝ≥0∞)
    (hI : MeasurableSet I) (hD : ∀ i, MeasurableSet (D i))
    (hcover : ∀ A ⊆ I, MeasurableSet A → c * ζ A ≤ ∑ i, θ i (A ×ˢ univ))
    (hprod : ∀ i, θ i ≤ C • ζ.prod τ) (hcost : ∀ i, θ i (D i) ≤ B)
    (hfinite : C * δ ≠ ∞) (hgap : d + C * δ ≤ c) :
    d * ζ (adverse τ I D δ) ≤ (Fintype.card ι : ℝ≥0∞) * B := by
  let A := adverse τ I D δ
  have hA : MeasurableSet A := adverse_measurable τ I D δ hI hD
  let g : ι → X → ℝ≥0∞ := fun i x => τ (Prod.mk x ⁻¹' (D i)ᶜ)
  have hg : ∀ i, Measurable (g i) := fun i => measurable_measure_prodMk_left (hD i).compl
  have hchart (i : ι) :
      θ i (A ×ˢ univ) ≤ B + C * ∫⁻ x in A, g i x ∂ζ := by
    have hp : (ζ.prod τ) ((A ×ˢ univ) \ D i) = ∫⁻ x in A, g i x ∂ζ := by
      rw [sdiff_eq, inter_comm, ← Measure.restrict_apply (hD i).compl,
        ← Measure.restrict_prod_eq_prod_univ, Measure.prod_apply (hD i).compl]
    rw [← measure_inter_add_sdiff (A ×ˢ univ) (hD i), ← hp]
    refine add_le_add ((measure_mono inter_subset_right).trans (hcost i)) ?_
    exact hprod i _
  have hsum : (∑ i, ∫⁻ x in A, g i x ∂ζ) ≤ δ * ζ A := by
    rw [← lintegral_finsetSum _ (fun i _ => hg i), ← setLIntegral_const]
    exact setLIntegral_mono' hA fun x hx => hx.2.le
  apply (ENNReal.add_le_add_iff_right (ENNReal.mul_ne_top hfinite (measure_ne_top ζ A))).mp
  calc
    d * ζ A + C * δ * ζ A = (d + C * δ) * ζ A := (add_mul _ _ _).symm
    _ ≤ c * ζ A := mul_le_mul_left hgap _
    _ ≤ ∑ i, θ i (A ×ˢ univ) := hcover A inter_subset_left hA
    _ ≤ ∑ i, (B + C * ∫⁻ x in A, g i x ∂ζ) := Finset.sum_le_sum fun i _ => hchart i
    _ = (Fintype.card ι : ℝ≥0∞) * B + C * (∑ i, ∫⁻ x in A, g i x ∂ζ) := by
      rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
        Finset.mul_sum]
    _ ≤ (Fintype.card ι : ℝ≥0∞) * B + C * δ * ζ A := by
      rw [mul_assoc C]
      exact add_le_add le_rfl (mul_le_mul_right hsum _)

variable (G : ι → Grid (X × Y)) (m : ι → Measure (X × Y)) (ε : ℝ≥0∞)

/-- The projected event for one marking threshold. -/
def testLevel : Set X :=
  adverse τ I (fun i => marked (G i) (ζ.prod τ) (m i) ε) δ

/-- The full estimate at one level, with ε normally equal to 2⁻ᵏ. -/
theorem test_bound (θ : ι → Measure (X × Y)) (c C d : ℝ≥0∞)
    (hI : MeasurableSet I)
    (hcover : ∀ A ⊆ I, MeasurableSet A → c * ζ A ≤ ∑ i, θ i (A ×ˢ univ))
    (hprod : ∀ i, θ i ≤ C • ζ.prod τ) (hm : ∀ i, θ i ≤ m i)
    (hfinite : C * δ ≠ ∞) (hgap : d + C * δ ≤ c) :
    MeasurableSet (testLevel ζ τ I δ G m ε) ∧
    d * ζ (testLevel ζ τ I δ G m ε) ≤ (Fintype.card ι : ℝ≥0∞) * (ε * τ univ) := by
  let D i := marked (G i) (ζ.prod τ) (m i) ε
  have hD : ∀ i, MeasurableSet (D i) := fun i => marked_measurable _ _ _ _
  refine ⟨adverse_measurable τ I D δ hI hD,
    adverse_bound ζ τ I D δ θ c C d _ hI hD hcover hprod ?_ hfinite hgap⟩
  intro i
  have hu : (ζ.prod τ) univ = τ univ := by
    simpa only [univ_prod_univ, measure_univ, one_mul] using
      (Measure.prod_prod (μ := ζ) (ν := τ) univ univ)
  rw [← hu]
  exact marked_bound _ _ _ _ _ (hm i)

omit [IsProbabilityMeasure ζ] [IsFiniteMeasure τ] in
/-- Passing one level yields a positive-volume section with simultaneous
lower mass bounds for every cell containing the point. -/
theorem good_section {x : X} (hx : x ∈ I) (hδ : 0 < δ)
    (hpass : x ∉ testLevel ζ τ I δ G m ε) :
    ∃ i, 0 < τ {y | ∀ n, (x, y) ∈ (G i).cell n →
      ε * (ζ.prod τ) ((G i).cell n) ≤ m i ((G i).hull n)} := by
  obtain ⟨i, hi⟩ := positive_section τ I _ δ hx hδ hpass
  refine ⟨i, hi.trans_le (measure_mono ?_)⟩
  intro y hy n hn
  exact le_of_not_gt fun h => hy (mem_iUnion.mpr ⟨n, mem_iUnion.mpr ⟨h, hn⟩⟩)

/-- The projection test after a single shift. A point of I outside its
intersection has a positive-volume section in one chart at a fixed level. -/
theorem shifted_test (θ : ι → Measure (X × Y)) (c C d : ℝ≥0∞)
    (hI : MeasurableSet I)
    (hcover : ∀ A ⊆ I, MeasurableSet A → c * ζ A ≤ ∑ i, θ i (A ×ˢ univ))
    (hprod : ∀ i, θ i ≤ C • ζ.prod τ) (hm : ∀ i, θ i ≤ m i)
    (hfinite : C * δ ≠ ∞) (hgap : d + C * δ ≤ c)
    (hd : 0 < d) (hdt : d ≠ ∞) (hδ : 0 < δ) :
    ∃ r : ℕ,
      (∀ k, MeasurableSet (testLevel ζ τ I δ G m (dyadic (r + k))) ∧
        ζ (testLevel ζ τ I δ G m (dyadic (r + k))) ≤ dyadic k) ∧
      ∀ x ∈ I, x ∉ ⋂ k, testLevel ζ τ I δ G m (dyadic (r + k)) →
        ∃ k i, 0 < τ {y | ∀ n, (x, y) ∈ (G i).cell n →
          dyadic (r + k) * (ζ.prod τ) ((G i).cell n) ≤ m i ((G i).hull n)} := by
  obtain ⟨r, hr⟩ := dyadic_shift
    (ENNReal.mul_ne_top (ENNReal.natCast_ne_top (Fintype.card ι)) (measure_ne_top τ univ)) hd
  refine ⟨r, fun k => ?_, ?_⟩
  · obtain ⟨hmeas, hle⟩ := test_bound ζ τ I δ G m (dyadic (r + k)) θ c C d
      hI hcover hprod hm hfinite hgap
    refine ⟨hmeas, (ENNReal.mul_le_mul_iff_right hd.ne' hdt).mp ?_⟩
    rw [mul_comm (dyadic (r + k)), ← mul_assoc] at hle
    exact hle.trans (hr k)
  · intro x hx hpass
    obtain ⟨k, hk⟩ := not_forall.mp (mt mem_iInter.mpr hpass)
    exact ⟨k, good_section ζ τ I δ G m _ hx hδ hk⟩

end Charts

/-- A countable family of candidates with positive sections almost everywhere
has one fixed positive product witness. The scalar measure ξ may be singular
with respect to the scalar law in the test bound. The transverse measure may
vary with the choice of the bounded box. -/
theorem fixed_witness [Countable ι] (ξ : Measure X) (τ : ι → Measure Y)
    [∀ i, SFinite (τ i)] (E : Set X) (W : ι → Set (X × Y)) (hE : ξ E ≠ 0)
    (hgood : ∀ᵐ x ∂ξ.restrict E, ∃ i, 0 < τ i (Prod.mk x ⁻¹' W i)) :
    ∃ i, 0 < ((ξ.restrict E).prod (τ i)) (W i) := by
  by_contra h
  have hnull : ∀ᵐ x ∂ξ.restrict E, ∀ i, τ i (Prod.mk x ⁻¹' W i) = 0 := by
    refine ae_all_iff.mpr fun i => Measure.measure_ae_null_of_prod_null ?_
    exact nonpos_iff_eq_zero.mp (le_of_not_gt (fun hi => h ⟨i, hi⟩))
  obtain ⟨x, _, ⟨i, hi⟩, hz⟩ :=
    Measure.exists_mem_of_measure_ne_zero_of_ae hE (hgood.and hnull)
  exact hi.ne' (hz i)

section Transfer

variable (G : Grid X) (ψ : Z → X) (Q : Set Z) (ν : Measure Z) (μ : Measure X)
    (s : ℝ≥0∞)

/-- Here X is the entire product coordinate space and μ its reference law.
Select cells whose closed preimage in the chart is contained in U and has
strictly more than the specified fraction of the cell's reference mass. -/
def transferLevel (U : Set Z) : Set X :=
  ⋃ n, ⋃ (_ : Q ∩ ψ ⁻¹' G.hull n ⊆ U),
    ⋃ (_ : s * μ (G.cell n) < ν (Q ∩ ψ ⁻¹' G.hull n)), G.cell n

/-- The strict comparison uses the hull. The charge is assigned to the cell,
using the hypothesis that their masses agree in the chart. -/
theorem transfer_bound (U : Set Z) (hψ : Measurable ψ)
    (hface : ∀ n, ν (Q ∩ ψ ⁻¹' G.hull n) = ν (Q ∩ ψ ⁻¹' G.cell n)) :
    MeasurableSet (transferLevel G ψ Q ν μ s U) ∧
      s * μ (transferLevel G ψ Q ν μ s U) ≤ ν U := by
  refine ⟨MeasurableSet.iUnion fun n => MeasurableSet.iUnion fun _ =>
    MeasurableSet.iUnion fun _ => G.measurable n, ?_⟩
  let H : Grid X := { G with hull := G.cell, inside := fun _ => Subset.rfl }
  let ρ := (ν.restrict (Q ∩ U)).map ψ
  have hsub : transferLevel G ψ Q ν μ s U ⊆ marked H ρ (s • μ) 1 := by
    intro p hp
    obtain ⟨n, hn⟩ := mem_iUnion.mp hp
    obtain ⟨hU, hn⟩ := mem_iUnion.mp hn
    obtain ⟨hgt, hpn⟩ := mem_iUnion.mp hn
    refine mem_iUnion.mpr ⟨n, mem_iUnion.mpr ⟨?_, hpn⟩⟩
    change s * μ (G.cell n) < 1 * ((ν.restrict (Q ∩ U)).map ψ) (G.cell n)
    rw [one_mul, Measure.map_apply hψ (G.measurable n),
      Measure.restrict_apply (hψ (G.measurable n))]
    rw [hface n] at hgt
    refine hgt.trans_le (measure_mono ?_)
    rintro z ⟨hzQ, hz⟩
    exact ⟨hz, hzQ, hU ⟨hzQ, G.inside n hz⟩⟩
  calc
    s * μ (transferLevel G ψ Q ν μ s U)
        ≤ (s • μ) (marked H ρ (s • μ) 1) := measure_mono (μ := s • μ) hsub
    _ ≤ 1 * ρ univ := marked_bound _ _ _ _ _ le_rfl
    _ = ν (Q ∩ U) := by
      unfold ρ
      rw [one_mul, Measure.map_apply hψ .univ, preimage_univ, Measure.restrict_apply_univ]
    _ ≤ ν U := measure_mono inter_subset_right

/-- A fixed smaller threshold gives a shifted test on the reference law.
At a point with the stronger cell bounds, passing the transferred test
implies passing the original test. The cofinality premise is supplied by
openness of the original test and shrinkage of the chart preimages. -/
theorem transfer_test [IsFiniteMeasure μ] (U : ℕ → Set Z) (hψ : Measurable ψ)
    (hface : ∀ n, ν (Q ∩ ψ ⁻¹' G.hull n) = ν (Q ∩ ψ ⁻¹' G.cell n))
    (hbudget : ∀ k, ν (U k) ≤ dyadic k) (hs : 0 < s) (ht : s ≠ ∞) :
    ∃ r : ℕ,
      (∀ k, MeasurableSet (transferLevel G ψ Q ν μ s (U (r + k))) ∧
        μ (transferLevel G ψ Q ν μ s (U (r + k))) ≤ dyadic k) ∧
      ∀ (z : Z) (b : ℝ≥0∞), s < b →
        (∀ n, ψ z ∈ G.cell n → 0 < μ (G.cell n) ∧
          b * μ (G.cell n) ≤ ν (Q ∩ ψ ⁻¹' G.hull n)) →
        (∀ j, z ∈ U j → ∃ n, ψ z ∈ G.cell n ∧ Q ∩ ψ ⁻¹' G.hull n ⊆ U j) →
        ψ z ∉ ⋂ k, transferLevel G ψ Q ν μ s (U (r + k)) → z ∉ ⋂ j, U j := by
  obtain ⟨r, hr⟩ := dyadic_shift ENNReal.one_ne_top hs
  refine ⟨r, fun k => ?_, ?_⟩
  · obtain ⟨hmeas, hle⟩ := transfer_bound G ψ Q ν μ s (U (r + k)) hψ hface
    refine ⟨hmeas, ?_⟩
    have hsk := hr k
    rw [one_mul] at hsk
    exact (ENNReal.mul_le_mul_iff_right hs.ne' ht).mp
      (hle.trans ((hbudget _).trans hsk))
  · intro z b hsb hgood hcofinal hpass hall
    apply hpass
    apply mem_iInter.mpr
    intro k
    obtain ⟨n, hn, hU⟩ := hcofinal (r + k) (mem_iInter.mp hall _)
    obtain ⟨hp, hle⟩ := hgood n hn
    have hgt := ((ENNReal.mul_lt_mul_iff_left hp.ne' (measure_ne_top μ _)).mpr hsb).trans_le hle
    exact mem_iUnion.mpr ⟨n, mem_iUnion.mpr ⟨hU, mem_iUnion.mpr ⟨hgt, hn⟩⟩⟩

end Transfer

#print axioms marked_measurable
#print axioms marked_bound
#print axioms dyadic_shift
#print axioms adverse_measurable
#print axioms positive_section
#print axioms cover_bound
#print axioms adverse_bound
#print axioms test_bound
#print axioms good_section
#print axioms shifted_test
#print axioms fixed_witness
#print axioms transfer_bound
#print axioms transfer_test

end ProjectedSections
