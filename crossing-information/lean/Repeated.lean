import Mathlib.MeasureTheory.Measure.RegularityCompacts
import Mathlib.MeasureTheory.OuterMeasure.BorelCantelli
import Uniform

section ManyPart

/-!
# Countably many copies of the sign experiment

Each coupled block comes from two independent Gaussian paths and an
independent auxiliary array. Negating the first path in one block
preserves the source law. For different indices the images of the
corresponding marked success events are pairwise disjoint. Almost
every source contains infinitely many marked blocks.

Only countably many tests, depending measurably on the source, enter
the argument for a Borel decoder. This avoids a measurability assumption
on the universal success event itself.
-/

open MeasureTheory ProbabilityTheory Set Filter Topology
open Tidal (Record)
open scoped ENNReal
noncomputable section
namespace Split.Many

abbrev Block := (Record × Record) × Aux
abbrev Source := ℕ → Block
abbrev Samples := ℕ → sample
abbrev Signs := ℕ → Bool

def data (A : ℝ) (u : ℕ → Record) (s : Signs) (e : Samples) : Samples :=
  fun k => observe A (u k) (s k) (e k)

def success (A : ℝ) (K : Set Record) (D : Samples → Signs) : Set Samples :=
  {e | ∀ u : ℕ → Record, (∀ i, u i ∈ K) → ∀ s, D (data A u s e) = s}

def noise (ν : Measure Aux) [IsProbabilityMeasure ν] : Measure Samples :=
  Measure.infinitePi fun _ : ℕ => standard.prod ν

def base (ν : Measure Aux) := (standard.prod standard).prod ν

instance base_probability (ν : Measure Aux) [IsProbabilityMeasure ν] :
    IsProbabilityMeasure (base ν) := by unfold base; infer_instance

def source (ν : Measure Aux) [IsProbabilityMeasure ν] : Measure Source :=
  Measure.infinitePi fun _ : ℕ => base ν

instance source_probability (ν : Measure Aux) [IsProbabilityMeasure ν] :
    IsProbabilityMeasure (source ν) := by unfold source; infer_instance

instance noise_probability (ν : Measure Aux) [IsProbabilityMeasure ν] :
    IsProbabilityMeasure (noise ν) := by unfold noise; infer_instance

/-- Every tail of an independent array contains a visit to a positive-mass set. -/
theorem visits {X : Type} [MeasurableSpace X] {μ : Measure X} [IsProbabilityMeasure μ]
    {H : Set X} (hH : MeasurableSet H) (hp : 0 < μ H) :
    ∀ᵐ ω ∂Measure.infinitePi (fun _ : ℕ => μ), ∀ N : ℕ, ∃ i ≥ N, ω i ∈ H := by
  have hlt : μ Hᶜ < 1 := by
    rw [measure_compl hH (measure_ne_top _ _),measure_univ]
    exact ENNReal.sub_lt_self ENNReal.one_ne_top one_ne_zero hp.ne'
  refine ae_all_iff.mpr fun N => ae_iff.mpr (le_antisymm ?_ bot_le)
  apply ge_of_tendsto (ENNReal.tendsto_pow_atTop_nhds_zero_of_lt_one hlt)
  refine Eventually.of_forall fun n => ?_
  let I := Finset.Ico N (N+n)
  have hsub : {ω : ℕ → X | ¬ ∃ i ≥ N, ω i ∈ H} ⊆ (I : Set ℕ).pi (fun _ => Hᶜ) := by
    intro ω hω i hi hmem
    exact hω ⟨i,(Finset.mem_Ico.mp hi).1,hmem⟩
  refine (measure_mono hsub).trans_eq ?_
  rw [Measure.infinitePi_pi _ (fun _ _ => hH.compl), Finset.prod_const]
  simp only [I,Nat.card_Ico,Nat.add_sub_cancel_left]

/-- A success event of positive mass cannot have disjoint images after
flipping one marked coordinate. -/
theorem disjoint_visits {X : Type} [MeasurableSpace X] {μ : Measure X}
    [IsProbabilityMeasure μ] {H : Set X} (hH : MeasurableSet H) (hp : 0 < μ H)
    {G : Set (ℕ → X)} (hg : MeasurableSet G) (τ : ℕ → (ℕ → X) → (ℕ → X))
    (ht : ∀ i, MeasurePreserving (τ i) (Measure.infinitePi fun _ => μ)
      (Measure.infinitePi fun _ => μ))
    (hd : ∀ i j, i ≠ j → ∀ ω, τ i ω ∈ G → τ i ω i ∈ H →
      τ j ω ∈ G → τ j ω j ∈ H → False) :
    (Measure.infinitePi fun _ => μ) G = 0 := by
  let P := Measure.infinitePi (fun _ : ℕ => μ)
  let B (i : ℕ) : Set (ℕ → X) := G ∩ (fun ω => ω i) ⁻¹' H
  let C (i : ℕ) := τ i ⁻¹' B i
  have hb (i : ℕ) : MeasurableSet (B i) := hg.inter (hH.preimage (measurable_pi_apply i))
  have hc (i : ℕ) : MeasurableSet (C i) := (hb i).preimage (ht i).measurable
  have he (i : ℕ) : P (C i) = P (B i) :=
    (ht i).measure_preimage (hb i).nullMeasurableSet
  have hd' : Pairwise (Function.onFun Disjoint C) := by
    intro i j hij
    refine Set.disjoint_left.mpr fun ω hi hj => ?_
    exact hd i j hij ω hi.1 hi.2 hj.1 hj.2
  have hs : (∑' i, P (B i)) ≠ ∞ := by
    rw [← tsum_congr he, ← measure_iUnion hd' hc]
    exact measure_ne_top _ _
  have hn : ∀ᵐ ω ∂P, ω ∉ G := by
    filter_upwards [visits hH hp, ae_eventually_notMem hs] with ω hω hf
    intro hw
    obtain ⟨N,hN⟩ := eventually_atTop.mp hf
    obtain ⟨i,hi,hmem⟩ := hω N
    exact hN i hi ⟨hw,hmem⟩
  simpa using ae_iff.mp hn

theorem preserve_copies {X Y : Type} [MeasurableSpace X] [MeasurableSpace Y]
    {μ : Measure X} {ν : Measure Y} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (f : ℕ → X → Y) (hf : ∀ i, MeasurePreserving (f i) μ ν) :
    MeasurePreserving (fun (ω : ℕ → X) i => f i (ω i))
      (Measure.infinitePi fun _ => μ) (Measure.infinitePi fun _ => ν) := by
  refine ⟨Measurable.of_eval fun i => (hf i).measurable.comp (measurable_pi_apply i),?_⟩
  rw [Measure.infinitePi_map_pi _ (f := f) (fun i => (hf i).measurable)]
  simp only [fun i => (hf i).map_eq]

def invert : Block → Block := Prod.map (Prod.map (fun u => -u) id) id
def flipAt (i : ℕ) (ω : Source) : Source := fun k => if k = i then invert (ω k) else ω k

def draw (a b : ℝ) (ω : Source) : Samples :=
  fun k => (mix a b (ω k).1, (ω k).2)

theorem continuous_draw (a b : ℝ) : Continuous (draw a b) := by
  unfold draw mix
  fun_prop

variable (ν : Measure Aux) [IsProbabilityMeasure ν]

theorem preserve_flip (i : ℕ) : MeasurePreserving (flipAt i) (source ν) (source ν) := by
  have hn : MeasurePreserving (fun u : Record => -u) standard standard := by
    refine ⟨by fun_prop,?_⟩
    change standard.map (fun u : Record => fun i => -u i) = standard
    unfold standard GaussianNoise.centered
    rw [Measure.infinitePi_map_pi _ (f := fun _ : ℕ => fun x : ℝ => -x) (by fun_prop)]
    simp only [gaussianReal_map_neg,neg_zero]
  have hi : MeasurePreserving invert (base ν) (base ν) :=
    (hn.prod (MeasurePreserving.id standard)).prod (MeasurePreserving.id ν)
  refine preserve_copies (μ := base ν) (ν := base ν)
    (fun k x => if k = i then invert x else x) fun k => ?_
  by_cases h : k = i
  · simp only [h,ite_true]
    exact hi
  · simp only [h,ite_false]
    exact MeasurePreserving.id (base ν)

theorem preserve_draw {a b : ℝ} (hab : a^2+b^2 = 1) :
    MeasurePreserving (draw a b) (source ν) (noise ν) := by
  have hp : MeasurePreserving (mix a b) (standard.prod standard) standard :=
    ⟨mix_measurable a b,mix_law hab⟩
  exact preserve_copies (fun _ => Prod.map (mix a b) id)
    (fun _ => hp.prod (MeasurePreserving.id ν))

def direction (v : Record) (i j : ℕ) (ω : Source) (k : ℕ) : Record :=
  if k = i then (ω i).1.1 else if k = j then -(ω j).1.1 else v

def bits (i : ℕ) (k : ℕ) : Bool := decide (k ≠ i)

def test (a b : ℝ) (v : Record) (i j : ℕ) (ω : Source) : Samples :=
  data a (direction v i j ω) (bits i) (draw a b ω)

theorem measurable_test (a b : ℝ) (v : Record) (i j : ℕ) :
    Measurable (test a b v i j) := by
  refine Measurable.of_eval fun k => ?_
  by_cases hk : k = i
  · subst k
    simp [test,data,direction,observe,bits,draw,mix]
    fun_prop
  by_cases hk' : k = j
  · subst k
    simp [test,data,direction,observe,bits,draw,mix,hk]
    fun_prop
  · simp [test,data,direction,hk,hk',observe,bits,draw,mix]
    fun_prop

theorem identical (a b : ℝ) (v : Record) {i j : ℕ} (hij : i ≠ j) (ω : Source) :
    test a b v i j (flipAt i ω) = test a b v j i (flipAt j ω) := by
  funext k
  by_cases hk : k = i
  · subst k
    apply Prod.ext
    · funext r
      simp [test,data,direction,observe,flipAt,invert,draw,bits,mix,hij]
    · simp [test,data,direction,observe,flipAt,invert,draw,hij]
  by_cases hk' : k = j
  · subst k
    apply Prod.ext
    · funext r
      simp [test,data,direction,observe,flipAt,invert,draw,bits,mix,hij.symm]
    · simp [test,data,direction,observe,flipAt,invert,draw,hij.symm]
  · simp [test,data,direction,flipAt,draw,bits,hk,hk']

def checks (a b : ℝ) (K : Set Record) (D : Samples → Signs) (v : Record) : Set Source :=
  {ω | ∀ i j, (ω i).1.1 ∈ K → -(ω j).1.1 ∈ K → D (test a b v i j ω) = bits i}

theorem measurable_checks {K : Set Record} {D : Samples → Signs}
    (hk : MeasurableSet K) (hd : Measurable D) (a b : ℝ) (v : Record) :
    MeasurableSet (checks a b K D v) := by
  unfold checks
  simp only [Set.ofPred_forall]
  refine MeasurableSet.iInter fun i => MeasurableSet.iInter fun j => ?_
  have h1 : MeasurableSet {ω : Source | (ω i).1.1 ∈ K} :=
    hk.preimage (show Measurable (fun ω : Source => (ω i).1.1) by fun_prop)
  have h2 : MeasurableSet {ω : Source | -(ω j).1.1 ∈ K} :=
    hk.preimage (show Measurable (fun ω : Source => -(ω j).1.1) by fun_prop)
  have h3 := measurableSet_eq_fun (hd.comp (measurable_test a b v i j))
    (measurable_const (a := bits i))
  simpa only [Set.compl_ofPred,Set.ofPred_or,Function.comp_def,imp_iff_not_or] using
    h1.compl.union (h2.compl.union h3)

variable {a b : ℝ} {K : Set Record} {D : Samples → Signs} {v : Record}

theorem success_checks (hv : v ∈ K) :
    draw a b ⁻¹' success a K D ⊆ checks a b K D v := by
  intro ω hω i j hi hj
  refine hω (direction v i j ω) (fun k => ?_) (bits i)
  unfold direction
  split
  · exact hi
  split
  · exact hj
  · exact hv

theorem disjoint_checks {i j : ℕ} (hij : i ≠ j) (ω : Source)
    (hi : flipAt i ω ∈ checks a b K D v) (hmi : (flipAt i ω i).1.1 ∈ K)
    (hj : flipAt j ω ∈ checks a b K D v) (hmj : (flipAt j ω j).1.1 ∈ K) : False := by
  have h1 : -(flipAt i ω j).1.1 ∈ K := by
    simpa [flipAt,invert,hij.symm] using hmj
  have h2 : -(flipAt j ω i).1.1 ∈ K := by
    simpa [flipAt,invert,hij] using hmi
  have h := hi i j hmi h1
  rw [identical a b v hij, hj j i hmj h2] at h
  simpa [bits,hij] using congrFun h i

/-- The measurable source witnesses for all tests have zero probability. -/
theorem source_null (hk : MeasurableSet K) (hp : 0 < standard K)
    {G : Set Source} (hg : MeasurableSet G) (hsub : G ⊆ checks a b K D v) :
    source ν G = 0 := by
  let H : Set Block := (fun x => x.1.1) ⁻¹' K
  have hm : MeasurableSet H := hk.preimage (measurable_fst.comp measurable_fst)
  have he : MeasurePreserving (fun x : Block => x.1.1) (base ν) standard :=
    measurePreserving_fst.comp measurePreserving_fst
  have hp' : 0 < base ν H := hp.trans_eq (he.measure_preimage hk.nullMeasurableSet).symm
  refine disjoint_visits hm hp' hg flipAt (preserve_flip ν) ?_
  exact fun _ _ hij ω hi hmi hj hmj =>
    disjoint_checks hij ω (hsub hi) hmi (hsub hj) hmj

/-- Even for a completely arbitrary decoder, every measurable subset of
the simultaneous success event has probability zero. -/
theorem no_positive_set (hk : MeasurableSet K) (hp : 0 < standard K)
    (ha : 0 ≤ a) (ha' : a ≤ 1) (D : Samples → Signs) {E : Set Samples}
    (hE : MeasurableSet E) (hs : E ⊆ success a K D) : noise ν E = 0 := by
  obtain ⟨v,hv⟩ := nonempty_of_measure_ne_zero hp.ne'
  let b := Real.sqrt (1 - a^2)
  have hab : a^2+b^2 = 1 := by
    have hb : 0 ≤ 1-a^2 := by nlinarith
    unfold b
    rw [Real.sq_sqrt hb]
    ring
  have hm := preserve_draw ν hab
  rw [← hm.measure_preimage hE.nullMeasurableSet]
  exact source_null ν hk hp (hE.preimage hm.measurable)
    ((Set.preimage_mono hs).trans (success_checks hv))

/-- A continuous probability-preserving map from a Polish probability
space reflects outer nullity. No measurability of the target set is used. -/
theorem reflect_null {X Y : Type} [TopologicalSpace X] [PolishSpace X] [MeasurableSpace X]
    [BorelSpace X] [TopologicalSpace Y] [T2Space Y] [MeasurableSpace Y] [BorelSpace Y]
    {μ : Measure X} [IsProbabilityMeasure μ] {P : Measure Y} {f : X → Y}
    (hc : Continuous f) (hp : MeasurePreserving f μ P) {S : Set Y} {G : Set X}
    (hg : MeasurableSet G) (hz : μ G = 0) (hs : f ⁻¹' S ⊆ G) : P S = 0 := by
  by_contra h
  obtain ⟨L,hL,hl,he⟩ := hg.compl.exists_isCompact_sdiff_lt (measure_ne_top μ Gᶜ) h
  have hsub : S ⊆ (f '' L)ᶜ := by
    rintro _ hy ⟨x,hx,rfl⟩
    exact hL hx (hs hy)
  have hpre : f ⁻¹' (f '' L)ᶜ ⊆ G ∪ (Gᶜ \ L) := by
    intro x hx
    by_cases ha : x ∈ G
    · exact Or.inl ha
    exact Or.inr ⟨ha,fun hxl => hx ⟨x,hxl,rfl⟩⟩
  have h1 := measure_mono (μ := P) hsub
  rw [← hp.measure_preimage (hl.image hc).isClosed.measurableSet.compl.nullMeasurableSet] at h1
  have h2 := (h1.trans (measure_mono hpre)).trans (measure_union_le _ _)
  rw [hz,zero_add] at h2
  exact he.not_ge h2

/-- Every Borel decoder has zero outer probability of simultaneous success. -/
theorem zero_success (hk : MeasurableSet K) (hp : 0 < standard K)
    (ha : 0 ≤ a) (ha' : a ≤ 1) (hd : Measurable D) :
    noise ν (success a K D) = 0 := by
  obtain ⟨v,hv⟩ := nonempty_of_measure_ne_zero hp.ne'
  let b := Real.sqrt (1 - a^2)
  have hab : a^2+b^2 = 1 := by
    have hb : 0 ≤ 1-a^2 := by nlinarith
    unfold b
    rw [Real.sq_sqrt hb]
    ring
  have : PolishSpace Source := by constructor
  have hg := measurable_checks hk hd a b v
  exact reflect_null (continuous_draw a b) (preserve_draw ν hab) hg
    (source_null ν hk hp hg Set.Subset.rfl) (success_checks hv)

#print axioms base_probability
#print axioms source_probability
#print axioms noise_probability
#print axioms visits
#print axioms disjoint_visits
#print axioms preserve_copies
#print axioms continuous_draw
#print axioms preserve_flip
#print axioms preserve_draw
#print axioms measurable_test
#print axioms identical
#print axioms measurable_checks
#print axioms success_checks
#print axioms disjoint_checks
#print axioms source_null
#print axioms no_positive_set
#print axioms reflect_null
#print axioms zero_success

end Split.Many

end
end ManyPart

section ManyThresholdPart

/-!
# The zero-one transition for countably many independent copies

At every positive amplitude one Borel rule succeeds almost surely
for each fixed label. Above one, simultaneous success is almost sure.
At or below one, every Borel rule has zero outer probability of
simultaneous success, even if it is asked for the signs alone.
-/

open MeasureTheory Set
open Tidal (Record)
noncomputable section
namespace Split.Many

abbrev Answers := ℕ → Record × Bool

def ordinary (a : ℝ) (K : Set Record) : Prop :=
  ∃ D : Samples → Answers, Measurable D ∧
    ∀ u : ℕ → Record, (∀ i, u i ∈ K) → ∀ s : Signs, ∀ᵐ z ∂noise Typical.Γ,
      D (data a u s z) = fun i => (u i, s i)

def uniform (a : ℝ) (K : Set Record) : Prop :=
  ∃ D : Samples → Answers, Measurable D ∧
    ∀ᵐ z ∂noise Typical.Γ, ∀ u : ℕ → Record, (∀ i, u i ∈ K) → ∀ s : Signs,
      D (data a u s z) = fun i => (u i, s i)

theorem every_coordinate {p : ℕ → sample → Prop}
    (hp : ∀ i, ∀ᵐ z ∂Split.noise, p i z) :
    ∀ᵐ z ∂noise Typical.Γ, ∀ i, p i (z i) := by
  refine ae_all_iff.mpr fun i => ?_
  exact (measurePreserving_eval_infinitePi (fun _ => Split.noise) i).quasiMeasurePreserving.ae
    (hp i)

variable {a : ℝ} {K : Set Record}

theorem copy_ordinary (h : Split.ordinary a K) : ordinary a K := by
  obtain ⟨D,hm,hd⟩ := h
  refine ⟨fun z i => D (z i), Measurable.of_eval fun i => hm.comp (measurable_pi_apply i),?_⟩
  intro u hu s
  have he : ∀ᵐ z ∂noise Typical.Γ, ∀ i, D (observe a (u i) (s i) (z i)) = (u i, s i) :=
    every_coordinate (p := fun i z => D (observe a (u i) (s i) z) = (u i, s i))
      (fun i => hd (u i) (hu i) (s i))
  exact he.mono fun _ hz => funext hz

theorem copy_uniform (h : Split.uniform a K) : uniform a K := by
  obtain ⟨D,hm,hd⟩ := h
  refine ⟨fun z i => D (z i), Measurable.of_eval fun i => hm.comp (measurable_pi_apply i),?_⟩
  have he := every_coordinate
    (p := fun _ z => ∀ u ∈ K, ∀ b, D (observe a u b z) = (u,b)) (fun _ => hd)
  exact he.mono fun _ hz u hu s => funext fun i => hz i (u i) (hu i) (s i)

theorem threshold :
    ∃ K : Set Record, IsCompact K ∧ 0 < standard K ∧ (∀ u ∈ K, Typical.UnitEnergy u) ∧
      ∀ a : ℝ, 0 < a → ordinary a K ∧ (1 < a → uniform a K) ∧
        (a ≤ 1 → ∀ D : Samples → Signs, Measurable D → noise Typical.Γ (success a K D) = 0) := by
  obtain ⟨K,hc,hp,he⟩ := Typical.compact_unitEnergy
  refine ⟨K,hc,hp,he,fun a ha => ⟨copy_ordinary (Split.pointwise he ha),
    fun h => copy_uniform (Split.above_one he h),?_⟩⟩
  exact fun h _ hd => zero_success Typical.Γ hc.isClosed.measurableSet hp ha.le h hd

#print axioms every_coordinate
#print axioms copy_ordinary
#print axioms copy_uniform
#print axioms threshold
end Split.Many

end
end ManyThresholdPart
