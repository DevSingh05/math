import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Tactic.Linarith

/-!
# Suffix bounds for diagonal trials

An auxiliary oracle z is sampled over a left-hand tail [u, β).
A requirement e uses the left ε e fraction of each of its disjoint
halting intervals to disagree with the oracle program. The continuations
have fresh bit indices. Only the last unresolved trial of each requirement
can contribute a persistent prefix error.
-/

open MeasureTheory Set Filter Topology
open scoped ENNReal

noncomputable section

namespace Diagonal

/-- The reserved left fraction of a record. -/
def left (ε a b : ℝ) : Set ℝ := Ico a (a + ε * (b - a))

theorem left_subset {ε a b : ℝ} (hab : a ≤ b) (hε : ε ≤ 1) :
    left ε a b ⊆ Ico a b := by
  refine Ico_subset_Ico le_rfl ?_
  linarith [mul_nonneg (sub_nonneg.mpr hε) (sub_nonneg.mpr hab)]

/-- Cutting a record on the left cannot increase its reserved fraction.
The hypothesis on β prevents a cut in the interior on the right. -/
theorem suffix {ε a b β : ℝ} (he : 0 ≤ ε) (he' : ε ≤ 1)
    (hβ : β ∉ Ico a b) (u : ℝ) :
    volume (Ico u β ∩ left ε a b) ≤
      ENNReal.ofReal ε * volume (Ico u β ∩ Ico a b) := by
  unfold left
  rw [Ico_inter_Ico, Ico_inter_Ico, Real.volume_Ico, Real.volume_Ico]
  by_cases h : a ≤ β
  · have hb : b ≤ β := le_of_not_gt fun h' => hβ ⟨h, h'⟩
    rw [min_eq_right hb, ← ENNReal.ofReal_mul he]
    apply ENNReal.ofReal_le_ofReal
    have h' := mul_nonneg (sub_nonneg.mpr he') (sub_nonneg.mpr (le_max_right u a))
    linarith [min_le_right β (a + ε * (b - a))]
  · have h' : min β (a + ε * (b - a)) - max u a ≤ 0 :=
      sub_nonpos.mpr ((min_le_left _ _).trans ((le_of_not_ge h).trans (le_max_right _ _)))
    rw [ENNReal.ofReal_eq_zero.mpr h']
    exact zero_le

/-- Finite lists can use empty intervals as padding. -/
structure Records where
  lo : ℕ → ℝ
  hi : ℕ → ℝ
  ordered : ∀ j, lo j ≤ hi j
  disjoint : Pairwise (fun i j => Disjoint (Ico (lo i) (hi i)) (Ico (lo j) (hi j)))

def Records.domain (T : Records) := ⋃ j, Ico (T.lo j) (T.hi j)

def Records.reserved (T : Records) (ε : ℝ) := ⋃ j, left ε (T.lo j) (T.hi j)

/-- An unresolved trial can spend at most its fraction of every suffix,
even with infinitely many false oracle records. -/
theorem unresolved_cost (T : Records) {ε β : ℝ} (he : 0 ≤ ε) (he' : ε ≤ 1)
    (hβ : β ∉ T.domain) (u : ℝ) :
    volume (Ico u β ∩ T.reserved ε) ≤ ENNReal.ofReal ε * volume (Ico u β) := by
  let S j := Ico u β ∩ Ico (T.lo j) (T.hi j)
  have hd : Pairwise (fun i j => Disjoint (S i) (S j)) := by
    intro i j hij
    exact (T.disjoint hij).mono inter_subset_right inter_subset_right
  have hm : ∀ j, MeasurableSet (S j) := fun _ => measurableSet_Ico.inter measurableSet_Ico
  rw [Records.reserved, inter_iUnion]
  calc
    _ ≤ ∑' j, volume (Ico u β ∩ left ε (T.lo j) (T.hi j)) := measure_iUnion_le _
    _ ≤ ∑' j, ENNReal.ofReal ε * volume (S j) := by
      refine ENNReal.tsum_le_tsum fun j => suffix he he' ?_ u
      exact fun h => hβ (mem_iUnion.mpr ⟨j, h⟩)
    _ = ENNReal.ofReal ε * volume (⋃ j, S j) := by
      rw [ENNReal.tsum_mul_left, measure_iUnion hd hm]
    _ ≤ _ := mul_le_mul_right (measure_mono (iUnion_subset fun _ => inter_subset_left)) _

/-- Each index labels just one bit. Two distinct trials of a requirement
are in disjoint regions or one is reached through a record of the other. -/
structure Forest where
  req : ℕ → ℕ
  region : ℕ → Set ℝ
  records : ℕ → Records
  separate : ∀ i j, i ≠ j → req i = req j →
    Disjoint (region i) (region j) ∨
      region i ⊆ (records j).domain ∨ region j ⊆ (records i).domain

def Forest.unresolved (F : Forest) (β : ℝ) : Set ℕ :=
  {i | β ∈ F.region i ∧ β ∉ (F.records i).domain}

theorem last_trial (F : Forest) (β : ℝ) :
    InjOn F.req (F.unresolved β) := by
  intro i hi j hj h
  by_contra hij
  rcases F.separate i j hij h with hd | hsub | hsub
  · exact disjoint_left.mp hd hi.1 hj.1
  · exact hj.2 (hsub hi.1)
  · exact hi.2 (hsub hj.1)

/-- Sum the costs of unresolved bits in a finite prefix. An error set may
be any subset of the reserved pieces, allowing for late enumeration. -/
theorem prefix_cost (F : Forest) (β u : ℝ) (ε : ℕ → ℝ) (η : ℝ≥0∞)
    (he : ∀ e, 0 ≤ ε e) (he' : ∀ e, ε e ≤ 1)
    (hsum : (∑' e, ENNReal.ofReal (ε e)) ≤ η)
    (S : Finset ℕ) (hS : (S : Set ℕ) ⊆ F.unresolved β)
    (E : Set ℝ) (hE : E ⊆ ⋃ i ∈ S, Ico u β ∩ (F.records i).reserved (ε (F.req i))) :
    volume E ≤ η * volume (Ico u β) := by
  have hinj : InjOn F.req (S : Set ℕ) := (last_trial F β).mono hS
  calc
    volume E ≤ ∑ i ∈ S, volume (Ico u β ∩ (F.records i).reserved (ε (F.req i))) :=
      (measure_mono hE).trans (measure_biUnion_finset_le _ _)
    _ ≤ ∑ i ∈ S, ENNReal.ofReal (ε (F.req i)) * volume (Ico u β) :=
      Finset.sum_le_sum fun i hi =>
        unresolved_cost _ (he _) (he' _) (hS hi).2 _
    _ = (∑ e ∈ S.image F.req, ENNReal.ofReal (ε e)) * volume (Ico u β) := by
      rw [Finset.sum_image hinj, Finset.sum_mul]
    _ ≤ η * volume (Ico u β) := mul_le_mul_left ((ENNReal.sum_le_tsum _).trans hsum) _

/-- A true bit is set by a record carrying a zero program output.
The predicate P selects those records, or their finite-stage subset. -/
def Records.bit (T : Records) (ε : ℝ) (P : ℕ → Prop) (x : ℝ) : Prop :=
  ∃ j, P j ∧ x ∈ left ε (T.lo j) (T.hi j)

theorem bit_record (T : Records) {ε x : ℝ} (he : ε ≤ 1) (P : ℕ → Prop) {j : ℕ}
    (hx : x ∈ Ico (T.lo j) (T.hi j)) :
    T.bit ε P x ↔ P j ∧ x < T.lo j + ε * (T.hi j - T.lo j) := by
  constructor
  · rintro ⟨k, hk, hl⟩
    have hkj : k = j := by
      by_contra h
      exact disjoint_left.mp (T.disjoint h) (left_subset (T.ordered k) he hl) hx
    subst k
    exact ⟨hk, hl.2⟩
  · rintro ⟨h, ht⟩
    exact ⟨j, h, hx.1, ht⟩

theorem bit_domain (T : Records) {ε x : ℝ} (he : ε ≤ 1) {P : ℕ → Prop}
    (hx : T.bit ε P x) : x ∈ T.domain := by
  obtain ⟨j, _, hl⟩ := hx
  exact mem_iUnion.mpr ⟨j, left_subset (T.ordered j) he hl⟩

/-- A genuine record containing the nondyadic endpoint controls every
late enough stage on the entire remaining suffix. -/
theorem resolved_record (T : Records) {ε β : ℝ} (he : ε ≤ 1) (P : ℕ → Prop)
    (stage : ℕ → ℕ) (u : ℕ → ℝ) (hu : Tendsto u atTop (𝓝 β))
    (hβ : β ∈ T.domain) (hlo : ∀ j, β ≠ T.lo j)
    (hcut : ∀ j, β ≠ T.lo j + ε * (T.hi j - T.lo j)) :
    ∀ᶠ s in atTop, ∀ z ∈ Ico (u s) β, ∀ t ≥ s,
      T.bit ε (fun j => P j ∧ stage j ≤ t) z ↔ T.bit ε P β := by
  obtain ⟨j, hj⟩ := mem_iUnion.mp hβ
  let d := T.lo j + ε * (T.hi j - T.lo j)
  have hside : ∀ᶠ s in atTop, ∀ z ∈ Ico (u s) β, z < d ↔ β < d := by
    rcases lt_or_gt_of_ne (hcut j) with h | h
    · exact Eventually.of_forall fun _ _ hz => iff_of_true (hz.2.trans h) h
    filter_upwards [hu.eventually_const_lt h] with s hs z hz
    exact iff_of_false (not_lt_of_ge (hs.le.trans hz.1)) (not_lt_of_ge h.le)
  filter_upwards [hside, hu.eventually_const_lt (hj.1.lt_of_ne (hlo j).symm),
    eventually_ge_atTop (stage j)] with s hs hs' hsj z hz t ht
  have hz' : z ∈ Ico (T.lo j) (T.hi j) := ⟨hs'.le.trans hz.1, hz.2.trans hj.2⟩
  rw [bit_record T he _ hz', bit_record T he _ hj, and_iff_left (hsj.trans ht)]
  exact and_congr_right fun _ => hs z hz

/-- Full prefix estimate for stage labels. The stage clock t(z) may be
different on each increment. The terminal interval is [u s, β). -/
theorem eventual_agreement (F : Forest) (ε : ℕ → ℝ) (η : ℝ≥0∞)
    (he : ∀ e, 0 ≤ ε e) (he' : ∀ e, ε e ≤ 1)
    (hsum : (∑' e, ENNReal.ofReal (ε e)) ≤ η)
    (β : ℝ) (u : ℕ → ℝ) (hu : Tendsto u atTop (𝓝 β))
    (t : ℝ → ℕ) (ht : ∀ s, ∀ z ∈ Ico (u s) β, s ≤ t z)
    (P : ℕ → ℕ → Prop) (stage : ℕ → ℕ → ℕ)
    (hsub : ∀ i, (F.records i).domain ⊆ F.region i)
    (hoff : ∀ i, β ∉ F.region i → ∀ᶠ s in atTop, Disjoint (Ico (u s) β) (F.region i))
    (hlo : ∀ i j, β ≠ (F.records i).lo j)
    (hcut : ∀ i j, β ≠ (F.records i).lo j + ε (F.req i) *
      ((F.records i).hi j - (F.records i).lo j))
    (N : ℕ) :
    ∀ᶠ s in atTop,
      (1 - η) * volume (Ico (u s) β) ≤
        volume {z | z ∈ Ico (u s) β ∧ ∀ i < N,
          (F.records i).bit (ε (F.req i)) (fun j => P i j ∧ stage i j ≤ t z) z ↔
          (F.records i).bit (ε (F.req i)) (P i) β} := by
  classical
  let good i z := (F.records i).bit (ε (F.req i)) (fun j => P i j ∧ stage i j ≤ t z) z ↔
    (F.records i).bit (ε (F.req i)) (P i) β
  let S := (Finset.range N).filter (fun i => i ∈ F.unresolved β)
  have hgood (i : ℕ) : ∀ᶠ s in atTop, ∀ z ∈ Ico (u s) β, ¬good i z →
      i ∈ F.unresolved β ∧ z ∈ (F.records i).reserved (ε (F.req i)) := by
    by_cases hd : β ∈ (F.records i).domain
    · filter_upwards [resolved_record _ (he' _) (P i) (stage i) u hu hd (hlo i) (hcut i)]
        with s hs z hz hbad
      exact (hbad (hs z hz _ (ht s z hz))).elim
    have hzero : ¬ (F.records i).bit (ε (F.req i)) (P i) β :=
      fun h => hd (bit_domain _ (he' _) h)
    by_cases hr : β ∈ F.region i
    · refine Eventually.of_forall fun s z _ hbad => ?_
      have hp : (F.records i).bit (ε (F.req i)) (fun j => P i j ∧ stage i j ≤ t z) z := by
        by_contra h
        exact hbad (iff_of_false h hzero)
      obtain ⟨j, _, hj⟩ := hp
      exact ⟨⟨hr, hd⟩, mem_iUnion.mpr ⟨j, hj⟩⟩
    filter_upwards [hoff i hr] with s hs z hz hbad
    exact (hbad (iff_of_false
      (fun h => disjoint_left.mp hs hz (hsub i (bit_domain _ (he' _) h))) hzero)).elim
  filter_upwards [(eventually_all_finset (Finset.range N)).mpr (fun i _ => hgood i)] with s hs
  let U := Ico (u s) β
  let E := {z | z ∈ U ∧ ∀ i < N, good i z}
  have herr : volume (U \ E) ≤ η * volume U := by
    refine prefix_cost F β (u s) ε η he he' hsum S
      (fun i hi => (Finset.mem_filter.mp hi).2) _ ?_
    rintro z ⟨hz, hne⟩
    obtain ⟨i, hi, hbad⟩ := not_forall₂.mp (fun h => hne ⟨hz, h⟩)
    have hi' := Finset.mem_range.mpr hi
    obtain ⟨hres, hmem⟩ := hs i hi' z hz hbad
    exact mem_iUnion₂.mpr ⟨i, Finset.mem_filter.mpr ⟨hi', hres⟩, hz, hmem⟩
  change (1 - η) * volume U ≤ volume E
  have hfin : volume U ≠ ∞ := by
    rw [show U = Ico (u s) β from rfl, Real.volume_Ico]
    exact ENNReal.ofReal_ne_top
  rw [ENNReal.sub_mul (fun _ _ => hfin), one_mul, tsub_le_iff_right]
  exact (measure_mono (show U ⊆ E ∪ (U \ E) from fun z hz =>
    or_iff_not_imp_left.mpr fun h => ⟨hz, h⟩)).trans
      ((measure_union_le _ _).trans (add_le_add le_rfl herr))

#print axioms bit_record
#print axioms bit_domain
#print axioms resolved_record
#print axioms eventual_agreement

#print axioms left_subset
#print axioms suffix
#print axioms unresolved_cost
#print axioms last_trial
#print axioms prefix_cost

end Diagonal
