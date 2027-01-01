import Mathlib.Algebra.BigOperators.Field
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Data.Bool.Basic
import Mathlib.Data.Finset.Max
import Mathlib.Data.List.Lex
import Mathlib.Data.List.OfFn
import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic
import Mathlib.MeasureTheory.Measure.Continuity
import Mathlib.MeasureTheory.Measure.Real
import Mathlib.Tactic.Linarith
import Mathlib.Topology.MetricSpace.PiNat

/-!
# Decoding from finite lists of descendants

At an encoding step, rank the equal-length descendants of the current word
lexicographically. A clopen approximation supplies decreasing rational masses
for these ranks. The decoder reads only the chosen rank and the current
finite approximations. It never needs to recognize stabilization.
-/

open Filter Finset Topology

namespace RandomControl

variable {α : Type*}

/-- Threshold used at the new level of length k + 2. -/
def threshold (k : ℕ) : ℚ := ((2 : ℚ) ^ (2 * (k + 2)))⁻¹

/-- If at most one cell reaches the threshold, the total cannot
exceed twice the mass of a full cell. -/
theorem two_large {S : Finset α} {μ : α → ℝ} {k : ℕ}
    (hcard : S.card ≤ 2 ^ (k + 2))
    (hcap : ∀ x ∈ S, μ x ≤ ((2 : ℝ) ^ (k + 2))⁻¹)
    (htotal : ((2 : ℝ) ^ k)⁻¹ ≤ ∑ x ∈ S, μ x) :
    1 < (S.filter fun x => (threshold k : ℝ) ≤ μ x).card := by
  let A := S.filter fun x => (threshold k : ℝ) ≤ μ x
  let D := S.filter fun x => ¬ (threshold k : ℝ) ≤ μ x
  by_contra! hone
  have hA : (∑ x ∈ A, μ x) ≤ ((2 : ℝ) ^ (k + 2))⁻¹ := by
    refine (sum_le_card_nsmul A μ _ fun x hx => hcap x (mem_filter.mp hx).1).trans ?_
    rw [nsmul_eq_mul]
    have hc : (A.card : ℝ) ≤ 1 := by exact_mod_cast hone
    exact mul_le_of_le_one_left (by positivity) hc
  have hD : (∑ x ∈ D, μ x) ≤ ((2 : ℝ) ^ (k + 2))⁻¹ := by
    refine (sum_le_card_nsmul D μ (threshold k : ℝ) fun x hx =>
      le_of_not_ge (mem_filter.mp hx).2).trans ?_
    have hbound : D.card ≤ 2 ^ (k + 2) := (card_filter_le _ _).trans hcard
    have hc : (D.card : ℝ) ≤ (2 : ℝ) ^ (k + 2) := by exact_mod_cast hbound
    rw [nsmul_eq_mul]
    refine (mul_le_mul_of_nonneg_right hc ?_).trans_eq ?_
    · unfold threshold
      positivity
    · unfold threshold
      rw [Rat.cast_inv, Rat.cast_pow, Rat.cast_ofNat, mul_comm 2 (k + 2),
        pow_mul, pow_two, mul_inv, ← mul_assoc, mul_inv_cancel₀ (by positivity), one_mul]
  have hsum : (∑ x ∈ A, μ x) + (∑ x ∈ D, μ x) = ∑ x ∈ S, μ x :=
    sum_filter_add_sum_filter_not S (fun x => (threshold k : ℝ) ≤ μ x) μ
  rw [← hsum] at htotal
  have h := htotal.trans (add_le_add hA hD)
  rw [pow_add, mul_inv] at h
  have hpos : 0 < ((2 : ℝ) ^ k)⁻¹ := by positivity
  norm_num at h
  linarith

/-- Finite rational comparisons only, including equality at the cutoff. -/
def candidates (S : Finset α) (q : ℕ → α → ℚ) (t : ℚ) (n : ℕ) : Finset α :=
  S.filter fun x => t ≤ q n x

/-- True survivors remain visible at every stage and all other
descendants have been removed by some common finite stage. -/
theorem survival {S : Finset α} {μ : α → ℝ} {q : ℕ → α → ℚ}
    (hmono : ∀ x ∈ S, Antitone fun n => (q n x : ℝ))
    (hlim : ∀ x ∈ S, Tendsto (fun n => (q n x : ℝ)) atTop (𝓝 (μ x))) (t : ℚ) :
    let A := S.filter fun x => (t : ℝ) ≤ μ x
    (∀ n, A ⊆ candidates S q t n) ∧
      ∀ᶠ n in atTop, candidates S q t n = A := by
  intro A
  have hsub : ∀ n, A ⊆ candidates S q t n := by
    intro n x hx
    obtain ⟨hS, hm⟩ := mem_filter.mp hx
    exact mem_filter.mpr ⟨hS, Rat.cast_le.mp (hm.trans
      ((hmono x hS).le_of_tendsto (hlim x hS) n))⟩
  refine ⟨hsub, ?_⟩
  have he : ∀ᶠ n in atTop, ∀ x ∈ S, t ≤ q n x → (t : ℝ) ≤ μ x := by
    rw [eventually_all_finset]
    intro x hx
    by_cases h : (t : ℝ) ≤ μ x
    · exact Eventually.of_forall fun _ _ => h
    filter_upwards [(hlim x hx).eventually_lt_const (lt_of_not_ge h)] with n hn
    exact fun ht => (hn.not_ge (Rat.cast_le.mpr ht)).elim
  filter_upwards [he] with n hn
  apply Subset.antisymm _ (hsub n)
  intro x hx
  obtain ⟨hS, hq⟩ := mem_filter.mp hx
  exact mem_filter.mpr ⟨hS, hn x hS hq⟩

variable [LinearOrder α]

/-- The decoder's response from a single finite list. -/
def readBit (L : Finset α) (x : α) : Option Bool :=
  if h : L.Nonempty then
    if x = L.min' h then some false
    else if x = L.max' h then some true
    else none
  else none

/-- The actual left and right choices cannot be confused at any
earlier stage, even before spurious candidates have disappeared. -/
theorem reliable_ends {A : Finset α} (hA : 1 < A.card)
    {L : ℕ → Finset α} (hsub : ∀ n, A ⊆ L n)
    (he : ∀ᶠ n in atTop, L n = A) :
    ∃ x ∈ A, ∃ y ∈ A, x < y ∧
      (∀ n, readBit (L n) x ≠ some true ∧ readBit (L n) y ≠ some false) ∧
      ∀ᶠ n in atTop, readBit (L n) x = some false ∧ readBit (L n) y = some true := by
  have ha : A.Nonempty := card_pos.mp (by omega)
  have hxy : A.min' ha < A.max' ha := A.min'_lt_max'_of_card hA
  refine ⟨A.min' ha, A.min'_mem ha, A.max' ha, A.max'_mem ha, hxy, ?_, ?_⟩
  · intro n
    have hx := hsub n (A.min'_mem ha)
    have hy := hsub n (A.max'_mem ha)
    have hl : (L n).Nonempty := ⟨_, hx⟩
    have h₁ := lt_of_lt_of_le hxy ((L n).le_max' _ hy)
    have h₂ := lt_of_le_of_lt ((L n).min'_le _ hx) hxy
    simp [readBit, hl, h₁.ne, h₂.ne']
  · filter_upwards [he] with n hn
    simp [hn, readBit, ha, hxy.ne']

/-- Search the first n stages, retaining the first answer. -/
def search (L : ℕ → Finset α) (x : α) : ℕ → Option Bool
  | 0 => none
  | n + 1 =>
    match search L x n with
    | some b => some b
    | none => readBit (L n) x

/-- No time budget gives an incorrect answer. All sufficiently
large time budgets give the intended bit. -/
def Decodes (L : ℕ → Finset α) (x : α) (b : Bool) : Prop :=
  (∀ n, search L x n = none ∨ search L x n = some b) ∧
    ∃ N, ∀ n ≥ N, search L x n = some b

theorem search_correct {L : ℕ → Finset α} {x : α} {b : Bool}
    (hsafe : ∀ n, readBit (L n) x ≠ some (!b))
    (he : ∀ᶠ n in atTop, readBit (L n) x = some b) : Decodes L x b := by
  have hs : ∀ n, search L x n = none ∨ search L x n = some b := by
    intro n
    induction n with
    | zero => exact Or.inl rfl
    | succ n ih =>
      rw [search]
      rcases ih with h | h
      · rw [h]
        have hne := hsafe n
        cases hread : readBit (L n) x with
        | none => exact Or.inl rfl
        | some c =>
          right
          cases b <;> cases c <;> simp_all
      · rw [h]
        exact Or.inr rfl
  obtain ⟨N, hN⟩ := eventually_atTop.mp he
  refine ⟨hs, N + 1, ?_⟩
  rintro (_ | n) hn
  · omega
  rw [search, hN n (by omega)]
  rcases hs n with h | h <;> rw [h]

/-- One coding step. The two choices have enough true mass for the
next step with new exponent 2(k+2). They can be distinguished by the
same finite search, using no true masses as input to the decoder. -/
theorem coding_step {S : Finset α} {μ : α → ℝ} {q : ℕ → α → ℚ} {k : ℕ}
    (hcard : S.card ≤ 2 ^ (k + 2))
    (hcap : ∀ x ∈ S, μ x ≤ ((2 : ℝ) ^ (k + 2))⁻¹)
    (htotal : ((2 : ℝ) ^ k)⁻¹ ≤ ∑ x ∈ S, μ x)
    (hmono : ∀ x ∈ S, Antitone fun n => (q n x : ℝ))
    (hlim : ∀ x ∈ S, Tendsto (fun n => (q n x : ℝ)) atTop (𝓝 (μ x))) :
    ∃ x ∈ S, ∃ y ∈ S, x < y ∧
      ((2 : ℝ) ^ (2 * (k + 2)))⁻¹ ≤ μ x ∧
      ((2 : ℝ) ^ (2 * (k + 2)))⁻¹ ≤ μ y ∧
      Decodes (candidates S q (threshold k)) x false ∧
      Decodes (candidates S q (threshold k)) y true := by
  have hA := two_large hcard hcap htotal
  obtain ⟨hs, he⟩ := survival hmono hlim (threshold k)
  obtain ⟨x, hx, y, hy, hxy, hsafe, halt⟩ := reliable_ends hA hs he
  obtain ⟨hxS, hxμ⟩ := mem_filter.mp hx
  obtain ⟨hyS, hyμ⟩ := mem_filter.mp hy
  simp only [threshold, Rat.cast_inv, Rat.cast_pow, Rat.cast_ofNat] at hxμ hyμ
  exact ⟨x, hxS, y, hyS, hxy, hxμ, hyμ,
    search_correct (fun n => (hsafe n).1) (halt.mono fun _ h => h.1),
    search_correct (fun n => (hsafe n).2) (halt.mono fun _ h => h.2)⟩

end RandomControl

#print axioms RandomControl.two_large
#print axioms RandomControl.survival
#print axioms RandomControl.reliable_ends
#print axioms RandomControl.search_correct
#print axioms RandomControl.coding_step

/-!
# A single decoder for every message in a closed class of positive mass

Words are lists in their natural reading order. The finite searches may inspect
only the given rational table and the two indicated prefixes of a binary tape.
The choices of a sequence of large descendants and of a tape in their
intersection are existence statements.
-/

open Filter Topology MeasureTheory

namespace RandomControl

abbrev Tape := ℕ → Bool
abbrev Word := List Bool

/-- First n digits of C. -/
def stem (C : Tape) (n : ℕ) : Word :=
  List.ofFn fun i : Fin n => C i

/-- The binary cylinder of a word. -/
def cell (w : Word) : Set Tape := {C | stem C w.length = w}

/-- All extensions of w of total length l. -/
def descendants (w : Word) (l : ℕ) : Finset Word :=
  (Finset.univ.image (List.ofFn : (Fin l → Bool) → Word)).filter
    fun u => u.take w.length = w

theorem stem_take (C : Tape) {m n : ℕ} (hmn : m ≤ n) :
    (stem C n).take m = stem C m := by
  apply List.ext_getElem
  · simp [stem, Nat.min_eq_left hmn]
  intro i _ _
  simp [stem]

theorem cell_closed (w : Word) : IsClosed (cell w) := by
  have h : cell w = ⋂ i : Fin w.length, {C : Tape | C i = w.get i} := by
    ext C
    change stem C w.length = w ↔ _
    rw [Set.mem_iInter]
    change List.ofFn (fun i : Fin w.length => C i) = w ↔ ∀ i : Fin w.length, C i = w.get i
    exact ⟨fun h i => congrFun (List.ofFn_inj.mp (h.trans (List.ofFn_get w).symm)) i,
      fun he => (congrArg List.ofFn (funext he)).trans (List.ofFn_get w)⟩
  rw [h]
  exact isClosed_iInter fun i => isClosed_eq (continuous_apply _) continuous_const

theorem mem_descendants {w u : Word} {l : ℕ} :
    u ∈ descendants w l ↔ u.length = l ∧ u.take w.length = w := by
  rw [descendants, Finset.mem_filter, Finset.mem_image]
  refine and_congr_left fun _ => ⟨?_, ?_⟩
  · rintro ⟨v, _, rfl⟩
    exact List.length_ofFn
  · rintro rfl
    exact ⟨u.get, Finset.mem_univ _, List.ofFn_get u⟩

theorem descendants_card (w : Word) (l : ℕ) :
    (descendants w l).card ≤ 2 ^ l := by
  refine (Finset.card_filter_le _ _).trans (Finset.card_image_le.trans ?_)
  simp

theorem cell_subset {w u : Word} {l : ℕ} (hl : w.length ≤ l)
    (hu : u ∈ descendants w l) : cell u ⊆ cell w := by
  obtain ⟨hlen, htake⟩ := mem_descendants.mp hu
  intro C hC
  change stem C u.length = u at hC
  change stem C w.length = w
  rw [← stem_take C (hl.trans_eq hlen.symm), hC, htake]

/-- The mass identity for a closed class R follows from the finite
partition into descendants. -/
theorem mass_partition {μ : Measure Tape} [IsFiniteMeasure μ]
    {R : Set Tape} (hR : IsClosed R) {w : Word} {l : ℕ} (hl : w.length ≤ l) :
    μ.real (R ∩ cell w) = ∑ u ∈ descendants w l, μ.real (R ∩ cell u) := by
  have hcover : R ∩ cell w = ⋃ u ∈ descendants w l, R ∩ cell u := by
    ext C
    rw [Set.mem_iUnion₂]
    constructor
    · rintro ⟨hCR, hC⟩
      have hlen : (stem C l).length = l := List.length_ofFn
      refine ⟨stem C l, mem_descendants.mpr ⟨hlen, (stem_take C hl).trans hC⟩, hCR, ?_⟩
      change stem C (stem C l).length = stem C l
      rw [hlen]
    · rintro ⟨u, hu, hCR, hC⟩
      exact ⟨hCR, cell_subset hl hu hC⟩
  rw [hcover]
  apply measureReal_biUnion_finset
  · intro u hu v hv hne
    apply Set.disjoint_left.mpr
    rintro C ⟨_, hCu⟩ ⟨_, hCv⟩
    change stem C u.length = u at hCu
    change stem C v.length = v at hCv
    rw [(mem_descendants.mp hu).1] at hCu
    rw [(mem_descendants.mp hv).1] at hCv
    exact hne (hCu.symm.trans hCv)
  · exact fun u _ => (hR.inter (cell_closed u)).measurableSet

  · exact fun _ _ => measure_ne_top _ _

/-- Exponent of the guaranteed true mass at step i. -/
def exponent : ℕ → ℕ
  | 0 => 1
  | i + 1 => 2 * (exponent i + 2)

/-- The ith prefix length does not depend on the message or its code. -/
def depth : ℕ → ℕ
  | 0 => 0
  | i + 1 => exponent i + 2

theorem depth_le (i : ℕ) : depth i ≤ exponent i := by
  cases i
  · decide
  · rw [depth, exponent]
    omega

/-- A decoder with budget s reads two prefixes and inspects finitely
many rational entries of q. -/
def decode (q : ℕ → Word → ℚ) (C : Tape) (i s : ℕ) : Option Bool :=
  search (candidates (descendants (stem C (depth i)) (depth (i+1)))
    q (threshold (exponent i))) (stem C (depth (i+1))) s

/-- An admissible word at the ith level, with its length and mass bounds. -/
def Node (μ : Measure Tape) (R : Set Tape) (i : ℕ) :=
  {w : Word // w.length = depth i ∧ ((2 : ℝ) ^ exponent i)⁻¹ ≤ μ.real (R ∩ cell w)}

variable {μ : Measure Tape} [IsFiniteMeasure μ] {R : Set Tape} {q : ℕ → Word → ℚ}

/-- A large child for either bit, preserving the lower mass invariant. -/
theorem extend_node (hfair : ∀ w, μ.real (cell w) = ((2 : ℝ) ^ w.length)⁻¹)
    (hR : IsClosed R)
    (hmono : ∀ w, Antitone fun n => (q n w : ℝ))
    (hlim : ∀ w, Tendsto (fun n => (q n w : ℝ)) atTop (𝓝 (μ.real (R ∩ cell w))))
    (i : ℕ) (u : Node μ R i) (b : Bool) :
    ∃ v : Node μ R (i+1), cell v.val ⊆ cell u.val ∧
      Decodes (candidates (descendants u.val (depth (i+1))) q
        (threshold (exponent i))) v.val b := by
  have hl : u.val.length ≤ depth (i+1) := by
    rw [u.property.1, depth]
    exact (depth_le i).trans (Nat.le_add_right _ _)
  have cap : ∀ w ∈ descendants u.val (depth (i+1)),
      μ.real (R ∩ cell w) ≤ ((2 : ℝ) ^ (exponent i + 2))⁻¹ := by
    intro w hw
    refine (measureReal_mono Set.inter_subset_right).trans_eq ?_
    rw [hfair, (mem_descendants.mp hw).1, depth]
  have total := u.property.2.trans_eq (mass_partition hR hl)
  obtain ⟨x, hx, y, hy, _, hxμ, hyμ, dx, dy⟩ :=
    coding_step (k := exponent i) (μ := fun w => μ.real (R ∩ cell w))
      (descendants_card u.val (depth (i+1))) cap total
      (fun w _ => hmono w) (fun w _ => hlim w)
  cases b
  · exact ⟨⟨x, (mem_descendants.mp hx).1, hxμ⟩, cell_subset hl hx, dx⟩
  · exact ⟨⟨y, (mem_descendants.mp hy).1, hyμ⟩, cell_subset hl hy, dy⟩

/-- For every infinite message, a single tape inside R decodes correctly
at every index. A finite budget can time out but cannot give a wrong bit.
The decoder itself is fixed before the message is chosen. -/
theorem code_all (hfair : ∀ w, μ.real (cell w) = ((2 : ℝ) ^ w.length)⁻¹)
    (hR : IsClosed R) (hhalf : 1 / 2 ≤ μ.real R)
    (hmono : ∀ w, Antitone fun n => (q n w : ℝ))
    (hlim : ∀ w, Tendsto (fun n => (q n w : ℝ)) atTop (𝓝 (μ.real (R ∩ cell w))))
    (message : Tape) :
    ∃ C ∈ R, ∀ i, (∀ s, decode q C i s = none ∨ decode q C i s = some (message i)) ∧
      ∃ N, ∀ s ≥ N, decode q C i s = some (message i) := by
  have hroot : ((2 : ℝ) ^ exponent 0)⁻¹ ≤ μ.real (R ∩ cell []) := by
    have hcell : cell [] = Set.univ := by ext; simp [cell, stem]
    simpa [hcell, exponent, one_div] using hhalf
  let root : Node μ R 0 := ⟨[], rfl, hroot⟩
  have hstep := fun i (u : Node μ R i) =>
    extend_node hfair hR hmono hlim i u (message i)
  let nodes : (i : ℕ) → Node μ R i :=
    Nat.rec (motive := fun i => Node μ R i) root fun i u => (hstep i u).choose
  have links (i : ℕ) : cell (nodes (i+1)).val ⊆ cell (nodes i).val ∧
      Decodes (candidates (descendants (nodes i).val (depth (i+1))) q
        (threshold (exponent i))) (nodes (i+1)).val (message i) :=
    (hstep i (nodes i)).choose_spec
  let F := fun i => R ∩ cell (nodes i).val
  have hclosed : ∀ i, IsClosed (F i) := fun i => hR.inter (cell_closed _)
  have hne : ∀ i, (F i).Nonempty := by
    intro i
    have hp : 0 < μ.real (F i) := lt_of_lt_of_le (by positivity) (nodes i).property.2
    by_contra h
    rw [Set.not_nonempty_iff_eq_empty.mp h, measureReal_empty] at hp
    exact lt_irrefl _ hp
  obtain ⟨C, hC⟩ := IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed F
    (fun i => Set.inter_subset_inter_right _ (links i).1) hne
    (hclosed 0).isCompact hclosed
  have hmem := Set.mem_iInter.mp hC
  refine ⟨C, (hmem 0).1, fun i => ?_⟩
  have hstem (j : ℕ) : stem C (depth j) = (nodes j).val := by
    exact (congrArg (stem C) (nodes j).property.1.symm).trans (hmem j).2
  unfold decode
  rw [hstem i, hstem (i+1)]
  exact (links i).2

/-- A stage decides membership from a fixed finite prefix. -/
structure Stage where
  width : ℕ
  accept : Word → Bool

def Stage.region (a : Stage) : Set Tape :=
  {C | a.accept (stem C a.width) = true}

/-- Exact rational mass at a stage, computed by a finite sum. -/
def Stage.weight (a : Stage) (w : Word) : ℚ :=
  let l := max a.width w.length
  ∑ u ∈ descendants w l,
    if a.accept (u.take a.width) then ((2 : ℚ) ^ l)⁻¹ else 0

theorem Stage.closed (a : Stage) : IsClosed a.region := by
  have h : a.region =
      ⋃ u ∈ (descendants [] a.width).filter (fun u => a.accept u), cell u := by
    ext C
    rw [Set.mem_iUnion₂]
    constructor
    · intro hC
      have hlen : (stem C a.width).length = a.width := List.length_ofFn
      refine ⟨stem C a.width, Finset.mem_filter.mpr
        ⟨mem_descendants.mpr ⟨hlen, rfl⟩, hC⟩, ?_⟩
      change stem C (stem C a.width).length = stem C a.width
      rw [hlen]
    · rintro ⟨u, hu, hC⟩
      obtain ⟨hdesc, ha⟩ := Finset.mem_filter.mp hu
      change stem C u.length = u at hC
      rw [(mem_descendants.mp hdesc).1] at hC
      change a.accept (stem C a.width) = true
      rw [hC]
      exact ha
  rw [h]
  exact isClosed_biUnion_finset fun u _ => cell_closed u

theorem Stage.weight_eq (a : Stage)
    (hfair : ∀ w, μ.real (cell w) = ((2 : ℝ) ^ w.length)⁻¹) (w : Word) :
    (a.weight w : ℝ) = μ.real (a.region ∩ cell w) := by
  rw [mass_partition a.closed (le_max_right a.width w.length)]
  unfold Stage.weight
  dsimp only
  rw [Rat.cast_sum]
  refine Finset.sum_congr rfl fun u hu => ?_
  have hlen := (mem_descendants.mp hu).1
  have hprefix (C : Tape) (hC : C ∈ cell u) : stem C a.width = u.take a.width := by
    change stem C u.length = u at hC
    rw [hlen] at hC
    rw [← stem_take C (le_max_left a.width w.length), hC]
  split
  next ha =>
    have hsub : cell u ⊆ a.region := by
      intro C hC
      change a.accept (stem C a.width) = true
      rw [hprefix C hC]
      exact ha
    rw [Set.inter_eq_self_of_subset_right hsub, hfair, hlen, Rat.cast_inv,
      Rat.cast_pow, Rat.cast_ofNat]
  next ha =>
    have he : a.region ∩ cell u = ∅ := by
      apply Set.disjoint_iff_inter_eq_empty.mp
      apply Set.disjoint_left.mpr
      intro C hR hC
      change a.accept (stem C a.width) = true at hR
      rw [hprefix C hC] at hR
      exact ha hR
    rw [he, measureReal_empty, Rat.cast_zero]

/-- From decreasing finite prefix tests of limiting mass at least one half,
construct the rational table used by a fixed decoder. The selected code
passes every test stage. The conclusion is simultaneous over bit indices. -/
theorem code_from_stages (hfair : ∀ w, μ.real (cell w) = ((2 : ℝ) ^ w.length)⁻¹)
    (a : ℕ → Stage) (hdown : Antitone fun j => (a j).region)
    (hhalf : 1 / 2 ≤ μ.real (⋂ j, (a j).region)) (message : Tape) :
    let D := decode (fun j => (a j).weight)
    ∃ C ∈ (⋂ j, (a j).region), ∀ i,
      (∀ s, D C i s = none ∨ D C i s = some (message i)) ∧
        ∃ N, ∀ s ≥ N, D C i s = some (message i) := by
  have hclosed := isClosed_iInter fun j => (a j).closed
  refine code_all (q := fun j => (a j).weight) hfair hclosed hhalf ?_ ?_ message
  · intro w j n hjn
    dsimp only
    rw [(a n).weight_eq hfair, (a j).weight_eq hfair]
    exact measureReal_mono (Set.inter_subset_inter_left _ (hdown hjn))
  · intro w
    have ht := tendsto_measure_iInter_atTop (μ := μ)
      (s := fun j => (a j).region ∩ cell w)
      (fun j => ((a j).closed.inter (cell_closed _)).measurableSet.nullMeasurableSet)
      (fun _ _ hjn => Set.inter_subset_inter_left _ (hdown hjn))
      ⟨0, measure_ne_top _ _⟩
    rw [← Set.iInter_inter] at ht
    simp_rw [Stage.weight_eq _ hfair]
    exact (ENNReal.tendsto_toReal (measure_ne_top _ _)).comp ht

end RandomControl

#print axioms RandomControl.stem_take
#print axioms RandomControl.cell_closed
#print axioms RandomControl.mem_descendants
#print axioms RandomControl.descendants_card
#print axioms RandomControl.cell_subset
#print axioms RandomControl.mass_partition
#print axioms RandomControl.depth_le
#print axioms RandomControl.extend_node
#print axioms RandomControl.code_all
#print axioms RandomControl.Stage.closed
#print axioms RandomControl.Stage.weight_eq
#print axioms RandomControl.code_from_stages
