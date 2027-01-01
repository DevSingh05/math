import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Topology.Algebra.InfiniteSum.ENNReal
import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.Data.List.OfFn

/-!
# A single decreasing limit for prefix-deficiency tails

K assigns a natural number to each finite binary word. Only Kraft's
bound is needed for the normalized sums. For the application take K
to be optimal prefix-free complexity relative to the fixed oracle.
The identification with an atom uses the separate allocation argument.
-/

open Filter Topology
open scoped ENNReal

namespace KTail

noncomputable section

abbrev Word := List Bool
abbrev Tape := ℕ → Bool

def stem (x : Tape) (j : ℕ) : Word :=
  List.ofFn fun i : Fin j => x i

def decay (d : ℕ) : ℝ≥0∞ := (1 / 2 : ℝ≥0∞)^d

def defect (K : Word → ℕ) (w : Word) : ℕ :=
  (Finset.range (w.length + 1)).sup fun i => i - K (w.take i)

def Kraft (K : Word → ℕ) : Prop := (∑' w, decay (K w)) ≤ 1

def weight (K : Word → ℕ) (n : ℕ) (w : Word) : ℝ≥0∞ :=
  if n ≤ w.length then decay (K w) else 0

def tail (K : Word → ℕ) (n : ℕ) : ℝ≥0∞ := ∑' w, weight K n w

def share (K : Word → ℕ) (x : Tape) (j n : ℕ) (w : Word) : ℝ≥0∞ :=
  if w.take j = stem x j then weight K n w / tail K n else 0

/-- Fraction of the whole n-tail coming from extensions with all prefix
deficiencies at most d. -/
def good (K : Word → ℕ) (x : Tape) (d j n : ℕ) : ℝ≥0∞ :=
  ∑' w, if defect K w ≤ d then share K x j n w else 0

/-- Fraction weighted by the exponential penalty for maximal deficiency. -/
def score (K : Word → ℕ) (x : Tape) (j n : ℕ) : ℝ≥0∞ :=
  ∑' w, decay (defect K w) * share K x j n w

def envelope (K : Word → ℕ) (x : Tape) (j : ℕ) : ℝ≥0∞ :=
  ⨆ n : ℕ, ⨆ (_ : j ≤ n), score K x j n

def value (K : Word → ℕ) (x : Tape) : ℝ≥0∞ :=
  ⨅ j : ℕ, envelope K x j

variable {K : Word → ℕ} {x : Tape} {i j n d : ℕ}

theorem decay_pos (d : ℕ) : 0 < decay d :=
  pos_iff_ne_zero.mpr (pow_ne_zero d (ENNReal.half_pos one_ne_zero).ne')

theorem decay_anti : Antitone decay := fun _ _ h =>
  pow_le_pow_of_le_one zero_le (ENNReal.half_lt_self one_ne_zero ENNReal.one_ne_top).le h

theorem decay_zero : Tendsto decay atTop (𝓝 0) :=
  ENNReal.tendsto_pow_atTop_nhds_zero_of_lt_one
    (ENNReal.half_lt_self one_ne_zero ENNReal.one_ne_top)

theorem stem_take (x : Tape) (h : i ≤ j) :
    (stem x j).take i = stem x i := by
  apply List.ext_getElem
  · simp [stem, Nat.min_eq_left h]
  intro k _ _
  simp [stem]

theorem shorter {w : Word} (h : i ≤ j) (hp : w.take j = stem x j) :
    w.take i = stem x i := by
  rw [← stem_take x h, ← hp, List.take_take, Nat.min_eq_left h]

/-- Any good extension already bounds the complexity deficiency at j. -/
theorem bounded_defect {w : Word} (hp : w.take j = stem x j)
    (hd : defect K w ≤ d) : j ≤ K (stem x j) + d := by
  have hlen := congrArg List.length hp
  simp only [List.length_take, stem, List.length_ofFn] at hlen
  have hj : j ∈ Finset.range (w.length + 1) := Finset.mem_range.mpr (by omega)
  have h : j - K (w.take j) ≤ defect K w := Finset.le_sup
    (f := fun i => i - K (w.take i)) hj
  rw [hp] at h
  omega

theorem tail_pos (K : Word → ℕ) (n : ℕ) : 0 < tail K n := by
  let w := List.replicate n false
  have hp : 0 < weight K n w := by simp [weight, w, decay_pos]
  exact hp.trans_le (ENNReal.le_tsum w)

theorem tail_le_one (hK : Kraft K) (n : ℕ) : tail K n ≤ 1 := by
  apply le_trans _ hK
  exact ENNReal.tsum_le_tsum fun _ => by unfold weight; split <;> simp

theorem share_le_one (hK : Kraft K) (x : Tape) (j n : ℕ) :
    (∑' w, share K x j n w) ≤ 1 := by
  have ht : tail K n ≠ ∞ := ne_top_of_le_ne_top ENNReal.one_ne_top (tail_le_one hK n)
  calc
    _ ≤ ∑' w, (tail K n)⁻¹ * weight K n w := ENNReal.tsum_le_tsum fun _ => by
      unfold share
      split <;> simp [ENNReal.div_eq_inv_mul]
    _ = 1 := by
      rw [ENNReal.tsum_mul_left]
      exact ENNReal.inv_mul_cancel (tail_pos K n).ne' ht

theorem share_anti (K : Word → ℕ) (x : Tape) (h : i ≤ j) (n : ℕ) (w : Word) :
    share K x j n w ≤ share K x i n w := by
  unfold share
  split_ifs with hj hi
  · exact le_rfl
  · exact (hi (shorter h hj)).elim
  · exact zero_le
  · exact zero_le

theorem good_anti (K : Word → ℕ) (x : Tape) (h : i ≤ j) (d n : ℕ) :
    good K x d j n ≤ good K x d i n := by
  apply ENNReal.tsum_le_tsum
  intro w
  split_ifs
  · exact share_anti K x h n w
  · exact le_rfl

theorem score_anti (K : Word → ℕ) (x : Tape) (h : i ≤ j) (n : ℕ) :
    score K x j n ≤ score K x i n :=
  ENNReal.tsum_le_tsum fun w =>
    mul_le_mul_of_nonneg_left (share_anti K x h n w) zero_le

theorem score_le_one (hK : Kraft K) (x : Tape) (j n : ℕ) :
    score K x j n ≤ 1 := by
  apply le_trans _ (share_le_one hK x j n)
  apply ENNReal.tsum_le_tsum
  intro w
  exact mul_le_of_le_one_left zero_le
    (by simpa only [decay, pow_zero] using decay_anti (Nat.zero_le (defect K w)))

theorem envelope_le_one (hK : Kraft K) (x : Tape) (j : ℕ) :
    envelope K x j ≤ 1 := iSup_le fun n => iSup_le fun _ => score_le_one hK x j n

theorem score_le_envelope (K : Word → ℕ) (x : Tape) (h : j ≤ n) :
    score K x j n ≤ envelope K x j := le_iSup₂_of_le n h le_rfl

theorem envelope_anti (K : Word → ℕ) (x : Tape) : Antitone (envelope K x) :=
  fun _ _ h => iSup_le fun n => iSup_le fun hn =>
    (score_anti K x h n).trans (score_le_envelope K x (h.trans hn))

theorem decreasing_limit (K : Word → ℕ) (x : Tape) :
    Tendsto (envelope K x) atTop (𝓝 (value K x)) :=
  tendsto_atTop_iInf (envelope_anti K x)


theorem score_lower (K : Word → ℕ) (x : Tape) (d j n : ℕ) :
    decay d * good K x d j n ≤ score K x j n := by
  unfold good
  rw [← ENNReal.tsum_mul_left]
  apply ENNReal.tsum_le_tsum
  intro w
  split_ifs with hd
  · exact mul_le_mul_of_nonneg_right (decay_anti hd) zero_le
  · simp

theorem score_upper (hK : Kraft K) (x : Tape) (d j n : ℕ) :
    score K x j n ≤ good K x d j n + decay (d+1) := by
  calc
    _ ≤ ∑' w, ((if defect K w ≤ d then share K x j n w else 0) +
        decay (d+1) * share K x j n w) := by
      apply ENNReal.tsum_le_tsum
      intro w
      split_ifs with hd
      · have h : decay (defect K w) ≤ 1 := by
          simpa only [decay, pow_zero] using decay_anti (Nat.zero_le (defect K w))
        exact (mul_le_of_le_one_left zero_le h).trans le_self_add
      · rw [zero_add]
        exact mul_le_mul_of_nonneg_right (decay_anti (by omega)) zero_le
    _ ≤ _ := by
      rw [ENNReal.tsum_add, ENNReal.tsum_mul_left]
      exact add_le_add le_rfl (mul_le_of_le_one_right zero_le (share_le_one hK x j n))

/-- A positive limit is equivalent to one fixed deficiency cutoff and
one positive conditional fraction recurring at every prefix. -/
theorem positive_iff (hK : Kraft K) (x : Tape) :
    0 < value K x ↔ ∃ (d : ℕ) (ε : ℝ≥0∞), 0 < ε ∧
      ∀ j, ∃ n ≥ j, ε ≤ good K x d j n := by
  constructor
  · intro hv
    have ht : Tendsto (fun d => decay d + decay d) atTop (𝓝 0) := by
      simpa only [add_zero] using decay_zero.add decay_zero
    obtain ⟨d, hd⟩ := (ht.eventually_lt_const hv).exists
    refine ⟨d, decay d, decay_pos d, ?_⟩
    intro j
    have h : decay d + decay d < envelope K x j :=
      hd.trans_le (iInf_le (envelope K x) j)
    obtain ⟨n, hj, hn⟩ := by
      simpa only [envelope, lt_iSup_iff] using h
    refine ⟨n, hj, le_of_not_gt fun he => hn.not_ge ?_⟩
    exact (score_upper hK x d j n).trans
      (add_le_add he.le (decay_anti (Nat.le_succ _)))
  · rintro ⟨d, ε, he, h⟩
    refine (ENNReal.mul_pos (decay_pos d).ne' he.ne').trans_le (le_iInf fun j => ?_)
    obtain ⟨n, hj, hn⟩ := h j
    exact (mul_le_mul_of_nonneg_left hn zero_le).trans
      ((score_lower K x d j n).trans (score_le_envelope K x hj))

/-- Any desired lower bound N on the tested tail length is allowed.
Bounded deficiency along the infinite path is forced by positivity. -/
theorem positive_iff_deep (hK : Kraft K) (x : Tape) :
    0 < value K x ↔ ∃ (d : ℕ) (ε : ℝ≥0∞), 0 < ε ∧
      (∀ j, j ≤ K (stem x j) + d) ∧
      ∀ j N, ∃ n ≥ N, ε ≤ good K x d j n := by
  rw [positive_iff hK x]
  constructor
  · rintro ⟨d, ε, he, h⟩
    refine ⟨d, ε, he, ?_, ?_⟩
    · intro j
      obtain ⟨n, _, hn⟩ := h j
      by_contra hbad
      have hzero : good K x d j n = 0 := by
        apply ENNReal.tsum_eq_zero.mpr
        intro w
        unfold share
        split_ifs with h1 h2
        · exact (hbad (bounded_defect h2 h1)).elim
        all_goals rfl
      exact he.not_ge (hn.trans_eq hzero)
    · intro j N
      obtain ⟨n, hn, he'⟩ := h (max j N)
      exact ⟨n, (le_max_right _ _).trans hn,
        he'.trans (good_anti K x (le_max_left j N) d n)⟩
  · rintro ⟨d, ε, he, _, h⟩
    exact ⟨d, ε, he, fun j => h j j⟩

/-- Numerator-over-tail form using the actual prefix complexity weights. -/
theorem score_formula (K : Word → ℕ) (x : Tape) (j n : ℕ) :
    score K x j n =
    (∑' w : Word, if n ≤ w.length ∧ w.take j = stem x j then
      decay (defect K w) * decay (K w) else 0) / tail K n := by
  rw [ENNReal.div_eq_inv_mul, ← ENNReal.tsum_mul_left]
  apply tsum_congr
  intro w
  by_cases hl : n ≤ w.length <;> by_cases hp : w.take j = stem x j <;>
    simp [share, weight, hl, hp, ENNReal.div_eq_inv_mul, mul_left_comm]

theorem good_formula (K : Word → ℕ) (x : Tape) (d j n : ℕ) :
    good K x d j n =
    (∑' w : Word, if n ≤ w.length ∧ w.take j = stem x j ∧ defect K w ≤ d then
      decay (K w) else 0) / tail K n := by
  rw [ENNReal.div_eq_inv_mul, ← ENNReal.tsum_mul_left]
  apply tsum_congr
  intro w
  by_cases hl : n ≤ w.length <;> by_cases hp : w.take j = stem x j <;>
    by_cases hd : defect K w ≤ d <;> simp [share, weight, hl, hp, hd, ENNReal.div_eq_inv_mul]

theorem value_le_one (hK : Kraft K) (x : Tape) : value K x ≤ 1 :=
  (iInf_le (envelope K x) 0).trans (envelope_le_one hK x 0)

end

end KTail

#print axioms KTail.decay_pos
#print axioms KTail.decay_anti
#print axioms KTail.decay_zero
#print axioms KTail.stem_take
#print axioms KTail.shorter
#print axioms KTail.bounded_defect
#print axioms KTail.tail_pos
#print axioms KTail.tail_le_one
#print axioms KTail.share_le_one
#print axioms KTail.share_anti
#print axioms KTail.good_anti
#print axioms KTail.score_anti
#print axioms KTail.score_le_one
#print axioms KTail.envelope_le_one
#print axioms KTail.score_le_envelope
#print axioms KTail.envelope_anti
#print axioms KTail.decreasing_limit
#print axioms KTail.score_lower
#print axioms KTail.score_upper
#print axioms KTail.positive_iff
#print axioms KTail.positive_iff_deep
#print axioms KTail.score_formula
#print axioms KTail.good_formula
#print axioms KTail.value_le_one
