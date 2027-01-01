import Mathlib.Algebra.BigOperators.Field
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-!
# Moving intervals in a single oracle computation record

The record is an interval with rational endpoints a < b. Stage i
represents the increment from r i to r (i + 1). For a given word, d i
is its share of that increment. Every endpoint is rational.
-/

open MeasureTheory Set Filter Topology

namespace MovingIntervals

/-- A record uses exactly the increments contained in its interior. -/
abbrev selected (r : ℕ → ℚ) (a b : ℚ) (i : ℕ) : Prop :=
  a < r i ∧ r (i + 1) < b

/-- The right endpoint after i stages, starting at the record's left end. -/
def endpoint (r d : ℕ → ℚ) (a b q : ℚ) : ℕ → ℚ
  | 0 => a
  | i + 1 =>
    if selected r a b i then max (endpoint r d a b q i) (r i) + d i / q
    else endpoint r d a b q i

/-- For skipped stages the right endpoint stays fixed and this set is empty. -/
def window (r d : ℕ → ℚ) (a b q : ℚ) (i : ℕ) : Set ℝ :=
  Ioo (↑(max (endpoint r d a b q i) (r i)) : ℝ) (↑(endpoint r d a b q (i + 1)))

variable {r d : ℕ → ℚ} {a b q : ℚ} {α D : ℝ}

/-- If the tail after s is large enough, some enumerated interval
strictly contains α. This includes crossings before the chosen stage s. -/
theorem crossing_of_tail (hq : 0 < q) (ha : (a : ℝ) < α)
    (hα : ∀ v : ℚ, (v : ℝ) ≠ α) (hr : ∀ i, (r i : ℝ) < α)
    {s : ℕ} (hsel : ∀ i ≥ s, selected r a b i)
    (hd : HasSum (fun i => (d (i + s) : ℝ)) D)
    (hD : (q : ℝ) * (α - (r s : ℝ)) < D) :
    ∃ i, selected r a b i ∧ α ∈ window r d a b q i := by
  by_contra hnone
  let L : ℕ → ℝ := fun i => (endpoint r d a b q i : ℝ)
  let A : ℕ → ℝ := fun i => (↑(max (endpoint r d a b q i) (r i)) : ℝ)
  have hL : ∀ i, L i < α := by
    intro i
    induction i with
    | zero => exact ha
    | succ i ih =>
      by_cases h : selected r a b i
      · have hleft : A i < α := by
          dsimp [A]
          rw [Rat.cast_max]
          exact max_lt ih (hr i)
        apply lt_of_le_of_ne _ (hα _)
        exact le_of_not_gt fun hright => hnone ⟨i, h, hleft, hright⟩
      · simpa only [L, endpoint, ite_eq_right h] using ih
  have hA (i : ℕ) : A i < α := by
    dsimp [A]
    rw [Rat.cast_max]
    exact max_lt (hL i) (hr i)
  have hstep (i : ℕ) (hi : s ≤ i) : A i + (d i : ℝ) / q ≤ A (i + 1) := by
    calc
      _ = L (i + 1) := by
        dsimp [A, L]
        rw [endpoint, ite_eq_left (hsel i hi), Rat.cast_add, Rat.cast_div]
      _ ≤ A (i + 1) := by
        dsimp [A, L]
        rw [Rat.cast_max]
        exact le_max_left _ _
  have hsum (n : ℕ) : (r s : ℝ) + (∑ i ∈ Finset.range n, (d (i+s) : ℝ) / q) ≤ A (n+s) := by
    induction n with
    | zero =>
      simp only [Finset.range_zero, Finset.sum_empty, add_zero, zero_add, A, Rat.cast_max]
      exact le_max_right _ _
    | succ n ih =>
      rw [Finset.sum_range_succ, ← add_assoc, Nat.succ_add]
      exact (add_le_add_left ih _).trans (hstep (n+s) (Nat.le_add_left _ _))
  have hupper : (r s : ℝ) + D / q ≤ α :=
    le_of_tendsto ((hd.div_const (q : ℝ)).tendsto_sum_nat.const_add (r s : ℝ))
      (Eventually.of_forall fun n => (hsum n).trans (hA _).le)
  have hpos : (0 : ℝ) < q := by exact_mod_cast hq
  rw [mul_comm] at hD
  exact (not_lt_of_ge (le_sub_iff_add_le'.mpr hupper)) ((lt_div_iff₀ hpos).mpr hD)

/-- The ratio limit needs no effective modulus. One sufficiently late s
simultaneously gives an excess and puts every later increment in the record. -/
theorem crossing_of_ratio {R : ℝ} (hq : 0 < q)
    (ha : (a : ℝ) < α) (hb : α < (b : ℝ))
    (hα : ∀ v : ℚ, (v : ℝ) ≠ α) (hr : ∀ i, (r i : ℝ) < α)
    (hl : Tendsto (fun i => (r i : ℝ)) atTop (𝓝 α))
    (hd : Summable (fun i => (d i : ℝ)))
    (ht : Tendsto (fun s => (∑' i, (d (i + s) : ℝ)) / (α - (r s : ℝ))) atTop (𝓝 R))
    (hR : (q : ℝ) < R) :
    ∃ i, selected r a b i ∧ α ∈ window r d a b q i := by
  obtain ⟨N, hN⟩ := eventually_atTop.mp (hl.eventually_const_lt ha)
  obtain ⟨s, hs, hs'⟩ := ((eventually_ge_atTop N).and (ht.eventually_const_lt hR)).exists
  have hsel (i : ℕ) (hi : s ≤ i) : selected r a b i := by
    constructor
    · exact_mod_cast hN i (hs.trans hi)
    · exact_mod_cast (hr (i+1)).trans hb
  exact crossing_of_tail hq ha hα hr hsel ((summable_nat_add_iff s).2 hd).hasSum
    ((lt_div_iff₀ (sub_pos.mpr (hr s))).mp hs')

/-- A used stage contributes exactly its assigned length even if the
window extends past the record. Skipped stages contribute nothing. -/
theorem window_length (hq : 0 < q) (hd : ∀ i, 0 ≤ d i) (r : ℕ → ℚ) (a b : ℚ) (i : ℕ) :
    volume.real (window r d a b q i) =
      if selected r a b i then (d i : ℝ) / q else 0 := by
  rw [window, Real.volume_real_Ioo, endpoint]
  by_cases h : selected r a b i
  · rw [ite_eq_left h, ite_eq_left h, Rat.cast_add, Rat.cast_div, add_sub_cancel_left, max_eq_left]
    exact_mod_cast div_nonneg (hd i) hq.le
  · rw [ite_eq_right h, ite_eq_right h, max_eq_right]
    rw [sub_nonpos, Rat.cast_max]
    exact le_max_left _ _

variable {τ : Type*} [Fintype τ] {w : τ → ℕ → ℚ}

/-- Clipping r to [a,b] bounds the contribution of every stage.
This counts intervals with multiplicity across words and stages. -/
theorem record_length (hq : 0 < q) (hab : a ≤ b) (hr : Monotone r)
    (hw : ∀ t i, 0 ≤ w t i) (hs : ∀ i, ∑ t, w t i = r (i+1) - r i) :
    Summable (fun i => ∑ t, volume.real (window r (w t) a b q i)) ∧
    (∑' i, ∑ t, volume.real (window r (w t) a b q i)) ≤ ((b : ℝ) - a) / q := by
  let R : ℕ → ℝ := fun i => min (b : ℝ) (max (a : ℝ) (r i : ℝ))
  have hpos : (0 : ℝ) < q := by exact_mod_cast hq
  have hmono : Monotone R := by
    refine monotone_const.min (monotone_const.max ?_)
    intro i j hij
    change (r i : ℝ) ≤ r j
    exact_mod_cast hr hij
  have step (i : ℕ) : (∑ t, volume.real (window r (w t) a b q i)) ≤
      R (i+1) / q - R i / q := by
    simp_rw [fun t => window_length hq (hw t) r a b i]
    rw [Finset.sum_ite_irrel, ← sub_div]
    by_cases h : selected r a b i
    · have lo : (a : ℝ) ≤ r i := by exact_mod_cast h.1.le
      have hi : (r (i+1) : ℝ) ≤ b := by exact_mod_cast h.2.le
      have inc : (r i : ℝ) ≤ r (i+1) := by exact_mod_cast hr (Nat.le_succ i)
      rw [ite_eq_left h, ← Finset.sum_div]
      dsimp [R]
      rw [max_eq_right (lo.trans inc), max_eq_right lo, min_eq_right hi,
        min_eq_right (inc.trans hi)]
      exact le_of_eq (congrArg (fun v : ℝ => v / q) (by exact_mod_cast hs i))
    · rw [ite_eq_right h, Finset.sum_const_zero]
      exact div_nonneg (sub_nonneg.mpr (hmono (Nat.le_succ _))) hpos.le
  have hbound (n : ℕ) :
      (∑ i ∈ Finset.range n, ∑ t, volume.real (window r (w t) a b q i)) ≤
        ((b : ℝ) - a) / q := by
    refine (Finset.sum_le_sum (fun i _ => step i)).trans ?_
    rw [Finset.sum_range_sub (fun i => R i / q), ← sub_div]
    apply div_le_div_of_nonneg_right _ hpos.le
    exact sub_le_sub (min_le_left _ _) (le_min (by exact_mod_cast hab) (le_max_left _ _))
  have hnonneg (i : ℕ) : 0 ≤ ∑ t, volume.real (window r (w t) a b q i) :=
    Finset.sum_nonneg fun _ _ => ENNReal.toReal_nonneg
  exact ⟨summable_of_sum_range_le hnonneg hbound, Real.tsum_le_of_sum_range_le hnonneg hbound⟩

#print axioms MovingIntervals.crossing_of_tail
#print axioms MovingIntervals.crossing_of_ratio
#print axioms MovingIntervals.window_length
#print axioms MovingIntervals.record_length

end MovingIntervals
