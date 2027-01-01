import MovingData
import Crossing

/-!
# A moving interval test for one label

The occupied set is covered up to endpoints. A single overweight tail
places the target in the open cover. The excess over the occupied set
costs at most twice the tolerance times the occupied measure.
-/

open MeasureTheory MovingIntervals Set Filter Topology
open scoped ENNReal
noncomputable section

namespace MovingHit

/-- A single record on (-1,2) includes every normalized increment. -/
def E (r : ℕ → ℚ) (active : ℕ → Prop) [DecidablePred active] (ε : ℚ) : Set ℝ :=
  ⋃ i, window r (gain r active) (-1) 2 (1-ε) i

theorem open_E (r : ℕ → ℚ) (active : ℕ → Prop) [DecidablePred active] (ε : ℚ) :
    IsOpen (E r active ε) :=
  isOpen_iUnion fun _ => isOpen_Ioo

variable {r : ℕ → ℚ} {active : ℕ → Prop} [DecidablePred active] {ε : ℚ}

theorem all_selected (hlo : ∀ i, 0 ≤ r i) (hhi : ∀ i, r i ≤ 1) (i : ℕ) :
    selected r (-1) 2 i := by
  exact ⟨lt_of_lt_of_le (by norm_num) (hlo i), lt_of_le_of_lt (hhi _) (by norm_num)⟩

/-- No convergence modulus or ratio limit is needed for a hit. -/
theorem hit {α D : ℝ} {j : ℕ}
    (hlo : ∀ i, 0 ≤ r i) (hhi : ∀ i, r i ≤ 1) (he : ε ≤ 1/2)
    (hα : ∀ v : ℚ, (v : ℝ) ≠ α) (hr : ∀ i, (r i : ℝ) < α)
    (hd : HasSum (fun i => (gain r active (i+j) : ℝ)) D)
    (hD : (1-(ε : ℝ)) * (α - (r j : ℝ)) < D) : α ∈ E r active ε := by
  have ha : ((-1 : ℚ) : ℝ) < α := lt_trans (Rat.cast_lt.mpr (all_selected hlo hhi 0).1) (hr 0)
  have hq : 0 < 1 - ε := sub_pos.mpr (he.trans_lt (by norm_num))
  rw [← Rat.cast_one (α := ℝ), ← Rat.cast_sub] at hD
  obtain ⟨i,_,hi⟩ := crossing_of_tail hq ha hα hr (s := j)
    (fun n _ => all_selected hlo hhi n) hd hD
  exact mem_iUnion.mpr ⟨i,hi⟩

/-- At an interior point of an occupied increment, the current or an
earlier window has passed the point. Only rational endpoints can be missed. -/
theorem covers (hr : Monotone r) (hlo : ∀ i, 0 ≤ r i) (hhi : ∀ i, r i ≤ 1)
    (he0 : 0 < ε) (he : ε ≤ 1/2) {t : ℝ}
    (ht : ∀ v : ℚ, (v : ℝ) ≠ t) (hv : t ∈ V r active) : t ∈ E r active ε := by
  obtain ⟨i,hi,ht₁,ht₂⟩ := mem_iUnion₂.mp hv
  have ht' : (r i : ℝ) < t := lt_of_le_of_ne ht₁ (ht _)
  let L := endpoint r (gain r active) (-1) 2 (1-ε)
  by_contra hx
  have hleft : ∀ m ≤ i+1, (L m : ℝ) < t := by
    intro m
    induction m with
    | zero =>
      intro _
      exact (Rat.cast_lt.mpr (all_selected hlo hhi i).1).trans ht'
    | succ m ih =>
      intro hm
      have hrm : (r m : ℝ) < t := by
        have hmono : r m ≤ r i := by
          exact hr (Nat.le_of_succ_le_succ hm)
        exact (Rat.cast_le.mpr hmono).trans_lt ht'
      have hle : (↑(max (L m) (r m)) : ℝ) < t := by
        rw [Rat.cast_max]
        exact max_lt (ih (Nat.le_of_succ_le hm)) hrm
      apply lt_of_le_of_ne _ (ht _)
      exact le_of_not_gt fun hgt => hx (mem_iUnion.mpr ⟨m, hle, hgt⟩)
  have hend : r (i+1) ≤ L (i+1) := by
    change r (i+1) ≤ endpoint r (gain r active) (-1) 2 (1-ε) (i+1)
    rw [endpoint, ite_eq_left (all_selected hlo hhi i), gain, ite_eq_left hi]
    have hq : 0 < 1 - ε := sub_pos.mpr (he.trans_lt (by norm_num))
    have hd : 0 ≤ r (i+1) - r i := sub_nonneg.mpr (Rat.cast_le.mp (ht'.trans ht₂).le)
    have hl := le_div_self hd hq (sub_le_self (1 : ℚ) he0.le)
    apply le_trans _ (add_le_add (le_max_right _ _) hl)
    rw [add_sub_cancel]
  exact (not_lt_of_ge (Rat.cast_le.mpr hend)) ((hleft _ le_rfl).trans ht₂)

theorem growth (hr : Monotone r) (hlo : ∀ i, 0 ≤ r i) (hhi : ∀ i, r i ≤ 1)
    (he : ε ≤ 1/2)
    (hv : HasSum (fun i => (gain r active i : ℝ)) (volume.real (V r active))) :
    volume (E r active ε) ≤ ENNReal.ofReal (volume.real (V r active) / (1-(ε : ℝ))) := by
  have hq : 0 < 1 - ε := sub_pos.mpr (he.trans_lt (by norm_num))
  have hqr : (0 : ℝ) < 1 - (ε : ℝ) := by exact_mod_cast hq
  have hd (i : ℕ) : 0 ≤ gain r active i := by
    unfold gain
    split
    · exact sub_nonneg.mpr (hr (Nat.le_succ i))
    · exact le_rfl
  have hnn (i : ℕ) : 0 ≤ (gain r active i : ℝ) / (1 - (ε : ℝ)) :=
    div_nonneg (Rat.cast_nonneg.mpr (hd i)) hqr.le
  have hh := hv.div_const (1 - (ε : ℝ))
  refine (measure_iUnion_le _).trans ?_
  rw [← hh.tsum_eq, ENNReal.ofReal_tsum_of_nonneg hnn hh.summable]
  apply ENNReal.tsum_le_tsum
  intro i
  have hlen := window_length hq hd r (-1) 2 i
  rw [ite_eq_left (all_selected hlo hhi i), Rat.cast_sub, Rat.cast_one] at hlen
  rw [← hlen, Measure.real, ENNReal.ofReal_toReal]
  exact measure_Ioo_lt_top.ne

theorem excess (hr : Monotone r) (hlo : ∀ i, 0 ≤ r i) (hhi : ∀ i, r i ≤ 1)
    (he0 : 0 < ε) (he : ε ≤ 1/2)
    (hv : HasSum (fun i => (gain r active i : ℝ)) (volume.real (V r active))) :
    volume (E r active ε \ V r active) ≤ ENNReal.ofReal (2 * (ε : ℝ)) * volume (V r active) := by
  have hm : MeasurableSet (V r active) :=
    MeasurableSet.iUnion fun _ => MeasurableSet.iUnion fun _ => measurableSet_Ico
  have hfin : volume (V r active) ≠ ∞ := by
    refine ne_of_lt (lt_of_le_of_lt (measure_mono ?_) (measure_Icc_lt_top (a := (0 : ℝ)) (b := 1)))
    intro x hx
    obtain ⟨i,_,hl,hh⟩ := mem_iUnion₂.mp hx
    exact ⟨le_trans (by exact_mod_cast hlo i) hl, hh.le.trans (by exact_mod_cast hhi (i+1))⟩
  have heq : volume (E r active ε ∩ V r active) = volume (V r active) := by
    apply le_antisymm (measure_mono inter_subset_right)
    apply measure_mono_ae
    apply ae_iff.mpr
    apply measure_mono_null _ ((countable_range (fun q : ℚ => (q : ℝ))).measure_zero volume)
    intro t ht
    by_contra hn
    have hne : ∀ v : ℚ, (v : ℝ) ≠ t := fun v h => hn ⟨v,h⟩
    exact ht (fun h => ⟨covers hr hlo hhi he0 he hne h,h⟩)
  have he0' : 0 < (ε : ℝ) := by exact_mod_cast he0
  have he' : (ε : ℝ) ≤ 1/2 := by simpa using (Rat.cast_le (K := ℝ)).mpr he
  have hbound : ∀ v : ℝ, 0 ≤ v → v / (1 - (ε : ℝ)) ≤ 2 * ε * v + v := by
    intro v hv'
    apply (div_le_iff₀ (by linarith : 0 < 1 - (ε : ℝ))).mpr
    nlinarith only [mul_nonneg (mul_nonneg he0'.le hv') (by linarith : 0 ≤ 1 - 2*(ε : ℝ))]
  apply ENNReal.le_of_add_le_add_right hfin
  calc
    _ = volume (E r active ε) := by rw [← heq, measure_sdiff_add_inter _ hm]
    _ ≤ ENNReal.ofReal (volume.real (V r active) / (1 - (ε : ℝ))) :=
      growth hr hlo hhi he hv
    _ ≤ ENNReal.ofReal (2 * ε * volume.real (V r active) + volume.real (V r active)) :=
      ENNReal.ofReal_le_ofReal (hbound _ ENNReal.toReal_nonneg)
    _ = _ := by
      have hz : 0 ≤ volume.real (V r active) := ENNReal.toReal_nonneg
      rw [ENNReal.ofReal_add (by positivity) hz, ENNReal.ofReal_mul (by positivity),
        Measure.real, ENNReal.ofReal_toReal hfin]

#print axioms open_E
#print axioms all_selected
#print axioms hit
#print axioms covers
#print axioms growth
#print axioms excess
end MovingHit
