import MovingData
import Mathlib.MeasureTheory.Measure.Real

/-!
# Simultaneous detections from bounded lists

A list of labels may change at each stage. An open set of detections for a
label may overshoot its original support. More than k distinct detections
force at least one overshoot if the stage lists have size at most k.
-/

open MeasureTheory Set MovingHit
open scoped ENNReal Function
noncomputable section
namespace HeavyList

variable {Ω U : Type*} [Fintype U]

open scoped Classical in
def labels (V : U → Set Ω) (x : Ω) : Finset U :=
  Finset.univ.filter fun u => x ∈ V u

theorem mem_labels {V : U → Set Ω} {x : Ω} {u : U} : u ∈ labels V x ↔ x ∈ V u := by
  simp [labels]

def excess (V : U → Set Ω) (k : ℕ) : Set Ω := {x | k < (labels V x).card}

theorem open_excess [TopologicalSpace Ω] {E : U → Set Ω} {k : ℕ}
    (ho : ∀ u, IsOpen (E u)) : IsOpen (excess E k) := by
  apply isOpen_iff_forall_mem_open.mpr
  intro x hx
  refine ⟨⋂ u ∈ labels E x, E u, ?_, isOpen_biInter_finset fun u _ => ho u,
    mem_iInter₂.mpr fun _ hu => mem_labels.mp hu⟩
  intro y hy
  have hs : labels E x ⊆ labels E y := fun u hu => mem_labels.mpr (mem_iInter₂.mp hy u hu)
  exact lt_of_lt_of_le hx (Finset.card_le_card hs)

theorem excess_subset {V E : U → Set Ω} {k : ℕ}
    (hc : ∀ x, (labels V x).card ≤ k) :
    excess E k ⊆ ⋃ u, E u \ V u := by
  intro x hx
  by_contra hm
  have hs : labels E x ⊆ labels V x := by
    intro u hu
    apply mem_labels.mpr
    by_contra hv
    exact hm (mem_iUnion.mpr ⟨u, mem_labels.mp hu, hv⟩)
  exact (not_lt.mpr ((Finset.card_le_card hs).trans (hc x))) hx

theorem excess_bound [TopologicalSpace Ω] [MeasurableSpace Ω] {μ : Measure Ω}
    {ε : ℝ} {V E : U → Set Ω} {k : ℕ}
    (ho : ∀ u, IsOpen (E u))
    (hcost : ∀ u, μ (E u \ V u) ≤ ENNReal.ofReal (2*ε) * μ (V u))
    (hc : ∀ x, (labels V x).card ≤ k) (hs : ∑ u, μ (V u) ≤ (k : ℝ≥0∞)) :
    IsOpen (excess E k) ∧ μ (excess E k) ≤ ENNReal.ofReal (2*ε) * k := by
  refine ⟨open_excess ho, ?_⟩
  refine (measure_mono (excess_subset hc)).trans ((measure_iUnion_fintype_le _ _).trans ?_)
  refine (Finset.sum_le_sum (fun u _ => hcost u)).trans ?_
  rw [← Finset.mul_sum]
  exact mul_le_mul_of_nonneg_left hs zero_le

#print axioms mem_labels
#print axioms open_excess
#print axioms excess_subset
#print axioms excess_bound

variable {r : ℕ → ℚ} {active : ℕ → Prop}

def stage (r : ℕ → ℚ) (i : ℕ) := Ico (r i : ℝ) (r (i+1))

theorem stage_disjoint (hr : Monotone r) : Pairwise (Disjoint on stage r) := by
  have hu {i j : ℕ} (h : i < j) : Disjoint (stage r i) (stage r j) := by
    refine disjoint_left.mpr ?_
    intro x hx hy
    have hle : (r (i+1) : ℝ) ≤ r j := Rat.cast_le.mpr (hr h)
    exact hx.2.not_ge (hle.trans hy.1)
  exact fun i j hij => (lt_or_gt_of_ne hij).elim hu fun h => (hu h).symm

theorem duration (hr : Monotone r) (hlo : ∀ i, 0 ≤ r i) (hhi : ∀ i, r i ≤ 1) :
    (∑' i, volume (stage r i)) ≤ 1 := by
  have hs : (⋃ i, stage r i) ⊆ Ico (0 : ℝ) 1 := by
    refine iUnion_subset fun i => Ico_subset_Ico ?_ ?_
    · exact_mod_cast hlo i
    · exact_mod_cast hhi (i+1)
  rw [← measure_iUnion (stage_disjoint hr) (fun _ => measurableSet_Ico)]
  simpa using (measure_mono (μ := volume) hs)

theorem volume_eq [DecidablePred active] (hr : Monotone r) :
    volume (V r active) = ∑' i, if active i then volume (stage r i) else 0 := by
  let J (i : ℕ) := ⋃ (_ : active i), stage r i
  have hsub (i : ℕ) : J i ⊆ stage r i := iUnion_subset fun _ => Subset.rfl
  have hd : Pairwise (Disjoint on J) :=
    fun i j hij => (stage_disjoint hr hij).mono (hsub i) (hsub j)
  have hm (i : ℕ) : MeasurableSet (J i) := MeasurableSet.iUnion fun _ => measurableSet_Ico
  change volume (⋃ i, J i) = _
  rw [measure_iUnion hd hm]
  apply tsum_congr
  intro i
  by_cases h : active i <;> simp [J,h]

theorem volume_V [DecidablePred active] (hr : Monotone r)
    (hlo : ∀ i, 0 ≤ r i) (hhi : ∀ i, r i ≤ 1) :
    HasSum (fun i => (gain r active i : ℝ)) (volume.real (V r active)) := by
  let f (i : ℕ) := if active i then volume (stage r i) else 0
  have hb (i : ℕ) : f i ≤ volume (stage r i) := by
    unfold f
    split <;> simp
  have hs : (∑' i, f i) ≠ ∞ :=
    ne_of_lt (((ENNReal.tsum_le_tsum hb).trans (duration hr hlo hhi)).trans_lt ENNReal.one_lt_top)
  have hfin (i : ℕ) : f i ≠ ∞ :=
    ne_of_lt ((hb i).trans_lt (by simp [stage, Real.volume_Ico]))
  have heq : (fun i => (gain r active i : ℝ)) = fun i => (f i).toReal := by
    funext i
    by_cases h : active i
    · have hn : (r i : ℝ) ≤ r (i+1) := Rat.cast_le.mpr (hr (Nat.le_succ i))
      simp [gain,f,h,stage,Real.volume_Ico,ENNReal.toReal_ofReal (sub_nonneg.mpr hn)]
    · simp [gain,f,h]
  rw [heq, measureReal_def, volume_eq hr]
  rw [ENNReal.tsum_toReal_eq hfin]
  exact ENNReal.hasSum_toReal hs

theorem list_bound [DecidableEq U] {L : ℕ → Finset U} {k : ℕ}
    (hr : Monotone r) (hlo : ∀ i, 0 ≤ r i) (hhi : ∀ i, r i ≤ 1)
    (hc : ∀ s, (L s).card ≤ k) :
    (∀ x, (labels (fun u => V r (fun i => u ∈ L i)) x).card ≤ k) ∧
    (∑ u, volume (V r (fun i => u ∈ L i))) ≤ (k : ℝ≥0∞) := by
  constructor
  · intro x
    let A := labels (fun u => V r (fun i => u ∈ L i)) x
    have hmem {u : U} (h : u ∈ A) : ∃ i, u ∈ L i ∧ x ∈ stage r i :=
      by
        have h' : x ∈ V r (fun i => u ∈ L i) :=
          (mem_labels (V := fun v => V r (fun i => v ∈ L i)) (x := x) (u := u)).mp h
        unfold V at h'
        obtain ⟨i,hui,hx⟩ := mem_iUnion₂.mp h'
        exact ⟨i,hui,hx⟩
    by_cases ha : A.Nonempty
    · obtain ⟨u,hu⟩ := ha
      obtain ⟨i,_,hi⟩ := hmem hu
      have hsub : A ⊆ L i := by
        intro v hv
        obtain ⟨j,hj,hx⟩ := hmem hv
        have he : i = j := by
          by_contra hne
          exact disjoint_left.mp (stage_disjoint hr hne) hi hx
        exact he.symm ▸ hj
      exact (Finset.card_le_card hsub).trans (hc i)
    · change A.card ≤ _
      simp [Finset.not_nonempty_iff_eq_empty.mp ha]
  · have heq (u : U) : volume (V r (fun i => u ∈ L i)) =
        ∑' i, if u ∈ L i then volume (stage r i) else 0 :=
      volume_eq (active := fun i => u ∈ L i) hr
    simp_rw [heq]
    have ht : (∑' u : U, ∑' i, if u ∈ L i then volume (stage r i) else 0) =
        ∑ u : U, ∑' i, if u ∈ L i then volume (stage r i) else 0 := tsum_fintype _
    rw [← ht, ENNReal.tsum_comm]
    have hi (i : ℕ) : (∑' u, if u ∈ L i then volume (stage r i) else 0) ≤
        (k : ℝ≥0∞) * volume (stage r i) := by
      rw [tsum_fintype, Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const, nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (hc i)) zero_le
    refine (ENNReal.tsum_le_tsum hi).trans ?_
    rw [ENNReal.tsum_mul_left]
    exact mul_le_of_le_one_right zero_le (duration hr hlo hhi)

#print axioms stage_disjoint
#print axioms duration
#print axioms volume_eq
#print axioms volume_V
#print axioms list_bound

end HeavyList
end
