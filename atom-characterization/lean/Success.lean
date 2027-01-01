import Realization
import Mathlib.MeasureTheory.Measure.Continuity

/-!
# Allocating a forecast which is only right with positive tail weight

The words need not converge on any individual bit. The key requirement is
one positive p which works for every prefix, with the cutoff allowed to
depend on the prefix. Only the mass of stages making the correct forecast
enters the lower bound.
-/

open MeasureTheory Set Filter Topology PiNat Realization
open scoped ENNReal Function
noncomputable section
namespace Forecast

def agrees (s : Data) (x : Bits) (l i : ℕ) : ℝ :=
  (cylinder x l).indicator (fun _ => s.d i) (s.steps i)

def success (s : Data) (x : Bits) (β p : ℝ) :=
  ∀ l : ℕ, ∀ᶠ n : ℕ in atTop,
    p * (β - ∑ i ∈ Finset.range n, s.d i) ≤ ∑' i, agrees s x l (i+n)

variable {μ : Measure Bits} [IsProbabilityMeasure μ] {s : Data} {x : Bits} {β p : ℝ}

theorem capture (hf : CylinderSplit.Fair μ)
    (hd : HasSum s.d β) (hb : β ≤ 1) {k : ℕ}
    (hx : x ∉ test μ s k) (l : ℕ) :
    ∀ᶠ i in atTop, s.steps i ∈ cylinder x l →
      stream μ s k i ⊆ cylinder x l := by
  have hpos : 0 < μ.real (cylinder x l) := by rw [hf]; positivity
  have ht := (hd.mul_left (scale k)).summable.tendsto_atTop_zero.eventually
    (gt_mem_nhds (half_pos hpos))
  filter_upwards [eventually_ge_atTop l,ht] with i hi hsmall hy
  have heq := mem_cylinder_iff_eq.mp hy
  have he : Prefix.eligible μ (Prefix.prior (stream μ s k) i)
      (fun j => scale k * s.d j) s.steps i l := by
    rw [Prefix.eligible, heq]
    exact ⟨by linarith only [hsmall], le_of_not_gt fun h => hx ⟨l,i,h⟩⟩
  intro z hz
  have hmem := ((stream_spec hf hd hb k i).2.1 hz).1
  exact heq.subset (cylinder_anti (s.steps i) (Prefix.depth_max hi he) hmem)

/-- Replacing an arbitrary sequence of sets by the subfamily on the
correct stages gives the weighted lower bound without interchanging limits. -/
theorem eventual_bound (hf : CylinderSplit.Fair μ) (hd : HasSum s.d β) (hb : β ≤ 1)
    (hp : ∀ n, 0 < β - ∑ i ∈ Finset.range n, s.d i)
    {k : ℕ} (hx : x ∉ test μ s k) (hw : success s x β p) (l : ℕ) :
    ∀ᶠ n : ℕ in atTop, scale k * p ≤ ratio μ s β k (cylinder x l) n := by
  classical
  let V := stream μ s k
  let W (i : ℕ) := if s.steps i ∈ cylinder x l then V i else ∅
  have hs (i : ℕ) : W i ⊆ V i := by unfold W; split <;> simp
  have hm (i : ℕ) : MeasurableSet (W i) := by
    unfold W
    split
    · exact (stream_spec hf hd hb k i).1.isOpen.measurableSet
    · exact MeasurableSet.empty
  have hdis : Pairwise (Disjoint on W) :=
    fun i j h => ((test_spec hf hd hb k).2.2 h).mono (hs i) (hs j)
  have hv (i : ℕ) : μ.real (W i) = scale k * agrees s x l i := by
    unfold W V agrees
    rw [indicator_apply]
    split
    · exact (stream_spec hf hd hb k i).2.2
    · simp
  obtain ⟨N,hN⟩ := eventually_atTop.mp (capture hf hd hb hx l)
  filter_upwards [eventually_ge_atTop N,hw l] with n hn hsucc
  have hsub : (⋃ i ≥ n, W i) ⊆ (⋃ i ≥ n, V i) ∩ cylinder x l := by
    intro z hz
    obtain ⟨i,hi,hzi⟩ := mem_iUnion₂.mp hz
    refine ⟨mem_iUnion₂.mpr ⟨i,hi,hs i hzi⟩,?_⟩
    have hit : s.steps i ∈ cylinder x l := by
      by_contra hno
      unfold W at hzi
      rw [ite_eq_right hno] at hzi
      exact hzi
    exact hN i (hn.trans hi) hit (hs i hzi)
  have eq : μ.real (⋃ i ≥ n, W i) = scale k * ∑' i, agrees s x l (i+n) := by
    have pair : Pairwise (Disjoint on (fun i => W (i+n))) :=
      fun _ _ h => hdis (fun hh => h (Nat.add_right_cancel hh))
    rw [iUnion_ge_eq_iUnion_nat_add, measureReal_def, measure_iUnion pair (fun i => hm (i+n)),
      ENNReal.tsum_toReal_eq (f := fun i => μ (W (i+n))) (fun _ => measure_ne_top _ _)]
    change ∑' i, μ.real (W (i+n)) = _
    simp_rw [hv]
    rw [tsum_mul_left]
  apply (le_div_iff₀ (hp n)).mpr
  rw [mul_assoc]
  apply (mul_le_mul_of_nonneg_left hsucc (show 0 ≤ scale k by unfold scale; positivity)).trans
  exact eq.symm.trans_le (measureReal_mono hsub)

theorem atom (hf : CylinderSplit.Fair μ) (hd : HasSum s.d β) (hb : β ≤ 1)
    (hp : ∀ n, 0 < β - ∑ i ∈ Finset.range n, s.d i)
    (hw : success s x β p) (hpos : 0 < p)
    (hx : x ∉ ⋂ k, test μ s k)
    (σ : ℕ → Measure Bits) [∀ k, IsFiniteMeasure (σ k)] (ν : Measure Bits)
    (hr : ∀ k l, Tendsto (ratio μ s β k (cylinder x l)) atTop
      (𝓝 ((σ k).real (cylinder x l))))
    (ha : ∀ k, σ k ≪ ν) :
    (∃ k, scale k * p ≤ (σ k).real {x}) ∧ 0 < ν {x} := by
  obtain ⟨k,hk⟩ := not_forall.mp (mt mem_iInter.mpr hx)
  have hlow (l : ℕ) : scale k * p ≤ (σ k).real (cylinder x l) :=
    ge_of_tendsto (hr k l) (eventual_bound hf hd hb hp hk hw l)
  obtain ⟨hm,hi,he⟩ := Prefix.cylinder_basis x
  have ht := tendsto_measure_iInter_atTop (μ := σ k) (s := cylinder x)
    (fun i => (hm i).nullMeasurableSet) hi ⟨0,measure_ne_top _ _⟩
  rw [he] at ht
  have hp' : scale k * p ≤ (σ k).real {x} :=
    ge_of_tendsto (ENNReal.tendsto_toReal (measure_ne_top _ _) |>.comp ht)
      (Eventually.of_forall hlow)
  refine ⟨⟨k,hp'⟩,pos_iff_ne_zero.mpr fun e => ?_⟩
  have hs : (σ k) {x} = 0 := ha k e
  rw [measureReal_def,hs,ENNReal.toReal_zero] at hp'
  exact (not_lt_of_ge hp') (mul_pos (by unfold scale; positivity) hpos)

#print axioms capture
#print axioms eventual_bound
#print axioms atom
end Forecast
