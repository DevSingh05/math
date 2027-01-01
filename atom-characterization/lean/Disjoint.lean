import Mathlib.Topology.MetricSpace.PiNat
import Mathlib.MeasureTheory.Measure.Real
import Mathlib.MeasureTheory.Measure.Continuity
import Mathlib.MeasureTheory.Measure.Dirac.Basic
import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic

/-!
# Disjoint events converging to a binary sequence

Index the events from zero. After n stages the unallocated benchmark
mass is β minus the sum of d i for i < n. The argument uses the assumed
derivative identity only on cylinders about x, including the whole space.
-/

open MeasureTheory Set Filter Topology PiNat
open scoped ENNReal Function

namespace LateAtoms

abbrev Bits := ℕ → Bool

/-- Disjointness turns the sum of remaining event sizes into an exact
tail mass, with no correction term for overlaps. -/
theorem disjoint_tail_mass {α : Type*} [MeasurableSpace α] {μ : Measure α}
    [IsFiniteMeasure μ] {V : ℕ → Set α} {d : ℕ → ℝ} {β c : ℝ}
    (hm : ∀ i, MeasurableSet (V i)) (hpw : Pairwise (Disjoint on V))
    (hv : ∀ i, μ.real (V i) = c * d i) (hd : HasSum d β) (n : ℕ) :
    μ.real (⋃ i ≥ n, V i) = c * (β - ∑ i ∈ Finset.range n, d i) := by
  have hpw' : Pairwise (Disjoint on (fun i => V (i + n))) :=
    fun _ _ h => hpw (fun heq => h (Nat.add_right_cancel heq))
  have ht : ∑' i, d (i + n) = β - ∑ i ∈ Finset.range n, d i := by
    rw [eq_sub_iff_add_eq, add_comm, hd.summable.sum_add_tsum_nat_add, hd.tsum_eq]
  rw [iUnion_ge_eq_iUnion_nat_add, measureReal_def,
    measure_iUnion hpw' (fun i => hm (i + n)),
    ENNReal.tsum_toReal_eq (f := fun i => μ (V (i + n))) (fun _ => measure_ne_top _ _)]
  change ∑' i, μ.real (V (i + n)) = _
  simp_rw [hv]
  rw [tsum_mul_left, ht]

variable {μ σ ν : Measure Bits} [IsFiniteMeasure μ] [IsFiniteMeasure σ]
    {V : ℕ → Set Bits} {d : ℕ → ℝ} {β c : ℝ} {x : Bits}

/-- Every fixed cylinder about x eventually contains the entire tail.
The normalized mass there is then exactly c. -/
theorem cylinder_ratio_of_disjoint_tails
    (hm : ∀ i, MeasurableSet (V i)) (hpw : Pairwise (Disjoint on V))
    (hv : ∀ i, μ.real (V i) = c * d i) (hd : HasSum d β)
    (hp : ∀ n, 0 < β - ∑ i ∈ Finset.range n, d i)
    (hx : ∀ l, ∀ᶠ j in atTop, V j ⊆ cylinder x l) (l : ℕ) :
    ∀ᶠ n in atTop, μ.real ((⋃ i ≥ n, V i) ∩ cylinder x l) /
      (β - ∑ i ∈ Finset.range n, d i) = c := by
  obtain ⟨N, hN⟩ := eventually_atTop.mp (hx l)
  filter_upwards [eventually_ge_atTop N] with n hn
  have hsub : (⋃ i ≥ n, V i) ⊆ cylinder x l :=
    iUnion₂_subset fun i hi => hN i (hn.trans hi)
  rw [inter_eq_self_of_subset_left hsub, disjoint_tail_mass hm hpw hv hd,
    mul_div_cancel_right₀ _ (hp n).ne']

/-- The decreasing cylinders exhaust the mass at x. Depth zero also
fixes the total mass, so there is no mass outside the singleton. -/
theorem dirac_of_disjoint_tails
    (hm : ∀ i, MeasurableSet (V i)) (hpw : Pairwise (Disjoint on V))
    (hv : ∀ i, μ.real (V i) = c * d i) (hd : HasSum d β)
    (hp : ∀ n, 0 < β - ∑ i ∈ Finset.range n, d i)
    (hx : ∀ l, ∀ᶠ j in atTop, V j ⊆ cylinder x l)
    (hs : ∀ l, Tendsto (fun n => μ.real ((⋃ i ≥ n, V i) ∩ cylinder x l) /
      (β - ∑ i ∈ Finset.range n, d i)) atTop (𝓝 (σ.real (cylinder x l)))) :
    σ {x} = ENNReal.ofReal c ∧ σ = ENNReal.ofReal c • Measure.dirac x := by
  have hs' (l : ℕ) : σ (cylinder x l) = ENNReal.ofReal c := by
    have heq : σ.real (cylinder x l) = c :=
      tendsto_nhds_unique (hs l)
        (tendsto_const_nhds.congr'
          ((cylinder_ratio_of_disjoint_tails hm hpw hv hd hp hx l).mono fun _ h => h.symm))
    rw [← heq, measureReal_def, ENNReal.ofReal_toReal (measure_ne_top _ _)]
  have hinter : ⋂ l, cylinder x l = {x} := by
    ext y
    rw [mem_iInter, mem_singleton_iff]
    exact ⟨fun h => funext fun i => h (i + 1) i (Nat.lt_succ_self _),
      fun h => h ▸ self_mem_cylinder x⟩
  have hlim := tendsto_measure_iInter_atTop (μ := σ) (s := cylinder x)
    (fun l => (isOpen_cylinder _ x l).measurableSet.nullMeasurableSet)
    (fun _ _ h => cylinder_anti x h) ⟨0, measure_ne_top _ _⟩
  rw [hinter] at hlim
  have hpt : σ {x} = ENNReal.ofReal c :=
    tendsto_nhds_unique hlim
      (tendsto_const_nhds.congr' (Eventually.of_forall fun l => (hs' l).symm))
  have hall : σ univ = ENNReal.ofReal c := by simpa only [cylinder_zero] using hs' 0
  have hae : ∀ᵐ y ∂σ, y ∈ ({x} : Set Bits) := by
    rw [ae_iff]
    change σ {x}ᶜ = 0
    rw [measure_compl (measurableSet_singleton _) (measure_ne_top _ _), hall, hpt, tsub_self]
  exact ⟨hpt, (Measure.restrict_eq_self_of_ae_mem hae).symm.trans
    (by rw [Measure.restrict_singleton, hpt])⟩

/-- One positive comparison constant transfers this atom to the target. -/
theorem atom_of_disjoint_tails
    (hm : ∀ i, MeasurableSet (V i)) (hpw : Pairwise (Disjoint on V))
    (hv : ∀ i, μ.real (V i) = c * d i) (hd : HasSum d β)
    (hp : ∀ n, 0 < β - ∑ i ∈ Finset.range n, d i)
    (hx : ∀ l, ∀ᶠ j in atTop, V j ⊆ cylinder x l)
    (hs : ∀ l, Tendsto (fun n => μ.real ((⋃ i ≥ n, V i) ∩ cylinder x l) /
      (β - ∑ i ∈ Finset.range n, d i)) atTop (𝓝 (σ.real (cylinder x l))))
    (hc : 0 < c) (hdom : ∃ t : ℝ≥0∞, 0 < t ∧ t • σ ≤ ν) :
    σ {x} = ENNReal.ofReal c ∧ σ = ENNReal.ofReal c • Measure.dirac x ∧ 0 < ν {x} := by
  obtain ⟨hpt, heq⟩ := dirac_of_disjoint_tails hm hpw hv hd hp hx hs
  obtain ⟨t, ht, hle⟩ := hdom
  refine ⟨hpt, heq, lt_of_lt_of_le ?_ (Measure.le_iff'.mp hle {x})⟩
  rw [Measure.smul_apply, smul_eq_mul, hpt]
  exact ENNReal.mul_pos ht.ne' (ENNReal.ofReal_pos.mpr hc).ne'

#print axioms LateAtoms.disjoint_tail_mass
#print axioms LateAtoms.cylinder_ratio_of_disjoint_tails
#print axioms LateAtoms.dirac_of_disjoint_tails
#print axioms LateAtoms.atom_of_disjoint_tails

end LateAtoms
