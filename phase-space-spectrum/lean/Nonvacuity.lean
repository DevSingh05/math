import Spectrum
import Alignment

/-!
# A concrete test for the spectrum implication

Use the identity chart in dimension two, with the product of a scalar
point mass and one-dimensional volume on the unit interval. All three
measures coincide. The admissible property requires the first coordinate
to vanish. The output gives both dimensions of the resulting joint set.
-/

open MeasureTheory Set Filter Topology PhaseGeometry PhaseDimension PhaseLower PhasePacking
open scoped ENNReal

namespace Independent

noncomputable section

def Y : Set (Fin 1 → ℝ) := cell 0 0
def ξ : Measure ℝ := Measure.dirac 0
def κ : Measure (ℝ × (Fin 1 → ℝ)) := ξ.prod (volume.restrict Y)
def ν : Measure (Space 2) := κ.map PhaseGeometry.join
def E : Set (Space 2) := Spectrum.joint ν ν (fun z => z 0 = 0) 1 1

theorem unit_volume : volume Y = 1 := by
  have h : volume.real Y = 1 := by rw [Y, cell_volume]; simp [side]
  have h' := ENNReal.toReal_pos_iff.mp (h.trans_gt zero_lt_one)
  rw [← ENNReal.ofReal_toReal h'.2.ne, ← measureReal_def, h, ENNReal.ofReal_one]

theorem line_dimensions : dimH E = 1 ∧ packingDim E = 1 := by
  let : IsProbabilityMeasure ξ := by unfold ξ; infer_instance
  have hY : volume Y ≠ ∞ := by rw [unit_volume]; exact ENNReal.one_ne_top
  let : IsFiniteMeasure (volume.restrict Y) := isFiniteMeasure_restrict.mpr hY
  let : IsFiniteMeasure ν := by unfold ν κ; infer_instance
  let G : Set (ℝ × (Fin 1 → ℝ)) := ({0} : Set ℝ) ×ˢ Y
  have hG : (ξ.prod (volume.restrict Y)) G ≠ 0 := by
    have hY' : MeasurableSet Y := cell_measurable _ _
    unfold G ξ
    rw [Measure.prod_prod, Measure.dirac_apply_of_mem (mem_singleton _),
      Measure.restrict_apply hY', inter_self, unit_volume, one_mul]
    exact one_ne_zero
  have mark (p : ℝ × (Fin 1 → ℝ)) (hp : p ∈ G) (n : ℕ) :
      side n ≤ ν.real (closedCell n (index n (PhaseGeometry.join p))) := by
    let k := index n (PhaseGeometry.join p)
    have hz : p.1 = 0 := hp.1
    have hp' : p ∈ interval n (k 0) ×ˢ cell n (fun j => k j.succ) := by
      rw [← join_preimage_cell]
      exact cell_mem _ _
    have hzero : 0 ∈ interval n (k 0) := hz ▸ hp'.1
    have hsub : cell n (fun j => k j.succ) ⊆ Y := by
      rcases cell_alignment (Nat.zero_le n) 0 (fun j => k j.succ) with hd | ht
      · exact (Set.disjoint_left.mp hd hp.2 hp'.2).elim
      · exact ht
    have hv : ν.real (cell n k) = side n := by
      rw [ν, measureReal_def, Measure.map_apply measurable_join (cell_measurable _ _),
        join_preimage_cell, κ, ξ, Measure.prod_prod, Measure.dirac_apply_of_mem hzero, one_mul,
        Measure.restrict_apply (cell_measurable _ _), inter_eq_self_of_subset_left hsub,
        ← measureReal_def, cell_volume, pow_one]
    exact hv.symm.trans_le (measureReal_mono (μ := ν)
      (show cell n k ⊆ closedCell n k from fun _ hx j => ⟨(hx j).1, (hx j).2.le⟩))
  have hpair : Pair (fun n : ℕ => (0 : ℝ) / n) 0 0 := by
    simp only [zero_div]
    exact ⟨isBoundedUnder_of_eventually_ge (Eventually.of_forall fun _ => le_refl 0),
      isBoundedUnder_of_eventually_le (Eventually.of_forall fun _ => le_refl 0),
      liminf_const _, limsup_const _⟩
  have h := Spectrum.phase_spectrum (h := 1) (ψ := id) (Q := univ) (U := univ)
    (K := 1) (r := 1) (L := 1) (R := 2) (a := 0) (b := 0)
    ξ Y hY ν (η := ν) (νs := ν) le_rfl le_rfl measurable_id (by simp)
    zero_lt_one zero_le_one (by norm_num)
    (fun _ _ _ _ => by simp) (fun _ _ _ _ => by simp)
    LipschitzWith.id.lipschitzOnWith (fun z => z 0 = 0) (G := G) hG
    (fun p hp => ⟨PhaseGeometry.join p, mem_univ _, rfl, by
      simpa only [PhaseGeometry.join, Fin.cons_zero] using (show p.1 = 0 from hp.1)⟩)
    (f := fun _ => 0) (g := fun _ => 0)
    (Eventually.of_forall fun _ _ => by simp only [neg_zero, Real.rpow_zero]; exact measureReal_le_one)
    (fun p hp => Eventually.of_forall fun n => by simpa using mark p hp n)
    (by norm_num) (by norm_num) hpair (by simp)
    (Eventually.of_forall fun _ => le_rfl)
  simpa only [E, Nat.cast_one, add_zero, ENNReal.ofReal_one] using h

end

#print axioms unit_volume
#print axioms line_dimensions

end Independent
