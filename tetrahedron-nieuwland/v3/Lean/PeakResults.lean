import Ratio
import SharpFormula
import SpikeSimilarity
noncomputable section
namespace Tetra.Spike
open Real
set_option maxHeartbeats 1200000

def Obstruction : Prop := ∀ W : I → Row, stochastic W → ∀ u v, ¬grows M W u v

theorem peak_number (obstruct : Obstruction) {P : I → Space} (ind : AffineIndependent ℝ P)
    (peak : atPeak (normalized P)) : nieuwland P = scale M := by
  refine le_antisymm ?_ ((peak_bound ind peak).symm.le.trans (stability P ind))
  have one : PassageAt P 1 := straight_passage P ind 1 (by norm_num)
    (target_positive.trans_le (bound_ge ind))
  apply csSup_le (show {t : ℝ | PassageAt P t}.Nonempty from ⟨1,one⟩)
  intro s pass
  by_contra! h
  obtain ⟨w,u,v,st,g⟩ := growth_of_peak peak pass h
  exact obstruct w st u v g

theorem equality_iff (obstruct : Obstruction) {P : I → Space} (ind : AffineIndependent ℝ P)
    (ne : shortest P < longest P) :
    nieuwland P = goal + C * (1-shortest P/longest P) ↔
    ∃ (σ : Equiv.Perm I) (f : Motion),
      ∀ i, f (spike M i) = (longest P)⁻¹ • P (σ i) := by
  rw [← peak_iff_similar ind]
  exact ⟨fun e => equality_shape P ind ne e.le,
    fun peak => (peak_number obstruct ind peak).trans (peak_bound ind peak).symm⟩

theorem sample_good : AffineIndependent ℝ (spike M) :=
  independent M_root (spike_edges M_root)

theorem sample_nonregular : shortest (spike M) < longest (spike M) := by
  obtain ⟨a,b⟩ := spike_lengths M_root (spike_edges M_root)
  rw [a,b];linarith [sqrt_m M_root]

theorem sample_value (obstruct : Obstruction) :
    nieuwland (spike M) = goal + C * deficits (spike M) := by
  have peak := peak_example M_root (spike_edges M_root)
  exact (peak_number obstruct sample_good peak).trans (peak_bound sample_good peak).symm

theorem sample_breaks (obstruct : Obstruction) {c : ℝ} (h : C < c) :
    nieuwland (spike M) < goal + c * (1 - shortest (spike M)/longest (spike M)) := by
  rw [sample_value obstruct]
  exact add_lt_add_right (mul_lt_mul_of_pos_right h (deficit_pos sample_good sample_nonregular)) _

theorem attained (obstruct : Obstruction) : IsLeast stabilityRatios C := by
  refine ⟨⟨spike M,sample_good,sample_nonregular,?_⟩,slope_lower⟩
  rw [div_eq_iff (deficit_pos sample_good sample_nonregular).ne', sample_value obstruct]
  ring

theorem best (obstruct : Obstruction) : IsGreatest admissibleCoefficients C := by
  refine ⟨fun P ind => stability P ind,?_⟩
  intro c claim
  by_contra! h
  exact not_lt.mpr (claim (spike M) sample_good) (sample_breaks obstruct h)

#print axioms best
#print axioms attained
#print axioms equality_iff
end Tetra.Spike
