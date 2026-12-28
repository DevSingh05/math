import PeakResults
import SideSet
import SpikeUpper

/-! Exact stability coefficient for the strict straight-passage problem.
The geometric witnesses, the upper obstruction and all certificates are
dependencies of these theorems. -/
noncomputable section
namespace Tetra
open Real
namespace Spike

theorem no_growth : Obstruction :=
  upper M M_root.eq M_root.lo M_root.hi

theorem optimal_at_spike : nieuwland (spike M) = √(4/(4-M)) :=
  peak_number no_growth sample_good (peak_example M_root (spike_edges M_root))

/-- One explicitly constructed shape defeats *every* larger coefficient. -/
theorem sharpness {c : ℝ} (hc : C < c) :
    nieuwland (spike M) < goal + c * (1 - shortest (spike M)/longest (spike M)) :=
  sample_breaks no_growth hc

theorem reject_rounding :
    nieuwland (spike M) < goal + 0.051731 * (1-shortest (spike M)/longest (spike M)) :=
  sharpness (by linarith [precise.2])

theorem reject_last_digit :
    nieuwland (spike M) < goal + 0.05173011231861822685 *
      (1-shortest (spike M)/longest (spike M)) := sharpness precise.2

theorem equality_nonregular (P : I → Space) (ind : AffineIndependent ℝ P)
    (ne : shortest P < longest P) :
    nieuwland P = goal + C * (1-shortest P/longest P) ↔
      ∃ (σ : Equiv.Perm I) (f : Motion),
        ∀ i, f (spike M i) = (longest P)⁻¹ • P (σ i) :=
  equality_iff no_growth ind ne

end Spike

theorem sharp_stability :
    IsGreatest admissibleCoefficients Spike.C ∧
    IsLeast stabilityRatios Spike.C ∧
    0.05173011231861822684 < Spike.C ∧ Spike.C < 0.05173011231861822685 :=
  ⟨Spike.best Spike.no_growth,Spike.attained Spike.no_growth,Spike.precise⟩

/-- Statement in the squared-height convention of the second edition. -/
theorem sharp_stability_formula (H : ℝ) (lo : 9 < H) (_hi : H < 10)
    (poly : 4*H^3-36*H^2-12*H+1=0) :
    let c := (2*√((H+1)/(4*H+1))-(2*√3-√6))/(1-√(3/(H+1)))
    IsGreatest {b : ℝ | ∀ P : Fin 4 → EuclideanSpace ℝ (Fin 3), AffineIndependent ℝ P →
      2*√3-√6 + b * (1-shortest P/longest P) ≤ nieuwland P} c ∧
    IsLeast {val : ℝ | ∃ P : Fin 4 → EuclideanSpace ℝ (Fin 3), AffineIndependent ℝ P ∧
      shortest P < longest P ∧
      (nieuwland P - (2*√3-√6))/(1-shortest P/longest P) = val} c := by
  have eq : H=Spike.heightSq := Spike.height_unique H lo poly
  change IsGreatest admissibleCoefficients (Spike.formula H) ∧
    IsLeast stabilityRatios (Spike.formula H)
  rw [eq,Spike.exact_formula]
  exact ⟨sharp_stability.1,sharp_stability.2.1⟩

theorem sharp_in_matrix_coordinates : IsGreatest FourVertices.coefficients Spike.C := by
  rw [FourVertices.equivalent]
  exact sharp_stability.1

theorem complete_bound (P : I → Space) (ind : AffineIndependent ℝ P) :
    nieuwland P = goal + Spike.C * (1-shortest P/longest P) ↔
    IsRegular P ∨ ∃ (σ : Equiv.Perm I) (f : Motion),
       ∀ i, f (Spike.spike Spike.M i) = (longest P)⁻¹ • P (σ i) := by
  rcases (lengths_pos ind).2.eq_or_lt with eq|ne
  · have pos := (lengths_pos ind).1.trans_eq eq
    have reg : IsRegular P := by
      intro i j h
      obtain ⟨l,r⟩ := lengths_bound (P:=P) h
      exact le_antisymm r (eq.ge.trans l)
    rw [eq,div_self pos.ne',sub_self,mul_zero,add_zero]
    exact ⟨fun _ => Or.inl reg, fun _ => (minimum_iff P ind).mpr reg⟩
  · rw [Spike.equality_nonregular P ind ne]
    refine ⟨Or.inr,?_⟩
    rintro (reg | peak)
    · obtain ⟨i,j,h,e⟩ := min_real P
      exact (ne.ne (e.symm.trans (reg i j h))).elim
    · exact peak

#print axioms complete_bound
#print axioms sharp_in_matrix_coordinates
#print axioms Spike.reject_last_digit
#print axioms Spike.optimal_at_spike
#print axioms Spike.sharpness
#print axioms Spike.reject_rounding
#print axioms Spike.equality_nonregular
#print axioms sharp_stability
#print axioms sharp_stability_formula
end Tetra
