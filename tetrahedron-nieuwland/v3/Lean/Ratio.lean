import MatrixAudit

/-! The sharp constant as the greatest admissible coefficient. The
lower bound here is complemented by an attaining example in SharpStability. -/
noncomputable section
namespace Tetra
open Real

def deficits (P : I → Space) := 1 - shortest P / longest P
def stabilityRatios : Set ℝ :=
  {x | ∃ P : I → Space, AffineIndependent ℝ P ∧ shortest P < longest P ∧
    (nieuwland P - goal) / deficits P = x}

def admissibleCoefficients : Set ℝ :=
  {c | ∀ P : I → Space, AffineIndependent ℝ P → goal + c * deficits P ≤ nieuwland P}

theorem ratios_nonempty : stabilityRatios.Nonempty := by
  refine ⟨_, Sanity.right, Sanity.right_independent, ?_, rfl⟩
  rw [Sanity.right_lengths.1, Sanity.right_lengths.2]
  norm_num

theorem deficit_pos {P : I → Space} (ind : AffineIndependent ℝ P)
    (ne : shortest P < longest P) : 0 < deficits P :=
  sub_pos.mpr ((div_lt_one ((lengths_pos ind).1.trans ne)).mpr ne)

theorem slope_lower : Spike.C ∈ lowerBounds stabilityRatios := by
  rintro _ ⟨P,ind,ne,rfl⟩
  apply (le_div_iff₀ (deficit_pos ind ne)).mpr
  have h : goal + Spike.C * (1 - shortest P/longest P) ≤ nieuwland P := stability P ind
  unfold deficits
  linarith only [h]

theorem sharp_coefficient_lower : Spike.C ≤ sInf stabilityRatios :=
  le_csInf ratios_nonempty slope_lower

theorem greatest_coefficient : IsGreatest admissibleCoefficients (sInf stabilityRatios) := by
  constructor
  · intro P ind
    rcases (lengths_pos ind).2.eq_or_lt with h|h
    · have z : deficits P = 0 := by
        have pos : 0 < longest P := (lengths_pos ind).1.trans_eq h
        unfold deficits
        rw [h,div_self pos.ne',sub_self]
      rw [z,mul_zero,add_zero]
      exact tetrahedron_conjecture P ind
    · have e : sInf stabilityRatios ≤ (nieuwland P - goal)/deficits P :=
        csInf_le ⟨_,slope_lower⟩ ⟨P,ind,h,rfl⟩
      linarith only [(le_div_iff₀ (deficit_pos ind h)).mp e]
  · intro c ok
    apply le_csInf ratios_nonempty
    rintro _ ⟨P,ind,h,rfl⟩
    apply (le_div_iff₀ (deficit_pos ind h)).mpr
    linarith only [ok P ind]

theorem factor_185 : 185 * ((1:ℝ) / 3700) ≤ sInf stabilityRatios := by
  linarith only [sharp_coefficient_lower, Spike.precise.1]

#print axioms sharp_coefficient_lower
#print axioms greatest_coefficient
#print axioms factor_185
end Tetra
