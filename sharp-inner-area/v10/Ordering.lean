import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith

/- Section 14. The variable x is angular distance from the two-unit
   endpoint. D R x is its area advantage at the optimal depth.
   L R is H(R) - h₀. The integral estimate and the description of
   the competing angles are hypotheses. -/
namespace ContactOrder

def Endpoint (L : ℝ → ℝ) (D : ℝ → ℝ → ℝ) (r : ℝ) : Prop :=
  ∀ x, 0 < x → x ≤ L r → 0 ≤ D r x

def Rival (L : ℝ → ℝ) (D : ℝ → ℝ → ℝ) (r : ℝ) : Prop :=
  ∃ x, 0 < x ∧ x ≤ L r ∧ D r x ≤ 0

variable {L : ℝ → ℝ} {D : ℝ → ℝ → ℝ} {I : ℝ → Prop}
variable (nested : ∀ a b, I a → I b → a < b → L b ≤ L a)
variable (gain : ∀ a b x, I a → I b → a < b → 0 < x → x ≤ L b →
    3 / 50 * x * (b - a) < D b x - D a x)

include nested gain in
theorem ordered {r s : ℝ} (hr : I r) (hs : I s)
    (endwin : Endpoint L D r) (other : Rival L D s) : s ≤ r := by
  apply le_of_not_gt
  intro h
  obtain ⟨x, hx, hxs, hval⟩ := other
  have before := endwin x hx (le_trans hxs (nested r s hr hs h))
  have pos := mul_pos hx (sub_pos.mpr h)
  nlinarith only [before, hval, pos, gain r s x hr hs h hx hxs]

include nested gain in
theorem unique_tie {r s : ℝ} (hr : I r) (hs : I s)
    (a : Endpoint L D r ∧ Rival L D r)
    (b : Endpoint L D s ∧ Rival L D s) : r = s :=
  le_antisymm (ordered nested gain hs hr b.1 a.2)
    (ordered nested gain hr hs a.1 b.2)

#print axioms ordered
#print axioms unique_tie
end ContactOrder
