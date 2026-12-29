import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# The asymmetric comparison at the second moving tie

The competitor has arc parameters a, b, c. The model has parameters
a₀, b₀, c₀ with L = a₀ + b₀. The supporting tangent inequality for
the inverse arc function provides the nonnegative remainder ε.
The trimming estimate is an input from the corner comparison.
-/

namespace PerimeterDiagram

/-- Convert the weighted tangent inequality to a bound for the full
intersection, retaining the remainder. -/
theorem thin_tangent {a b c a₀ b₀ c₀ L g₁ g₂ g₃ ε : ℝ}
    (hL : L = a₀ + b₀) (h₃ : 0 < g₃)
    (ht : ε ≤ g₁*(a₀-a) + g₂*(b₀-b) + g₃*(c₀-c)) :
    2*(a+b+c) - 2*(L+c₀) + 2*ε/g₃ ≤
      2*(g₂-g₁)/g₃*(a-a₀) + 2*(g₃-g₂)/g₃*(a+b-L) := by
  rw [div_mul_eq_mul_div, div_mul_eq_mul_div, ← add_div, ← le_sub_iff_add_le']
  rw [div_sub' h₃.ne', div_le_div_iff_of_pos_right h₃, hL]
  linarith only [ht]

/-- Subtract the cost of trimming the one potentially excessive chord.
The extra terms on the left are retained for the rigidity argument. -/
theorem thin_deficit {a b c a₀ b₀ c₀ L g₁ g₂ g₃ ε P : ℝ}
    (hL : L = a₀ + b₀) (h₃ : 0 < g₃)
    (h₂₃ : g₂ ≤ g₃) (hr : 3*g₃ ≤ 4*g₂)
    (ht : ε ≤ g₁*(a₀-a) + g₂*(b₀-b) + g₃*(c₀-c))
    (hc : P ≤ 2*(a+b+c) - (1/2)*max (a+b-L) 0) :
    P + 2*ε/g₃ + 2*(g₂-g₁)/g₃*(a₀-a) ≤ 2*(L+c₀) := by
  have hn : 0 ≤ 2*(g₃-g₂)/g₃ := by
    rw [le_div_iff₀ h₃]
    linarith only [h₂₃]
  have hu : 2*(g₃-g₂)/g₃ ≤ 1/2 := by
    rw [div_le_iff₀ h₃]
    linarith only [hr]
  have he : 2*(g₃-g₂)/g₃*(a+b-L) ≤ (1/2)*max (a+b-L) 0 :=
    (mul_le_mul_of_nonneg_left (le_max_left _ _) hn).trans
      (mul_le_mul_of_nonneg_right hu (le_max_right _ _))
  linarith only [thin_tangent hL h₃ ht, hc, he]

/-- A strict tangent away from the model and the one-chord loss
force equality of all three lengths whenever the model value is met.
The derivative ratio assumption is the eventual bound g₂/g₃ ≥ 3/4. -/
theorem thin_rigidity {a b c a₀ b₀ c₀ L g₁ g₂ g₃ P : ℝ}
    (hL : L = a₀ + b₀) (ha : a ≤ a₀) (h₃ : 0 < g₃)
    (h₁₂ : g₁ ≤ g₂) (h₂₃ : g₂ ≤ g₃) (hr : 3*g₃ ≤ 4*g₂)
    (ht : 0 ≤ g₁*(a₀-a) + g₂*(b₀-b) + g₃*(c₀-c))
    (hs : g₁*(a₀-a) + g₂*(b₀-b) + g₃*(c₀-c) = 0 →
      a = a₀ ∧ b = b₀ ∧ c = c₀)
    (hc : P ≤ 2*(a+b+c) - (1/2)*max (a+b-L) 0) :
    P ≤ 2*(L+c₀) ∧ (2*(L+c₀) ≤ P → a = a₀ ∧ b = b₀ ∧ c = c₀) := by
  have h₀ := mul_nonneg
    (div_nonneg (mul_nonneg (show (0 : ℝ) ≤ 2 by linarith) (sub_nonneg.mpr h₁₂)) h₃.le)
    (sub_nonneg.mpr ha)
  have hε := div_nonneg (mul_nonneg (show (0 : ℝ) ≤ 2 by linarith) ht) h₃.le
  have h := thin_deficit (g₁ := g₁) (c₀ := c₀) hL h₃ h₂₃ hr (le_refl _) hc
  refine ⟨by linarith only [h, h₀, hε], fun hp => hs ?_⟩
  have he : 2*(g₁*(a₀-a) + g₂*(b₀-b) + g₃*(c₀-c))/g₃ ≤ 0 := by
    linarith only [h, h₀, hp]
  rw [div_le_iff₀ h₃] at he
  linarith only [ht, he]

/-- Substitution of the two first-order cap heights and the two
slope coefficients into the quadratic support integral estimate. -/
theorem thin_cap_coefficient (k : ℝ) :
    (8*k-2) + (4*k-2) - ((2*k-4)^2 + (2*k)^2)/2 + 4^2/2 =
    -4*k^2 + 20*k - 4 := by
  ring

/-- The arc-length balance determines D. Subtracting the symmetric
quadratic coefficient gives τ − 3, with edge D = 2 at τ = 13. -/
theorem thin_tie_coefficients {τ D : ℝ}
    (he : (τ/2 - 9/2) + (2*D - 6) = 0) :
    D = (21-τ)/4 ∧ 2*(2-2*D) - (-14) = τ-3 ∧
    (D = 2 ↔ τ = 13) ∧ (2*(2-2*D) = -14 ↔ τ = 3) := by
  refine ⟨?_, ?_, ⟨?_, ?_⟩, ⟨?_, ?_⟩⟩ <;> intros <;> linarith

end PerimeterDiagram

#print axioms PerimeterDiagram.thin_tangent
#print axioms PerimeterDiagram.thin_deficit
#print axioms PerimeterDiagram.thin_rigidity
#print axioms PerimeterDiagram.thin_cap_coefficient
#print axioms PerimeterDiagram.thin_tie_coefficients
