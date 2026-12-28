import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith

/- Supporting inequalities in the nonagon construction.
   The support test, the trigonometric inputs and the Cheeger theorem
   are outside this file. -/
namespace InnerGap

variable {X I : Type} (dot : X → I → ℝ)

def region (f : I → ℝ) : Set X := {x | ∀ i, dot x i ≤ f i}

/-- At an inactive direction the linear functional is a nonnegative
combination of two unchanged endpoint functionals. -/
def Generated (p g : I → ℝ) (i : I) : Prop :=
  ∃ a b : I, ∃ u v : ℝ, 0 ≤ u ∧ 0 ≤ v ∧
    (∀ x, dot x i = u * dot x a + v * dot x b) ∧
    g i = u * p a + v * p b

theorem exact_region {p g : I → ℝ} (minor : ∀ i, g i ≤ p i)
    (cover : ∀ i, g i = p i ∨ Generated dot p g i) :
    region dot p = region dot g := by
  apply Set.ext
  intro x
  constructor
  · intro hx i
    rcases cover i with h | ⟨a, b, u, v, hu, hv, h, he⟩
    · rw [h]
      exact hx i
    · rw [h x, he]
      exact add_le_add (mul_le_mul_of_nonneg_left (hx a) hu)
        (mul_le_mul_of_nonneg_left (hx b) hv)
  · exact fun hx i => (hx i).trans (minor i)

/-- A strict increase in an attained support gives proper inclusion. -/
theorem strict_change {p₁ p₂ g₁ g₂ : I → ℝ}
    (m₁ : ∀ i, g₁ i ≤ p₁ i) (m₂ : ∀ i, g₂ i ≤ p₂ i)
    (h₁ : ∀ i, g₁ i = p₁ i ∨ Generated dot p₁ g₁ i)
    (h₂ : ∀ i, g₂ i = p₂ i ∨ Generated dot p₂ g₂ i)
    (mono : ∀ i, g₁ i ≤ g₂ i)
    (att : ∃ i, g₁ i < g₂ i ∧ ∃ x ∈ region dot g₂, dot x i = g₂ i) :
    region dot p₁ ⊂ region dot p₂ := by
  rw [exact_region dot m₁ h₁, exact_region dot m₂ h₂]
  constructor
  · exact fun _ hx i => (hx i).trans (mono i)
  · rintro sub
    obtain ⟨i, hi, x, hx, he⟩ := att
    have h : dot x i ≤ g₁ i := sub hx i
    exact hi.not_ge (he ▸ h : g₂ i ≤ g₁ i)

#print axioms strict_change
end InnerGap
