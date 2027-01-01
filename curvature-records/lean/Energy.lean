import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith

/-! Worst-case finite-record squared signal in noise units.
The input-to-sequence bound is an explicit hypothesis. -/
open Finset
namespace Weyl.Energy

variable {X : Type*} {v : X → ℕ → ℝ} {g : ℕ → ℝ} {A : Set X}

def bounded (A : Set X) (v : X → ℕ → ℝ) (g : ℕ → ℝ) (K : ℝ) : Prop :=
  ∀ w ∈ A, ∀ s : Finset ℕ, ∑ n ∈ s, (g n * v w n)^2 ≤ K^2

theorem upper {B G : ℝ} (hb : ∀ w ∈ A, ∀ s : Finset ℕ, ∑ n ∈ s, (v w n)^2 ≤ B^2)
    (hg : ∀ n, |g n| ≤ G) : bounded A v g (G*B) := by
  intro w hw s
  calc
    _ ≤ ∑ n ∈ s, G^2*(v w n)^2 := by
      apply sum_le_sum
      intro n _
      rw [mul_pow]
      exact mul_le_mul_of_nonneg_right
        (by simpa using pow_le_pow_left₀ (abs_nonneg _) (hg n) 2) (sq_nonneg _)
    _ ≤ (G*B)^2 := by
      rw [← Finset.mul_sum, mul_pow]
      exact mul_le_mul_of_nonneg_left (hb w hw s) (sq_nonneg _)

theorem necessary {c K : ℝ} (hc : 0 < c) (hk : bounded A v g K)
    (h : ∀ n, ∃ w ∈ A, c ≤ |v w n|) (n : ℕ) : |g n| ≤ |K|/c := by
  obtain ⟨w,hw,hn⟩ := h n
  have hs := hk w hw {n}
  rw [sum_singleton] at hs
  rw [le_div_iff₀ hc]
  apply (mul_le_mul_of_nonneg_left hn (abs_nonneg (g n))).trans
  rw [← abs_mul]
  exact (sq_le_sq).mp hs

theorem criterion {B c : ℝ} (hc : 0 < c)
    (hb : ∀ w ∈ A, ∀ s : Finset ℕ, ∑ n ∈ s, (v w n)^2 ≤ B^2)
    (h : ∀ n, ∃ w ∈ A, c ≤ |v w n|) :
    (∃ K, bounded A v g K) ↔ ∃ G, ∀ n, |g n| ≤ G := by
  constructor
  · rintro ⟨K,hk⟩
    exact ⟨_,necessary hc hk h⟩
  · rintro ⟨G,hg⟩
    exact ⟨_,upper hb hg⟩

#print axioms upper
#print axioms necessary
#print axioms criterion
end Weyl.Energy
