import Chords

open Finset Chords
namespace Interlace
noncomputable section
variable {ι τ : Type*} [Fintype τ]

/-- Each time receives one quarter, one half and one quarter of its budget.
    The two shifts may be arbitrary permutations of a finite time set. -/
theorem balance (S : τ → ℝ) (l r : Equiv.Perm τ) :
    (∑ t, (S (l t) + 2*S t + S (r t))/4) = ∑ t, S t := by
  simp only [div_eq_mul_inv, ← sum_mul, sum_add_distrib, ← mul_sum,
    Equiv.sum_comp l S, Equiv.sum_comp r S]
  ring

/-- Sum a family of triple tests on a common clock, with the exact
    coefficient sum C. The individual terms may have either sign. -/
theorem coupled (I : Finset ι) (c : ι → ℝ) (l r : ι → Equiv.Perm τ)
    (S : τ → ℝ) (F : τ → τ → τ → ℝ) {C : ℝ}
    (hC : 0 < C) (hc : ∀ i ∈ I, 0 ≤ c i) (hs : ∑ i ∈ I, c i = C)
    (ht : ∀ a b d, C * F a b d ≤ (S a + 2*S b + S d)/4) :
    (∑ t, ∑ i ∈ I, c i * F (l i t) t (r i t)) ≤ ∑ t, S t := by
  rw [sum_comm]
  apply le_of_mul_le_mul_left _ hC
  rw [mul_sum]
  calc
    _ ≤ ∑ i ∈ I, c i * ∑ t, S t := by
      apply sum_le_sum
      intro i hi
      rw [← balance S (l i) (r i), mul_sum, mul_sum]
      apply sum_le_sum
      intro t _
      rw [mul_left_comm]
      exact mul_le_mul_of_nonneg_left (ht _ _ _) (hc i hi)
    _ = _ := by rw [← sum_mul, hs]

omit [Fintype τ] in
/-- Ordinary parent charge with the exact coefficient sum. -/
theorem ordinary (I : Finset ι) (c : ι → ℝ) (l r : ι → τ → τ)
    (s : τ → ℝ) {C a b γ : ℝ} (hγ : 0 ≤ γ)
    (hc : ∀ i ∈ I, 0 ≤ c i) (hs : ∑ i ∈ I, c i = C)
    (hb : ∀ t, a ≤ s t ∧ s t ≤ b) (t : τ) :
    γ * (∑ i ∈ I, c i * gain (s (l i t)) (s t) (s (r i t))) ≤
    γ * (C * ((s t-a)*(b-s t))) := by
  apply mul_le_mul_of_nonneg_left _ hγ
  rw [← hs, sum_mul]
  exact sum_le_sum fun i hi => mul_le_mul_of_nonneg_left
    (pointwise (hb _) (hb _) (hb _)) (hc i hi)

def joint (x y : τ → ℝ) (middle parent : ℝ) (a b d : τ) : ℝ :=
  middle * (gain (x a) (x b) (x d) + gain (y a) (y b) (y d)) +
  parent * gain (x a+y a) (x b+y b) (x d+y d)

def slack (U s : τ → ℝ) (M γ C a b : ℝ) (t : τ) : ℝ :=
  M - U t - γ * (C * ((s t-a)*(b-s t)))

/-- The usual parent clock uses l₀ and r₀. The two intermediate paths and
    the remaining parent term use the common clock l and r. In row E take
    γ = (1-e)B, middle = 4λr and parent = eB. The hypothesis ht is the
    finite triple test restricted to the points of the path. -/
theorem path (I : Finset ι) (c : ι → ℝ)
    (l₀ r₀ : ι → τ → τ) (l r : ι → Equiv.Perm τ)
    (U x y : τ → ℝ) (M γ middle parent C a b : ℝ)
    (hC : 0 < C) (hγ : 0 ≤ γ)
    (hc : ∀ i ∈ I, 0 ≤ c i) (hs : ∑ i ∈ I, c i = C)
    (hb : ∀ t, a ≤ x t+y t ∧ x t+y t ≤ b)
    (ht : ∀ u v w, C * joint x y middle parent u v w ≤
      (slack U (x+y) M γ C a b u + 2*slack U (x+y) M γ C a b v +
       slack U (x+y) M γ C a b w)/4) :
    (∑ t, (U t +
      γ * (∑ i ∈ I, c i * gain ((x+y) (l₀ i t)) ((x+y) t) ((x+y) (r₀ i t))) +
      ∑ i ∈ I, c i * joint x y middle parent (l i t) t (r i t))) ≤
    Fintype.card τ * M := by
  have h := coupled I c l r (slack U (x+y) M γ C a b)
    (joint x y middle parent) hC hc hs ht
  rw [sum_add_distrib]
  refine le_trans (add_le_add le_rfl h) ?_
  rw [← sum_add_distrib, ← nsmul_eq_mul, ← card_univ, ← sum_const]
  apply sum_le_sum
  intro t _
  unfold slack
  linarith only [ordinary I c l₀ r₀ (x+y) hγ hc hs hb t]

end
end Interlace
