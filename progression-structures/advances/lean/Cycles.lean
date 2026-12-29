import Mathlib.Tactic

/-! Finiteness at a single sampling step, range matching along cycles,
and passing a quantitative estimate from prime steps to multiples. -/
namespace SampleCycles
open Finset

theorem matching {u v b r l : ℤ} (lo : l ≤ u+b) (hi : u+b+r ≤ l+r)
    (next : v+b = l) : v = u := by omega

theorem boundary_sum {α : Type*} (v : ℕ → α) (b : α → ℤ) (n : ℕ)
    (hv : v n = v 0) :
    (∑ i ∈ range n, (b (v i) - b (v (i+1)))) = 0 := by
  have h := Finset.sum_range_sub (fun i => b (v i)) n
  simp only [hv, sub_self, sum_sub_distrib] at h
  rw [sum_sub_distrib]
  exact sub_eq_zero.mpr (sub_eq_zero.mp h).symm

theorem sign_parity (x : ℕ → ℤ) (h : ∀ i, x i = 1 ∨ x i = -1) (n : ℕ) :
    ∃ k : ℤ, (∑ i ∈ range n, x i) = n + 2*k := by
  induction n with
  | zero => exact ⟨0, by simp⟩
  | succ n ih =>
    obtain ⟨k,hk⟩ := ih
    rw [sum_range_succ, hk]
    rcases h n with hp|hp
    · exact ⟨k, by omega⟩
    · exact ⟨k-1, by omega⟩

theorem odd_cycle (x : ℕ → ℤ) (h : ∀ i, x i = 1 ∨ x i = -1) (j : ℕ) :
    (∑ i ∈ range (2*j+1), x i) ≠ 0 := by
  obtain ⟨k,hk⟩ := sign_parity x h (2*j+1)
  omega

/-- Pull any cycle back through all levels of an onto edge action. -/
theorem cycles_survive {V : Type*} (T : V → V) (C : Set V)
    (sur : ∀ x ∈ C, ∃ y ∈ C, T y = x)
    (s : ℕ → V → ℤ) (step : ∀ j x, s (j+1) x = s j (T x))
    (n : ℕ) (kill : ∀ x ∈ C, s n x = 0) :
    ∀ x ∈ C, s 0 x = 0 := by
  induction n with
  | zero => exact kill
  | succ n ih =>
    apply ih
    intro x hx
    obtain ⟨y,hy,rfl⟩ := sur x hx
    rw [← step]
    exact kill y hy

theorem extract {P D A H : ℝ} (hP : 0 < P)
    (hm : A ≤ 4*P*D) (ht : 4*P*H ≤ A) : H ≤ D := by
  exact le_of_mul_le_mul_left (ht.trans hm) (by positivity : 0 < 4*P)

theorem descend {A B C m X : ℝ} (hm : m ≤ X) (hc : 0 ≤ C)
    (hx : 0 < X) (h : A ≤ m*C) (hb : X*B ≤ A) : B ≤ C := by
  exact le_of_mul_le_mul_left (hb.trans (h.trans (mul_le_mul_of_nonneg_right hm hc))) hx

/-- Weighting each member of a finite exceptional set. -/
theorem count {α : Type*} (s : Finset α) (w : α → ℝ) (x y : ℝ)
    (hx : 0 ≤ x) (each : ∀ i ∈ s, 1 ≤ x*w i) (upper : ∑ i ∈ s, w i ≤ y) :
    (s.card : ℝ) ≤ x*y := by
  have h := sum_le_sum each
  rw [sum_const, nsmul_eq_mul, mul_one, ← mul_sum] at h
  exact h.trans (mul_le_mul_of_nonneg_left upper hx)

#print axioms matching
#print axioms boundary_sum
#print axioms sign_parity
#print axioms odd_cycle
#print axioms cycles_survive
#print axioms extract
#print axioms descend
#print axioms count
end SampleCycles
