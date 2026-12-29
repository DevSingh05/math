import Mathlib.Tactic

/-!
The interval geometry and harmonic weights in Section 4 of Local.
A witness assigned to a retained interval meets it and is no longer.
-/
namespace LocalIntervals
open Finset

/-- A witness [a,a+b) for n lies in a triple enlargement with a lower cutoff. -/
theorem geometry {s h a b n : ℕ}
    (hb : b ≤ a) (bl : b ≤ h)
    (left : s < a+b) (right : a < s+h) (lo : a ≤ n) (hi : n < a+b) :
    n ∈ Ico (s-h) (s+2*h) ∧ s < 2*n := by
  rw [mem_Ico]
  omega

/-- The harmonic mass of all assigned sites costs at most six times h/s. -/
theorem assigned (s h : ℕ) (A : Finset ℕ) (hs : 0 < s) (hh : h ≤ s)
    (ha : ∀ n ∈ A, ∃ a b : ℕ, b ≤ a ∧ b ≤ h ∧ s < a+b ∧ a < s+h ∧ a ≤ n ∧ n < a+b) :
    ∑ n ∈ A, (1:ℝ)/n ≤ 6*h/s := by
  have aux (n : ℕ) (hn : n ∈ A) : n ∈ Ico (s-h) (s+2*h) ∧ s < 2*n := by
    obtain ⟨a,b,u,v,w,x,y,z⟩ := ha n hn
    exact geometry u v w x y z
  have hc : A.card ≤ 3*h := by
    have sub : A ⊆ Ico (s-h) (s+2*h) := fun n hn => (aux n hn).1
    have c := card_le_card sub
    rw [Nat.card_Ico] at c
    omega
  calc
    _ ≤ ∑ _n ∈ A, (2:ℝ)/s := by
      apply sum_le_sum
      intro n hn
      have ht := (aux n hn).2
      have hpos : 0 < n := by omega
      rw [div_le_div_iff₀ (by positivity) (by positivity),one_mul]
      exact_mod_cast ht.le
    _ = (A.card : ℝ)*(2/s) := by simp
    _ ≤ (3*h:ℝ)*(2/s) := mul_le_mul_of_nonneg_right (by exact_mod_cast hc) (by positivity)
    _ = _ := by ring

/-- After division by H, interval mass pays for its boundary. -/
theorem endpoint (s h H : ℕ) (hs : 0 < s) (hh : h ≤ s) (hH : H ≤ h) :
    H * ((1:ℝ)/s) ≤ 2 * ∑ n ∈ Ico s (s+h), (1:ℝ)/n := by
  calc
    _ ≤ (h:ℝ)*(1/s) := mul_le_mul_of_nonneg_right (by exact_mod_cast hH) (by positivity)
    _ = ∑ _n ∈ Ico s (s+h), (1:ℝ)/s := by simp
    _ ≤ _ := by
      rw [mul_sum]
      apply sum_le_sum
      intro n hn
      rw [mem_Ico] at hn
      have hpos : 0 < n := by omega
      rw [← mul_div_assoc, mul_one, div_le_div_iff₀ (by positivity) (by positivity),one_mul]
      exact_mod_cast (show n ≤ 2*s by omega)

/-- The phase-aligned unweighted correlation survives the linear ramp. -/
theorem ramp (s h : ℕ) (hs : 0 < s) (g : ℕ → ℂ) :
    ∑ j ∈ range h, ((s+j : ℂ)/(s+h))*g j/(s+j) =
    (∑ j ∈ range h, g j)/(s+h) := by
  rw [sum_div]
  apply sum_congr rfl
  intro j _
  have hn : (s+j : ℂ) ≠ 0 := by exact_mod_cast (show s+j ≠ 0 by omega)
  field_simp

end LocalIntervals
#print axioms LocalIntervals.geometry
#print axioms LocalIntervals.assigned
#print axioms LocalIntervals.endpoint
#print axioms LocalIntervals.ramp
