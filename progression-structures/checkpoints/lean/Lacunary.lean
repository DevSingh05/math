import Mathlib.Tactic

/-! Finite inequalities for sparse moves on a fixed signing. -/

namespace Lacunary
open Finset

/-- A signed gain cannot be negative at a site prescribed the opposite colour. -/
theorem prescribed {s x y : ℝ} (hs : s = 1 ∨ s = -1) (hx : x = -s)
    (hy : y = 1 ∨ y = -1) :
    s * (y-x) = if y = s then 2 else 0 := by
  rcases hs with rfl|rfl <;> rcases hy with rfl|rfl <;> norm_num [hx]

/-- After conditioning, the change probability still exceeds half the inverse cap. -/
theorem conditionalChange {s a b p : ℝ} (hs : 0 ≤ s) (h1 : s ≤ 1) (ha : 0 < a)
    (ha' : a ≤ 1+s/12) (hp : s/3 ≤ p) (hb : 2*p - s/12 ≤ b) :
    s/2 ≤ b/a := by
  rw [le_div_iff₀ ha]
  nlinarith

/-- A bound on the total of the early gains and individual lower bounds for the
late gains yield many starts with a large net gain. Here s is the inverse cap. -/
theorem manyStarts {α ι : Type*} (A : Finset α) (J : Finset ι)
    (f : α → ℝ) (early : α → ℝ) (g : ι → α → ℝ) (s k : ℝ)
    (hs : 0 ≤ s) (hk : 0 < k) (hl : k ≤ 2*(J.card : ℝ))
    (hadd : ∀ a ∈ A, f a = early a + ∑ i ∈ J, g i a)
    (hf : ∀ a ∈ A, f a ≤ 2*k)
    (he : -(A.card : ℝ)*s*k/6 ≤ ∑ a ∈ A, early a)
    (hg : ∀ i ∈ J, (A.card : ℝ)*s ≤ ∑ a ∈ A, g i a) :
    (A.card : ℝ)*s/12 ≤ ((A.filter fun a => k*s/6 ≤ f a).card : ℝ) := by
  have hsum : ∑ a ∈ A, f a = (∑ a ∈ A, early a) + ∑ i ∈ J, ∑ a ∈ A, g i a := by
    rw [sum_congr rfl hadd, sum_add_distrib, sum_comm (s := A) (t := J)]
  have htail := sum_le_sum hg
  rw [sum_const, nsmul_eq_mul] at htail
  have hlow : (A.card : ℝ)*s*k/3 ≤ ∑ a ∈ A, f a := by
    have hh := mul_le_mul_of_nonneg_right hl (show 0 ≤ (A.card : ℝ)*s by positivity)
    linarith
  have hup : ∀ a ∈ A, f a ≤ k*s/6 + (if k*s/6 ≤ f a then 2*k else 0) := by
    intro a ha
    split
    · linarith [hf a ha, mul_nonneg hk.le hs]
    · linarith
  have h := hlow.trans (sum_le_sum hup)
  rw [sum_add_distrib, ← sum_filter, sum_const, sum_const, nsmul_eq_mul, nsmul_eq_mul] at h
  apply le_of_mul_le_mul_right _ hk
  linarith

/-- For comparison, the absolute gain of k moves can never exceed 2k. -/
theorem moveCost {ι : Type*} (J : Finset ι) (x y : ι → ℝ)
    (hx : ∀ i ∈ J, |x i| ≤ 1) (hy : ∀ i ∈ J, |y i| ≤ 1) :
    |∑ i ∈ J, (y i-x i)| ≤ 2*(J.card : ℝ) := by
  refine (abs_sum_le_sum_abs _ _).trans ?_
  have h : ∀ i ∈ J, |y i-x i| ≤ (2 : ℝ) := by
    intro i hi
    linarith [abs_sub (y i) (x i), hx i hi, hy i hi]
  have hu := sum_le_sum h
  rw [sum_const, nsmul_eq_mul] at hu
  linarith

/-- Simultaneous cancellation from the same prescribed signs in several rows. -/
theorem commonGaps {ι : Type*} (X : Finset ι) (R B : ι → ℝ) (L : ℝ)
    (h : ∀ i ∈ X, |R i-L| ≤ B i) : ∀ i ∈ X, L-B i ≤ R i := by
  intro i hi
  linarith [(abs_le.mp (h i hi)).1]

end Lacunary
#print axioms Lacunary.prescribed
#print axioms Lacunary.conditionalChange
#print axioms Lacunary.manyStarts
#print axioms Lacunary.moveCost
#print axioms Lacunary.commonGaps

namespace Lacunary

/-- Moving the next site instead of the current site changes the gain at some
nearby start, provided the step-d row is nonconstant within the given length. -/
theorem adjacentChoice (y : ℕ → ℤ) (d r : ℕ)
    (hy : ∀ n, y n = 1 ∨ y n = -1)
    (h : ∃ k ≤ r, y (d*k) ≠ y 0) :
    ∃ a < d*r, y (a+1) - y a ≠ y (a+d+1) - y (a+d) := by
  by_contra! he
  have hi : ∀ n ≤ d*r, y (n+d)-y n = y d-y 0 := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      intro hn
      have ho := he n (by omega)
      have hl := ih (by omega)
      rw [Nat.succ_add, Nat.succ_eq_add_one]
      omega
  obtain ⟨k,hk,hd⟩ := h
  have hr : 1 ≤ r := by
    by_contra! hr
    have heq : k = 0 := by omega
    simp [heq] at hd
  have ht := hi d (by simpa using Nat.mul_le_mul_left d hr)
  have hz : y d = y 0 := by
    have hu := hy 0
    have hv := hy d
    have hw := hy (d+d)
    omega
  apply hd
  clear hd
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Nat.mul_succ]
    have hstep := hi (d*k) (Nat.mul_le_mul_left d (by omega))
    have hp := ih (by omega)
    omega

/-- Widely separated readings imply a large prefix after differencing. -/
theorem prefixFork {a b c e B R : ℝ} (ha : |a| ≤ B) (hb : |b| ≤ B)
    (hc : |c| ≤ B) (he : |e| ≤ B) (h : 2*R ≤ (a-b)-(c-e)) : R ≤ 2*B := by
  linarith [(abs_le.mp ha).2, (abs_le.mp hb).1, (abs_le.mp hc).1, (abs_le.mp he).2]

end Lacunary
#print axioms Lacunary.adjacentChoice
#print axioms Lacunary.prefixFork
