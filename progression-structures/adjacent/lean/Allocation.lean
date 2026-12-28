import Mathlib.Tactic

/-! Algebra and level induction for the allocation of divisors to neighbouring steps. -/
namespace Adjacent
open Finset

/-- If a competitor has another index at a known ratio on the other form,
the new congruence has a nonzero constant coefficient. -/
theorem transfer {a b s t ai N M L P Δ : ℤ}
    (hab : b * M = a * N)
    (hst : t * (ai * L - Δ) = s * (ai * M - Δ))
    (hp : P ∣ L) (hne : s ≠ t) (hd : Δ ≠ 0) :
    P ∣ ai*s*a*N + Δ*(t-s)*b ∧ Δ*(t-s) ≠ 0 := by
  have he : ai*s*a*N + Δ*(t-s)*b = ai*t*b*L := by
    linear_combination (-ai*s)*hab + (-b)*hst
  exact ⟨he.symm ▸ dvd_mul_of_dvd_right hp (ai*t*b), mul_ne_zero hd
    (sub_ne_zero.mpr (Ne.symm hne))⟩

/-- Two small competitors of one target produce a small ratio
to one another. In lowest terms its denominator can only decrease. -/
theorem competitor {x y z a b c d m B : ℕ}
    (hx : b*x=a*z) (hy : d*y=c*z)
    (hb : b ≤ m) (hc : c ≤ 2*m) (hm : 2*m^2 ≤ B) :
    (b*c)*x = (a*d)*y ∧ b*c ≤ B := by
  constructor
  · calc
      _ = c*(b*x) := by ring
      _ = a*(d*y) := by rw [hx,hy]; ring
      _ = _ := by ring
  · calc
      _ ≤ m*(2*m) := Nat.mul_le_mul hb hc
      _ = 2*m^2 := by ring
      _ ≤ _ := hm

/-- One integer cannot have prime factors in an empty range. -/
theorem no_prime {a Y : ℕ}
    (htop : ∀ p : ℕ, Nat.Prime p → p ∣ a → p ≤ Y)
    (hbottom : ∀ p : ℕ, Nat.Prime p → p ∣ a → Y < p) : a = 1 := by
  by_contra h
  obtain ⟨p,hp,hpa⟩ := Nat.exists_prime_and_dvd h
  exact (not_lt_of_ge (htop p hp hpa)) (hbottom p hp hpa)

/-- A shared divisor is impossible. Alive means both indices have reached
the current level. The two rejection rules and the excluded prime ranges
are hypotheses, as are the elementary numerical cutoffs. -/
theorem descent (H a b : ℕ) (Y A M : ℕ → ℕ) (alive high : ℕ → Prop)
    (pos : 0 < b) (different : b ≠ 1) (start : alive 0)
    (initial : ∀ p : ℕ, Nat.Prime p → p ∣ b → p ≤ Y 0)
    (final : ∀ p : ℕ, Nat.Prime p → p ∣ b → Y H < p)
    (size : ∀ i < H, alive i → (∀ p : ℕ, Nat.Prime p → p ∣ b → p ≤ Y i) →
        a ≤ M i ∧ b ≤ M i)
    (nostop : ∀ i < H, alive i → a ≤ M i → b ≤ M i → alive (i+1))
    (large : ∀ i < H, alive i → a ≤ M i → b ≤ M i → high i → b ≤ 2*A i)
    (low : ∀ i < H, alive i → ¬ high i → ∀ p : ℕ, Nat.Prime p → p ∣ b →
        p ≤ Y i → p ≤ Y (i+1))
    (gap : ∀ i < H, 2*A i < Y (i+1)) : False := by
  have step (i : ℕ) (hi : i ≤ H) : alive i ∧
      ∀ p : ℕ, Nat.Prime p → p ∣ b → p ≤ Y i := by
    induction i with
    | zero => exact ⟨start,initial⟩
    | succ j ih =>
      obtain ⟨hj,hp⟩ := ih (by omega)
      obtain ⟨ha,hb⟩ := size j hi hj hp
      refine ⟨nostop j hi hj ha hb, ?_⟩
      intro p hprime hdiv
      by_cases h : high j
      · exact (Nat.le_of_dvd pos hdiv).trans
          ((large j hi hj ha hb h).trans (gap j hi).le)
      · exact low j hi hj h p hprime hdiv (hp p hprime hdiv)
  exact different (no_prime (step H (le_refl H)).2 final)

end Adjacent

#print axioms Adjacent.transfer
#print axioms Adjacent.competitor
#print axioms Adjacent.descent
