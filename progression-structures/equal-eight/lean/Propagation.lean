import Mathlib.Data.Nat.Basic
import Mathlib.Data.Int.Basic
import Mathlib.Tactic.Ring

namespace Propagation

/-- Repeatedly inheriting a nonzero coefficient at shifted exponents is
inconsistent with ever larger common divisors. -/
theorem impossible (s r g : ℕ → ℕ) (hs : 0 < s 0) (r0 : r 0 = 0)
    (grow : ∀ n, s (n+1) = 8 * s n)
    (inherit : ∀ n, r (n+1) = r n + s n)
    (step : ∀ n, g n ∣ s n) (coeff : ∀ n, g n ∣ r n)
    (large : ∀ a, ∃ n, a < g n) : False := by
  have eq (n : ℕ) : s n = 7 * r n + s 0 := by
    induction n with
    | zero => omega
    | succ n ih => rw [grow,inherit]; omega
  obtain ⟨n,hn⟩ := large (s 0)
  have dvd : g n ∣ s 0 := by
    have sub : s 0 = s n - 7 * r n := by have := eq n; omega
    rw [sub]
    exact Nat.dvd_sub (step n) (dvd_mul_of_dvd_right (coeff n) _)
  exact Nat.not_le_of_gt hn (Nat.le_of_dvd hs dvd)

/-- The inherited coefficient stays before the discarded remainder. -/
theorem safe (s r m : ℕ) (h : 7*r ≤ s) (h' : 8*s < 7*m) :
    r+s < m ∧ 7*(r+s) ≤ 8*s := by omega

/-- Two distinct first discrepancies cannot persist with a fixed gap. -/
theorem gap (h e g : ℕ) (gt : h < e) (large : e < g) (same : g ∣ e-h) :
    False := by
  have := Nat.le_of_dvd (by omega : 0 < e-h) same
  omega

/-- The truncated update transfers a nonzero coefficient forever. -/
theorem transfer (s r m : ℕ → ℕ) (c : ℕ → ℕ → ℤ)
    (sign : ℕ → ℤ)
    (nonzero : ∀ n, sign n ≠ 0)
    (init : c 0 0 ≠ 0) (r0 : r 0 = 0)
    (grow : ∀ n, s (n+1) = 8 * s n)
    (inherit : ∀ n, r (n+1) = r n + s n)
    (trunc : ∀ n, 8 * s n < 7 * m n)
    (update : ∀ n k, k + s n < m n →
        c (n+1) (k + s n) = sign n * c n k) :
    ∀ n, c n (r n) ≠ 0 ∧ 7 * r n ≤ s n := by
  intro n
  induction n with
  | zero => rw [r0]; exact ⟨init,by omega⟩
  | succ n ih =>
    obtain ⟨small,bound⟩ := safe _ _ _ ih.2 (trunc n)
    rw [inherit, grow, update n _ small]
    exact ⟨mul_ne_zero (nonzero n) ih.1,bound⟩

#print axioms transfer
#print axioms impossible
#print axioms safe
#print axioms gap
end Propagation
