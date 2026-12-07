import Mathlib

namespace BinomialWindow

/-- The exact two prime intervals above the central coefficient. -/
theorem near_center {k h p : ℕ} (hk : 10 ≤ k) (hh : 2*h ≤ k)
    (hp : p.Prime) (hlo : k < 2*p) (hhi : p ≤ k) :
    p ∣ (2*k+h).choose k ↔
      4*p ≤ 2*k+h ∨ (k+h < 2*p ∧ 3*p ≤ 2*k+h) := by
  have hn : 0 < 2*k+h := by omega
  have hs : 2*k+h < p^2 := by
    have h6 : 6 ≤ p := by omega
    nlinarith [Nat.mul_le_mul_left p h6]
  have hfac := Nat.factorization_choose (n:=2*k+h) (k:=k) (b:=2)
    hp (by omega) (Nat.log_lt_of_lt_pow hn.ne' hs)
  have hnz : (2*k+h).choose k ≠ 0 := (Nat.choose_pos (by omega)).ne'
  have hcarry : p ∣ (2*k+h).choose k ↔ p ≤ k%p + (k+h)%p := by
    have hI : Finset.Ico 1 2 = ({1} : Finset ℕ) := by decide
    rw [hI] at hfac
    have hd : 2*k+h-k=k+h := by omega
    simp only [hd] at hfac
    by_cases test : p ≤ k%p+(k+h)%p
    · have hv : ((2*k+h).choose k).factorization p ≠ 0 := by simp [hfac,test]
      exact iff_of_true (Nat.dvd_of_factorization_pos hv) test
    · have hv : ((2*k+h).choose k).factorization p = 0 := by simp [hfac, Nat.lt_of_not_ge test]
      exact iff_of_false (fun d => (hp.factorization_pos_of_dvd hnz d).ne' hv) test
  rw [hcarry]
  have hmod : k%p=k-p := by
    rw [Nat.mod_eq_sub_mod hhi, Nat.mod_eq_of_lt (by omega)]
  have hge : p ≤ k+h := by omega
  rw [hmod, Nat.mod_eq_sub_mod hge]
  by_cases h : k+h < 2*p
  · rw [Nat.mod_eq_of_lt (by omega)]
    omega
  · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
    omega

#print axioms near_center
end BinomialWindow
