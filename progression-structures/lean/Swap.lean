import Mathlib.Tactic

/-! # The swap argument
A dyadic separation condition on the exponents forces distinct subset
sums modulo the tested step. A second calculation bounds the maximum
of the three-factor product. -/
namespace Swap
open Finset

def addDigits (w : ℕ → ℤ) (b : ℕ → Bool) (n : ℕ) : ℤ :=
  ∑ i ∈ range n, if b i then w i else 0

theorem digit_difference (w : ℕ → ℤ) (b c : ℕ → Bool) (n : ℕ) :
    addDigits w b n - addDigits w c n =
      ∑ i ∈ range n, ((if b i then w i else 0) - (if c i then w i else 0)) := by
  unfold addDigits
  rw [sum_sub_distrib]

/-- Here hsep supplies a divisor for each digit dividing all higher
digits as well as q, but failing to divide that digit. -/
theorem distinct (w : ℕ → ℤ) (q : ℤ) (n : ℕ)
    (hsep : ∀ i < n, ∃ d : ℤ, d ∣ q ∧ ¬ d ∣ w i ∧ ∀ j, i < j → j < n → d ∣ w j)
    (b c : ℕ → Bool) (he : q ∣ addDigits w b n - addDigits w c n) :
    ∀ i < n, b i = c i := by
  by_contra! h
  let P := fun i => i < n ∧ b i ≠ c i
  have ex : ∃ i, P i := h
  let i := Nat.find ex
  have hi : P i := Nat.find_spec ex
  obtain ⟨d,hd,hno,hj⟩ := hsep i hi.1
  let g := fun k => (if b k then w k else 0) - (if c k then w k else 0)
  have hh : d ∣ ∑ k ∈ range n, g k := by
    rw [digit_difference] at he
    exact hd.trans he
  have diff : d ∣ ∑ k ∈ (range n).erase i, g k := by
    apply Finset.dvd_sum
    intro k hk
    obtain ⟨hne, hlt⟩ := mem_erase.mp hk
    have hk0 := mem_range.mp hlt
    rcases lt_or_gt_of_ne hne with hki | hik
    · have e : b k = c k := by
        by_contra hnc
        exact (Nat.find_min ex hki) ⟨hk0,hnc⟩
      simp [g,e]
    · have dvd := hj k hik hk0
      unfold g
      split <;> split <;> simp [dvd]
  have eq := add_sum_erase (range n) g (mem_range.mpr hi.1)
  have key : d ∣ g i := by
    rw [← eq] at hh
    exact (dvd_add_left diff).mp hh
  have ne := hi.2
  unfold g at key
  cases h1 : b i <;> cases h2 : c i <;> simp [h1,h2,hno] at key ne

theorem peak {R a b c x y z : ℝ}
    (hr : 1 ≤ R) (hx : 0 ≤ x) (hy : 0 ≤ y) (hz : 0 ≤ z)
    (h₁ : 4*x + a^2 = 4) (h₂ : 4*y + b^2 = 4) (h₃ : 4*z + c^2 = 4)
    (h : 2 ≤ R * max a (max b c)) :
    x*y*z ≤ 1-1/R^2 := by
  have x1 : x ≤ 1 := by nlinarith [sq_nonneg a]
  have y1 : y ≤ 1 := by nlinarith [sq_nonneg b]
  have z1 : z ≤ 1 := by nlinarith [sq_nonneg c]
  have lt (p t : ℝ) (eq : 4*p + t^2 = 4) (hh : 2 ≤ R*t) : p ≤ 1-1/R^2 := by
    have le := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 2) hh 2
    rw [mul_pow] at le
    have hR : 0 < R := by linarith
    rw [le_sub_comm, div_le_iff₀ (by positivity : 0 < R^2)]
    nlinarith [congrArg (fun u => R^2*u) eq]
  rcases max_choice a (max b c) with ha|hbc
  · rw [ha] at h
    apply le_trans _ (lt _ _ h₁ h)
    simpa using mul_le_mul (mul_le_mul (le_refl x) y1 hy hx) z1 hz (by positivity)
  · rw [hbc] at h
    rcases max_choice b c with hb|hc
    · rw [hb] at h
      apply le_trans _ (lt _ _ h₂ h)
      simpa using mul_le_mul (mul_le_mul x1 (le_refl y) hy (by norm_num)) z1 hz (by positivity)
    · rw [hc] at h
      apply le_trans _ (lt _ _ h₃ h)
      simpa using mul_le_mul (mul_le_mul x1 y1 hy (by norm_num)) (le_refl z) hz (by positivity)

theorem absorb {p f norm eps : ℝ} (hp : 0 ≤ p) (hf : 0 ≤ f)
    (he : 0 < eps) (h : eps ≤ norm) :
    p*f / norm ≤ p*f / eps := by gcongr

#print axioms digit_difference
#print axioms distinct
#print axioms peak
#print axioms absorb
end Swap
