import Mathlib

/-! Small arithmetic steps in the cubic rank-two and formal-series arguments.
These statements do not formalize the passage from dice to the input equations. -/
namespace RankChecks

/-- The only half-integral slopes compatible with the trace and the third bit. -/
theorem half_slope (T m t : ℤ)
    (ht : 0 ≤ T ∧ T ≤ 3) (hm : m % 2 = 1)
    (he : 1 - T + m = 0 ∨ 1 - T + m = 1)
    (hp : (3*t + m*T) % 2 = 0)
    (hl : 0 < t ∨ 0 < t + m)
    (hu : t < 2 ∨ t + m < 2) :
    (m = -1 ∧ T = 0 ∧ t = 2) ∨
    (m = 1 ∧ T = 1 ∧ t = 1) ∨
    (m = 1 ∧ T = 2 ∧ t = 0) ∨
    (m = 3 ∧ T = 3 ∧ (t = -1 ∨ t = 1)) := by
  rcases ht with ⟨lo,hi⟩
  interval_cases T <;> simp at hp <;> omega

theorem small_norm (T L N : ℤ)
    (lo : 0 ≤ T) (hi : T ≤ 3) (hn : 1 ≤ N) (hl : N ≤ L - T)
    (h : 2*L ≤ 6 + T*(T-1)) :
    (¬ (8 ∣ N)) ∧ (¬ (8 ∣ (1 - T + L - N))) := by
  interval_cases T <;> norm_num at h <;> omega

/-- Two distinct elements of the digit set differ by two. -/
theorem doubled_departure (g u v : ℤ)
    (hu : u = 0 ∨ u = 1 ∨ u = g) (hv : v = 0 ∨ v = 1 ∨ v = g)
    (h : u - v = 2 ∨ u - v = -2) :
    g = -2 ∨ g = -1 ∨ g = 2 ∨ g = 3 := by omega

theorem binary_departure (h L x y : ℤ) (hh : 2 ≤ h)
    (hx : x=0 ∨ x=1) (hy : y=0 ∨ y=1) (he : x=h*L+y) :
    L=0 := by
  have hb : -1 ≤ h*L ∧ h*L ≤ 1 := by omega
  by_contra hn
  rcases (show L ≤ -1 ∨ 1 ≤ L by omega) with hL | hL
  · have h' := mul_le_mul_of_nonneg_left hL (by omega : 0 ≤ h)
    linarith
  · have h' := mul_le_mul_of_nonneg_left hL (by omega : 0 ≤ h)
    linarith

theorem split_bits (t s r e : ℤ)
    (ht : t=0 ∨ t=1)
    (h1 : r+1-s=0 ∨ r+1-s=1) (h2 : r+1-t=0 ∨ r+1-t=1)
    (h3 : r=0 ∨ r=1) (h4 : r+t-s=0 ∨ r+t-s=1)
    (he : e = r+1-s) :
    (t=0 ∧ r=0 ∧ s=0 ∧ e=1) ∨ (t=1 ∧ (s=r ∨ s=r+1)) := by omega

theorem cubic_rationalization {K : Type*} [CommRing K] (a T L N x : K)
    (h : a^3-T*a^2+L*a-N=0) :
    (1+a*x)*(1+(T-a)*x+(L-T*a+a^2)*x^2) = 1+T*x+L*x^2+N*x^3 := by
  linear_combination x^3*h

theorem no_third_step (T k : ℤ)
    (ht : T=0 ∨ T=1 ∨ T=3) (hk : k≠0 ∧ k≠1)
    (h : 1-T+2*k=0 ∨ 1-T+2*k=1 ∨ 1-T+2*k=2) :
    T=3 ∧ k=2 := by omega

#print axioms half_slope
#print axioms small_norm
#print axioms doubled_departure
#print axioms binary_departure
#print axioms split_bits
#print axioms cubic_rationalization
#print axioms no_third_step
end RankChecks
