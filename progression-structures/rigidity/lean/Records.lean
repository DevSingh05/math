import Mathlib.Tactic

/-!
Norm, covariance and finite counting inequalities in ManySpeeds.
The spectral separation and conditional ranks are analytic inputs.
-/
namespace ManySpeeds
open Finset

theorem projected {I : Type*} (s : Finset I) {N L R : ℝ} (k : ℕ) (v : I → ℝ)
    (hN : 0 ≤ N) (hL : 0 < L) (hR : 0 < R)
    (hcard : (s.card:ℝ) ≤ L*k) (h : ∀ j ∈ s, v j ≤ N/(L*R)) :
    ∑ j ∈ s, v j ≤ N*k/R := by
  calc
    _ ≤ ∑ _ ∈ s, N/(L*R) := sum_le_sum h
    _ = s.card * (N/(L*R)) := by rw [sum_const,nsmul_eq_mul]
    _ ≤ (L*k)*(N/(L*R)) := mul_le_mul_of_nonneg_right hcard (by positivity)
    _ = _ := by field_simp

theorem band {N k s R r z : ℝ} (hn : 0 < N) (hr : 0 < R)
    (hs : 0 < s) (h : z^2 ≤ (N*k/R)*((1+N/R)*s))
    (hsmall : k ≤ r^2*s) (hp : R ≤ N) (hr0 : 0 ≤ r) :
    |z| / N ≤ 2*r*s/R := by
  have a : N*k/R ≤ N*(r^2*s)/R := by gcongr
  have b : 1+N/R ≤ 2*N/R := by
    field_simp
    linarith
  have hmain : z^2 ≤ (N*(r^2*s)/R)*((2*N/R)*s) := by
    apply le_trans h
    exact mul_le_mul a (mul_le_mul_of_nonneg_right b hs.le) (by positivity) (by positivity)
  have e : (N*(r^2*s)/R)*((2*N/R)*s) = 2*(N*r*s/R)^2 := by ring
  rw [e] at hmain
  apply (div_le_iff₀ hn).mpr
  have u : 0 ≤ 2*r*s/R*N := by positivity
  by_contra! hf
  have hsq := pow_lt_pow_left₀ hf u (show (2:ℕ) ≠ 0 by decide)
  rw [sq_abs, show 2*r*s/R*N = 2*(N*r*s/R) by ring, mul_pow] at hsq
  linarith [sq_nonneg (N*r*s/R)]

theorem mismatch {I : Type*} (s : Finset I) (f g : I → ℝ)
    (hf : ∀ i ∈ s, f i = 1 ∨ f i = -1)
    (hg : ∀ i ∈ s, g i = 1 ∨ g i = -1)
    (bound : 8*(s.filter (fun i => f i ≠ g i)).card ≤ s.card) :
    (3:ℝ)/4*s.card ≤ ∑ i ∈ s, f i*g i := by
  classical
  have eq (i) (hi : i ∈ s) :
      f i*g i = 1-2*(if f i ≠ g i then 1 else 0:ℝ) := by
    rcases hf i hi with hp|hp <;> rcases hg i hi with hq|hq <;> norm_num [hp,hq]
  rw [sum_congr rfl eq,sum_sub_distrib,← mul_sum,← sum_filter]
  simp only [sum_const,nsmul_eq_mul,mul_one]
  have b : (8:ℝ)*(s.filter (fun i => f i ≠ g i)).card ≤ s.card := by exact_mod_cast bound
  linarith

end ManySpeeds
#print axioms ManySpeeds.projected
#print axioms ManySpeeds.band
#print axioms ManySpeeds.mismatch
