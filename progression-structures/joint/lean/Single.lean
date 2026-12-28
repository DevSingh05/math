import Mathlib.Tactic

/-! Elementary estimates from Single.tex for a nonlinear polynomial at comparable indices. -/
namespace OnePolynomial
open Finset

/-- Subtract the slope before estimating the signed lattice area. -/
theorem collinear {u v a b : ℤ} {K ε slope : ℝ}
    (hK : 0 ≤ K) (hsmall : 2*K*ε < 1)
    (hu : |(u:ℝ)| ≤ K) (hv : |(v:ℝ)| ≤ K)
    (ha : |(a:ℝ) - slope*u| ≤ ε) (hb : |(b:ℝ) - slope*v| ≤ ε) :
    u*b-v*a=0 := by
  have hm : |((u*b-v*a:ℤ):ℝ)| < 1 := by
    push_cast
    rw [show (u:ℝ)*b-v*a = u*((b:ℝ)-slope*v) - v*((a:ℝ)-slope*u) by ring]
    have h1 := mul_le_mul hu hb (abs_nonneg _) hK
    have h2 := mul_le_mul hv ha (abs_nonneg _) hK
    rw [← abs_mul] at h1 h2
    exact (abs_sub _ _).trans_lt (by linarith)
  have hi : |u*b-v*a| < 1 := by exact_mod_cast hm
  rw [abs_lt] at hi
  omega

/-- A nontrivial positive dilation cannot preserve another nonzero coefficient. -/
theorem coefficient {x a : ℝ} {m j : ℕ} (hj : j < m)
    (hx : 0 < x) (hone : x ≠ 1) (he : a*x^j = x^m*a) : a = 0 := by
  by_contra ha
  rw [mul_comm _ a] at he
  have eq := mul_left_cancel₀ ha he
  rcases lt_or_gt_of_ne hone with h | h
  · have hv : 1 < x⁻¹ := (one_lt_inv₀ hx).mpr h
    have ht := pow_lt_pow_right₀ hv hj
    rw [inv_pow, inv_pow, eq] at ht
    exact (lt_irrefl _) ht
  · exact (ne_of_lt (pow_lt_pow_right₀ h hj)) eq

/-- The small-denominator part costs O(N) when each denominator b occurs
at most K*b times. Every remaining pair costs at most the reciprocal of N. -/
theorem pair_sum {ι : Type*} (s : Finset ι) (b : ι → ℕ)
    (N K : ℕ) (hN : 0 < N) (hs : s.card ≤ N^2)
    (hb : ∀ t ∈ s, 0 < b t)
    (hm : ∀ q ∈ Icc 1 N, (s.filter fun t => b t = q).card ≤ K*q) :
    ∑ t ∈ s, 1 / (b t : ℝ) ≤ (K+1:ℝ)*N := by
  have hp : (0:ℝ) < N := by exact_mod_cast hN
  have he : ∀ t ∈ s, (1:ℝ)/b t ≤ (1:ℝ)/N +
      ∑ q ∈ Icc 1 N, if b t=q then (1:ℝ)/q else 0 := by
    intro t ht
    rw [sum_ite_eq]
    by_cases h : b t ≤ N
    · rw [if_pos (mem_Icc.mpr ⟨hb t ht,h⟩)]
      exact le_add_of_nonneg_left (by positivity)
    · rw [if_neg (fun h₁ => h (mem_Icc.mp h₁).2),add_zero]
      exact one_div_le_one_div_of_le hp (by exact_mod_cast (le_of_not_ge h))
  apply le_trans (sum_le_sum he)
  rw [sum_add_distrib,sum_comm (s := s) (t := Icc 1 N)]
  have h1 : ∑ _t ∈ s, (1:ℝ)/N ≤ N := by
    rw [sum_const,nsmul_eq_mul,mul_one_div]
    apply (div_le_iff₀ hp).mpr
    exact_mod_cast (show s.card ≤ N*N by simpa only [sq] using hs)
  have h2 : ∑ q ∈ Icc 1 N, ∑ t ∈ s, (if b t=q then (1:ℝ)/q else 0) ≤ N*(K:ℝ) := by
    calc
      _ ≤ ∑ _q ∈ Icc 1 N, (K:ℝ) := by
        refine sum_le_sum (fun q hq => ?_)
        rw [← sum_filter, sum_const,nsmul_eq_mul,mul_one_div]
        have hq0 : (0:ℝ) < q := by exact_mod_cast (show 0 < q from (mem_Icc.mp hq).1)
        exact (div_le_iff₀ hq0).mpr (by exact_mod_cast hm q hq)
      _ = _ := by rw [sum_const,nsmul_eq_mul,Nat.card_Icc]; simp
  linarith

end OnePolynomial

#print axioms OnePolynomial.collinear
#print axioms OnePolynomial.coefficient
#print axioms OnePolynomial.pair_sum
