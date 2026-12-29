import Mathlib.Tactic

/-! Arithmetic and translation estimates for the angle experiment. -/
namespace AngleSampling
open Finset

/-- Real form of the congruence change at a convergent. -/
theorem convergent {a b c d p q t v : ℝ}
    (hc : 0 < c) (hd : 0 < d) (ha : 0 < a)
    (hq : q = a*d) (hp : p = c*v-b*d)
    (h : q * |q*t-p| ≤ 1) :
    (a*c)*d*|d*((a*t+b)/c)-v| ≤ 1 := by
  have e : d*((a*t+b)/c)-v = (q*t-p)/c := by
    rw [hq,hp]; field_simp; ring
  rw [e, abs_div, abs_of_pos hc]
  calc
    _ = q * |q*t-p| := by rw [hq]; field_simp
    _ ≤ _ := h

/-- The gain at one transformed denominator. -/
theorem gain {H d z : ℝ} (hH : 0 ≤ H) (hd : 0 < d)
    (hz : 0 < z) (h : H*d*z ≤ 1) :
    H^2 ≤ 1 / (d^2 * z^2) := by
  rw [le_div_iff₀ (by positivity)]
  have k := pow_le_pow_left₀ (by positivity) h 2
  rw [mul_pow,mul_pow,one_pow] at k
  linarith

/-- Elementary Euler-product bound in order of increasing prime divisors. -/
theorem product_bound (n : ℕ) (p : ℕ → ℝ)
    (h : ∀ i < n, (i:ℝ)+2 ≤ p i) :
    ∏ i ∈ range n, (p i/(p i-1)) ≤ (n:ℝ)+1 := by
  induction n with
  | zero => simp
  | succ n ih =>
    have lo := h n (by omega)
    have hn : 0 < p n - 1 := by linarith [Nat.cast_nonneg (α:=ℝ) n]
    rw [prod_range_succ, Nat.cast_succ]
    refine le_trans (mul_le_mul_of_nonneg_right (ih fun i hi => h i (by omega))
      (show 0 ≤ p n/(p n-1) from div_nonneg (by linarith) hn.le)) ?_
    rw [← mul_div_assoc,div_le_iff₀ hn]
    linarith

/-- A translation discrepancy at one positive time forces linear discrepancy
at each sufficiently small translation once continuity is used. -/
theorem translate (p : ℝ → ℝ) (hp : ∀ x, 0 ≤ p x)
    (hsub : ∀ x y, p (x+y) ≤ p x + p y)
    (hzero : p 0 = 0) (n : ℕ) {t h : ℝ}
    (hh : 0 ≤ h) (hn : n*h ≤ t) (hk : p t/2 ≤ p (n*h)) :
    h*p t ≤ 2*t*p h := by
  have k (m : ℕ) : p (m*h) ≤ m*p h := by
    induction m with
    | zero => simp [hzero]
    | succ m ih =>
      rw [Nat.cast_succ, add_mul, one_mul, add_mul, one_mul]
      exact le_trans (hsub _ _) (add_le_add_left ih _)
  linarith only [mul_le_mul_of_nonneg_left (hk.trans (k n)) hh,
    mul_le_mul_of_nonneg_right hn (hp h)]


/-- Summation of the fourth moment estimate for a collection of dyadic bands. -/
theorem bands {ι κ : Type*} (H : Finset ι) (K : Finset κ)
    (w : ι → κ → ℝ) (g : κ → ℝ) (B : ℝ)
    (hw : ∀ i ∈ H, ∀ j ∈ K, 0 ≤ w i j) (hb : 0 ≤ B)
    (row : ∀ i ∈ H, ∑ j ∈ K, w i j ≤ B) (col : ∀ j ∈ K, ∑ i ∈ H, w i j ≤ B) :
    ∑ i ∈ H, (∑ j ∈ K, w i j * g j)^2 ≤ B^2 * ∑ j ∈ K, (g j)^2 := by
  calc
    _ ≤ ∑ i ∈ H, B * ∑ j ∈ K, w i j * (g j)^2 := by
      refine sum_le_sum fun i hi => ?_
      have h := sum_mul_sq_le_sq_mul_sq K
        (fun j => Real.sqrt (w i j)) (fun j => Real.sqrt (w i j) * g j)
      have e₀ : ∑ j ∈ K, Real.sqrt (w i j) * (Real.sqrt (w i j) * g j) =
          ∑ j ∈ K, w i j * g j := by
        refine sum_congr rfl fun j hj => ?_
        rw [← mul_assoc, ← sq, Real.sq_sqrt (hw i hi j hj)]
      have e₁ : ∑ j ∈ K, Real.sqrt (w i j)^2 = ∑ j ∈ K, w i j :=
        sum_congr rfl fun j hj => Real.sq_sqrt (hw i hi j hj)
      have e₂ : ∑ j ∈ K, (Real.sqrt (w i j) * g j)^2 =
          ∑ j ∈ K, w i j * (g j)^2 := by
        refine sum_congr rfl fun j hj => ?_
        rw [mul_pow, Real.sq_sqrt (hw i hi j hj)]
      rw [e₀,e₁,e₂] at h
      exact h.trans (mul_le_mul_of_nonneg_right (row i hi)
        (sum_nonneg fun j hj => mul_nonneg (hw i hi j hj) (sq_nonneg _)))
    _ ≤ _ := by
      rw [← mul_sum,sum_comm,sq B,mul_assoc]
      refine mul_le_mul_of_nonneg_left ?_ hb
      rw [mul_sum]
      refine sum_le_sum fun j hj => ?_
      rw [← sum_mul]
      exact mul_le_mul_of_nonneg_right (col j hj) (sq_nonneg _)

/-- The mismatch of the translated integer approximation is at least
the long-translation gain divided by the length of the chain. -/
theorem mismatch {h c D k m err p q : ℝ}
    (hh : 0 ≤ h) (hc : 0 ≤ c) (hp : 0 ≤ p)
    (hk : k*h ≤ 5*c) (h1 : m ≤ 16*D^2*(k*p))
    (h2 : p ≤ q + err) (h3 : 160*c*D^2*err ≤ h*m) :
    h*m ≤ 160*c*D^2*q := by
  linarith only [mul_le_mul_of_nonneg_left h1 hh,
    mul_le_mul_of_nonneg_right hk (show 0 ≤ D^2*p by positivity),
    mul_le_mul_of_nonneg_left h2 (show 0 ≤ c*D^2 by positivity),h3]

end AngleSampling
#print axioms AngleSampling.convergent
#print axioms AngleSampling.gain
#print axioms AngleSampling.product_bound
#print axioms AngleSampling.translate
#print axioms AngleSampling.bands
#print axioms AngleSampling.mismatch
