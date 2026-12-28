import Mathlib.Tactic

namespace Secant
open Finset

/-- Weighted form of convexity in one variable. -/
def ThreePoint (V : ℝ → ℝ) : Prop :=
  ∀ l m r, l ≤ m → m ≤ r →
    (r-l)*V m ≤ (r-m)*V l + (m-l)*V r

theorem outside {V : ℝ → ℝ} (hv : ThreePoint V) (s a y : ℝ)
    (ha : 0 < a) (hy : a ≤ |y|) :
    (V (s+a)+V (s-a))/2 + y*((V (s+a)-V (s-a))/(2*a)) ≤ V (s+y) := by
  field_simp
  rcases le_abs.mp hy with hp | hn
  · linarith only [hv (s-a) (s+a) (s+y) (by linarith) (by linarith)]
  · linarith only [hv (s+y) (s-a) (s+a) (by linarith) (by linarith)]

/-- Each secant uses a different function, determined by the remaining
number of increments. No independence of the actual increments is required. -/
theorem path (V : ℕ → ℝ → ℝ) (s y : ℕ → ℝ) (a : ℝ) (n : ℕ)
    (ha : 0 < a) (step : ∀ i, s (i+1)=s i+y i)
    (hy : ∀ i, a ≤ |y i|) (hc : ∀ i, ThreePoint (V i))
    (avg : ∀ i x, V i x = (V (i+1) (x+a)+V (i+1) (x-a))/2) :
    V 0 (s 0) +
     ∑ i ∈ range n, y i*((V (i+1) (s i+a)-V (i+1) (s i-a))/(2*a)) ≤ V n (s n) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [sum_range_succ, ← add_assoc, step]
    refine (add_le_add_left ih _).trans ?_
    rw [avg n (s n)]
    exact outside (hc (n+1)) _ _ _ ha (hy n)

theorem removed {c M r : ℝ} (hc : 0 < c) (hm : 0 < M)
    (hr : 0 ≤ r) (h : c*Real.sqrt M ≤ Real.sqrt r + c*Real.sqrt M/2) :
    c^2*M/4 ≤ r := by
  have e : c*Real.sqrt M/2 ≤ Real.sqrt r := by linarith
  have sq := pow_le_pow_left₀ (by positivity) e 2
  rw [div_pow,mul_pow,Real.sq_sqrt hm.le,Real.sq_sqrt hr] at sq
  norm_num at sq
  linarith

theorem gain {h risk corr p : ℝ} (hh : 0 ≤ h) (hc : corr ≤ -h) (hp : p ≤ 1) :
    risk + 2*h*corr + h^2*p ≤ risk - h^2 := by
  nlinarith [mul_le_mul_of_nonneg_left hp (sq_nonneg h)]

#print axioms outside
#print axioms path
#print axioms removed
#print axioms gain
end Secant
