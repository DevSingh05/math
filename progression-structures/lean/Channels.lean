import Mathlib.Data.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! Determinants and energy estimates for stationary Gaussian channels. -/

namespace Channels
open Finset

/-- Two errors from rounding multiples of the same angle give an integer determinant. -/
theorem determinant (p q a b : ℤ) (t : ℝ) :
    q * (p*t - a) - p * (q*t - b) = ((p*b - q*a : ℤ) : ℝ) := by
  push_cast
  ring

/-- A vanishing determinant identifies the old and new rational approximations. -/
theorem equal_ratios (p q a b : ℤ) (hp : 0 < p) (hq : 0 < q)
    (hd : p*b - q*a = 0) : (a:ℝ) / p = (b:ℝ) / q := by
  have ep : (p:ℝ) ≠ 0 := by positivity
  have eq : (q:ℝ) ≠ 0 := by positivity
  rw [div_eq_div_iff ep eq]
  exact_mod_cast (show a*q = b*p by linarith)

/-- At a nonzero integer determinant, a unit of separation pays for the short error. -/
theorem short_error (p q x y : ℝ) (d : ℤ)
    (hp : 0 ≤ p) (hq : 0 < q) (hpq : p ≤ q)
    (hd : q*x - p*y = d) :
    |x| ≤ (p/q)*|y| + q*(2*x^2 + y^2) := by
  have hmain : 0 ≤ q*(2*x^2 + y^2) := by positivity
  by_cases h : d = 0
  · rw [h,Int.cast_zero] at hd
    have hx : x = (p/q)*y := by
      rw [div_mul_eq_mul_div, eq_div_iff hq.ne']
      linarith
    calc
      |x| = (p/q)*|y| := by rw [hx, abs_mul, abs_of_nonneg (div_nonneg hp hq.le)]
      _ ≤ _ := le_add_of_nonneg_right hmain
  have hone : (1:ℝ) ≤ |(d:ℝ)| := by
    exact_mod_cast (show (1:ℤ) ≤ |d| by have := abs_pos.mpr h; omega)
  have hdet : (1:ℝ) ≤ q * (|x| + |y|) := by
    rw [← hd] at hone
    apply le_trans hone
    apply le_trans (abs_sub _ _)
    rw [abs_mul, abs_mul, abs_of_nonneg hq.le, abs_of_nonneg hp, mul_add]
    exact add_le_add (le_refl _) (mul_le_mul_of_nonneg_right hpq (abs_nonneg _))
  have hs : |x| *(|x| + |y|) ≤ 2*x^2 + y^2 := by
    nlinarith [sq_nonneg (|x| - |y|), sq_abs x, sq_abs y, sq_nonneg x, sq_nonneg y]
  calc
    |x| ≤ |x| * (q*(|x| + |y|)) := le_mul_of_one_le_right (abs_nonneg _) hdet
    _ = q * (|x| *(|x| + |y|)) := by ring
    _ ≤ q*(2*x^2 + y^2) := mul_le_mul_of_nonneg_left hs hq.le
    _ ≤ _ := le_add_of_nonneg_left (by positivity)

/-- Integrating the short-gap estimate on a finite probability space. -/
theorem cluster {ι : Type} (s : Finset ι) (w x y : ι → ℝ)
    (d : ι → ℤ) (p q r : ℝ)
    (hp : 0 ≤ p) (hq : 0 < q) (hpq : p ≤ q)
    (hw : ∀ i ∈ s, 0 ≤ w i)
    (hd : ∀ i ∈ s, q*x i - p*y i = d i)
    (hy : ∑ i ∈ s, w i * |y i| ≤ 2*r)
    (hx2 : ∑ i ∈ s, w i * (x i)^2 ≤ 4*r^2)
    (hy2 : ∑ i ∈ s, w i * (y i)^2 ≤ 4*r^2) :
    ∑ i ∈ s, w i * |x i| ≤ (p/q)*(2*r) + 12*q*r^2 := by
  calc
    _ ≤ ∑ i ∈ s, ((p/q)*(w i * |y i|) +
            q*(2*(w i * (x i)^2)+ w i*(y i)^2)) := by
      apply sum_le_sum
      intro i hi
      apply le_trans (mul_le_mul_of_nonneg_left
        (short_error p q (x i) (y i) (d i) hp hq hpq (hd i hi)) (hw i hi))
      exact le_of_eq (by ring)
    _ = (p/q)*(∑ i ∈ s, w i * |y i|) +
        q*(2*(∑ i ∈ s, w i * (x i)^2) + (∑ i ∈ s, w i * (y i)^2)) := by
      simp only [mul_sum, sum_add_distrib, mul_add]
    _ ≤ _ := by
      apply add_le_add (mul_le_mul_of_nonneg_left hy (by positivity))
      have hm := mul_le_mul_of_nonneg_left
        (show 2*(∑ i ∈ s, w i * (x i)^2) + (∑ i ∈ s, w i * (y i)^2)
          ≤ 12*r^2 by linarith) hq.le
      linarith

/-- Clean conversion from the cluster estimate to a bound for the cluster size. -/
theorem pack (n p q m r t u a : ℝ)
    (hn : 0 < n) (hq : 0 < q)
    (ht : 0 < t) (hu : 0 ≤ u) (hta : t ≤ a) (hmt : m*t^2 ≤ a)
    (hr : r = u*t) (h1 : n*p ≤ q) (h2 : n*q ≤ m)
    (h : a ≤ (p/q)*(2*r) + 12*q*r^2) :
    n ≤ 2*u + 12*u^2 := by
  subst r
  apply le_of_mul_le_mul_right _ (ht.trans_le hta)
  have h3 : n*(p/q) ≤ 1 := by
    rw [← mul_div_assoc, div_le_iff₀ hq]
    simpa using h1
  calc
    _ ≤ n*((p/q)*(2*(u*t)) + 12*q*(u*t)^2) := mul_le_mul_of_nonneg_left h hn.le
    _ = n*(p/q)*(2*(u*t)) + (n*q*t^2)*(12*u^2) := by ring
    _ ≤ 1*(2*(u*a)) + a*(12*u^2) :=
      add_le_add (mul_le_mul h3 (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hta hu) (by norm_num)) (by positivity) (by positivity))
        (mul_le_mul_of_nonneg_right
          ((mul_le_mul_of_nonneg_right h2 (sq_nonneg t)).trans hmt) (by positivity))
    _ = _ := by ring

/-- A single record length pays for all selected shorter dyadic lengths. -/
theorem degree_charge (m V w L : ℝ) (hw : 0 ≤ w)
    (hlo : m/2*w ≤ V) (hlen : L ≤ 2*m) : L*w ≤ 4*V := by
  have ht := mul_le_mul_of_nonneg_right hlen hw
  linarith

/-- A pair of adjacent approximation errors pays for the integer update. -/
theorem update_cost (p q x y m : ℝ) (hp : 0 ≤ p) (hq : 0 ≤ q)
    (hpm : p ≤ m) (hqm : q ≤ 2*m) :
    |q*x - p*y| ≤ 2*m * |x| + m * |y| := by
  apply le_trans (abs_sub _ _)
  rw [abs_mul, abs_mul, abs_of_nonneg hp, abs_of_nonneg hq]
  exact add_le_add (mul_le_mul_of_nonneg_right hqm (abs_nonneg _))
    (mul_le_mul_of_nonneg_right hpm (abs_nonneg _))

/-- A channel with a linear entropy lower bound must pay logarithmic cost. -/
theorem entropy_cost (b j c z : ℝ) (hj : 0 < j)
    (hc : 0 < c)
    (hz2 : z^2 ≤ b*j) (h : c*j ≤ z+b) :
    c^2*j ≤ 4*b ∨ c*j ≤ 2*b := by
  by_cases hsmall : c*j ≤ 2*b
  · exact Or.inr hsmall
  left
  have hp : (c*j)^2 ≤ (2*z)^2 := by
    apply pow_le_pow_left₀ (by positivity) (by linarith)
  apply le_of_mul_le_mul_right _ hj
  nlinarith

/-- A correlation test against signs gives an exact Hamming distance comparison. -/
theorem distance {ι : Type} (I : Finset ι) (x y : ι → ℤ)
    (hx : ∀ i ∈ I, x i = 1 ∨ x i = -1)
    (hy : ∀ i ∈ I, y i = 1 ∨ y i = -1) :
    (∑ i ∈ I, x i * y i) = (I.card : ℤ) - 2*((I.filter fun i => x i ≠ y i).card : ℤ) := by
  have hp : (∑ i ∈ I, x i * y i) = ∑ i ∈ I, (1 - 2*(if x i ≠ y i then (1:ℤ) else 0)) := by
    apply sum_congr rfl
    intro i hi
    rcases hx i hi with h | h <;> rcases hy i hi with k | k <;> norm_num [h,k]
  rw [hp, sum_sub_distrib, ← mul_sum, ← sum_filter]
  simp

end Channels

#print axioms Channels.determinant
#print axioms Channels.equal_ratios
#print axioms Channels.short_error
#print axioms Channels.cluster
#print axioms Channels.pack
#print axioms Channels.degree_charge
#print axioms Channels.update_cost
#print axioms Channels.entropy_cost
#print axioms Channels.distance
