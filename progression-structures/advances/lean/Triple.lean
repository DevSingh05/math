import Mathlib.Tactic

/-! Finite estimates in "Three copies at independent offsets". -/
namespace IndependentOffsets
open Finset
variable {ι : Type*}

theorem triple_bound (s : Finset ι) (x y z : ι → ℝ) :
    (∑ i ∈ s, x i * y i * z i)^4 ≤
      (∑ i ∈ s, (x i)^4)*(∑ i ∈ s, (y i)^4) * (∑ i ∈ s, (z i)^2)^2 := by
  have h := Finset.sum_mul_sq_le_sq_mul_sq s (fun i => x i * y i) z
  have g := Finset.sum_mul_sq_le_sq_mul_sq s (fun i => (x i)^2) (fun i => (y i)^2)
  have q (a : ℝ) : (a^2)^2 = a^4 := by ring
  simp_rw [q] at g
  simp_rw [mul_pow] at h
  rw [← q]
  exact (pow_le_pow_left₀ (sq_nonneg _) h 2).trans
    (by rw [mul_pow]; exact mul_le_mul_of_nonneg_right g (sq_nonneg _))

theorem three_exponents {γ : ℝ} :
    (1/2-2*γ)/4 + 1/8 + 1/4 = 1/2-γ/2 := by ring

theorem exponent_rows (γ : ℝ) (hg : 0 < γ) :
    (2+γ/10)*(1/2-γ/2) < 1-γ/10 := by nlinarith

theorem exponent_fractions (γ : ℝ) (hg : 0 < γ) :
    (2+γ/2)*(1/2-γ/2) < 1 := by nlinarith

theorem lag_bound (s : Finset ι) (x y : ι → ℝ) {E : ℝ}
    (h : ∑ i ∈ s, x i ^ 2 ≤ E) (g : ∑ i ∈ s, y i ^ 2 ≤ E) :
    ∑ i ∈ s, |x i| * |y i| ≤ E := by
  have p : ∑ i ∈ s, 2 * (|x i| * |y i|) ≤ ∑ i ∈ s, (x i ^ 2 + y i ^ 2) :=
    sum_le_sum fun i _ => by nlinarith [sq_nonneg (|x i|-|y i|), sq_abs (x i), sq_abs (y i)]
  rw [← mul_sum, sum_add_distrib] at p
  linarith

theorem energy (s : Finset ι) (w v : ι → ℝ) {E L m : ℝ}
    (he : 0 ≤ E) (hm : 3/4 ≤ m)
    (hw : ∑ i ∈ s, w i ≤ 1/8)
    (hv : ∀ i ∈ s, -(E*w i) ≤ v i)
    (hl : m*E + 2*∑ i ∈ s, v i ≤ L) : E/2 ≤ L := by
  have g := sum_le_sum hv
  rw [sum_neg_distrib, ← mul_sum] at g
  linarith [mul_le_mul_of_nonneg_left hw he, mul_le_mul_of_nonneg_right hm he]

theorem exceptional (s t : Finset ι) (w : ι → ℝ) {K : ℝ}
    (ht : t ⊆ s) (hw : ∀ i ∈ s, 0 ≤ w i)
    (hu : ∑ i ∈ s, w i ≤ K) (hb : ∀ i ∈ t, 1/8 ≤ w i) :
    (t.card : ℝ) ≤ 8*K := by
  have h := sum_le_sum hb
  rw [sum_const, nsmul_eq_mul] at h
  have g : ∑ i ∈ t, w i ≤ ∑ i ∈ s, w i :=
    sum_le_sum_of_subset_of_nonneg ht fun i hi _ => hw i hi
  linarith

theorem incompatible {a β m K e : ℝ}
    (hb : 0 < β) (hK : K*β < a/2) (he : e ≤ a*β/2)
    (low : a*β-e ≤ m) (up : m ≤ K*β^2) : False := by
  linarith [mul_lt_mul_of_pos_right hK hb]

#print axioms triple_bound
#print axioms three_exponents
#print axioms exponent_rows
#print axioms exponent_fractions
#print axioms lag_bound
#print axioms energy
#print axioms exceptional
#print axioms incompatible
end IndependentOffsets
