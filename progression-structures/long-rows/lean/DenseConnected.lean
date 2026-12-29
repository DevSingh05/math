import Mathlib.Tactic

/-! Finite steps from the signed power-sum and adjacent-length refinements. -/
namespace DenseConnected
open Finset Real

/-- The positive part of the weighted sum, allowing the error
from the analytic approximation. -/
theorem signed_kernel {L W b total_abs total_real pos cost : ℝ}
    (hb : b ≤ 6*W) (hL : 160*W ≤ L)
    (ha : L/2 - 3*b/2 ≤ total_abs) (hr : -(3*b/2) ≤ total_real)
    (hp : 2*pos = total_abs + total_real) (he : cost ≤ 16*W) :
    3*L/32 ≤ pos - cost := by linarith

theorem extract_positive {ι : Type*} (s : Finset ι) (w a : ι → ℝ) {L : ℝ}
    (hl : 0 < L) (hw : ∀ i ∈ s, 0 ≤ w i)
    (hs : ∑ i ∈ s, w i ≤ L) (hp : 3*L/32 ≤ ∑ i ∈ s, w i * max 0 (a i)) :
    ∃ i ∈ s, 1/16 ≤ a i := by
  by_contra! h
  have ha : ∑ i ∈ s, w i * max 0 (a i) ≤ ∑ i ∈ s, w i * (1/16) :=
    sum_le_sum fun i hi => mul_le_mul_of_nonneg_left
      (max_le (by norm_num) (h i hi).le) (hw i hi)
  rw [← sum_mul] at ha
  linarith

/-- Polynomial identity underlying the two-sided triangular taper. -/
theorem taper {R : Type*} [CommSemiring R] (z : R) (n k : ℕ) :
    ∑ i ∈ range k, ∑ j ∈ range k, z^(n+i+j) =
      z^n * (∑ i ∈ range k, z^i)^2 := by
  simp_rw [pow_add, ← mul_sum, ← sum_mul, ← mul_sum]
  ring

/-- A central power sum above one half, with small tapered total,
forces a negative power sum nearby. -/
theorem negative_neighbour {ι : Type*} (s : Finset ι) (w a : ι → ℝ) {P : ℝ}
    (hp : 0 < P) (hw : ∀ i ∈ s, 0 ≤ w i)
    (hb : ∑ i ∈ s, w i ≤ P)
    (hs : 1/2 + ∑ i ∈ s, w i * a i ≤ 1/8) :
    ∃ i ∈ s, a i ≤ -(1/(4*P)) := by
  by_contra! h
  have ha : ∑ i ∈ s, w i * (-(1/(4*P))) ≤ ∑ i ∈ s, w i * a i :=
    sum_le_sum fun i hi => mul_le_mul_of_nonneg_left (h i hi).le (hw i hi)
  rw [← sum_mul] at ha
  have hu := mul_le_mul_of_nonpos_right hb
    (neg_nonpos.mpr (show 0 ≤ 1/(4*P) by positivity))
  rw [show P * (-(1/(4*P))) = -(1/4) by field_simp] at hu
  linarith

theorem positive_neighbour {P a b c : ℝ} (hp : 0 < P) (ha : a ≤ -(1/(4*P)))
    (hb : |b+a| ≤ 1/(16*P)) (hc : |b-c| ≤ 1/(16*P)) : 1/(8*P) ≤ c := by
  have h₁ := (abs_le.mp hb).1
  have h₂ := (abs_le.mp hc).2
  field_simp at ha h₁ h₂ ⊢
  linarith

/-- Selection through the norm of the positive part. -/
theorem retained {u v w : ℝ} (hu : 0 ≤ u) (hl : 1/2 ≤ u^2)
    (hv : v ≤ 1/10) (hw : u ≤ v+w) : 3/5 ≤ w := by
  by_contra! h
  nlinarith

theorem shifted {m l j main error row : ℝ}
    (hm : 0 ≤ m) (hl : 0 < l) (hj : 0 < j)
    (hsize : j*l ≤ 2*m)
    (hmain : sqrt m/2 ≤ main - error)
    (h : main ≤ j*row+error) : 1/(8*j) ≤ row^2/l := by
  have hh : sqrt m / 2 ≤ j * row := by linarith
  have hs := pow_le_pow_left₀ (by positivity) hh 2
  rw [div_pow, Real.sq_sqrt hm, mul_pow] at hs
  rw [div_le_div_iff₀ (by positivity) hl]
  apply le_of_mul_le_mul_left _ hj
  linarith

theorem clip {j v cost mean_sq : ℝ} (hj : 0 < j)
    (h : 1/(8*j) ≤ v) (hc : cost ≤ 1/(128*j))
    (hm : mean_sq ≤ 1/(128*j)) : 1/(16*j) ≤ v-cost-mean_sq := by
  field_simp at h hc hm ⊢
  linarith

end DenseConnected
#print axioms DenseConnected.signed_kernel
#print axioms DenseConnected.extract_positive
#print axioms DenseConnected.taper
#print axioms DenseConnected.negative_neighbour
#print axioms DenseConnected.positive_neighbour
#print axioms DenseConnected.retained
#print axioms DenseConnected.shifted
#print axioms DenseConnected.clip
