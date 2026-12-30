import Mathlib.Tactic

/-! Finite inequalities for the two-input information test. -/
namespace PairInformation
open Finset
variable {ι κ : Type*}

theorem cell_mass (s : Finset ι) (w : ι → ℝ) {B : ℝ}
    (h : ∑ i ∈ s, w i ^ 2 ≤ B) :
    (∑ i ∈ s, w i)^2 ≤ s.card*B := by
  have g := sum_mul_sq_le_sq_mul_sq s (fun _ => (1:ℝ)) w
  simp at g
  exact g.trans (mul_le_mul_of_nonneg_left h (by positivity))

theorem fourth (s : Finset ι) (x y : ι → ℝ) :
    (∑ i ∈ s, (x i*y i)^2)^2 ≤
          (∑ i ∈ s, (x i)^4)*(∑ i ∈ s, (y i)^4) := by
  have h := sum_mul_sq_le_sq_mul_sq s (fun i => (x i)^2) (fun i => (y i)^2)
  have g (z : ℝ) : (z^2)^2 = z^4 := by ring
  simp_rw [g] at h
  simp_rw [mul_pow]
  exact h

theorem pivot {α γ : ℝ} (h : α < γ) :
    (1/2 + α) + (-1/2 - γ) < 0 := by linarith

theorem previous {α R : ℝ} (ha : 0 < α) (hr : R < α/10) :
    2*R-α/2 < -α/4 := by linarith

theorem sparse (s : Finset ι) (P m : ι → ℝ) {a L : ℝ}
    (ha : 0 ≤ a) (hs : L/2 ≤ s.card)
    (hm : ∀ i ∈ s, a ≤ m i)
    (hp : ∑ i ∈ s, P i < a*L/4) :
    ∑ i ∈ s, (P i - m i) < -(a*L/4) := by
  have t := sum_le_sum hm
  rw [sum_const, nsmul_eq_mul] at t
  rw [sum_sub_distrib]
  nlinarith [mul_le_mul_of_nonneg_right hs ha]

theorem variance (s : Finset ι) (t : Finset κ) (p : ι → ℝ)
    (X : κ → ι → ℝ) {B : ℝ}
    (h : ∀ i ∈ t, ∑ j ∈ t, ∑ k ∈ s, p k*X i k*X j k ≤ B) :
    ∑ k ∈ s, p k*(∑ i ∈ t, X i k)^2 ≤ t.card*B := by
  have g := sum_le_sum h
  rw [sum_const, nsmul_eq_mul] at g
  refine le_trans ?_ g
  have h1 (i : κ) : (∑ j ∈ t, ∑ k ∈ s, p k*X i k*X j k) =
      ∑ k ∈ s, ∑ j ∈ t, p k*X i k*X j k := sum_comm
  simp_rw [h1]
  rw [sum_comm (s:=t) (t:=s)]
  apply le_of_eq
  refine sum_congr rfl fun k _ => ?_
  simp_rw [← mul_sum]
  rw [← sum_mul, ← mul_sum, sq, mul_assoc]

theorem majority (s : Finset ι) (w : ι → ℝ) (p : Finset κ)
    (a : ι → κ → ℝ) (hw : ∀ i ∈ s, 0 ≤ w i)
    (ha : ∀ i ∈ s, p.card/2 ≤ ∑ j ∈ p, a i j) :
    (p.card:ℝ)/2 * ∑ i ∈ s, w i ≤ ∑ j ∈ p, ∑ i ∈ s, a i j*w i := by
  rw [sum_comm, mul_sum]
  exact sum_le_sum fun i hi => by
    rw [← sum_mul]
    exact mul_le_mul_of_nonneg_right (ha i hi) (hw i hi)

theorem density_tail {t L K e : ℝ} (h : t*L-e ≤ K)
    (hl : 0 < L) : t ≤ (K+e)/L := by
  exact (le_div_iff₀ hl).mpr (by linarith)

theorem two_cuts {x y e : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (he : 0 < e)
    (h : e ≤ x+2*(y+e/10)+e/10) :
    e^2/100 ≤ x^2 ∨ e^2/100 ≤ y^2 := by
  by_contra! g
  have hx' : x < e/10 := by nlinarith [g.1]
  have hy' : y < e/10 := by nlinarith [g.2]
  linarith

#print axioms cell_mass
#print axioms fourth
#print axioms pivot
#print axioms previous
#print axioms sparse
#print axioms variance
#print axioms majority
#print axioms density_tail
#print axioms two_cuts
end PairInformation
