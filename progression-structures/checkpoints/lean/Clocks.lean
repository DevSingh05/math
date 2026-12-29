import Mathlib.Tactic

open Finset
namespace Checkpoints

/-- The finite version of the difference-of-two-draws calculation. -/
theorem separated {ι : Type*} (s : Finset ι) (p x : ι → ℝ)
    (hm : ∑ i ∈ s, p i = 1) (hz : ∑ i ∈ s, p i * x i = 0) :
    (∑ i ∈ s, ∑ j ∈ s, p i * p j * (x i - x j)^2) =
    2 * ∑ i ∈ s, p i * (x i)^2 := by
  have row (i : ι) :
      (∑ j ∈ s, p i * p j * (x i - x j)^2) =
        p i * x i ^ 2 + p i * (∑ j ∈ s, p j * x j ^ 2) := by
    have h (j : ι) : p i * p j * (x i - x j)^2 =
        (p i*x i^2) * p j - (2*p i*x i)*(p j*x j) + p i*(p j*x j^2) := by ring
    simp_rw [h]
    rw [sum_add_distrib, sum_sub_distrib, ← mul_sum, ← mul_sum, ← mul_sum, hm, hz]
    ring
  simp_rw [row]
  rw [sum_add_distrib, ← sum_mul, hm]
  ring

theorem mass {ι : Type*} (s : Finset ι) (p : ι → ℝ) (bad : ι → ℝ)
    {M a : ℝ}
    (hb : ∀ i ∈ s, 0 ≤ bad i) (ht : ∀ i ∈ s, p i ≤ M)
    (low : a ≤ ∑ i ∈ s, p i * bad i) :
    a ≤ M * ∑ i ∈ s, bad i := by
  rw [mul_sum]
  exact low.trans (sum_le_sum fun i hi => mul_le_mul_of_nonneg_right (ht i hi) (hb i hi))

/-- No two endpoint types have a common physical slope. -/
theorem residues {d e D p i j : ℕ} (d0 : D ≤ d) (d1 : d < 2*D)
    (e1 : e < 2*D) (hp : 4*D < p) :
    (i*p+2)*d ≠ (j*p+1)*e := by
  intro h
  have g : (i*d)*p + 2*d = (j*e)*p + e := by linarith
  have eq : 2*d = e := by
    have k := congrArg (fun t : ℕ => t % p) g
    simp only [Nat.mul_mod_left, Nat.add_mod,
      Nat.zero_add, Nat.mod_eq_of_lt (show 2*d < p by omega),
      Nat.mod_eq_of_lt (show e < p by omega)] at k
    exact k
  omega

theorem exact_readings (g x : ℕ → ℤ) (h : ∀ i, g (i+1) - g i = x i)
    (i l : ℕ) : ∑ j ∈ range l, x (i+j) = g (i+l) - g i := by
  induction l with
  | zero => simp
  | succ n ih =>
    rw [sum_range_succ, ih, ← h, ← Nat.add_assoc]
    ring

theorem levels {g : ℕ → ℤ} {b s : ℤ} {i j : ℕ} {u v : ℤ}
    (hi : g i = s+b*u) (hj : g j = s+b*v) :
    g j - g i = b*(v-u) := by rw [hi,hj]; ring

theorem repayment (b u v : ℤ) :
    2*(b*((1-v)-u)) = -(b*(2*u-1)+b*(2*v-1)) := by ring

theorem gap_fraction {h p : ℕ} (hp : 2 ≤ p) :
    (h-1:ℤ)*p < (h:ℤ)*p-1 := by linarith

theorem all_positive (b h : ℤ) :
    h*b - (h-1)*b = b := by ring

#print axioms separated
#print axioms mass
#print axioms residues
#print axioms exact_readings
#print axioms levels
#print axioms repayment
#print axioms gap_fraction
#print axioms all_positive
end Checkpoints
