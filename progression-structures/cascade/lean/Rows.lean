import Mathlib.Tactic
import Mathlib.Combinatorics.Additive.PluenneckeRuzsa

/-!
Finite inequalities from "Discrepancy from low-dimensional rows".
All logarithms in the Lean statements are natural.
The entropy comparison takes the spectral weights and overlap bound
as hypotheses. Indices with zero marginal weight have been removed.
-/

open Finset
open scoped Pointwise NNRat
namespace Rows

theorem log_compare {p l A : ℝ}
    (hp : 0 < p) (hl : 0 < l) (hA : 0 < A) :
    A * (p * (Real.log l - Real.log p - Real.log A)) ≤ l - A * p := by
  have h := Real.log_le_sub_one_of_pos (show 0 < l / (p * A) by positivity)
  rw [Real.log_div hl.ne' (by positivity), Real.log_mul hp.ne' hA.ne'] at h
  have h' := mul_le_mul_of_nonneg_right h (show 0 ≤ p * A by positivity)
  rw [sub_mul _ 1, div_mul_cancel₀ _ (show p * A ≠ 0 by positivity)] at h'
  linarith only [h']

variable {ι κ : Type*} [Fintype ι] [Fintype κ]

/-- The relative entropy estimate with an unnormalized overlap measure. -/
theorem entropy_comparison (p : ι → ℝ) (l : κ → ℝ) (t : ι → κ → ℝ) (A : ℝ)
    (hp : ∀ i, 0 < p i) (hl : ∀ j, 0 < l j) (ht : ∀ i j, 0 ≤ t i j)
    (hA : 0 < A) (h1 : ∑ i, p i = 1) (hr : ∀ i, ∑ j, t i j = 1)
    (hc : ∀ j, ∑ i, p i * t i j = l j)
    (hov : ∑ i, ∑ j, t i j * l j ≤ A) :
    -(∑ i, p i * Real.log (p i)) ≤ -(∑ j, l j * Real.log (l j)) + Real.log A := by
  have f : ∀ i j,
      A * (p i * t i j * Real.log (l j) - p i * Real.log (p i) * t i j -
        Real.log A * (p i * t i j)) ≤ t i j * l j - A * (p i * t i j) := by
    intro i j
    linarith only [mul_le_mul_of_nonneg_right (log_compare (hp i) (hl j) hA) (ht i j)]
  have g := sum_le_sum (s := univ) (fun i _ =>
    sum_le_sum (s := univ) (fun j _ => f i j))
  have hx : ∑ i, ∑ j, p i * t i j * Real.log (l j) = ∑ j, l j * Real.log (l j) := by
    rw [sum_comm]
    simp_rw [← sum_mul, hc]
  simp only [← mul_sum, sum_sub_distrib] at g
  simp only [hr, mul_one, h1, hx] at g
  apply le_of_mul_le_mul_left _ hA
  linarith only [g, hov]

/-- A scalar bound for each row in the information estimate. -/
theorem row_variational {p r u a b h : ℝ}
    (hp : 0 < p) (hr : 0 < r) (hu : 0 < u)
    (ha : h ^ 2 ≤ a) (hb : h ^ 2 ≤ b) :
    2 * p * h - r * a - u * p * b ≤ p ^ 2 / (r + u * p) := by
  have hs : 0 < r + u * p := by positivity
  have h1 := mul_le_mul_of_nonneg_left ha hr.le
  have h2 := mul_le_mul_of_nonneg_left hb (show 0 ≤ u * p by positivity)
  apply (le_div_iff₀ hs).mpr
  linarith only [sq_nonneg (p - (r + u * p) * h),
    mul_le_mul_of_nonneg_right h1 hs.le, mul_le_mul_of_nonneg_right h2 hs.le]

theorem split_correlation {a b r f B δ : ℝ}
    (hr : |r| ≤ 1) (hf : |f| ≤ 1) (h : |a| + |b| ≤ δ * B) :
    |f * (a + b * r)| ≤ δ * B := by
  rw [abs_mul]
  apply le_trans (mul_le_mul_of_nonneg_right hf (abs_nonneg _))
  rw [one_mul]
  apply le_trans (abs_add_le _ _)
  rw [abs_mul]
  linarith only [h, mul_le_mul_of_nonneg_left hr (abs_nonneg b)]

theorem marker_cost {m h S v c L : ℝ}
    (lo : m / 2 - 2 * L - c ≤ h)
    (hi : h ≤ m - S - v + c) :
    S + v - m / 2 ≤ 2 * L + 2 * c := by
  linarith

/-- A coprime pair gives distinct positions in the rectangular sampling array. -/
theorem grid_injective {u v i i' j j' : ℕ} (hu : 0 < u) (cop : u.Coprime v)
    (hj : j < u) (hj' : j' < u)
    (eqn : u * i + v * j = u * i' + v * j') : i = i' ∧ j = j' := by
  have h₁ : u ∣ v * (j - j') := by
    rw [Nat.mul_sub, show v * j - v * j' = u * i' - u * i from by omega]
    exact Nat.dvd_sub (dvd_mul_right _ _) (dvd_mul_right _ _)
  have h₂ : u ∣ v * (j' - j) := by
    rw [Nat.mul_sub, show v * j' - v * j = u * i - u * i' from by omega]
    exact Nat.dvd_sub (dvd_mul_right _ _) (dvd_mul_right _ _)
  have a := Nat.eq_zero_of_dvd_of_lt (cop.dvd_of_dvd_mul_left h₁) (by omega)
  have b := Nat.eq_zero_of_dvd_of_lt (cop.dvd_of_dvd_mul_left h₂) (by omega)
  have hjj : j = j' := by omega
  rw [hjj] at eqn
  exact ⟨Nat.mul_left_cancel hu (Nat.add_right_cancel eqn), hjj⟩

/-- Bound on the sum of overlaps using variation on all translated cells.
Each column is one conditioning cell for the second independent point. -/
theorem grid_overlap (p : ι → ℝ) (kernel mass var : κ → ι → ℝ)
    (D E F : ℝ) (hp : ∀ i, 0 ≤ p i) (h1 : ∑ i, p i = 1)
    (hκ : ∀ k i, kernel k i ≤ D * mass k i + var k i)
    (hm : ∀ i, ∑ k, mass k i = E)
    (hv : ∀ i, ∑ k, var k i ≤ F) :
    ∑ k, ∑ i, p i * kernel k i ≤ D * E + F := by
  rw [sum_comm]
  calc
    _ ≤ ∑ i, p i * (D * E + F) := by
      refine sum_le_sum fun i _ => ?_
      rw [← mul_sum]
      apply mul_le_mul_of_nonneg_left _ (hp i)
      have hk := sum_le_sum (s := univ) (fun k _ => hκ k i)
      rw [sum_add_distrib, ← mul_sum, hm] at hk
      linarith only [hk, hv i]
    _ = _ := by rw [← sum_mul, h1, one_mul]

theorem grid_exponent {m h a b c z e : ℝ}
    (lo : m - 2 * z - c ≤ h)
    (hi : h ≤ a + b + c)
    (s : a + b ≤ (1 - e) * m) :
    e * m ≤ 2 * z + 2 * c := by
  linarith

#print axioms grid_injective
#print axioms grid_overlap
#print axioms grid_exponent

theorem three_information {x y z m : ℝ} :
    |x - m / 2| ≤ (|x + y - m| + |x + z - m| + |y + z - m|) / 2 := by
  rw [abs_le]
  constructor
  · linarith only [neg_le_abs (x+y-m), neg_le_abs (x+z-m), le_abs_self (y+z-m)]
  · linarith only [le_abs_self (x+y-m), le_abs_self (x+z-m), neg_le_abs (y+z-m)]

theorem three_exponents {g k t : ℝ} (hg : 0 < g)
    (hk : k = g / 10000) (ht : t = 100 * k) :
    -g + (65 * t + 33 * k) / 2 < -10 * t - 4 * k := by
  linarith

theorem retained_size {p m u b : ℝ} (hp : 0 < p) (hm : 0 < m) (hb : 0 ≤ b)
    (h : p*m / 2 ≤ u - 100*b / (p^2*m)) :
    p*m / 4 ≤ u - 16*b / (p^2*m) := by
  have h' : 0 ≤ b / (p ^ 2 * m) := by positivity
  rw [mul_div_assoc 100] at h
  rw [mul_div_assoc 16]
  linarith only [h, h', mul_pos hp hm]

#print axioms three_information
#print axioms three_exponents
#print axioms retained_size


/-- Closing the two path-counting estimates into a fourth-power growth
bound for the sum of two endpoint differences. -/
theorem double_difference {G : Type*} [AddCommGroup G] [DecidableEq G]
    (A Z : Finset G) (ha : A.Nonempty) :
    (#((Z - A) + (Z - A)) : ℚ≥0) ≤
    ((#(A + Z) + #(A - A) : ℚ≥0) / #A)^4 * #A := by
  let B := Z ∪ (-A)
  have h₁ : Z - A ⊆ B + B := by
    rw [sub_eq_add_neg]
    exact Finset.add_subset_add (subset_union_left) (subset_union_right)
  have h₂ : (Z-A) + (Z-A) ⊆ (4:ℕ) • B := by
    rw [show 4 = 2 + 2 from rfl, add_nsmul, two_nsmul]
    exact Finset.add_subset_add h₁ h₁
  have h₃ : #(A + B) ≤ #(A + Z) + #(A - A) := by
    unfold B
    rw [Finset.add_union, sub_eq_add_neg]
    exact card_union_le _ _
  calc
    _ ≤ (#((4:ℕ) • B) : ℚ≥0) := by exact_mod_cast card_le_card h₂
    _ ≤ (#(A + B) / #A : ℚ≥0)^4 * #A := pluennecke_ruzsa_inequality_nsmul_add ha B 4
    _ ≤ _ := by
      have hc : (#(A+B) : ℚ≥0) ≤ #(A+Z) + #(A-A) := by exact_mod_cast h₃
      gcongr
#print axioms double_difference

#print axioms log_compare
#print axioms entropy_comparison
#print axioms row_variational
#print axioms split_correlation
#print axioms marker_cost
end Rows
