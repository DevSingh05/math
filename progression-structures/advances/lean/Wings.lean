import Mathlib.Tactic

/-! Finite calculations for Changing the exact score on an intact progression.
The limiting pattern estimates and the discrepancy input are assumed. -/

open Finset

namespace Wings

/-- The square of the central probability obeys this recurrence.
The same quantity is the return probability in the two-dimensional walk. -/
theorem central (p : ℕ → ℝ) (p0 : p 0 = 1)
    (recP : ∀ n : ℕ, p (n+1) * (2*(n:ℝ)+2)^2 = p n * (2*(n:ℝ)+1)^2)
    (n : ℕ) : p n * (n+1:ℝ) ≤ 1 ∧ 1 ≤ p (n+1) * (4*((n:ℝ)+1)) := by
  induction n with
  | zero =>
    have ht := recP 0
    norm_num [p0] at ht ⊢
    linarith
  | succ n ih =>
    constructor
    · have hh := mul_le_mul_of_nonneg_right ih.1 (show 0 ≤ (2*(n:ℝ)+1)^2 * (n+2) by positivity)
      push_cast
      apply le_of_mul_le_mul_left _ (show 0 < ((n:ℝ)+1) * (2*n+2)^2 by positivity)
      linarith only [hh, congrArg (fun x : ℝ => x * ((n:ℝ)+1) * (n+2)) (recP n),
        Nat.cast_nonneg (α:=ℝ) n]
    · have hh := mul_le_mul_of_nonneg_right ih.2 (show 0 ≤ (2*((n:ℝ)+1)+1)^2 * (n+2) by positivity)
      have ht := recP (n+1)
      push_cast at ht ⊢
      apply le_of_mul_le_mul_left _ (show 0 < ((n:ℝ)+1) * (2*((n:ℝ)+1)+2)^2 by positivity)
      linarith only [hh, congrArg (fun x : ℝ => x * (4*((n:ℝ)+1)) * (n+2)) ht,
        Nat.cast_nonneg (α:=ℝ) n]

variable {ι κ : Type*}

/-- First visits with at least H expected future visits each. -/
theorem first_visits (s : Finset ι) (t : Finset κ) (hit : ι → ℝ)
    (pay : ι → κ → ℝ) {H : ℝ}
    (low : ∀ i ∈ s, H*hit i ≤ ∑ j ∈ t, pay i j)
    (high : ∀ j ∈ t, ∑ i ∈ s, pay i j ≤ 1) :
    H*(∑ i ∈ s, hit i) ≤ t.card := by
  rw [mul_sum]
  refine le_trans (sum_le_sum low) ?_
  rw [sum_comm]
  simpa using sum_le_sum high

/-- Cauchy on the actual nonempty cells. -/
theorem table (s : Finset ι) (v : ι → ℝ) :
    (∑ i ∈ s, |v i|)^2 ≤ s.card * (∑ i ∈ s, (v i)^2) := by
  simpa using sum_mul_sq_le_sq_mul_sq s (fun _ => (1:ℝ)) (fun i => |v i|)

/-- The prescribed change after translating both endpoints by n readings. -/
theorem advance {A B : ℕ → ℤ} {σ : ℤ} (hs : σ*σ=1) (n : ℕ)
    (left : ∀ i < n, A (i+1) = A i - σ)
    (right : ∀ i < n, B (i+1) = B i + σ) :
    σ*(B n-A n) = σ*(B 0-A 0)+2*n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [left n (by omega),right n (by omega), Nat.cast_succ]
    linarith only [ih (fun i hi => left i (by omega)) (fun i hi => right i (by omega)), hs]

theorem wing {R s j : ℤ} (hs : |s| ≤ R) (hj : |j| ≤ R)
    (hp : 2 ∣ (s-R)) :
    |2*R + 2*j - s| ≤ 5*R ∧ 2 ∣ (2*R + 2*j - s - 5*R) := by
  rw [abs_le] at hs hj ⊢
  omega

theorem atom {R w p : ℝ} (hR : 1 ≤ R) (hw : w = 256*R^2) (hp : 0 ≤ p)
    (h : p^2*(w+1) ≤ 1) : (4*R+1)*p ≤ 1/2 := by
  have h1 : 0 ≤ R := by linarith
  have h2 : 16*R*p ≤ 1 := by
    rw [hw] at h
    nlinarith [sq_nonneg p, sq_nonneg (16*R*p-1)]
  nlinarith [mul_le_mul_of_nonneg_right hR hp]

/-- Cells missing even one pattern cost a fixed share in total variation. -/
theorem deficient (s : Finset ι) (mass loss : ι → ℝ) {r : ℝ}
    (low : ∀ i ∈ s, r*mass i ≤ loss i) :
    r*(∑ i ∈ s, mass i) ≤ ∑ i ∈ s, loss i := by
  rw [mul_sum]
  exact sum_le_sum low

theorem choose_cell (s : Finset ι) (mass : ι → ℝ) {a : ℝ}
    (large : s.card * a < ∑ i ∈ s, mass i) :
    ∃ i ∈ s, a < mass i := by
  by_contra! h
  have h' := sum_le_sum h
  rw [sum_const, nsmul_eq_mul] at h'
  exact not_le.mpr large h'

/-- From the variation of the score masses along each parity class. -/
theorem cross_balance (s : Finset ι) (u v f g : ι → ℝ)
    (A B E : ℝ)
    (plus : ∑ i ∈ s, |u i / 4 - f i| ≤ A)
    (minus : ∑ i ∈ s, |v i / 4 - g i| ≤ B)
    (charge : ∑ i ∈ s, |f i - g i| ≤ E) :
    ∑ i ∈ s, |u i - v i| ≤ 4 * (A+B+E) := by
  calc
    _ ≤ ∑ i ∈ s, 4 * (|u i / 4 - f i| + |v i / 4 - g i| + |f i - g i|) := by
      refine sum_le_sum fun i _ => ?_
      rw [abs_le]
      constructor <;> linarith [abs_le.mp (le_refl |u i/4 - f i|),
        abs_le.mp (le_refl |v i/4 - g i|), abs_le.mp (le_refl |f i - g i|)]
    _ ≤ _ := by rw [← mul_sum, sum_add_distrib, sum_add_distrib]; linarith

theorem floor_bound {V d C δ : ℝ} (hd : 0 < d) (hc : 0 < C)
    (hV : V ≤ -1/4)
    (ht : |V| ≤ 2*C*d*δ) : 1/(8*C*d) ≤ δ := by
  apply (div_le_iff₀ (by positivity)).mpr
  linarith [neg_le_abs V]

#print axioms cross_balance
#print axioms floor_bound
#print axioms central
#print axioms first_visits
#print axioms table
#print axioms advance
#print axioms wing
#print axioms atom
#print axioms deficient
#print axioms choose_cell
end Wings
