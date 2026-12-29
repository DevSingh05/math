import Mathlib.Tactic

/-! Finite calculations for "When two steps occupy the same interval".
The ambient dynamical arguments are in the paper. -/

namespace IntervalSwitch
open Finset

theorem paired_powers (w : ℂ) (k : ℕ) :
    (1-w) * ∑ i ∈ range k, (w^2)^i =
      ∑ j ∈ range (2*k), (-w)^j := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Nat.mul_succ, sum_range_succ, mul_add, ih, sum_range_succ, sum_range_succ,
      pow_succ (-w) (2*k), pow_mul (-w) 2 k, neg_sq]
    ring

theorem geometric (w : ℂ) (k : ℕ) :
    (1-w) * ∑ i ∈ range k, w^i = 1 - w^k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [sum_range_succ, pow_succ, mul_add, ih]
    ring

/-- The interior polynomial has 2k-1 coefficients of magnitude |A-B|. -/
theorem switch_polynomial (A B u : ℂ) (m k : ℕ) :
    (1-u) * ((A+u^m*B)*(∑ i ∈ range m, u^i)*(∑ j ∈ range k, ((u^m)^2)^j)) =
      (A-B)*(∑ j ∈ range (2*k), (-(u^m))^j) + B*(1-(u^m)^(2*k)) := by
  rw [← paired_powers, pow_mul, ← geometric ((u^m)^2) k]
  have h := geometric u m
  linear_combination (A+u^m*B)*(∑ j ∈ range k, ((u^m)^2)^j)*h

theorem resonance (A B u : ℂ) (k : ℕ) (hu : u = -1) :
    (1-u)*(A+u*B)*(∑ j ∈ range k, (u^2)^j) = 2*k*(A-B) := by
  subst u
  simp
  ring

theorem even_price (k s : ℝ) (hk : 1 ≤ k) (hs : 0 < s) (hsk : s ≤ 2*k) :
    2*k-1 ≤ 4*k^2/s := by
  rw [le_div_iff₀ hs]
  nlinarith

/-- A sum of an odd number of odd jumps cannot be zero. -/
theorem odd_jumps (v : ℕ → ℤ) (h : ∀ i, Odd (v i)) (r : ℕ) (hr : Odd r) :
    1 ≤ |∑ i ∈ range r, v i| := by
  have aux (n : ℕ) : (∑ i ∈ range n, v i) % 2 = (n:ℤ) % 2 := by
    induction n with
    | zero => simp
    | succ n ih =>
      obtain ⟨t,ht⟩ := h n
      rw [sum_range_succ, ht, Nat.cast_succ]
      omega
  obtain ⟨a,ha⟩ := hr
  have h1 := aux r
  rw [le_abs]
  omega

theorem norm_barrier {E : Type*} [NormedAddCommGroup E] (x y h : E)
    (hy : ‖y-h‖ = ‖x-h‖) (hodd : 1 ≤ ‖x-y‖) :
    1/4 ≤ ‖x-h‖^2 := by
  have ht : ‖x-y‖ ≤ ‖x-h‖ + ‖y-h‖ := by
    rw [norm_sub_rev y h]
    simpa only [sub_add_sub_cancel] using norm_add_le (x-h) (h-y)
  nlinarith

theorem shared_arc (x y z : ℝ) (hx : 0 < x) (hy : 0 < y)
    (hz : 0 < z) (h : z ≤ x+y) :
    1/(x*y) ≤ (1/x + 1/y)/z := by
  field_simp
  linarith

/-- If every step has too little positive weight or too little negative
weight, it contributes too little to the cancellation statistic. -/
theorem both_signs {ι : Type*} (I : Finset ι) (x : ι → ℝ) (t : ℝ) (ht0 : 0 ≤ t)
    (h : 2*I.card*t < (∑ i ∈ I, |x i|) - |∑ i ∈ I, x i|) :
    (∃ i ∈ I, t < x i) ∧ (∃ i ∈ I, x i < -t) := by
  constructor
  · by_contra! small
    have hw : (∑ i ∈ I, (|x i| + x i)) ≤ ∑ _i ∈ I, 2*t := by
      refine sum_le_sum fun i hi => ?_
      rcases le_total (x i) 0 with ht|ht
      · rw [abs_of_nonpos ht]
        have := small i hi
        linarith
      · rw [abs_of_nonneg ht]
        linarith [small i hi]
    rw [sum_add_distrib, sum_const, nsmul_eq_mul] at hw
    linarith [neg_le_abs (∑ i ∈ I, x i)]
  · by_contra! small
    have hw : (∑ i ∈ I, (|x i| - x i)) ≤ ∑ _i ∈ I, 2*t := by
      refine sum_le_sum fun i hi => ?_
      rcases le_total (x i) 0 with ht|ht
      · rw [abs_of_nonpos ht]
        linarith [small i hi]
      · rw [abs_of_nonneg ht]
        have := small i hi
        linarith
    rw [sum_sub_distrib, sum_const, nsmul_eq_mul] at hw
    linarith [le_abs_self (∑ i ∈ I, x i)]

theorem pair_gain (a b : ℤ) (k : ℕ) :
    (∑ _i ∈ range k, (a* (1-0)+b*(0-1))) = k*(a-b) := by
  rw [sum_const, card_range, nsmul_eq_mul]
  ring

theorem intact (w : ℕ → ℤ) (b : ℤ) (k : ℕ) :
    ∑ i ∈ range k, b*(w (i+1)-w i) = b*(w k-w 0) := by
  induction k with
  | zero => simp
  | succ n ih =>
    rw [sum_range_succ, ih]
    ring

#print axioms paired_powers
#print axioms geometric
#print axioms switch_polynomial
#print axioms resonance
#print axioms even_price
#print axioms odd_jumps
#print axioms norm_barrier
#print axioms shared_arc
#print axioms both_signs
#print axioms pair_gain
#print axioms intact

/-- The switched sum reduces to an alternating sample of the primitive
for the contrast of the two steps, plus two boundary terms. -/
theorem primitive_expansion (F Q : ℕ → ℝ) (k : ℕ) :
    ∑ j ∈ range k, ((F (2*j) - F (2*j+1)) +
                       (Q (2*j) - Q (2*j+2))) =
      ∑ j ∈ range (2*k), ((-1:ℝ)^j * F j) + (Q 0-Q (2*k)) := by
  induction k with
  | zero => simp
  | succ n ih =>
    rw [Nat.mul_succ, sum_range_succ, ih, sum_range_succ, sum_range_succ,
      pow_succ (-1:ℝ) (2*n), pow_mul (-1:ℝ) 2 n]
    norm_num
    ring

theorem untwist (P : ℕ → ℂ) (k : ℕ) :
    (∑ j ∈ range k, ((-1:ℂ)^j * ((-1:ℂ)^j * P j))) =
      ∑ j ∈ range k, P j := by
  refine sum_congr rfl fun i _ => ?_
  rw [← mul_assoc, ← mul_pow]
  norm_num

theorem odd_distance {E : Type*} [NormedAddCommGroup E]
    (F h : E) (S : E → E) (hiso : ∀ x y, ‖S x-S y‖ = ‖x-y‖)
    (hfix : S h = h) (hodd : 1 ≤ ‖F-S F‖) : 1/4 ≤ ‖F-h‖^2 := by
  apply norm_barrier F (S F) h _ hodd
  simpa only [hfix] using hiso F h

theorem boundary_cost (a b q ε k : ℝ) (hg : ε*k ≤ |a|)
    (hb : |b| ≤ 2*q) (hq : 4*q ≤ ε*k) :
    ε*k/2 ≤ |a+b| := by
  have h := abs_sub (a+b) b
  rw [add_sub_cancel_right] at h
  linarith

theorem row_energy {ι : Type*} (I : Finset ι) (Y : ι → ℝ) {M : ℝ}
    (hm : ∀ i ∈ I, |Y i| ≤ M) :
    ∑ i ∈ I, (Y i)^2 ≤ M * ∑ i ∈ I, |Y i| := by
  rw [mul_sum]
  refine sum_le_sum fun i hi => ?_
  simpa only [← sq, sq_abs] using mul_le_mul_of_nonneg_right (hm i hi) (abs_nonneg (Y i))

#print axioms primitive_expansion
#print axioms untwist
#print axioms odd_distance
#print axioms boundary_cost
#print axioms row_energy

/-- The even run count gives complete cancellation for a sequence of flips. -/
theorem paired_flips (x : ℕ → ℤ) (h : ∀ i, x (i+1) = -x i) (k : ℕ) :
    (∑ i ∈ range (2*k), x i) = 0 := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Nat.mul_succ, sum_range_succ, sum_range_succ, ih, h (2*k)]
    ring

/-- The first-height component is recovered by taking a difference in width. -/
theorem width_difference (H B : ℕ → ℝ) (m n k : ℕ) :
    ((∑ i ∈ range (2*k*(m+n)), B i) +
      ∑ j ∈ range (2*k-1), (-1:ℝ)^j * (∑ i ∈ range ((j+1)*(m+n)), H i))
      - ((∑ i ∈ range (2*k*m), B i) +
      ∑ j ∈ range (2*k-1), (-1:ℝ)^j * (∑ i ∈ range ((j+1)*m), H i)) =
    (∑ i ∈ range (2*k*n), B (2*k*m+i)) +
      ∑ j ∈ range (2*k-1), (-1:ℝ)^j *
        (∑ i ∈ range ((j+1)*n), H ((j+1)*m+i)) := by
  rw [mul_add, sum_range_add, add_sub_add_comm, add_sub_cancel_left, ← sum_sub_distrib]
  congr 1
  refine sum_congr rfl fun j _ => ?_
  rw [mul_add, sum_range_add, ← mul_sub, add_sub_cancel_left]

theorem short_interval_energy {ι : Type*} (I : Finset ι) (cov : ι → ι → ℝ)
    (b c : ℝ) (h₀ : 0 ≤ c)
    (hdiag : ∀ i ∈ I, cov i i ≤ b)
    (hoff : ∀ i ∈ I, ∀ j ∈ I, i ≠ j → cov i j ≤ c) :
    (∑ i ∈ I, ∑ j ∈ I, cov i j) ≤ I.card*b + (I.card:ℝ)^2*c := by
  classical
  calc
    _ ≤ ∑ i ∈ I, ∑ j ∈ I, (c + if j = i then b else 0) := by
      refine sum_le_sum fun i hi => sum_le_sum fun j hj => ?_
      by_cases h : j = i
      · subst j
        simp only [if_true]
        linarith [hdiag i hi]
      · simp only [if_neg h, add_zero]
        exact hoff i hi j hj (Ne.symm h)
    _ = _ := by
      rw [show (∑ i ∈ I, ∑ j ∈ I, (c + if j = i then b else 0)) =
        ∑ _i ∈ I, (I.card*c+b) from by
          refine sum_congr rfl fun i hi => ?_
          simp [sum_add_distrib, hi]]
      rw [sum_const, nsmul_eq_mul]
      ring

/-- If the column energy is large, many ordinary progressions have to contribute. -/
theorem many_columns {ι : Type*} (I : Finset ι) (Y : ι → ℝ)
    (b t E : ℝ) (hb : ∀ i ∈ I, (Y i)^2 ≤ b)
    (he : E ≤ ∑ i ∈ I, (Y i)^2)
    (ht : I.card * t^2 ≤ E/2) :
    E/2 ≤ ((I.filter (fun i => t^2 ≤ (Y i)^2)).card:ℝ) * b := by
  classical
  let J := I.filter (fun i => t^2 ≤ (Y i)^2)
  have hj : J ⊆ I := filter_subset _ _
  have large : (∑ i ∈ J, (Y i)^2) ≤ J.card * b := by
    rw [← nsmul_eq_mul, ← sum_const]
    exact sum_le_sum fun i hi => hb i (hj hi)
  have small : (∑ i ∈ I \ J, (Y i)^2) ≤ I.card * t^2 := by
    rw [← nsmul_eq_mul, ← sum_const]
    refine le_trans (sum_le_sum (s:=I \ J) (g:=fun _ => t^2) ?_) ?_
    · intro i hi
      obtain ⟨hi,hij⟩ := mem_sdiff.mp hi
      by_contra! hh
      exact hij (mem_filter.mpr ⟨hi,hh.le⟩)
    · exact sum_le_sum_of_subset_of_nonneg sdiff_subset (fun _ _ _ => sq_nonneg t)
  rw [← sum_sdiff hj] at he
  change E/2 ≤ (J.card:ℝ)*b
  linarith

#print axioms paired_flips
#print axioms width_difference
#print axioms short_interval_energy
#print axioms many_columns

end IntervalSwitch
