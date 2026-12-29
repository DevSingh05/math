import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Tactic

/-! Iterating the conditional large digit bound on a finite probability
space. The hypothesis on weighted hits follows from the conditional
probability estimate since all earlier factors are known at that time. -/
namespace DigitTilt
open Finset Real

noncomputable def factor (b : Bool) : ℝ := if b then 1 / 4 else 1
noncomputable def past {ι : Type*} (hit : ℕ → ι → Bool) (j : ℕ) (x : ι) :=
  ∏ k ∈ range j, factor (hit k x)

theorem count {ι : Type*} (hit : ℕ → ι → Bool) (n : ℕ) (x : ι) :
    past hit n x = (1/4:ℝ)^((range n).filter fun k => hit k x).card := by
  induction n with
  | zero => simp [past]
  | succ n ih =>
    simp only [past] at ih ⊢
    rw [prod_range_succ, ih, range_add_one, filter_insert]
    cases e : hit n x <;> simp [factor, e, pow_succ]

theorem tail {ι : Type*} (I : Finset ι) (p : ι → ℝ) (hit : ℕ → ι → Bool)
    (n : ℕ) {A : ℝ} (ha : 1 ≤ A) (hp : ∀ x ∈ I, 0 ≤ p x) (hs : ∑ x ∈ I, p x = 1)
    (hm : ∀ j < n, (∑ x ∈ I, p x * past hit j x) / A ≤
      ∑ x ∈ I, if hit j x then p x * past hit j x else 0)
    (U : Finset ι) (hu : U ⊆ I)
    (hf : ∀ x ∈ U, ((range n).filter fun k => hit k x).card < (n:ℝ)/(4*A)) :
    ∑ x ∈ U, p x ≤ exp (-(2/5) * n / A) := by
  have hA : 0 < A := by linarith
  have pos (j : ℕ) (x : ι) : 0 ≤ past hit j x := by rw [count]; positivity
  have step (j : ℕ) (hj : j ≤ n) :
      ∑ x ∈ I, p x * past hit j x ≤ exp (-(3/4) * j / A) := by
    induction j with
    | zero => simp [past,hs]
    | succ j ih =>
      have ident : ∑ x ∈ I, p x * past hit (j+1) x =
          (∑ x ∈ I, p x * past hit j x) -
          3/4 * ∑ x ∈ I, if hit j x then p x * past hit j x else 0 := by
        rw [mul_sum, ← sum_sub_distrib]
        refine sum_congr rfl fun x _ => ?_
        unfold past
        rw [prod_range_succ]
        cases hit j x <;> simp [factor]
        ring
      rw [ident, Nat.cast_succ, show -(3/4:ℝ) * (j+1) / A =
        -(3/4:ℝ) * j / A + -(3/4:ℝ) / A by ring, exp_add]
      have hnon : 0 ≤ ∑ x ∈ I, p x * past hit j x :=
        sum_nonneg fun x hx => mul_nonneg (hp x hx) (pos j x)
      apply le_trans _ (mul_le_mul_of_nonneg_right (ih (by omega))
                              (exp_pos (-(3/4) / A)).le)
      have he := mul_le_mul_of_nonneg_left (add_one_le_exp (-(3/4)/A)) hnon
      have h1 := hm j hj
      rw [div_eq_mul_inv] at h1
      rw [div_eq_mul_inv (-(3/4:ℝ))] at he ⊢
      linarith only [h1,he]
  have hlog : log 4 < 14/10 := by
    rw [show (4:ℝ) = 2*2 by norm_num, Real.log_mul (by norm_num) (by norm_num)]
    linarith only [Real.log_two_lt_d9]
  have low (x : ι) (hx : x ∈ U) : exp (-(7/20) * n / A) ≤ past hit n x := by
    rw [count, show (1/4:ℝ) = exp (-log 4) by
      rw [Real.exp_neg, Real.exp_log (by norm_num : (4:ℝ) > 0), one_div],
      ← exp_nat_mul, exp_le_exp]
    have ht := mul_le_mul_of_nonneg_left hlog.le
      (Nat.cast_nonneg (α:=ℝ) ((range n).filter fun k => hit k x).card)
    have hg := hf x hx
    field_simp at hg ⊢
    nlinarith [mul_le_mul_of_nonneg_right ht hA.le]
  apply le_of_mul_le_mul_right _ (exp_pos (-(7/20)*n/A))
  rw [sum_mul, ← exp_add, show -(2/5:ℝ) * n / A + -(7/20) * n / A =
      -(3/4) * n / A by ring]
  apply le_trans _ (step n le_rfl)
  apply le_trans (sum_le_sum fun x hx => mul_le_mul_of_nonneg_left
                    (low x hx) (hp x (hu hx)))
  exact sum_le_sum_of_subset_of_nonneg hu fun x hx _ =>
    mul_nonneg (hp x hx) (pos n x)
end DigitTilt
#print axioms DigitTilt.count
#print axioms DigitTilt.tail
