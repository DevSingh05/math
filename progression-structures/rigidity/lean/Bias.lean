import Mathlib.Tactic

/-! Counting sign strings after the block law. Uniform means a fair sign.
The proof checks the fair average of the squared conditional likelihood,
the exponential compensation for any binary decision tree and the
counting estimate after restricting to successful strings. -/
namespace BiasedSigns
open Finset

theorem one_step (x : ℝ) :
    ((1-x)^2+(1+x)^2)/2 * Real.exp (-(x^2)) ≤ 1 := by
  rw [show ((1-x)^2+(1+x)^2)/2 = x^2+1 by ring]
  exact (mul_le_mul_of_nonneg_right (Real.add_one_le_exp (x^2))
      (Real.exp_pos _).le).trans_eq (by rw [← Real.exp_add, add_neg_cancel, Real.exp_zero])

inductive ChoiceTree where
  | leaf
  | branch (q : ℝ) (left right : ChoiceTree)

/-- The fair average of likelihood squared times the exponential of
minus the cumulative sum of squared shifts. -/
noncomputable def moment : ChoiceTree → ℝ
  | .leaf => 1
  | .branch q a b =>
      ((1-q)^2 * moment a + (1+q)^2 * moment b)/2 * Real.exp (-(q^2))

theorem compensation (t : ChoiceTree) : moment t ≤ 1 := by
  induction t with
  | leaf => exact le_rfl
  | branch q a b ha hb =>
    simp only [moment]
    apply le_trans _ (one_step q)
    apply mul_le_mul_of_nonneg_right _ (Real.exp_pos _).le
    gcongr
    · exact mul_le_of_le_one_right (sq_nonneg _) ha
    · exact mul_le_of_le_one_right (sq_nonneg _) hb

theorem count {ι : Type*} (all good : Finset ι) (hsub : good ⊆ all)
    (w L cost : ι → ℝ) (A p : ℝ)
    (hw : ∀ i ∈ all, 0 ≤ w i)
    (hcap : ∀ i ∈ good, cost i ≤ A)
    (havg : ∑ i ∈ all, w i * (L i)^2 * Real.exp (-(cost i)) ≤ 1)
    (hp : 0 ≤ p)
    (hbiased : p ≤ ∑ i ∈ good, w i * L i) :
    p^2 ≤ (∑ i ∈ good, w i) * Real.exp A := by
  have hm : ∑ i ∈ good, w i * (L i)^2 ≤ Real.exp A := by
    apply le_trans _ (mul_le_of_le_one_left (Real.exp_pos A).le havg)
    rw [sum_mul]
    apply le_trans _ (sum_le_sum_of_subset_of_nonneg hsub
      (fun i hi _ => by have := hw i hi; positivity))
    refine sum_le_sum (fun i hi => ?_)
    rw [mul_assoc, ← Real.exp_add]
    exact le_mul_of_one_le_right (mul_nonneg (hw i (hsub hi)) (sq_nonneg _))
      (Real.one_le_exp_iff.mpr (by linarith [hcap i hi]))
  have hc := sum_mul_sq_le_sq_mul_sq good (fun i => Real.sqrt (w i))
      (fun i => Real.sqrt (w i) * L i)
  have hi (i) (h : i ∈ good) : Real.sqrt (w i)^2 = w i :=
    Real.sq_sqrt (hw i (hsub h))
  have h1 : (∑ i ∈ good, Real.sqrt (w i) * (Real.sqrt (w i) * L i)) =
        ∑ i ∈ good, w i * L i := by
    refine sum_congr rfl fun i h => ?_
    rw [← mul_assoc, ← sq, hi i h]
  have h2 : (∑ i ∈ good, (Real.sqrt (w i) * L i)^2) =
        ∑ i ∈ good, w i * (L i)^2 := by
    refine sum_congr rfl fun i h => ?_
    rw [mul_pow, hi i h]
  rw [h1,h2,sum_congr rfl hi] at hc
  exact (pow_le_pow_left₀ hp hbiased 2).trans
    (hc.trans (mul_le_mul_of_nonneg_left hm (sum_nonneg fun i h => hw i (hsub h))))

theorem barrier {m K B L : ℝ}
    (hm : 0 < m) (hb : 0 < B) (hl : 4*B ≤ L)
    (h : L ≤ 2*(K + Real.sqrt m * Real.sqrt B) * Real.sqrt B / Real.sqrt m) :
    Real.sqrt m * L ≤ 4 * K * Real.sqrt B := by
  have hh := (le_div_iff₀ (Real.sqrt_pos.mpr hm)).mp h
  nlinarith [congrArg (fun t => Real.sqrt m * t) (Real.sq_sqrt hb.le),
    mul_le_mul_of_nonneg_left hl (Real.sqrt_nonneg m)]

end BiasedSigns
#print axioms BiasedSigns.one_step
#print axioms BiasedSigns.compensation
#print axioms BiasedSigns.count
#print axioms BiasedSigns.barrier
