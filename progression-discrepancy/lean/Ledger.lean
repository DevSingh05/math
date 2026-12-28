import Visits
namespace Ledger
open Finset

/-- Return from i to j, followed by no further return to the same site. -/
theorem last_exit (I : Finset ℕ) (p : ℕ → ℝ) (h : ℕ → ℕ → ℝ)
    (hp : ∀ i ∈ I, 0 ≤ p i ∧ p i ≤ 1)
    (hh : ∀ i ∈ I, ∀ j ∈ I, 0 ≤ h i j)
    (hs : ∀ i j, h i j = h j i)
    (endpoints : ∀ i ∈ I, (∑ j ∈ I, if i ≤ j then h i j * p j else 0) = 1) :
    (∑ i ∈ I, ∑ j ∈ I, h i j * (p i * p j)) ≤ 2 * ∑ i ∈ I, p i := by
  let f := fun i j => if i ≤ j then h i j * (p i * p j) else 0
  have t : (∑ i ∈ I, ∑ j ∈ I, f i j) = ∑ i ∈ I, p i := by
    refine sum_congr rfl fun i hi => ?_
    have hh' := congrArg (fun z => p i * z) (endpoints i hi)
    try dsimp only at hh'
    rw [mul_one,mul_sum] at hh'
    apply Eq.trans _ hh'
    apply sum_congr rfl
    intro j _
    unfold f
    rw [mul_ite,mul_zero,mul_left_comm]
  have t' : (∑ i ∈ I, ∑ j ∈ I, f j i) = ∑ i ∈ I, p i := by rw [sum_comm]; exact t
  have ub : ∀ i ∈ I, ∀ j ∈ I, h i j * (p i * p j) ≤ f i j + f j i := by
    intro i hi j hj
    have a := hp i hi
    have b := hp j hj
    have h₀ := hh i hi j hj
    unfold f
    rw [hs j i,mul_comm (p j) (p i)]
    have hx := mul_nonneg h₀ (mul_nonneg a.1 b.1)
    split_ifs <;> first | omega | linarith
  have z := sum_le_sum (s:=I) fun i hi => sum_le_sum (s:=I) (ub i hi)
  simp only [sum_add_distrib,t,t'] at z
  linarith only [z]

/-- The moment loss when an arbitrary subset of sites is selected after the walk. -/
theorem adaptive {ι : Type} (I : Finset ι) (d : ι → ℝ)
    (w : ι → ℝ) (hw : ∀ i ∈ I, |w i| ≤ 1) :
    (∑ i ∈ I, w i * d i)^2 ≤ (I.card:ℝ) * ∑ i ∈ I, d i ^ 2 := by
  apply (sum_mul_sq_le_sq_mul_sq I w d).trans
  apply mul_le_mul_of_nonneg_right _ (sum_nonneg fun i _ => sq_nonneg _)
  have h := sum_le_sum (s:=I) (f:=fun i => w i ^ 2) (g:=fun _ => (1:ℝ)) fun i hi => by
    simpa [sq_abs] using pow_le_pow_left₀ (abs_nonneg (w i)) (hw i hi) 2
  simpa using h

theorem missing {L error base actual : ℝ} (h : |actual - base| ≤ error)
    (hm : L ≤ base) (ha : actual = 0) : L ≤ error := by
  rw [ha,zero_sub,abs_neg] at h
  exact hm.trans ((le_abs_self _).trans h)

end Ledger
