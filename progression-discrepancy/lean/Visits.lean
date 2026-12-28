import Mathlib.Tactic

namespace Visits
open Finset

variable {ι κ : Type}
theorem cs (s : Finset ι) (f : ι → ℝ) :
    (∑ i ∈ s, f i)^2 ≤ (s.card:ℝ) * ∑ i ∈ s, (f i)^2 := by
  simpa using sum_mul_sq_le_sq_mul_sq s (fun _ => (1:ℝ)) f

theorem central (n : ℕ) :
    (4:ℝ)^(2*n) ≤ (4*n+1)*((Nat.centralBinom n:ℝ)^2) := by
  induction n with
  | zero => norm_num
  | succ n h =>
    have hv := congrArg (fun x : ℕ => (x:ℝ)) (Nat.succ_mul_centralBinom_succ n)
    push_cast at hv ⊢
    have he := congrArg (fun x : ℝ => x^2) hv
    try dsimp only at he
    rw [show 2*(n+1) = 2*n+2 by omega, pow_add]
    have hh : 0 < ((n:ℝ)+1)^2 := by positivity
    apply le_of_mul_le_mul_left _ hh
    have hg := mul_le_mul_of_nonneg_left h (show 0 ≤ 16*((n:ℝ)+1)^2 by positivity)
    have ha := congrArg (fun r : ℝ => (4*((n:ℝ)+1)+1)*r) he
    try dsimp only at ha
    linarith only [ha,hg,sq_nonneg (Nat.centralBinom n:ℝ)]

variable [DecidableEq κ]

def collision (s : Finset ι) (p : ι → ℝ) (c : ι → κ) :=
  ∑ i ∈ s, ∑ j ∈ s, (if c i = c j then p i * p j else 0)

theorem cells (s : Finset ι) (A : Finset κ) (p : ι → ℝ) (c : ι → κ)
    (hc : ∀ i ∈ s, c i ∈ A) :
    (∑ i ∈ s, p i)^2 ≤ (A.card:ℝ) * collision s p c := by
  let f (b : κ) := ∑ i ∈ s with c i = b, p i
  have ht : ∑ b ∈ A, f b = ∑ i ∈ s, p i := sum_fiberwise_of_maps_to hc p
  have hh : ∑ b ∈ A, f b ^ 2 = collision s p c := by
    unfold collision
    rw [← sum_fiberwise_of_maps_to hc (fun i => ∑ j ∈ s, if c i = c j then p i * p j else 0)]
    apply sum_congr rfl
    intro b _
    unfold f
    rw [sq,sum_mul]
    refine sum_congr rfl ?_
    intro i hi
    rw [(mem_filter.mp hi).2, mul_sum,sum_filter]
    apply sum_congr rfl; intro j _; exact if_congr eq_comm rfl rfl
  simpa only [ht,hh] using cs A f

/-- p j is the probability of a last visit. The kernel is the symmetric
    return probability and the classes are dyadic intervals split by parity. -/
theorem multiscale (s : Finset ι) (p : ι → ℝ) (R : Finset ℕ)
    (A : ℕ → Finset κ) (c : ℕ → ι → κ) (w : ℕ → ℝ)
    (h : ι → ι → ℝ) (J : ℝ) (hp : ∀ i ∈ s, 0 ≤ p i)
    (hj : 0 ≤ J)
    (hc : ∀ r ∈ R, ∀ i ∈ s, c r i ∈ A r)
    (size : ∀ r ∈ R, ((A r).card:ℝ) ≤ 4*J*w r)
    (kernel : ∀ i ∈ s, ∀ j ∈ s,
      (∑ r ∈ R, if c r i = c r j then w r else 0) ≤ 4*h i j)
    (budget : (∑ i ∈ s, ∑ j ∈ s, h i j*(p i*p j)) ≤ 2*∑ i ∈ s, p i) :
    (R.card:ℝ)*(∑ i ∈ s, p i)^2 ≤ 32*J*(∑ i ∈ s, p i) := by
  have h₁ : (R.card:ℝ)*(∑ i ∈ s, p i)^2 ≤
      4*J * ∑ r ∈ R, w r * collision s p (c r) := by
    rw [mul_sum,← nsmul_eq_mul,← sum_const]
    apply sum_le_sum
    intro r hr
    apply (cells s _ p _ (hc r hr)).trans
    rw [← mul_assoc]
    apply mul_le_mul_of_nonneg_right (size r hr)
    unfold collision
    exact sum_nonneg fun i hi => sum_nonneg fun j hj' => by
      split
      · exact mul_nonneg (hp i hi) (hp j hj')
      · exact le_rfl
  have h₂ : (∑ r ∈ R, w r * collision s p (c r)) ≤
      4 * ∑ i ∈ s, ∑ j ∈ s, h i j*(p i*p j) := by
    simp only [collision,mul_sum]
    rw [sum_comm]
    apply sum_le_sum
    intro i hi
    rw [sum_comm]
    apply sum_le_sum
    intro j hj'
    have hh := mul_le_mul_of_nonneg_right (kernel i hi j hj') (mul_nonneg (hp i hi) (hp j hj'))
    simpa only [sum_mul,ite_mul,mul_ite,zero_mul,mul_zero,mul_assoc] using hh
  have hh := mul_le_mul_of_nonneg_left (show (∑ r ∈ R, w r * collision s p (c r)) ≤ 8*∑ i ∈ s, p i
    by linarith only [h₂,budget]) (show 0 ≤ 4*J by positivity)
  linarith only [h₁,hh]

end Visits
