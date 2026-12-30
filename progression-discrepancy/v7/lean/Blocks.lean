import Mathlib.Tactic

/-! The dyadic maximal argument for sliding a score.
f is a cumulative sum and a block is the difference of its endpoints. -/
namespace SegmentControl
open Finset

def energy (f : ℕ → ℝ) (a : ℕ) : ℕ → ℝ
  | 0 => (f (a+1)-f a)^2
  | k+1 => (f (a+2^(k+1))-f a)^2 + energy f a k + energy f (a+2^k) k

theorem dominates (f : ℕ → ℝ) (a k : ℕ) :
    (f (a+2^k)-f a)^2 ≤ energy f a k := by
  induction k generalizing a with
  | zero => simp [energy]
  | succ k ih =>
    have p := le_trans (sq_nonneg _) (ih a)
    have q := le_trans (sq_nonneg _) (ih (a+2^k))
    rw [energy]
    linarith

theorem combine {x y e h w : ℝ} (hw : 0 < w)
    (hx : x^2 ≤ e) (hy : y^2 ≤ w*h) :
    (x+y)^2 ≤ (w+1)*(e+h) := by
  apply le_of_mul_le_mul_left _ hw
  nlinarith only [sq_nonneg (w*x-y),
    mul_le_mul_of_nonneg_left hx (show 0 ≤ w*(w+1) by positivity),
    mul_le_mul_of_nonneg_left hy (show 0 ≤ w+1 by positivity)]
theorem prefix_bound (f : ℕ → ℝ) (k a j : ℕ) (hj : j ≤ 2^k) :
    (f (a+j)-f a)^2 ≤ (k+1:ℝ)*energy f a k := by
  induction k generalizing a j with
  | zero =>
    simp only [pow_zero] at hj
    interval_cases j <;> simp [energy, sq_nonneg]
  | succ k ih =>
    have hl := le_trans (sq_nonneg _) (dominates f a k)
    have hr := le_trans (sq_nonneg _) (dominates f (a+2^k) k)
    rw [Nat.cast_succ, energy]
    by_cases h : j ≤ 2^k
    · apply (ih a j h).trans
      nlinarith [sq_nonneg (f (a+2^(k+1))-f a)]
    · have h2 : j-2^k ≤ 2^k := by rw [pow_succ] at hj; omega
      have q := ih (a+2^k) (j-2^k) h2
      rw [show a+2^k+(j-2^k) = a+j by omega] at q
      have c := combine (show 0 < (k:ℝ)+1 by positivity) (dominates f a k) q
      rw [show f (a+2^k)-f a+(f (a+j)-f (a+2^k))=f (a+j)-f a by ring] at c
      apply c.trans
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      linarith [sq_nonneg (f (a+2^(k+1))-f a)]

theorem total {ι : Type*} (s : Finset ι) (p : ι → ℝ) (f : ι → ℕ → ℝ)
    (C : ℝ) (k : ℕ) (a : ℕ)
    (cost : ∀ b l : ℕ, l ≤ k →
      (∑ i ∈ s, p i * (f i (b+2^l)-f i b)^2) ≤ C*(2:ℝ)^l) :
    (∑ i ∈ s, p i * energy (f i) a k) ≤ (k+1:ℝ)*C*2^k := by
  induction k generalizing a with
  | zero => simpa [energy] using cost a 0 le_rfl
  | succ k ih =>
    have lower := fun b => ih b (fun c l hl => cost c l (by omega))
    simp only [energy, mul_add, sum_add_distrib,Nat.cast_succ]
    apply (add_le_add (add_le_add (cost a (k+1) le_rfl) (lower a)) (lower (a+2^k))).trans
    exact le_of_eq (by ring)

#print axioms dominates
#print axioms combine
#print axioms prefix_bound
#print axioms total
end SegmentControl
