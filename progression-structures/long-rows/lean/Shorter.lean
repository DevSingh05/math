import Mathlib.Tactic

/-! Finite estimates for the reduced observation length. -/
namespace Shorter
open Finset

/-- Elementary symmetric sums by insertion of the first variable. -/
def symm : List ℝ → ℕ → ℝ
  | [], 0 => 1
  | [], _+1 => 0
  | _::_, 0 => 1
  | a::t, k+1 => symm t (k+1) + a * symm t k

theorem symm_zero (t : List ℝ) : symm t 0 = 1 := by
  cases t <;> rfl

theorem tangent (x y : ℝ) (hx : 0 ≤ x) (hy : 0 ≤ y) (k : ℕ) :
    x^(k+1) + (k+1:ℝ)*y*x^k ≤ (x+y)^(k+1) := by
  induction k with
  | zero => simp
  | succ k ih =>
    have h := mul_le_mul_of_nonneg_right ih (add_nonneg hx hy)
    rw [pow_succ (x+y) (k+1), Nat.cast_succ]
    have p : 0 ≤ ((k:ℝ)+1)*y*y*x^k := by positivity
    rw [pow_succ x k] at h
    rw [pow_succ x (k+1), pow_succ x k]
    linarith only [h,p]

/-- The factorial paid by the finite differences is recovered by
expanding a power of the sum of the reciprocal distances. -/
theorem symmetric_bound (t : List ℝ) (ht : ∀ x ∈ t, 0 ≤ x) (k : ℕ) :
    k.factorial * symm t k ≤ t.sum^k := by
  induction t generalizing k with
  | nil =>
    cases k with
    | zero => simp [symm]
    | succ k => simp [symm]
  | cons a t ih =>
    have ha := ht a (by simp)
    have hb : ∀ x ∈ t, 0 ≤ x := fun x hx => ht x (by simp [hx])
    cases k with
    | zero => simp [symm_zero]
    | succ k =>
      have h1 := ih hb (k+1)
      have h2 := mul_le_mul_of_nonneg_left (ih hb k)
        (show 0 ≤ ((k:ℝ)+1)*a by positivity)
      have hp := tangent t.sum a (List.sum_nonneg hb) ha k
      rw [List.sum_cons,add_comm a,symm]
      rw [Nat.factorial_succ, Nat.cast_mul,Nat.cast_add,Nat.cast_one] at h1 ⊢
      linarith only [h1,h2,hp]

theorem lengths {a s : ℝ} (h : max (1+3*a/2) (4*a) < s) :
    ∃ b z e k : ℝ, 0 < z ∧ 0 < e ∧ 0 < k ∧ b < s-1 ∧
      a+z-b < -a/2-5*k ∧ e+(b-1)/4+(a+z-b)/2 < -a/2-5*k := by
  let t := (s-max (1+3*a/2) (4*a))/100
  have ht : 0 < t := by unfold t; linarith
  refine ⟨s-1-t,t,t,t,ht,ht,ht,?_,?_,?_⟩
  all_goals
    unfold t
    linarith [le_max_left (1+3*a/2) (4*a),le_max_right (1+3*a/2) (4*a)]

theorem root_neighbour {u v T : ℝ} (ht : 0 < T)
    (hu : 1/T ≤ u) (hd : v ≤ u + 7/T) (hv : 0 < v) :
    1/u ≤ 8*(1/v) := by
  have hp : 0 < u := lt_of_lt_of_le (by positivity) hu
  rw [← mul_div_assoc, mul_one]
  apply (div_le_div_iff₀ hp hv).mpr
  rw [div_eq_mul_inv] at hu hd
  linarith

theorem shell_exponents (j l : ℕ) (hl : 1 ≤ l) :
    2*j*l ≥ 2*j := by nlinarith

theorem gram {n small loss : ℝ}
    (h : small ≤ n * loss) (p : ℝ) (hp : 0 ≤ p) :
    small * (2*p) ≤ 2*n*(loss*p) := by
  linarith only [mul_le_mul_of_nonneg_right h hp]

theorem exponent_gain {a s : ℝ} (ha : a < 2/3) (hs : 8/3 ≤ s) :
    max (1 + 3*a/2) (4*a) < s := by
  exact max_lt (by linarith) (by linarith)

theorem geometric_cost {a b D : ℝ} (hb : 0 < b)
    (hs : 100*a ≤ b) (hd : D ≤ 4*a) :
    D/b ≤ 1/25 := by
  apply (div_le_iff₀ hb).mpr
  linarith only [hs,hd]

end Shorter
#print axioms Shorter.tangent
#print axioms Shorter.symmetric_bound
#print axioms Shorter.lengths
#print axioms Shorter.root_neighbour
#print axioms Shorter.shell_exponents
#print axioms Shorter.gram
#print axioms Shorter.exponent_gain
#print axioms Shorter.geometric_cost
