import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! A comparison of every tail persists in every increasing weighted norm.
The entries below are squared component norms and the weights are squared
scale factors. Only one side needs to be summable with the new weight. -/
noncomputable section
namespace Weyl.Weighted
open Finset

def remaining (x : ℕ → ℝ) (n : ℕ) : ℝ := ∑' i, x (i+n)
def clipped (w x : ℕ → ℝ) (n : ℕ) : ℝ :=
  (∑ i ∈ range n, w i * x i) + w n * remaining x n

theorem advance {x : ℕ → ℝ} (hx : Summable x) (n : ℕ) :
    remaining x n = x n + remaining x (n+1) := by
  simpa only [remaining, zero_add, Nat.add_right_comm _ 1 n, Nat.add_assoc] using
    ((summable_nat_add_iff n).mpr hx).tsum_eq_zero_add

theorem increment (w : ℕ → ℝ) {x : ℕ → ℝ} (hx : Summable x) (n : ℕ) :
    clipped w x (n+1) = clipped w x n + (w (n+1) - w n) * remaining x (n+1) := by
  unfold clipped
  rw [sum_range_succ, advance hx n]
  ring

theorem clipped_le {w x y : ℕ → ℝ} (hw : Monotone w) (h0 : 0 ≤ w 0)
    (hx : Summable x) (hy : Summable y)
    {D : ℝ} (h : ∀ n, remaining x n ≤ D * remaining y n) (n : ℕ) :
    clipped w x n ≤ D * clipped w y n := by
  induction n with
  | zero =>
    simp only [clipped, range_zero, sum_empty, zero_add]
    exact (mul_le_mul_of_nonneg_left (h 0) h0).trans_eq (by ring)
  | succ i ih =>
    rw [increment w hx i, increment w hy i, mul_add D]
    apply add_le_add ih
    exact (mul_le_mul_of_nonneg_left (h (i+1))
      (sub_nonneg.mpr (hw (Nat.le_succ i)))).trans_eq (by ring)

theorem weighted {w x y : ℕ → ℝ} (hw : Monotone w) (h0 : 0 ≤ w 0)
    (hx0 : ∀ i, 0 ≤ x i) (hy0 : ∀ i, 0 ≤ y i)
    (hx : Summable x) (hy : Summable y)
    {D : ℝ} (hd : 0 ≤ D) (h : ∀ n, remaining x n ≤ D * remaining y n)
    (hs : Summable (fun i => w i * y i)) :
    Summable (fun i => w i * x i) ∧ (∑' i, w i * x i) ≤ D * ∑' i, w i * y i := by
  have hw0 (i : ℕ) : 0 ≤ w i := h0.trans (hw (Nat.zero_le i))
  have hnn (i : ℕ) := mul_nonneg (hw0 i) (hx0 i)
  have hn (n : ℕ) : (∑ i ∈ range n, w i * x i) ≤ D * ∑' i, w i * y i := by
    have hle : w n * remaining y n ≤ ∑' i, w (i+n) * y (i+n) := by
      have ht := (summable_nat_add_iff n).mpr hy
      unfold remaining
      rw [← ht.tsum_mul_left]
      exact (ht.mul_left _).tsum_le_tsum
        (fun i => mul_le_mul_of_nonneg_right (hw (Nat.le_add_left n i)) (hy0 (i+n)))
        ((summable_nat_add_iff n).mpr hs)
    have hp : 0 ≤ w n * remaining x n := mul_nonneg (hw0 n) (tsum_nonneg fun i => hx0 _)
    refine (le_add_of_nonneg_right hp).trans ((clipped_le hw h0 hx hy h n).trans ?_)
    apply mul_le_mul_of_nonneg_left _ hd
    exact (add_le_add_right hle _).trans_eq (hs.sum_add_tsum_nat_add n)
  exact ⟨summable_of_sum_range_le hnn hn, Real.tsum_le_of_sum_range_le hnn hn⟩

#print axioms advance
#print axioms increment
#print axioms clipped_le
#print axioms weighted
end Weyl.Weighted
