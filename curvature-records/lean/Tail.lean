import Sharp
import Mathlib.Algebra.Order.Group.MinMax

/-!
# Tail control for a triangular contraction

Consider the equation x + F x = z on a closed ball. The tail projections
are additive contractions. Each projected error depends only on the same
tail of the input. The local inverse preserves exact tail equality and
rapid decay with respect to any specified sequence of scales.
-/
open Metric
namespace Weyl.Tail
variable {E : Type*} [NormedAddCommGroup E]
variable {r : ℝ} {P : ℕ → E →+ E} {F : E → E}

structure Control (P : ℕ → E →+ E) (F : E → E) (r : ℝ) : Prop where
  radius : 0 ≤ r
  zero : F 0 = 0
  shrink : ∀ n x, ‖P n x‖ ≤ ‖x‖
  lip : ∀ x ∈ closedBall (0:E) r, ∀ y ∈ closedBall (0:E) r,
    ‖F x - F y‖ ≤ (1/2 : ℝ) * ‖x-y‖
  triangular : ∀ n x, x ∈ closedBall (0:E) r → P n (F x) = P n (F (P n x))

theorem inside (H : Control P F r) (n : ℕ) {x : E} (hx : x ∈ closedBall (0:E) r) :
    P n x ∈ closedBall (0:E) r :=
  mem_closedBall_zero_iff.mpr ((H.shrink n x).trans (mem_closedBall_zero_iff.mp hx))

theorem error (H : Control P F r) (n : ℕ) {x y : E}
    (hx : x ∈ closedBall (0:E) r) (hy : y ∈ closedBall (0:E) r) :
    ‖P n (F x) - P n (F y)‖ ≤ 1/2 * ‖P n x - P n y‖ := by
  rw [H.triangular n x hx, H.triangular n y hy, ← map_sub]
  exact (H.shrink n _).trans (H.lip _ (inside H n hx) _ (inside H n hy))

theorem compare (H : Control P F r) (n : ℕ) {x y : E}
    (hx : x ∈ closedBall (0:E) r) (hy : y ∈ closedBall (0:E) r) :
    ‖P n x - P n y‖ ≤ 2 * ‖P n (x + F x) - P n (y + F y)‖ ∧
    ‖P n (x + F x) - P n (y + F y)‖ ≤ 3/2 * ‖P n x - P n y‖ := by
  have he := error H n hx hy
  rw [map_add, map_add, add_sub_add_comm]
  constructor
  · have hl := norm_sub_le (P n x - P n y + (P n (F x) - P n (F y)))
      (P n (F x) - P n (F y))
    rw [add_sub_cancel_right] at hl
    linarith
  · exact (norm_add_le _ _).trans (by linarith)

theorem same_tail (H : Control P F r) (n : ℕ) {x y : E}
    (hx : x ∈ closedBall (0:E) r) (hy : y ∈ closedBall (0:E) r) :
    P n (x + F x) = P n (y + F y) ↔ P n x = P n y := by
  have hc := compare H n hx hy
  constructor
  · intro h
    rw [h,sub_self,norm_zero,mul_zero] at hc
    exact sub_eq_zero.mp (norm_eq_zero.mp (le_antisymm hc.1 (norm_nonneg _)))
  · intro h
    rw [h,sub_self,norm_zero,mul_zero] at hc
    exact sub_eq_zero.mp (norm_eq_zero.mp (le_antisymm hc.2 (norm_nonneg _)))

theorem bound (H : Control P F r) (n : ℕ) {x : E} (hx : x ∈ closedBall (0:E) r) :
    ‖P n x‖ ≤ 2 * ‖P n (x + F x)‖ ∧ ‖P n (x + F x)‖ ≤ 3/2 * ‖P n x‖ := by
  simpa [H.zero] using compare H n hx (mem_closedBall_self (x := (0:E)) H.radius)

/-- Uniform tail decay to every order in a prescribed sequence of scales. -/
def Rapid (P : ℕ → E →+ E) (t : ℕ → ℝ) (x : E) : Prop :=
  ∀ d : ℕ, ∃ C : ℝ, 0 ≤ C ∧ ∀ n, ‖P n x‖ ≤ C * t n ^ d

theorem rapid_iff (H : Control P F r) (t : ℕ → ℝ) {x : E}
    (hx : x ∈ closedBall (0:E) r) :
    Rapid P t (x + F x) ↔ Rapid P t x := by
  constructor
  · intro h d
    obtain ⟨C,hC,hb⟩ := h d
    refine ⟨2*C, by positivity, fun n => ?_⟩
    rw [mul_assoc]
    exact (bound H n hx).1.trans (mul_le_mul_of_nonneg_left (hb n) (by norm_num))
  · intro h d
    obtain ⟨C,hC,hb⟩ := h d
    refine ⟨3/2*C, by positivity, fun n => ?_⟩
    rw [mul_assoc]
    exact (bound H n hx).2.trans (mul_le_mul_of_nonneg_left (hb n) (by norm_num))

theorem solve [CompleteSpace E] (H : Control P F r) {z : E} (hz : ‖z‖ ≤ r/2) :
    ∃ x ∈ closedBall (0:E) r, x + F x = z ∧
      (∀ n, ‖P n x‖ ≤ 2 * ‖P n z‖) ∧
      ∀ t : ℕ → ℝ, Rapid P t z ↔ Rapid P t x := by
  obtain ⟨x,hx,h⟩ := Weyl.Sharp.surject H.radius H.zero H.lip hz
  subst z
  exact ⟨x,hx,rfl,fun n => (bound H n hx).1, fun t => rapid_iff H t hx⟩

#print axioms inside
#print axioms error
#print axioms compare
#print axioms same_tail
#print axioms bound
#print axioms rapid_iff
#print axioms solve
end Weyl.Tail
