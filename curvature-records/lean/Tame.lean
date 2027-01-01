import Weighted
import Tail

/-! Uniform weighted Lipschitz control for the same solution operator.
The two function arguments s and d encode input and output coordinate
norms squared. The hypotheses on tails are the standard square-sum
norm decompositions for sequences. -/
namespace Weyl.Weighted
open Metric

theorem tame {E : Type*} [NormedAddCommGroup E] {r : ℝ}
    {P : ℕ → E →+ E} {F : E → E} (H : Weyl.Tail.Control P F r)
    {x y : E} (hx : x ∈ closedBall (0:E) r) (hy : y ∈ closedBall (0:E) r)
    {s d w : ℕ → ℝ} (hs : Summable s) (hd : Summable d)
    (hs0 : ∀ i, 0 ≤ s i) (hd0 : ∀ i, 0 ≤ d i)
    (si : ∀ n, remaining s n = ‖P n x - P n y‖ ^ 2)
    (di : ∀ n, remaining d n = ‖P n (x + F x) - P n (y + F y)‖ ^ 2)
    (hw : Monotone w) (h0 : 0 ≤ w 0) :
    (Summable (fun i => w i * d i) ↔ Summable (fun i => w i * s i)) ∧
    (Summable (fun i => w i * d i) →
      (∑' i, w i * s i) ≤ 4 * ∑' i, w i * d i) ∧
    (Summable (fun i => w i * s i) →
      (∑' i, w i * d i) ≤ 9/4 * ∑' i, w i * s i) := by
  have hin (n : ℕ) : remaining s n ≤ 4 * remaining d n := by
    rw [si, di]
    exact (pow_le_pow_left₀ (norm_nonneg _) (Weyl.Tail.compare H n hx hy).1 2).trans_eq
      (by ring)
  have hout (n : ℕ) : remaining d n ≤ 9/4 * remaining s n := by
    rw [si, di]
    exact (pow_le_pow_left₀ (norm_nonneg _) (Weyl.Tail.compare H n hx hy).2 2).trans_eq
      (by ring)
  have h1 := weighted hw h0 hs0 hd0 hs hd (by norm_num : (0:ℝ) ≤ 4) hin
  have h2 := weighted hw h0 hd0 hs0 hd hs (by norm_num : (0:ℝ) ≤ 9/4) hout
  exact ⟨⟨fun h => (h1 h).1, fun h => (h2 h).1⟩, fun h => (h1 h).2, fun h => (h2 h).2⟩

#print axioms tame
end Weyl.Weighted
