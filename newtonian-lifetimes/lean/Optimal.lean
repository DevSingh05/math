import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
If a competitor has bounded overshoot, mix it with a reference approximation
and take running maxima. The convergence assumptions below are precisely
the two applications of the error-ratio theorem in the paper.
-/

open Filter Topology

namespace EscapeWindows

noncomputable def record (f : ℕ → ℝ) : ℕ → ℝ
  | 0 => f 0
  | n + 1 => max (record f n) (f (n+1))

theorem record_bounds {f : ℕ → ℝ} {a : ℝ} (h : ∀ n, f n ≤ a) :
    Monotone (record f) ∧ ∀ n, f n ≤ record f n ∧ record f n ≤ a := by
  constructor
  · exact monotone_nat_of_le_succ fun n => by rw [record]; exact le_max_left _ _
  · intro n
    induction n with
    | zero => rw [record]; exact ⟨le_rfl, h 0⟩
    | succ n ih =>
      rw [record]
      exact ⟨le_max_right _ _, max_le ih.2 (h _)⟩

/-- If the running envelope has the reference limit, no fixed
improvement in the signed ratio can occur infinitely often. -/
theorem optimal_signed_error {p b δ : ℕ → ℝ} {a c w : ℝ}
    (hd : ∀ n, 0 < δ n) (hw : 0 < w)
    (hp : Tendsto (fun n => (a - p n) / δ n) atTop (𝓝 c))
    (hm : ∀ n, (1-w) * p n + w * b n ≤ a)
    (hr : Tendsto (fun n =>
      (a - record (fun i => (1-w) * p i + w * b i) n) / δ n) atTop (𝓝 c))
    {e : ℝ} (he : e < c) :
    ∀ᶠ n in atTop, e < (a - b n) / δ n := by
  have lt : (1-w) * c + w * e < c := by nlinarith
  have hlim := (hp.const_mul (1-w)).add_const (w * e)
  filter_upwards [hlim.eventually_lt hr lt] with n hn
  have hb := (record_bounds hm).2 n |>.1
  have hle := div_le_div_of_nonneg_right (sub_le_sub_left hb a) (hd n).le
  have eq : (a - ((1-w) * p n + w * b n)) / δ n =
      (1-w) * ((a-p n) / δ n) + w * ((a-b n) / δ n) := by ring
  rw [eq] at hle
  exact (mul_lt_mul_iff_right₀ hw).mp (lt_of_add_lt_add_left (hn.trans_le hle))

#print axioms EscapeWindows.record_bounds
#print axioms EscapeWindows.optimal_signed_error

end EscapeWindows
