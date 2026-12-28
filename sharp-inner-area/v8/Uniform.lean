import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith

/- Section 15. P t R means an equilateral maximizing triple exists.
   b t denotes the sharp threshold below the Jung radius J.
   The geometric tests, analytic estimates and enclosures are inputs. -/
namespace InnerArea

theorem uniform_range (P : ℝ → ℝ → Prop) (b : ℝ → ℝ) (J T x : ℝ)
    (lower : 24 / 100 ≤ T) (upper : T ≤ 1 / 4)
    (low : 1 / 2 < b T) (high : b T < J)
    (depthTest : b (24/100) < 56368 / 100000)
    (early : ∀ t R, 0 ≤ t → t ≤ 22/100 → 1/2 < R → R ≤ 56368/100000 → P t R)
    (late : ∀ t R, 22/100 ≤ t → t ≤ 1/4 → 1/2 < R → R < J →
      (P t R ↔ R ≤ b t))
    (falling : ∀ t u, 22/100 ≤ t → t ≤ u → u ≤ 1/4 → b u ≤ b t) :
    (∀ t R, 0 ≤ t → t ≤ T → 1/2 < R → R ≤ x → P t R) ↔ x ≤ b T := by
  constructor
  · intro allT
    by_contra h
    have above : b T < x := lt_of_not_ge h
    let r := (b T + min J x) / 2
    have gap : b T < min J x := lt_min high above
    have a : b T < r := by unfold r; linarith
    have c : r < min J x := by unfold r; linarith
    have d := lt_of_lt_of_le c (min_le_left J x)
    have e := le_trans c.le (min_le_right J x)
    have k := lt_trans low a
    exact (not_le.mpr a) ((late T r (by linarith) upper k d).mp
      (allT T r (by linarith) (le_refl _) k e))
  · intro hx t R ht hT hr hR
    have hb := le_trans hR hx
    rcases le_total t (22/100) with h | h
    · exact early t R ht h hr (le_trans hb
        (le_trans (falling _ T (by linarith) lower upper) depthTest.le))
    · exact (late t R h (le_trans hT upper) hr (lt_of_le_of_lt hb high)).mpr
        (le_trans hb (falling t T h hT upper))

#print axioms uniform_range
end InnerArea
