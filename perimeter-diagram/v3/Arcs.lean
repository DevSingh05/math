import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Comparison of three arc lengths and the angular margin

The competitor lengths are a, b, c. The model lengths are L − h, h, h.
The opening-angle argument supplies a lower bound on the weighted
difference of these two triples. The first two lemmas retain this
remainder when passing to the perimeter and charging for the two cuts.
-/

namespace PerimeterDiagram

/-- The two coefficients multiply the excess arc lengths. The nonnegative
tangent remainder can also be retained in a quantitative comparison. -/
theorem arc_comparison {a b c L h w₁ w₂ w₃ D ε : ℝ}
    (hD : D = w₂ + w₃ - w₁) (hp : 0 < D)
    (ht : ε ≤ w₁ * (L - h - a) + w₂ * (h - b) + w₃ * (h - c)) :
    2 * (a + b + c) - 2 * (L + h) + 2 * ε / D ≤
      2 * (w₃ - w₁) / D * (a + b - L) +
      2 * (w₂ - w₁) / D * (a + c - L) := by
  rw [div_mul_eq_mul_div, div_mul_eq_mul_div, ← add_div, ← le_sub_iff_add_le']
  rw [div_sub' hp.ne', div_le_div_iff_of_pos_right hp]
  rw [hD]
  linarith only [ht]

private theorem excess_cost {k : ℝ} (x : ℝ) (hu : k ≤ 7/10) :
    k * x + (3/50 * max x 0 + k * max (-x) 0) ≤ 19/25 * max x 0 := by
  rcases le_total 0 x with hx | hx
  · rw [max_eq_left hx, max_eq_right (neg_nonpos.mpr hx)]
    linarith only [mul_le_mul_of_nonneg_right hu hx]
  · rw [max_eq_right hx, max_eq_left (neg_nonneg.mpr hx)]
    ring_nf
    exact le_rfl

/-- Charging 0.76 times each positive excess leaves at least 0.06 per
unit of positive excess, without losing the charge for a short arc. -/
theorem trimming_deficit {P P₀ P₁ X Y A B η : ℝ}
    (uA : A ≤ 7/10) (uB : B ≤ 7/10)
    (ht : P₁ - P₀ + η ≤ A*X + B*Y)
    (hc : P ≤ P₁ - 19/25 * (max X 0 + max Y 0)) :
    η + (3/50 * max X 0 + A * max (-X) 0) +
      (3/50 * max Y 0 + B * max (-Y) 0) ≤ P₀ - P := by
  linarith only [ht, hc, excess_cost X uA, excess_cost Y uB]

/-- The limiting coefficient lies in the closed interval [0, 7/11]. -/
theorem limiting_coefficient {p : ℝ} (hl : 2/5 ≤ p) (hu : p ≤ 1/2) :
    0 < 1-p-p^2 ∧
    0 ≤ (1+p)*(1-2*p)/(1-p-p^2) ∧
    (1+p)*(1-2*p)/(1-p-p^2) ≤ 7/11 := by
  have hlow : 4/25 ≤ p^2 := by nlinarith
  have htop : p^2 ≤ 1/4 := by nlinarith
  have hd : 0 < 1-p-p^2 := by linarith
  refine ⟨hd, ?_, ?_⟩
  · rw [le_div_iff₀ hd]
    linarith
  · rw [div_le_iff₀ hd]
    linarith

/-- Recover the common limiting coefficient from the two derivative
values. Here u is the limit of the first weight and v of either other
weight. The identities are stated with denominators cleared. -/
theorem limiting_weights {p r u v : ℝ} (hl : 2/5 ≤ p) (hu : p ≤ 1/2)
    (hr : 0 < r) (h1 : r*u = p^2) (h2 : 2*r*v = 1-p) :
    0 < 2*v-u ∧ 0 ≤ 2*(v-u)/(2*v-u) ∧ 2*(v-u)/(2*v-u) ≤ 7/11 := by
  obtain ⟨hd, hn, hc⟩ := limiting_coefficient hl hu
  have hd' : r*(2*v-u) = 1-p-p^2 := by linarith only [h1, h2]
  have hn' : r*(2*(v-u)) = (1+p)*(1-2*p) := by linarith only [h1, h2]
  have hp : 0 < 2*v-u := by
    apply pos_of_mul_pos_right _ hr.le
    rwa [hd']
  have he : 2*(v-u)/(2*v-u) = (1+p)*(1-2*p)/(1-p-p^2) := by
    rw [← hn', ← hd', mul_div_mul_left _ _ hr.ne']
  rw [he]
  exact ⟨hp, hn, hc⟩

/-- Strict margin in the Taylor comparison when s is the positive
square root of three. -/
theorem angular_margin {s : ℝ} (hs : 0 < s) (he : s^2 = 3) :
    18*(2-s)^2 < 3*s/4 := by
  have hi : 168 < 97*s := by
    by_contra! h
    nlinarith only [he, mul_nonneg (sub_nonneg.mpr h) (show 0 ≤ 168+97*s by linarith)]
  linarith only [hi, he]

end PerimeterDiagram

#print axioms PerimeterDiagram.arc_comparison
#print axioms PerimeterDiagram.trimming_deficit
#print axioms PerimeterDiagram.limiting_coefficient
#print axioms PerimeterDiagram.limiting_weights
#print axioms PerimeterDiagram.angular_margin
