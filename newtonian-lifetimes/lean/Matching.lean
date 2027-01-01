import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Scalar estimates for a matching of close pairs

Lengths have been divided by a radius r. The time unit is r^(3/2).
These lemmas check the force comparison in radial and angular coordinates
and the inequalities used in the continuation argument. They do not
formalize the Newtonian flow or the probabilistic estimates.
-/

namespace Matching

/-- Squared difference estimate for the inverse-square field at two radii.
In Euclidean coordinates, w is twice one minus the cosine of the angle. -/
theorem inverseSquareComparison (u v w : ℝ)
    (hu : 1 / 2 ≤ u) (hv : 1 / 2 ≤ v) (hw : 0 ≤ w) :
    ((1 / u) ^ 2 - (1 / v) ^ 2) ^ 2 + (1 / u) ^ 2 * (1 / v) ^ 2 * w ≤
      16 ^ 2 * ((u - v) ^ 2 + u * v * w) := by
  have up : 0 < u := by linarith
  have vp : 0 < v := by linarith
  have iu : 1 / u ≤ 2 := (div_le_iff₀ up).2 (by linarith)
  have iv : 1 / v ≤ 2 := (div_le_iff₀ vp).2 (by linarith)
  have huv : 1 / u * (1 / v) ≤ 4 := by
    have h := mul_le_mul iu iv (by positivity) (by norm_num)
    linarith
  let c := 1 / u * (1 / v) * (1 / u + 1 / v)
  have hc : c ≤ 16 := by
    have h := mul_le_mul huv (add_le_add iu iv) (by positivity) (by norm_num)
    unfold c
    linarith
  have hc0 : 0 ≤ c := by unfold c; positivity
  have identity : (1 / u) ^ 2 - (1 / v) ^ 2 = (v - u) * c := by
    unfold c
    field_simp
    ring
  have radial : ((1 / u) ^ 2 - (1 / v) ^ 2) ^ 2 ≤ 16 ^ 2 * (u - v) ^ 2 := by
    rw [identity, mul_pow, ← neg_sub u v, neg_sq]
    rw [mul_comm]
    exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hc0 hc 2) (sq_nonneg _)
  have angular : (1 / u) ^ 2 * (1 / v) ^ 2 ≤ 16 ^ 2 * (u * v) := by
    rw [← mul_pow]
    have h := mul_le_mul hu hv (by norm_num) up.le
    have hi := pow_le_pow_left₀ (by positivity) huv 2
    linarith
  rw [mul_add, ← mul_assoc (16 ^ 2) (u * v) w]
  exact add_le_add radial (mul_le_mul_of_nonneg_right angular hw)

#print axioms inverseSquareComparison

/-- Kepler energy controls distance times speed even at a close approach. -/
theorem weightedSpeed (q v m : ℝ) (hq : 0 < q) (hdiam : q ≤ 3 / 2)
    (hm : m ≤ 1) (he : v ^ 2 / 2 - m / q ≤ 4) :
    (q * v) ^ 2 ≤ 21 ∧ q * v < 5 := by
  have h1 : (v ^ 2 / 2 - 4) * q ≤ m := by
    apply (le_div_iff₀ hq).mp
    linarith
  have h2 := mul_le_mul_of_nonneg_right (h1.trans hm) hq.le
  have h3 := pow_le_pow_left₀ hq.le hdiam 2
  have bound : (q * v) ^ 2 ≤ 21 := by nlinarith only [h2, h3, hdiam]
  exact ⟨bound, by nlinarith only [bound, sq_nonneg (q * v - 5)]⟩

#print axioms weightedSpeed

/-- Outside the inner ball the ordinary speed is bounded. -/
theorem outerSpeed (q v m : ℝ) (hq : 1 / 32 ≤ q)
    (hm : m ≤ 1) (he : v ^ 2 / 2 - m / q ≤ 4) :
    v ^ 2 ≤ 72 ∧ v < 9 := by
  have hp : 0 < q := by linarith
  have h : m / q ≤ 32 := (div_le_iff₀ hp).2 (by linarith)
  have bound : v ^ 2 ≤ 72 := by linarith
  exact ⟨bound, by nlinarith only [bound, sq_nonneg (v - 9)]⟩

#print axioms outerSpeed

/-- The product of the tidal bound and the speed is below the energy slope cap. -/
theorem tidalWork (q v f : ℝ) (hv : 0 ≤ v) (hf : f ≤ 16 * q) (h : q * v < 5) :
    f * v < 80 := by
  linarith only [mul_le_mul_of_nonneg_right hf hv, h]

#print axioms tidalWork

/-- The energy bootstrap has a strict margin through the scaled horizon. -/
theorem energyMargin (h e₀ e : ℝ) (hh : h ≤ 1 / 64) (hstart : e₀ ≤ 2)
    (hgrowth : e ≤ e₀ + 80 * h) : e ≤ 13 / 4 ∧ e < 4 := by
  constructor <;> linarith

#print axioms energyMargin

/-- The outside portions of a pair trajectory have total duration at most h.
Only the net displacement between the first and last inner visits is charged. -/
theorem displacementMargin (h a b center pair : ℝ) (hh : h ≤ 1 / 64)
    (hn : 0 ≤ h) (hsum : a + b ≤ h)
    (hc : center ≤ h + 2 * h ^ 2)
    (hp : pair ≤ 9 * a + 2 / 32 + 9 * b) :
    center + pair ≤ 449 / 2048 ∧ center + pair < 1 / 4 := by
  have hs := pow_le_pow_left₀ hn hh 2
  constructor <;> linarith

#print axioms displacementMargin

end Matching
