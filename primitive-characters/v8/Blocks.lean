import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Algebraic steps in Section 16. All logarithms are normalized by log X.
The prime distribution, limiting process and numerical integration are separate. -/
namespace DivisorBlocks

/-- The block constraints survive passing to any divisor above the ordinary cutoff. -/
theorem inherited {δ x y u v : ℝ}
    (hx : x < 1/20 - 7*δ) (hs : 1/10 + 25*δ/2 < x+y)
    (hw : 3*x/5 + y < 1/10 - 4*δ) (hu : u ≤ x) (hv : v ≤ y)
    (hl : x+y-(u+v) < δ/2) :
    40*δ < u ∧ u < 1/20-7*δ ∧
    1/10+12*δ < u+v ∧ u+v < 1/10-4*δ+2*u/5 := by
  constructor
  · linarith
  constructor
  · linarith
  constructor <;> linarith

/-- Either order of the middle blocks gives the same distribution inequalities. -/
theorem witness {x A B U M t : ℝ} (lo : A < x) (hi : x < B)
    (hA : 5*(U-M)/2 ≤ A) (ht : U-t ≤ A) (hU : 2*B < U) (hp : 0 < B) :
    0 < U-x ∧ U-x < t ∧ 3*x/5+(U-x) < M ∧ x < U-x := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> linarith

/-- A sufficient cut separates a remaining interval into two short blocks. -/
theorem upper_cut {r T z t : ℝ} (hr : t ≤ r-T)
    (hl : r-t < z) (hu : z < T+t) :
    T < z ∧ z < r ∧ z-T < t ∧ r-z < t := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> linarith

/-- A lower increment in the denominator yields a uniform saving in the reciprocal. -/
theorem saving {s S c G : ℝ}
    (hs : 0 < s) (hc : 0 < c) (hS : s ≤ S) (hG : s+c ≤ G) :
    1/G + c/(S*(S+c)) ≤ 1/s := by
  have h : 0 < s+c := by linarith
  have h' : 0 < s*(s+c) := mul_pos hs h
  have hprod : s*(s+c) ≤ S*(S+c) :=
    mul_le_mul hS (by linarith) h.le (by linarith)
  have h1 := div_le_div_of_nonneg_left (by norm_num : (0:ℝ) ≤ 1) h hG
  have h2 := div_le_div_of_nonneg_left hc.le h' hprod
  refine le_trans (add_le_add h1 h2) ?_
  rw [div_add_div _ _ (ne_of_gt h) (ne_of_gt h')]
  apply (div_le_div_iff₀ (mul_pos h h') hs).mpr
  exact le_of_eq (by ring)

#print axioms inherited
#print axioms witness
#print axioms upper_cut
#print axioms saving
end DivisorBlocks
