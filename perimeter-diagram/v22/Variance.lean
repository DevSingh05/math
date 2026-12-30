import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Three support points at diameter at most one

The coordinates of the vectors n₁, n₂, n₃ balance with weights a, b, c.
The projection of p in direction −n is written `support n p`. The
parameter β is the positive solution of 3β² = 1. In particular 3β = √3.

The exact deficit splits into three squared errors and three pairwise
distance deficits. No convexity hypothesis is needed for this step.
-/

namespace PerimeterDiagram

abbrev Point := ℝ × ℝ

def center (a b c : ℝ) (p q r : Point) : Point :=
  (a*p.1 + b*q.1 + c*r.1, a*p.2 + b*q.2 + c*r.2)

def distSq (p q : Point) : ℝ :=
  (p.1 - q.1)^2 + (p.2 - q.2)^2

def support (n p : Point) : ℝ :=
  -(n.1*p.1 + n.2*p.2)

def errorSq (β : ℝ) (n p m : Point) : ℝ :=
  (p.1 - m.1 + β*n.1)^2 + (p.2 - m.2 + β*n.2)^2

noncomputable def imbalance (a b c : ℝ) : ℝ :=
  (a - 1/3)^2 + (b - 1/3)^2 + (c - 1/3)^2

variable {a b c β : ℝ} {p q r m n₁ n₂ n₃ : Point}

/-- Weighted variance as a sum of the squared pairwise distances. -/
theorem variance_eq (hs : a + b + c = 1) (hm : m = center a b c p q r) :
    a * distSq p m + b * distSq q m + c * distSq r m =
      a*b * distSq p q + b*c * distSq q r + c*a * distSq r p := by
  subst m
  obtain rfl : c = 1 - a - b := by linarith
  unfold distSq center
  dsimp only
  ring

theorem weights_eq (hs : a + b + c = 1) :
    a*b + b*c + c*a = 1/3 - imbalance a b c / 2 := by
  obtain rfl : c = 1 - a - b := by linarith
  unfold imbalance
  ring

/-- Variance bound from the diameter constraints. -/
theorem variance_le (hs : a + b + c = 1) (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c)
    (hpq : distSq p q ≤ 1) (hqr : distSq q r ≤ 1) (hrp : distSq r p ≤ 1)
    (hm : m = center a b c p q r) :
    a * distSq p m + b * distSq q m + c * distSq r m ≤ 1/3 - imbalance a b c / 2 := by
  rw [variance_eq hs hm, ← weights_eq hs]
  exact add_le_add (add_le_add
    (mul_le_of_le_one_right (mul_nonneg ha hb) hpq)
    (mul_le_of_le_one_right (mul_nonneg hb hc) hqr))
    (mul_le_of_le_one_right (mul_nonneg hc ha) hrp)

private theorem error_eq (β : ℝ) (p m n : Point) (hn : n.1^2 + n.2^2 = 1) :
    errorSq β n p m = distSq p m - 2*β*(support n p - support n m) + β^2 := by
  unfold errorSq distSq support
  linarith only [congrArg (fun u => β^2 * u) hn]

private theorem balance_eq (m : Point) (hn : center a b c n₁ n₂ n₃ = (0, 0)) :
    a * support n₁ m + b * support n₂ m + c * support n₃ m = 0 := by
  have hx : a*n₁.1 + b*n₂.1 + c*n₃.1 = 0 := congrArg Prod.fst hn
  have hy : a*n₁.2 + b*n₂.2 + c*n₃.2 = 0 := congrArg Prod.snd hn
  unfold support
  linarith only [congrArg (fun u => m.1 * u) hx, congrArg (fun u => m.2 * u) hy]

/-- Exact deficit from the linear bound in terms of the imbalance. -/
theorem deficit_eq (hs : a + b + c = 1) (ht : 3 * β^2 = 1)
    (hm : m = center a b c p q r) (hn : center a b c n₁ n₂ n₃ = (0, 0))
    (h₁ : n₁.1^2 + n₁.2^2 = 1) (h₂ : n₂.1^2 + n₂.2^2 = 1) (h₃ : n₃.1^2 + n₃.2^2 = 1) :
    2*β * (β - 3*β/4 * imbalance a b c -
      (a * support n₁ p + b * support n₂ q + c * support n₃ r)) =
    a * errorSq β n₁ p m + b * errorSq β n₂ q m + c * errorSq β n₃ r m +
      (a*b * (1 - distSq p q) + b*c * (1 - distSq q r) + c*a * (1 - distSq r p)) := by
  rw [error_eq β p m n₁ h₁, error_eq β q m n₂ h₂, error_eq β r m n₃ h₃]
  linarith only [variance_eq hs hm, weights_eq hs, ht,
    congrArg (fun u => β * u) (balance_eq m hn),
    congrArg (fun u => β^2 * u) hs, congrArg (fun u => imbalance a b c * u) ht]

private theorem error_nonneg (β : ℝ) (n p m : Point) : 0 ≤ errorSq β n p m :=
  add_nonneg (sq_nonneg _) (sq_nonneg _)

private theorem gaps_nonneg (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c)
    (hpq : distSq p q ≤ 1) (hqr : distSq q r ≤ 1) (hrp : distSq r p ≤ 1) :
    0 ≤ a*b * (1 - distSq p q) + b*c * (1 - distSq q r) + c*a * (1 - distSq r p) :=
  add_nonneg (add_nonneg
    (mul_nonneg (mul_nonneg ha hb) (sub_nonneg.mpr hpq))
    (mul_nonneg (mul_nonneg hb hc) (sub_nonneg.mpr hqr)))
    (mul_nonneg (mul_nonneg hc ha) (sub_nonneg.mpr hrp))

/-- Bound on the weighted projections of three points in balanced unit directions. -/
theorem support_le (hs : a + b + c = 1) (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c)
    (ht : 3 * β^2 = 1) (htp : 0 < β) (hn : center a b c n₁ n₂ n₃ = (0, 0))
    (h₁ : n₁.1^2 + n₁.2^2 = 1) (h₂ : n₂.1^2 + n₂.2^2 = 1) (h₃ : n₃.1^2 + n₃.2^2 = 1)
    (hpq : distSq p q ≤ 1) (hqr : distSq q r ≤ 1) (hrp : distSq r p ≤ 1) :
    a * support n₁ p + b * support n₂ q + c * support n₃ r ≤ β - 3*β/4 * imbalance a b c := by
  apply sub_nonneg.mp
  apply nonneg_of_mul_nonneg_right _ (mul_pos (two_pos (α := ℝ)) htp)
  rw [deficit_eq hs ht rfl hn h₁ h₂ h₃]
  exact add_nonneg
    (add_nonneg (add_nonneg
      (mul_nonneg ha (error_nonneg _ _ _ _))
      (mul_nonneg hb (error_nonneg _ _ _ _)))
      (mul_nonneg hc (error_nonneg _ _ _ _)))
    (gaps_nonneg ha hb hc hpq hqr hrp)

private theorem error_zero {n : Point} (h : errorSq β n p m = 0) :
    p = (m.1 - β*n.1, m.2 - β*n.2) := by
  unfold errorSq at h
  obtain ⟨hx, hy⟩ := (add_eq_zero_iff_of_nonneg (sq_nonneg _) (sq_nonneg _)).mp h
  apply Prod.ext
  · change p.1 = m.1 - β*n.1
    linarith only [sq_eq_zero_iff.mp hx]
  · change p.2 = m.2 - β*n.2
    linarith only [sq_eq_zero_iff.mp hy]

/-- With positive weights, equality determines all three points from their center. -/
theorem support_rigidity (hs : a + b + c = 1) (ha : 0 < a) (hb : 0 < b) (hc : 0 < c)
    (ht : 3 * β^2 = 1) (hm : m = center a b c p q r) (hn : center a b c n₁ n₂ n₃ = (0, 0))
    (h₁ : n₁.1^2 + n₁.2^2 = 1) (h₂ : n₂.1^2 + n₂.2^2 = 1) (h₃ : n₃.1^2 + n₃.2^2 = 1)
    (hpq : distSq p q ≤ 1) (hqr : distSq q r ≤ 1) (hrp : distSq r p ≤ 1)
    (heq : a * support n₁ p + b * support n₂ q + c * support n₃ r =
      β - 3*β/4 * imbalance a b c) :
    p = (m.1 - β*n₁.1, m.2 - β*n₁.2) ∧
    q = (m.1 - β*n₂.1, m.2 - β*n₂.2) ∧
    r = (m.1 - β*n₃.1, m.2 - β*n₃.2) := by
  have h := (deficit_eq hs ht hm hn h₁ h₂ h₃).symm
  rw [heq, sub_self, mul_zero] at h
  have h₁' := mul_nonneg ha.le (error_nonneg β n₁ p m)
  have h₂' := mul_nonneg hb.le (error_nonneg β n₂ q m)
  have h₃' := mul_nonneg hc.le (error_nonneg β n₃ r m)
  have hg := gaps_nonneg ha.le hb.le hc.le hpq hqr hrp
  obtain ⟨he, _⟩ := (add_eq_zero_iff_of_nonneg (add_nonneg (add_nonneg h₁' h₂') h₃') hg).mp h
  obtain ⟨h₁₂, h₃₀⟩ := (add_eq_zero_iff_of_nonneg (add_nonneg h₁' h₂') h₃').mp he
  obtain ⟨h₁₀, h₂₀⟩ := (add_eq_zero_iff_of_nonneg h₁' h₂').mp h₁₂
  exact ⟨error_zero ((mul_eq_zero_iff_left ha.ne').mp h₁₀),
    error_zero ((mul_eq_zero_iff_left hb.ne').mp h₂₀),
    error_zero ((mul_eq_zero_iff_left hc.ne').mp h₃₀)⟩

#print axioms variance_eq
#print axioms variance_le
#print axioms deficit_eq
#print axioms support_le
#print axioms support_rigidity

end PerimeterDiagram
