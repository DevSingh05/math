import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Distance and projection checks for the two-copy deformation

Use horizontal contraction a, vertical contraction b and displacement δ.
The coordinates obey u ≥ −1 and |v| ≤ η. For the small parameters of
the proof one can take a = A r δ, b = D δ and η = M r with M large
enough to bound both |v| / r and δ / r, then A ≥ 9 M.
-/

namespace PerimeterDiagram

private theorem contract_sq {a : ℝ} (ha : 0 ≤ a) (ha' : a ≤ 1) (x : ℝ) :
    ((1-a)*x)^2 ≤ (1-a)*x^2 := by
  rw [mul_pow]
  exact mul_le_mul_of_nonneg_right
    (by nlinarith only [mul_nonneg ha (sub_nonneg.mpr ha')]) (sq_nonneg x)

private theorem offset_range {u σ : ℝ} (hu : -1 ≤ u)
    (hσ : 0 ≤ σ) (hs : σ ≤ 1/2) :
    -1/2 ≤ σ * min u 0 ∧ σ * min u 0 ≤ 0 := by
  have hl : -1 ≤ min u 0 := le_min hu (by norm_num)
  constructor
  · linarith only [mul_le_mul_of_nonneg_left hl hσ, hs]
  · exact mul_nonpos_of_nonneg_of_nonpos hσ (min_le_right _ _)

/-- The squared vertical gap grows by at most 9ηδ/4. -/
theorem vertical_gap {η δ b y w : ℝ} (hδ : 0 ≤ δ) (hd : δ ≤ η)
    (hb : 0 ≤ b) (hb' : b ≤ 1)
    (hl : -2*η ≤ y) (hu : y ≤ 2*η) (hw : -1/2 ≤ w) (hw' : w ≤ 1/2) :
    ((1-b)*y + δ*w)^2 ≤ y^2 + 9*η*δ/4 := by
  let t := (1-b)*y
  have hη := hδ.trans hd
  have h₁ : -2*η ≤ t := by
    unfold t
    linarith only [mul_le_mul_of_nonneg_left hl (sub_nonneg.mpr hb'), mul_nonneg hb hη]
  have h₂ : t ≤ 2*η := by
    unfold t
    linarith only [mul_le_mul_of_nonneg_left hu (sub_nonneg.mpr hb'), mul_nonneg hb hη]
  have h₃ : t*w ≤ η := by
    linarith only [mul_nonneg (sub_nonneg.mpr h₂) (sub_nonneg.mpr hw),
      mul_nonneg (sub_nonneg.mpr h₁) (sub_nonneg.mpr hw')]
  have h₄ : t^2 ≤ y^2 := by
    exact (contract_sq hb hb' y).trans (by linarith only [mul_nonneg hb (sq_nonneg y)])
  have h₅ : w^2 ≤ 1/4 := by
    nlinarith only [mul_nonneg (sub_nonneg.mpr hw') (sub_nonneg.mpr hw)]
  change (t + δ*w)^2 ≤ _
  linarith only [h₄, mul_le_mul_of_nonneg_left h₃ hδ,
    mul_le_mul_of_nonneg_left h₅ (sq_nonneg δ), mul_le_mul_of_nonneg_left hd hδ]

/-- Independently choose the displacement fraction for each point.
For d = 1 this is the diameter test. Setting the second point to zero
and d = 1 − r gives the radial test for r ≤ 1/4. -/
theorem deformed_pair {η δ a b d u v p q σ τ : ℝ}
    (hδ : 0 ≤ δ) (hd : δ ≤ η) (hη : η ≤ 1/5)
    (ha : 9*η*δ ≤ a) (ha' : a ≤ 1) (hb : 0 ≤ b) (hb' : b ≤ 1)
    (hσ : 0 ≤ σ) (hs : σ ≤ 1/2) (hτ : 0 ≤ τ) (ht : τ ≤ 1/2)
    (hu : -1 ≤ u) (hp : -1 ≤ p)
    (hv : -η ≤ v) (hv' : v ≤ η) (hq : -η ≤ q) (hq' : q ≤ η)
    (hr : 3/4 ≤ d) (hpq : (u-p)^2 + (v-q)^2 ≤ d^2) :
    ((1-a)*u - (1-a)*p)^2 +
    ((1-b)*v + σ*δ*min u 0 - ((1-b)*q + τ*δ*min p 0))^2 ≤ d^2 := by
  obtain ⟨h₁, h₂⟩ := offset_range hu hσ hs
  obtain ⟨h₃, h₄⟩ := offset_range hp hτ ht
  have Y := vertical_gap (y := v-q) (w := σ * min u 0 - τ * min p 0)
    hδ hd hb hb' (by linarith only [hv, hq']) (by linarith only [hv', hq])
    (by linarith only [h₁, h₄]) (by linarith only [h₂, h₃])
  have ha₀ : 0 ≤ a := by linarith only [ha, mul_nonneg (hδ.trans hd) hδ]
  have X := contract_sq ha₀ ha' (u-p)
  by_cases h : 1/4 ≤ (u-p)^2
  · linarith only [X, Y, ha, hpq, mul_le_mul_of_nonneg_left h ha₀]
  · have hvq : (v-q)^2 ≤ 4/25 := by
      have hl : -2/5 ≤ v-q := by linarith only [hv, hq', hη]
      have hh : v-q ≤ 2/5 := by linarith only [hv', hq, hη]
      nlinarith only [mul_nonneg (sub_nonneg.mpr hl) (sub_nonneg.mpr hh)]
    have hr' : 9/16 ≤ d^2 := by nlinarith only [hr]
    have he : η * δ ≤ 1/25 := by
      linarith only [hd, hη, mul_le_mul_of_nonneg_right hη hδ]
    linarith only [X, Y, h, hvq, hr', he, mul_nonneg ha₀ (sq_nonneg (u-p))]

/-- At a point in the left half the second copy improves projection
by at least δ/8 over the first in each direction with vertical component
at most −1/2. The common part of the projection cancels. -/
theorem projection_gain {δ u v y : ℝ} (hδ : 0 ≤ δ)
    (hu : u ≤ -1/2) (hy : y ≤ -1/2) :
    y*v + δ/8 ≤ y*(v + (1/2)*δ*min u 0) := by
  rw [min_eq_left (show u ≤ 0 by linarith)]
  have h : 1/4 ≤ y*u := by
    nlinarith only [hu, hy, mul_nonneg (sub_nonneg.mpr hu) (sub_nonneg.mpr hy)]
  linarith only [mul_le_mul_of_nonneg_left h hδ]

end PerimeterDiagram

#print axioms PerimeterDiagram.vertical_gap
#print axioms PerimeterDiagram.deformed_pair
#print axioms PerimeterDiagram.projection_gain
