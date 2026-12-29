import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Angular weights in the clipped equilateral interval

The parameter s is the positive solution of s² = 3. A balanced triple of
normal vectors gives three squared chord identities. For the residual at
weight a, set A = 1 − 2a, B = 3bc and U = s b c x with x the opposite
chord. Then U² = A B. This avoids introducing separate square roots.
-/

namespace PerimeterDiagram

private theorem residual {A B U : ℝ} (ha : 0 ≤ A) (hb : 0 ≤ B)
    (hh : A + B ≤ 2) (he : U^2 = A*B) :
    (A-B)^2 ≤ 4*(A+B-2*U) := by
  have h : 0 ≤ A+B-2*U := by
    by_contra! H
    have h₁ : 0 < 2*U-A-B := by linarith
    have h₂ : 0 < 2*U+A+B := by linarith
    linarith only [mul_pos h₁ h₂, sq_nonneg (A-B), he]
  linarith only [sq_nonneg (A+B-2*U), mul_nonneg (sub_nonneg.mpr hh) h, he]

private theorem chord_residual {a b c s x : ℝ} (ha : 0 ≤ a) (ha' : a ≤ 1/2)
    (hb : 0 ≤ b) (hb' : b ≤ 1/2) (hc : 0 ≤ c) (hc' : c ≤ 1/2)
    (hs : s^2 = 3) (hx : b*c*x^2 = 1-2*a) :
    (1-2*a-3*b*c)^2 ≤ 4*(1-2*a+3*b*c-2*(s*b*c*x)) := by
  apply residual
  · linarith
  · linarith only [mul_nonneg hb hc]
  · linarith only [ha, hc', mul_le_mul_of_nonneg_right hb' hc]
  · calc
      (s*b*c*x)^2 = s^2 * (b*c*x^2) * (b*c) := by ring
      _ = (1-2*a)*(3*b*c) := by rw [hs, hx]; ring

private theorem pair_residual {a b c w : ℝ} (hc : c ≤ w) (hw : w ≤ 1/2) :
    (2-3*w)^2*(a-b)^2 ≤ ((1-2*a-3*b*c)-(1-2*b-3*c*a))^2 := by
  have h : (2-3*w)^2 ≤ (2-3*c)^2 := by
    have h₁ : 0 ≤ w-c := by linarith
    have h₂ : 0 ≤ 4-3*w-3*c := by linarith
    linarith only [mul_nonneg h₁ h₂]
  calc
    _ ≤ (2-3*c)^2*(a-b)^2 := mul_le_mul_of_nonneg_right h (sq_nonneg _)
    _ = _ := by ring

/-- The three residuals dominate the variance times the squared weight factor. -/
theorem residual_variance {a b c w W : ℝ} (h : a + b + c = 1)
    (ha : a ≤ w) (hb : b ≤ w) (hc : c ≤ w) (hw : w ≤ 1/2)
    (hW : W = (a-1/3)^2 + (b-1/3)^2 + (c-1/3)^2) :
    (2-3*w)^2*W ≤ (1-2*a-3*b*c)^2 + (1-2*b-3*c*a)^2 + (1-2*c-3*a*b)^2 := by
  have hv : 3*W = (a-b)^2 + (b-c)^2 + (c-a)^2 := by
    linarith only [hW, h, congrArg (fun u : ℝ => u^2) h]
  have t₁ := pair_residual (a := a) (b := b) hc hw
  have t₂ := pair_residual (a := b) (b := c) ha hw
  have t₃ := pair_residual (a := c) (b := a) hb hw
  linarith only [congrArg (fun u => (2-3*w)^2 * u) hv, t₁, t₂, t₃,
    sq_nonneg ((1-2*a-3*b*c) + (1-2*b-3*c*a) + (1-2*c-3*a*b))]

/-- The strengthened chord sum bound. The number w may be any upper
bound on the three weights that is at most one half. -/
theorem chord_bonus {a b c w W s x y z : ℝ} (h : a+b+c = 1)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c)
    (ha' : a ≤ w) (hb' : b ≤ w) (hc' : c ≤ w) (hw : w ≤ 1/2)
    (hW : W = (a-1/3)^2 + (b-1/3)^2 + (c-1/3)^2)
    (hs : s^2 = 3) (hp : 0 < s)
    (hx : b*c*x^2 = 1-2*a) (hy : c*a*y^2 = 1-2*b) (hz : a*b*z^2 = 1-2*c) :
    (3*s/4 + s/8*(2-3*w)^2)*W ≤ 3*(s/3 - (b*c*x+c*a*y+a*b*z)) := by
  have ha₂ := ha'.trans hw
  have hb₂ := hb'.trans hw
  have hc₂ := hc'.trans hw
  have t₁ := chord_residual ha ha₂ hb hb₂ hc hc₂ hs hx
  have t₂ := chord_residual hb hb₂ hc hc₂ ha ha₂ hs hy
  have t₃ := chord_residual hc hc₂ ha ha₂ hb hb₂ hs hz
  have hv := residual_variance h ha' hb' hc' hw hW
  have hw₂ : b*c+c*a+a*b = 1/3-W/2 := by
    linarith only [hW, h, congrArg (fun u : ℝ => u^2) h]
  have hg : (2-3*w)^2*W ≤ 8-6*W-8*s*(b*c*x+c*a*y+a*b*z) := by
    linarith only [hv, t₁, t₂, t₃, hw₂, h]
  linarith only [mul_le_mul_of_nonneg_left hg hp.le,
    congrArg (fun u => u*(b*c*x+c*a*y+a*b*z)) hs]

/-- The scale test gives strict loss from the projection, Taylor and
chord estimates. M is the constant term π, S the sum of three costs,
Q the cost at the chosen common scale and Q₀ the cost at full scale. -/
theorem scale_loss {P M S Q Q₀ A σ D b H W G T L : ℝ}
    (ha : 0 < A) (hs : 0 < σ)
    (hp : P ≤ M + 2*S - 6*(σ*A)*(D+b) + 6*(σ*A)*H)
    (ht : S - 3*Q ≤ (σ*A)*W*T)
    (hq : Q-Q₀-D*(σ*A-A) ≤ L*A^2*(1-σ)^2/2)
    (hg : G*W ≤ 3*(b-H))
    (hl : 3/2*A*L*(1-σ)^2 < σ*W*(G-T)) :
    P < M + 6*(Q₀-D*A) := by
  linarith only [hp, ht, hq, mul_le_mul_of_nonneg_left hg (mul_pos hs ha).le,
    mul_lt_mul_of_pos_left hl ha]

end PerimeterDiagram

#print axioms PerimeterDiagram.residual_variance
#print axioms PerimeterDiagram.chord_bonus
#print axioms PerimeterDiagram.scale_loss
