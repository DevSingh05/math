import ChargeWeights

/-!
# A direct scalar bound for the charged ternary rows

Write b = q3 and c = 1 - b. The product correction is bounded above by
γ x (b - x), where x is the height measured from the lower endpoint.
This follows from the ordinary product inequality for nonnegative
coefficients. The stronger scalar bound works for the actual rates of
all four rows. It uses γ ≤ 4 A h² / b² at an integer in the strip.

The strip either lies in one unit cell or contains an integer. In both
cases one centre works for all heights, including both endpoints.
-/
namespace ChargeTernary
noncomputable section
open ChargeWeights
open Weighted (q3)

def c : ℝ := 1-q3

def loss (δ y : ℝ) : ℝ :=
  2/3*y*(1-y) + δ*min (min y (1-y)) c

structure Data (A h δ γ : ℝ) : Prop where
  positive : 0 ≤ A
  penalty : 0 ≤ δ
  product : γ ≤ A
  middle : γ ≤ 4*A*h^2/q3^2
  slope : A*(q3-2*h) = 2/3*c + δ*c/q3

def valid (w δ γ : ℝ) : Prop := Data (w+1/3) (center w δ) δ γ

theorem valid_rows :
    valid w1 δ1 (w1*(99665/100000)/(1331/1000)) ∧
    valid w3 δ3 0 ∧ valid w9 δ9 0 ∧ valid w27 δ27 0 := by
  unfold valid
  refine ⟨⟨?_,?_,?_,?_,?_⟩, ⟨?_,?_,?_,?_,?_⟩, ⟨?_,?_,?_,?_,?_⟩, ⟨?_,?_,?_,?_,?_⟩⟩ <;>
    norm_num [w1, δ1, w3, δ3, w9, δ9, w27, δ27, center, c, q3]

variable {A h δ γ x a : ℝ}

private theorem inside_loss (hd : 0 ≤ δ)
    (ha : 0 ≤ a ∧ a ≤ c) (hx : 0 ≤ x ∧ x ≤ q3) :
    (2/3*c + δ*c/q3)*(x+a/c*(q3-2*x)) ≤ loss δ (a+x) := by
  have hcap : c/q3*(x+a/c*(q3-2*x)) ≤ min (min (a+x) (1-(a+x))) c := by
    refine le_min (le_min ?_ ?_) ?_ <;> norm_num [c, q3] at * <;>
      linarith only [ha.1, hx.1, sub_nonneg.mpr hx.2, sub_nonneg.mpr ha.2,
        mul_nonneg ha.1 hx.1, mul_nonneg (sub_nonneg.mpr ha.2) (sub_nonneg.mpr hx.2),
        mul_nonneg ha.1 (sub_nonneg.mpr hx.2), mul_nonneg (sub_nonneg.mpr ha.2) hx.1]
  have hm := mul_le_mul_of_nonneg_left hcap hd
  unfold loss
  norm_num [c, q3] at *
  linarith only [hm, mul_nonneg ha.1 (sub_nonneg.mpr ha.2),
    mul_nonneg hx.1 (sub_nonneg.mpr hx.2)]

/-- The lower endpoint is a above the integer at the left of the cell. -/
theorem inside (d : Data A h δ γ) (ha : 0 ≤ a ∧ a ≤ c) (hx : 0 ≤ x ∧ x ≤ q3) :
    A*(a+x-(h+a/c*(1-2*h)))^2 + γ*x*(q3-x) ≤ A*h^2 + loss δ (a+x) := by
  have hl := inside_loss d.penalty ha hx
  rw [← d.slope] at hl
  have h₁ := mul_nonneg (sub_nonneg.mpr d.product) (mul_nonneg hx.1 (sub_nonneg.mpr hx.2))
  have h₂ := mul_nonneg (mul_nonneg d.positive (mul_nonneg ha.1 (sub_nonneg.mpr ha.2)))
    (sq_nonneg ((q3-2*h)/c))
  norm_num [c, q3] at hl h₁ h₂ ⊢
  linarith only [hl, h₁, h₂]

private theorem outward_loss (hd : 0 ≤ δ) (hx : 0 ≤ x ∧ x ≤ q3) :
    (2/3*c + δ*c/q3)*x ≤ loss δ x := by
  simpa using
    inside_loss hd (a:=0) ⟨le_rfl, by norm_num [c, q3]⟩ hx

/-- To the right of the integer the slack is a sum of three nonnegative
    terms plus the loss above its linear lower bound. -/
theorem right (d : Data A h δ γ) (ha : 0 ≤ a) (hax : a ≤ x) (hx : x ≤ q3) :
    A*(x-a-h*(1-2*a/q3))^2 + γ*x*(q3-x) ≤ A*h^2 + loss δ (x-a) := by
  have hl := outward_loss d.penalty (x:=x-a) ⟨by linarith, by linarith⟩
  rw [← d.slope] at hl
  have h₁ := mul_nonneg (sub_nonneg.mpr d.product)
    (mul_nonneg (sub_nonneg.mpr hax) (sub_nonneg.mpr hx))
  have h₂ := mul_nonneg (sub_nonneg.mpr d.middle) (mul_nonneg ha (sub_nonneg.mpr hx))
  have h₃ := mul_nonneg (mul_nonneg d.positive (sq_nonneg (1-2*h/q3)))
    (mul_nonneg ha (sub_nonneg.mpr hax))
  norm_num [q3] at hl h₁ h₂ h₃ ⊢
  linarith only [hl, h₁, h₂, h₃]

/-- The lower endpoint is a below an integer. Reflection handles the
    heights to the left with the same centre. -/
theorem crossing (d : Data A h δ γ) (ha : 0 ≤ a ∧ a ≤ q3) (hx : 0 ≤ x ∧ x ≤ q3) :
    A*(x-a-h*(1-2*a/q3))^2 + γ*x*(q3-x) ≤ A*h^2 + loss δ |x-a| := by
  rcases le_total a x with he|he
  · rw [abs_of_nonneg (sub_nonneg.mpr he)]
    exact right d ha.1 he hx.2
  · rw [abs_of_nonpos (sub_nonpos.mpr he), neg_sub]
    have hr := right d (sub_nonneg.mpr ha.2) (sub_le_sub_left he q3)
      (sub_le_self q3 hx.1)
    rw [show q3-x-(q3-a) = a-x by ring] at hr
    norm_num [q3] at hr ⊢
    linarith only [hr]

end
end ChargeTernary
