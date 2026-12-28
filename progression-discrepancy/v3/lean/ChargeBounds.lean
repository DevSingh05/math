import ChargeWeights

/-!
# Bounds on the weighted multipliers

The lower estimates for the three trigonometric polynomials are inputs.
The clocks for the two occurrences of the pair (9,9) may be different.
-/
namespace ChargeBounds
noncomputable section
open ChargeWeights

def W₁ : ℝ := 1331/1000
def W₂ : ℝ := 758/1000
def W₃ : ℝ := 1054/1000
def W₄ : ℝ := 958/1000
def W₆ : ℝ := 569/1000
def W₁₂ : ℝ := 567/1000

theorem mean : (4*W₁+2*W₂+2*W₃+2*W₄+W₆+W₁₂)/12 = 1 := by
  norm_num [W₁, W₂, W₃, W₄, W₆, W₁₂]

def P₁ (A F : ℝ) := W₁ + A + 136/100000*F
def P₂ (E F : ℝ) := W₂ + 21/1000*W₂*E + 2567/100000*F
def P₃ (D : ℝ) := W₃ + D
def P₆ (E : ℝ) := W₆ + 17/1000*W₆*E

def bounded (W P : ℝ) : Prop := W/200 ≤ P ∧ P ≤ 11/8*W

theorem transfer {A E D F G : ℝ}
    (ha : 1399/100000 ≤ W₁ + A ∧ A ≤ 99665/200000)
    (he : -1 ≤ E ∧ E ≤ 7461/20000)
    (hd : -89/1000 ≤ D ∧ D ≤ 4743/200000)
    (hf : -4 ≤ F ∧ F ≤ 1/2) (hg : -4 ≤ G ∧ G ≤ 1/2) :
    bounded W₁ (P₁ A F) ∧ bounded W₂ (P₂ E G) ∧ bounded W₃ (P₃ D) ∧
    bounded W₄ W₄ ∧ bounded W₆ (P₆ E) ∧ bounded W₁₂ W₁₂ := by
  unfold bounded P₁ P₂ P₃ P₆
  unfold W₁ W₂ W₃ W₄ W₆ W₁₂ at *
  refine ⟨⟨?_,?_⟩,⟨?_,?_⟩,⟨?_,?_⟩,⟨?_,?_⟩,⟨?_,?_⟩,⟨?_,?_⟩⟩ <;> linarith

/-- The extra clock at 4v need only satisfy the global lower bound. -/
theorem large {A E D F G : ℝ}
    (ha : 0 ≤ A) (he : 0 ≤ E) (hd : 0 ≤ D) (hf : -4 ≤ F) (hg : 0 ≤ G) :
    567/1000 ≤ P₁ A F ∧ 567/1000 ≤ P₂ E G ∧ 567/1000 ≤ P₃ D ∧
    567/1000 ≤ W₄ ∧ 567/1000 ≤ P₆ E ∧ 567/1000 ≤ W₁₂ := by
  unfold P₁ P₂ P₃ P₆ W₁ W₂ W₃ W₄ W₆ W₁₂
  refine ⟨?_,?_,?_,?_,?_,?_⟩ <;> linarith

/-- The normalized quadratic forms in the merged row, the charged
    forks and the two kinds of B rows are nonnegative. -/
theorem forms {A E D F G : ℝ}
    (ha : 1399/100000 ≤ W₁ + A) (he : -1 ≤ E)
    (hd : -89/1000 ≤ D) (hf : -4 ≤ F) (hg : -4 ≤ G) :
    1/200 ≤ 1+A/W₁+e*F ∧ 1/200 ≤ 1+r*G ∧
    0 ≤ 1+D/s ∧ 0 ≤ 1+u₂*E ∧ 0 ≤ 1+u₆*E := by
  norm_num [W₁, e, r, s, u₂, u₆] at *
  refine ⟨?_,?_,?_,?_,?_⟩ <;> linarith

theorem singleton :
    (4743/100000)/W₃ ≤ 1 ∧ (17:ℝ)/1000*(7461/10000) ≤ 1 := by
  norm_num [W₃]

end
end ChargeBounds
