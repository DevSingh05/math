import Stress22Faces
import Stress22Middle
/-! Every point on both opposite faces works in the same frames with
one common translation. The exact same frames at the box center have
maximum scale one, even allowing a new translation. -/
noncomputable section
namespace Five.Stress22
open Tetra FourVertex Tetra.Expansion Real Oblique14
open scoped RealInnerProductSpace
set_option maxHeartbeats 5600000
set_option maxRecDepth 34000

abbrev Signs := Fin 8 → Bool

def step (a : ℝ) (b : Bool) : ℝ := if b then a+1/10000 else a-1/10000

def atCorner (b : Signs) :=
  Grid16.point (if b 0 then 0.36 else 0.14)
    (step (1/2) (b 1)) (step (49/200) (b 2)) (step (-12/25) (b 3))
    (step (5/22) (b 4)) (step (1/2) (b 5)) (step (1/32) (b 6)) (step (99/100) (b 7))

lemma radius (a : ℝ) (b : Bool) : |step a b-a|≤1/10000 := by
  unfold step;split <;>rw [abs_le] <;>constructor <;>linarith

theorem corners : Fintype.card Signs=256 ∧ ∀ b : Signs, strict (atCorner b) 1.00722384 shift := by
  refine ⟨by simp [Signs],?_⟩
  intro b
  apply faces
  exact ⟨by split <;>simp,radius _ _,radius _ _,by simpa only [neg_div,sub_neg_eq_add] using radius (-12/25) (b 3),
    radius _ _,radius _ _,radius _ _,radius _ _⟩

theorem valid (a h d e T α β r : ℝ) (m : Face a h d e T α β r) :
    Grid16.Domain a h d e T ∧ Grid16.unit α ∧ Grid16.unit β ∧ 0<r ∧ r<1 := by
  obtain ⟨ap,h0,d0,e0,T0,a0,b0,r0⟩ := m
  rw [abs_le] at h0 d0 e0 T0 a0 b0 r0
  have z : h^2≤0.5001^2 :=
    pow_le_pow_left₀ (by linarith only [h0] : 0≤h) (by linarith only [h0]) 2
  have la : a^2+h^2≤1 := by
    rcases ap with q|q <;>rw [q] <;>linarith only [z]
  have ra : (1-a)^2+h^2≤1 := by
    rcases ap with q|q <;>rw [q] <;>linarith only [z]
  refine ⟨⟨?_,?_,la,ra,?_,?_,?_⟩,?_,?_,?_,?_⟩
  · rcases ap with q|q <;> rw [q] <;> norm_num [Grid16.unit]
  all_goals first | exact (by constructor <;>linarith only [h0,d0,e0,T0,a0,b0,r0])
                  | linarith only [r0]

theorem failure :
    (∀ a h d e T α β r, Face a h d e T α β r →
      strict (Grid16.point a h d e T α β r) 1.00722384 shift) ∧
    works center 1 (9/80,9/40) ∧ ∀ s w, works center s w → s≤1 :=
  ⟨faces,equality,upper⟩
#print axioms corners
#print axioms valid
#print axioms failure
end Five.Stress22
