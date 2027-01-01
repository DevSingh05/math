import Passage18
import Lift19
/-! An affine family of sufficient conditions for the projected Gram
comparison. Dropping one square gives a test preserved by interpolation. -/
noncomputable section
namespace Five.Sector19
open Tetra FourVertex Gram18
open Grid16 (length2)
set_option maxHeartbeats 5200000
set_option maxRecDepth 31000

def Q (a m d g S l k A B x y : ℝ) :=
  ((1-l)^2*m+2*l*(1-l)*g+l^2*S-k+k*(2*d*A-S*A^2))*x^2 +
  2*((1-l)^2*a+l*(1-l)*d-k*a+k*(d*B+g*A-S*A*B))*x*y +
  ((1-l)^2-k*m+k*(2*g*B-S*B^2))*y^2

def test (a m d g S l k A B : ℝ) :=
  ∀ x y : ℝ, x≠0 ∨ y≠0 → 0<Q a m d g S l k A B x y

/-- The images of vertices 0 and 1 use the lower pole, and 2 the
upper pole. Then exchange indices 1 and 2. Indices are opposite vertices. -/
def model (a h d e t l : ℝ) : Tri :=
  ![(1-l)^2*((a-1)^2+h^2)+2*l*(1-l)*((a-1)*d+h*e)+l^2*length2 d e t,
    (1-l)^2,
    (1-l)^2*(a^2+h^2)+2*l*(1-l)*(a*d+h*e)+l^2*length2 d e t]

lemma good_of_poly (z : Tri)
    (m : ∀ x y : ℝ, x≠0 ∨ y≠0 → 0<Lift19.poly z x y) : good z := by
  have p : 0<z 2 := by simpa [Lift19.poly] using m 1 0 (.inl (by norm_num))
  have q : 0<z 1 := by simpa [Lift19.poly] using m 0 1 (.inr (by norm_num))
  have r : 0<z 0 := by
    have e := m 1 (-1) (.inl (by norm_num))
    unfold Lift19.poly at e
    linarith only [e]
  constructor
  · rw [Fin.sum_univ_three];linarith only [p,q,r]
  have e := m (z 0-z 1-z 2) (2*z 2) (.inr (by linarith only [p]))
  unfold Lift19.poly at e
  unfold form
  rw [Fin.sum_univ_three,Fin.sum_univ_three]
  apply pos_of_mul_pos_right _ p.le
  linarith only [e]

lemma decompose (a h d e t l k A B x y : ℝ) :
    let S := length2 d e t
    let g := a*d+h*e
    Lift19.poly (Lift19.difference a h d e t k (model a h d e t l)) x y =
      S * Q a (a^2+h^2) d g S l k A B x y + k*((d-S*A)*x+(g-S*B)*y)^2 := by
  norm_num [Lift19.poly,Lift19.difference,Lift19.source,Gram18.image,Gram18.edge,Gram18.dot,
    model,Q]
  ring

theorem sound {a h d e t l k A B : ℝ} (pt : 0<t) (pk : 0≤k)
    (f : test a (a^2+h^2) d (a*d+h*e) (length2 d e t) l k A B) :
    good (Lift19.difference a h d e t k (model a h d e t l)) := by
  apply good_of_poly
  intro x y ne
  rw [decompose]
  exact add_pos_of_pos_of_nonneg
    (mul_pos (by unfold length2;positivity) (f x y ne)) (mul_nonneg pk (sq_nonneg _))
#print axioms sound
end Five.Sector19
