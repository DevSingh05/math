import SpikeList
import UpperHard

/-! Analytic obstruction for the chart that attains the sharp scale.
Minimizing over the third source coordinate gives a binary quadratic
form. Its determinant cannot be positive when its second diagonal
entry is positive. -/
noncomputable section
namespace Tetra.Spike
set_option maxHeartbeats 6000000

namespace Tangency

def A (m x : ℝ) := (4-m)^3*x^2 - 4*(4-m)^2*x + 4*(m-2)^2
def B (m x y : ℝ) := (m-2)*((4-m)^2*(2-x)*(1-y) - 8*(3-m))
def C (m y : ℝ) := (4-m)^3*(1-y)^2 - 16*(3-m)

def energy (m X Y Z : ℝ) :=
  X^2 + Y^2 + Z^2 + (m-2)/(6-2*m)*(X+Y+Z)^2

/-- The output differences depend only on X and Y. -/
theorem action (m x y : ℝ) (z : Row) :
    F m (mv (chart special2 x y) z) =
      energy m (z 0-z 3) ((1-x)*(z 0-z 3)) ((1-y)*(z 1-z 3)) := by
  have eq : mv (chart special2 x y) z =
      ![z 0,(1-x)*z 0+x*z 3,(1-y)*z 1+y*z 3,z 3] := by
    funext i
    fin_cases i <;> norm_num [mv,chart,special2,layout,atom,dotRow,edgeRow,Fin.sum_univ_four]
  rw [eq]
  simp [F,energy]
  ring

theorem square {m : ℝ} (h : Root m) (x y X Y Z : ℝ) :
    2*(4-m)^2*(3-m) *
      (energy m X ((1-x)*X) ((1-y)*Y) - 4/(4-m)*energy m X Y Z) =
    Hard.quad (A m x) (B m x y) (C m y) X Y -
      4*((m-2)*(X+Y)+(4-m)*Z)^2 := by
  have p : 0 < 4-m := by linarith only [h.hi]
  have q : 0 < 6-2*m := by linarith only [h.hi]
  unfold energy Hard.quad A B C
  field_simp
  ring

theorem required {m : ℝ} (h : Root m) (x y : ℝ) (u v : Row)
    (g : Spike.grows m (chart special2 x y) u v) :
    0 < C m y ∧ 0 < A m x * C m y - (B m x y)^2 := by
  apply Hard.must_pos _ _ _ (u 0-u 3) (v 0-v 3) (u 1-u 3) (v 1-v 3)
  intro a b ne
  let z : Row := fun i => a*u i + b*v i
  have pos : 0 < F m (mv (chart special2 x y) z) - 4/(4-m)*F m z :=
    sub_pos.mpr (g a b ne)
  rw [action] at pos
  have k : 0 < 2*(4-m)^2*(3-m) := by
    have p : 0 < 4-m := by linarith only [h.hi]
    have q : 0 < 3-m := by linarith only [h.hi]
    positivity
  have d := mul_pos k pos
  change 0 < 2*(4-m)^2*(3-m) *
    (energy m (z 0-z 3) ((1-x)*(z 0-z 3)) ((1-y)*(z 1-z 3)) -
      4/(4-m)*energy m (z 0-z 3) (z 1-z 3) (z 2-z 3)) at d
  rw [square h] at d
  rw [show a*(u 0-u 3)+b*(v 0-v 3) = z 0-z 3 by unfold z; ring,
      show a*(u 1-u 3)+b*(v 1-v 3) = z 1-z 3 by unfold z; ring]
  exact lt_of_le_of_lt (by positivity) (sub_pos.mp d)

/-- A completed square in the first edge parameter. -/
def lead (m y : ℝ) := (4-m)^3*(3-m)*(4*(4-m)*(1-y)^2-16)

def linear (m y : ℝ) :=
  -4*(4-m)^2*C m y + 2*(m-2)*(4-m)^2*(1-y)*B m 0 y

theorem determinant (m x y : ℝ) :
    4*lead m y*(A m x*C m y - (B m x y)^2) =
      (2*lead m y*x + linear m y)^2 +
        16*(4-m)^4*(m-3)^2*C m y*(m*(m+(4-m)*y)^2 - 16*y^2) := by
  unfold linear lead A B C
  ring

theorem obstruct {m : ℝ} (h : Root m) (x y : ℝ) (hy : unit y)
    (hc : 0 < C m y) : A m x*C m y - (B m x y)^2 ≤ 0 := by
  have pm : 0 < m := by linarith only [h.lo]
  have pd : 0 < 4-m := by linarith only [h.hi]
  have pt : 0 < 3-m := by linarith only [h.hi]
  have py : 0 ≤ 1-y := sub_nonneg.mpr hy.2
  have pz : 0 ≤ y := hy.1
  have neg : lead m y < 0 := by
    have q : (1-y)^2 ≤ 1 := by nlinarith only [py,pz,mul_nonneg py pz]
    have l : 4*(4-m)*(1-y)^2-16 < 0 := by
      linarith only [pm,mul_le_mul_of_nonneg_left q pd.le]
    exact mul_neg_of_pos_of_neg (by positivity) l
  have cut : 0 < m-(4-m)*y := by
    have fact : C m y = (4-m)*(m-(4-m)*y)*((4-m)*(1-y)+(4-2*m)) := by
      unfold C
      linarith only [h.eq]
    have r : 0 < 4-2*m := by linarith only [h.hi]
    rw [fact] at hc
    exact pos_of_mul_pos_right (pos_of_mul_pos_left hc (by positivity)) pd.le
  have disc : 0 ≤ m*(m+(4-m)*y)^2-16*y^2 := by
    have fact : (4-m)^2*(m*(m+(4-m)*y)^2-16*y^2) =
        4*(m-(4-m)*y)*(m+3*(4-m)*y) := by
      linear_combination (m+(4-m)*y)^2 * h.eq
    apply nonneg_of_mul_nonneg_right _ (by positivity : 0 < (4-m)^2)
    rw [fact]
    exact mul_nonneg (mul_nonneg (by norm_num) cut.le) (by positivity)
  by_contra! hp
  have hn := mul_neg_of_neg_of_pos (mul_neg_of_pos_of_neg (by norm_num : (0:ℝ)<4) neg) hp
  rw [determinant] at hn
  exact (not_lt.mpr (by positivity)) hn

end Tangency

/-- The contact chart admits no strictly larger simultaneous expansion. -/
theorem touch {m : ℝ} (h : Root m) (x y : ℝ) (_hx : unit x) (hy : unit y)
    (u v : Row) : ¬ Spike.grows m (chart special2 x y) u v := by
  -- The discriminant bound is valid on the whole x-axis.
  intro g
  obtain ⟨hc,hd⟩ := Tangency.required h x y u v g
  exact (not_lt.mpr (Tangency.obstruct h x y hy hc)) hd

#print axioms touch
end Tetra.Spike
