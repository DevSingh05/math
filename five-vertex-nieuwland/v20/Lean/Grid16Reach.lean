import Grid16Index
/-! A global cut across the unit edge. The first edge test and the
existing angle constraint together control very thin equators. -/
noncomputable section
namespace Five.Grid16
open Tetra FourVertex Real Chord15 Oblique14
set_option maxHeartbeats 6400000
set_option maxRecDepth 34000
variable {a h d e t x y u v p q D b : ℝ}

def slope (D : ℝ) := (692/697)*D-1

lemma region (lo : 1.2≤D) (hi : D<7.89) (ph : 0<h) (pt : 0<t)
    (cross : slope D*h<t)
    (low : slope D*(t^2+e^2)<h*t*D^2) :
    |e|<3.945*h := by
  have z : 0<slope D := by unfold slope;linarith only [lo]
  rcases le_total D 3.5 with l|l
  · have a : D^2 ≤ 2*3.945*slope D := by
      unfold slope
      linarith only [mul_nonneg (sub_nonneg.mpr lo) (sub_nonneg.mpr l),lo]
    by_contra! g
    have k := mul_le_mul_of_nonneg_left g (show 0≤2*t*slope D by positivity)
    have w : (t-|e|)^2≥0 := sq_nonneg _
    have b : 2*t*|e|≤t^2+e^2 := by linarith only [w,sq_abs e]
    linarith only [low,k,mul_le_mul_of_nonneg_left b z.le,
      mul_le_mul_of_nonneg_left a (show 0≤h*t by positivity)]
  have j : D^2≤2*slope D^2 := by
    unfold slope
    linarith only [sq_nonneg (D-3.5),l]
  have k : D^2-slope D^2≤3.945^2 := by
    unfold slope
    linarith only [mul_nonneg (sub_nonneg.mpr hi.le)
      (show 0≤7.89+D by linarith only [lo]),hi]
  have g : h*D^2≤slope D*(t+slope D*h) := by
    linarith only [mul_le_mul_of_nonneg_left j ph.le,mul_le_mul_of_nonneg_left cross.le z.le]
  have b := mul_nonneg (sub_nonneg.mpr cross.le) (sub_nonneg.mpr g)
  have r := mul_le_mul_of_nonneg_left k (show 0≤slope D*h^2 by positivity)
  apply lt_of_pow_lt_pow_left₀ 2 (by positivity)
  rw [sq_abs]
  apply lt_of_mul_lt_mul_left _ z.le
  linarith only [low,b,r]

def outside (h d e t : ℝ) := 1.2^2 ≤ length2 d e t ∧ 3.945*h ≤ |e|

theorem clear (w : Passage15.Window a h x y u p q v)
    (cut : outside h (p-x) (q-y) (u+v)) :
    trial ≤ number (hull (family a h x y u p q v)) := by
  let D := chord x y u p q v
  have g := w.cross
  have pd : 0<D := chord_pos g
  have pt := add_pos g.pu g.pv
  have ph := g.ph
  have eq : D^2=length2 (p-x) (q-y) (u+v) := sq _ _ _ _ _ _
  have l : 1.2≤D := le_of_sq_le_sq (cut.1.trans_eq eq.symm) pd.le
  have sl : 0<slope D := by unfold slope;linarith only [l]
  have cr : slope D*h<u+v := by
    have z := w.angle.trans (mul_lt_mul_of_pos_right beats (by positivity))
    have r := mul_lt_mul_of_pos_right z ph
    field_simp at r
    unfold slope D
    unfold trial at r
    linarith only [r]
  apply direct g
  let M := m2 a h (p-x) (q-y) (u+v)
  have b : (u+v)^2+(q-y)^2 ≤ M := le_max_left _ _
  have m0 : 0≤M := le_trans (by positivity) b
  have hb : h*(u+v)*D^2 ≤ slope D*M := by
    by_contra! neg
    exact cut.2.not_gt (region l w.upper ph pt cr
      (lt_of_le_of_lt (mul_le_mul_of_nonneg_left b sl.le) neg))
  have ok : trial*(h*(u+v)*D^2+M) ≤ D*M := by
    unfold slope at hb
    unfold trial
    linarith only [hb]
  unfold test
  rw [←eq,←mul_pow,←mul_pow]
  exact pow_le_pow_left₀ (by have := tpos;positivity) ok 2

theorem transverse (w : Passage15.Window a h x y u p q v)
    (bad : number (hull (family a h x y u p q v)) < Origin.scale) :
    |q-y|<3.417 ∧ (1.2≤chord x y u p q v → |q-y|<3.945*h) := by
  have t : 1.2≤chord x y u p q v → |q-y|<3.945*h := by
    intro d
    by_contra! e
    have k := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 1.2) d 2
    rw [sq] at k
    exact bad.not_ge (beats.le.trans (clear w ⟨k,e⟩))
  refine ⟨?_,t⟩
  rcases le_or_gt 1.2 (chord x y u p q v) with d|d
  · linarith only [t d,w.altitude]
  have b : |q-y| ≤ chord x y u p q v := by
    apply le_of_sq_le_sq _ (chord_pos w.cross).le
    rw [sq_abs,sq,length2]
    linarith only [sq_nonneg (p-x),sq_nonneg (u+v)]
  linarith only [d,b]
#print axioms transverse
#print axioms clear
end Five.Grid16
