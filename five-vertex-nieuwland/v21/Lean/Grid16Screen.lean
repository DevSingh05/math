import Grid16Cell
/-! Exclusion of every box violating the earlier diameter, thickness
or angle restriction. The final comparison uses a rational scale
strictly above the contact value. -/
noncomputable section
namespace Five.Grid16
open Tetra FourVertex Real Chord15 Oblique14
set_option maxHeartbeats 5700000
set_option maxRecDepth 32000
variable {a h d e t x y u v p q α β r : ℝ}

def possible (h d e t : ℝ) :=
  h < 0.8661 ∧ length2 d e t < 7.89^2 ∧
  0.0086^2 * max 1 (length2 d e t) < (min h t)^2 ∧
  length2 d e t*h^2 < trial^2*(h+t)^2

lemma feasible (w : Passage15.Window a h x y u p q v) :
    possible h (p-x) (q-y) (u+v) := by
  have f := w.cross
  have ph := f.ph
  have t := add_pos f.pu f.pv
  have pc := chord_pos f
  unfold possible
  rw [←sq]
  refine ⟨?_,pow_lt_pow_left₀ w.upper pc.le (by decide),?_,?_⟩
  · nlinarith only [f.l,f.b,sq_nonneg (a-1/2)]
  · have h0 : 0<max 1 (chord x y u p q v) := lt_max_of_lt_left (by norm_num)
    have g := pow_lt_pow_left₀ w.lower
      (mul_nonneg (by norm_num : (0:ℝ) ≤ 0.0086) h0.le) (by decide : (2:ℕ)≠0)
    have r : (max 1 (chord x y u p q v))^2 = max 1 (chord x y u p q v ^ 2) := by
      rcases le_total 1 (chord x y u p q v) with l|l
      · rw [max_eq_right l,max_eq_right (by nlinarith only [l])]
      rw [max_eq_left l,one_pow,max_eq_left (by nlinarith only [l,pc])]
    rwa [mul_pow,r] at g
  have lt := w.angle.trans (mul_lt_mul_of_pos_right beats (by positivity))
  have z : chord x y u p q v*h < trial*(h+(u+v)) := by
    have e := mul_lt_mul_of_pos_right lt ph
    field_simp at e
    linarith only [e]
  rw [←mul_pow,←mul_pow]
  exact pow_lt_pow_left₀ z (by positivity) (by decide)

namespace Cell
variable {b : Cell}

def viable (c : Cell) :=
  c.A.floor2+c.H.floor2≤1 ∧ c.A.left.floor2+c.H.floor2≤1 ∧
  c.H.lo < 0.8661 ∧ c.low < 7.89^2 ∧
  0.0086^2 * max 1 c.low < (min c.H.hi c.T.hi)^2 ∧
  (0 ≤ c.H.lo → c.low*c.H.lo^2 < trial^2*(c.H.lo+c.T.hi)^2)
def pending (c : Cell) := c.viable ∧ ¬ c.accepts

lemma low_nonneg (c : Cell) : 0≤c.low := by unfold low I.floor2;positivity

lemma screen (g : b.contains a h d e t) (l : a^2+h^2≤1) (r : (1-a)^2+h^2≤1)
    (ph : 0<h) (pt : 0<t) (f : possible h d e t) : b.viable := by
  obtain ⟨alt,diam,broad,thin⟩ := f
  have R := (interval g).1
  have upper := min_le_min g.2.1.2 g.2.2.2.2.2
  obtain ⟨A,H,_,_,T⟩ := g
  refine ⟨(add_le_add (I.powers A).1 (I.powers H).1).trans l,
    (add_le_add (I.powers (I.shift A)).1 (I.powers H).1).trans (by linarith only [r]),
    H.1.trans_lt alt,R.trans_lt diam,?_,?_⟩
  · exact lt_of_le_of_lt (mul_le_mul_of_nonneg_left (max_le_max le_rfl R) (sq_nonneg _))
      (broad.trans_le (pow_le_pow_left₀ (le_min ph.le pt.le) upper 2))
  intro hh
  rcases hh.eq_or_lt with k|k
  · rw [←k,zero_pow (by decide : (2:ℕ)≠0),mul_zero,zero_add]
    have hi := pt.trans_le T.2
    have := tpos
    positivity
  have fall : h*b.T.hi ≥ t*b.H.lo :=
    (mul_le_mul_of_nonneg_right T.2 k.le).trans
      (by rw [mul_comm b.T.hi];exact mul_le_mul_of_nonneg_right H.1 (pt.le.trans T.2))
  have yy : (h+t)*b.H.lo ≤ h*(b.H.lo+b.T.hi) := by linarith only [fall]
  apply lt_of_mul_lt_mul_left _ (sq_nonneg h)
  have step := mul_lt_mul_of_pos_right thin (sq_pos_of_pos k)
  have endd := mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (by positivity) yy 2) (sq_nonneg trial)
  linarith only [step,endd,mul_le_mul_of_nonneg_right R (sq_nonneg (h*b.H.lo))]
#print axioms screen
end Cell

lemma sound {b : Cell} (w : Passage15.Window a h x y u p q v)
    (g : b.contains a h (p-x) (q-y) (u+v)) (o : ¬b.pending) :
    trial ≤ number (hull (family a h x y u p q v)) := by
  have m := w.cross
  have e := Cell.screen g m.l m.b m.ph (add_pos m.pu m.pv) (feasible w)
  exact Cell.accepted m g (by by_contra bad;exact o ⟨e,bad⟩)
#print axioms sound
end Five.Grid16
