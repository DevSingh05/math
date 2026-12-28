import RightSecant
import RightRoot

noncomputable section
namespace SharpRight.Secant
open Real
set_option maxHeartbeats 1800000

theorem I.nonpos {x : ℝ} {p : I} (h : p.mem x) (ok : p.b ≤ 0) : x ≤ 0 :=
  h.2.trans ((mono ok).trans (by norm_num [val]))

theorem I.leOne {x : ℝ} {p : I} (h : p.mem x) (ok : p.b ≤ D) : x ≤ 1 :=
  h.2.trans ((mono ok).trans (by norm_num [val,D]))

theorem I.leLimit {x : ℝ} {p : I} (h : p.mem x) (ok : p.b ≤ 39000000) : x ≤ 0.39 :=
  h.2.trans ((mono ok).trans (by norm_num [val,D]))

/-- A single six-parameter family contains both orderings of the two
    extremal edges, with the auxiliary restriction g ≤ b. -/
def family (M : ℝ) (w : Vec ℝ) : Data :=
  let m := M-w.a
  ⟨1-w.b,1-w.c,1-w.g,m+w.e,m,m+w.d,1-w.c-w.g,m+w.d⟩

def turn (x : Data) (s : ℝ) : ℝ := √(s^2*x.t-1)

def residual (x : Data) (s : ℝ) : ℝ :=
  let w := turn x s
  (x.P-x.Q*w)*x.J-x.B*(√(1+w^2)*x.Z)

theorem residual_eq {x : Data} (s : ℝ) (hj : 0 < x.J) :
    residual x s = x.Y (turn x s) * x.J := by
  unfold residual Data.Y
  dsimp only
  field_simp

structure Window (x : Data) (s : ℝ) : Prop where
  t : 0 < x.t
  L : 0 < x.L
  Z : 0 < x.Z
  J : 0 < x.J
  sp : 0 < s
  limit : turn x s ≤ 0.39
  high : x.Y 0.39 ≤ 0
  a0 : 0 ≤ x.alpha 0.39
  a1 : x.alpha (turn x s) ≤ 1
  b1 : x.beta 0.39 ≤ 1

theorem Window.good {x : Data} {s : ℝ} {strict : Prop} (hx : Window x s)
    (h : 0 ≤ residual x s) (hs : strict → 0 < residual x s) : Good s x strict := by
  rw [residual_eq s hx.J] at h hs
  apply good_of_signs hx.t hx.L hx.Z hx.J hx.sp (Real.sqrt_nonneg _) hx.limit ?_
    ((mul_nonneg_iff_of_pos_right hx.J).mp h)
    (fun ht => (mul_pos_iff_of_pos_right hx.J).mp (hs ht)) hx.high hx.a0 hx.a1 hx.b1
  rcases le_total 0 (s^2*x.t-1) with hp|hn
  · rw [Real.sq_sqrt hp]
    linarith
  · linarith only [hn,sq_nonneg (√(s^2*x.t-1))]

theorem form_M (w : Vec ℝ) {M : ℝ} (lo : 0.29072 ≤ M) (hi : M ≤ 0.29073) :
    Bound w M M (Form.const ⟨29072000,29073000⟩) := by
  apply Bound.const
  constructor <;> norm_num [val,D] <;> linarith

theorem form_1 (w : Vec ℝ) : Bound w 1 1 (Form.const (I.point D)) :=
  Bound.const I.one

theorem form_2 (w : Vec ℝ) : Bound w 2 2 (Form.const (I.point 200000000)) := by
  apply Bound.const
  norm_num [I.mem,I.point,val,D]

theorem form_4 (w : Vec ℝ) : Bound w 4 4 (Form.const (I.point 400000000)) := by
  apply Bound.const
  norm_num [I.mem,I.point,val,D]

theorem form_20 (w : Vec ℝ) : Bound w 20 20 (Form.const (I.point 2000000000)) := by
  apply Bound.const
  norm_num [I.mem,I.point,val,D]

theorem form_limit (w : Vec ℝ) : Bound w 0.39 0.39 (Form.const (I.point 39000000)) := by
  apply Bound.const
  norm_num [I.mem,I.point,val,D]

theorem form_a (w : Vec ℝ) :
    Bound w 0 w.a ⟨I.point 0,⟨I.point D,I.point 0,I.point 0,I.point 0,I.point 0,I.point 0⟩⟩ :=
  ⟨I.zero,⟨1,0,0,0,0,0⟩,⟨I.one,I.zero,I.zero,I.zero,I.zero,I.zero⟩,by simp [Vec.dot]⟩

theorem form_b (w : Vec ℝ) :
    Bound w 0 w.b ⟨I.point 0,⟨I.point 0,I.point D,I.point 0,I.point 0,I.point 0,I.point 0⟩⟩ :=
  ⟨I.zero,⟨0,1,0,0,0,0⟩,⟨I.zero,I.one,I.zero,I.zero,I.zero,I.zero⟩,by simp [Vec.dot]⟩

theorem form_c (w : Vec ℝ) :
    Bound w 0 w.c ⟨I.point 0,⟨I.point 0,I.point 0,I.point D,I.point 0,I.point 0,I.point 0⟩⟩ :=
  ⟨I.zero,⟨0,0,1,0,0,0⟩,⟨I.zero,I.zero,I.one,I.zero,I.zero,I.zero⟩,by simp [Vec.dot]⟩

theorem form_d (w : Vec ℝ) :
    Bound w 0 w.d ⟨I.point 0,⟨I.point 0,I.point 0,I.point 0,I.point D,I.point 0,I.point 0⟩⟩ :=
  ⟨I.zero,⟨0,0,0,1,0,0⟩,⟨I.zero,I.zero,I.zero,I.one,I.zero,I.zero⟩,by simp [Vec.dot]⟩

theorem form_e (w : Vec ℝ) :
    Bound w 0 w.e ⟨I.point 0,⟨I.point 0,I.point 0,I.point 0,I.point 0,I.point D,I.point 0⟩⟩ :=
  ⟨I.zero,⟨0,0,0,0,1,0⟩,⟨I.zero,I.zero,I.zero,I.zero,I.one,I.zero⟩,by simp [Vec.dot]⟩

theorem form_g (w : Vec ℝ) :
    Bound w 0 w.g ⟨I.point 0,⟨I.point 0,I.point 0,I.point 0,I.point 0,I.point 0,I.point D⟩⟩ :=
  ⟨I.zero,⟨0,0,0,0,0,1⟩,⟨I.zero,I.zero,I.zero,I.zero,I.zero,I.one⟩,by simp [Vec.dot]⟩

end SharpRight.Secant
