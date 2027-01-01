import Gram18Order
/-! One transposition works on a continuous sector, including directions
for which the earlier horizontal translation has no strict gain. -/
noncomputable section
namespace Five.Gram18
open Real Chord15 Oblique14
open Grid16 (length2 trial)
set_option maxRecDepth 33000
set_option maxHeartbeats 5200000
variable {a h d e t x y u p q v : ℝ}

structure Sector (a h d e t : ℝ) : Prop where
  half : a≤1/2
  low : 0.02 ≤ 1-a^2-h^2
  high : 1-a^2-h^2 ≤ 0.18
  rise : t≤1.5*d
  side : |e|≤0.1*d

lemma saved {b : ℝ} (pd : 0<d) (pe : |e|≤0.1*d)
    (ph : 0<h) (top : h≤0.8661) (pa : 0≤a) (mid : a≤1/2)
    (pt : 0<t) (rise : t≤1.5*d) (lo : 0.02≤b) (hi : b≤0.18) :
    0.0117*d^2 ≤ b*(d^2-(a*d+h*e)^2)-length2 d e t*b^2 := by
  have e0 := abs_le.mp pe
  have abs : |a*d+h*e| ≤ 0.587*d := by
    rw [abs_le]
    have up := mul_le_mul_of_nonneg_right top pd.le
    have s := mul_le_mul_of_nonneg_right mid pd.le
    constructor <;> linarith only [up,s,mul_nonneg pa pd.le,
      mul_le_mul_of_nonneg_left e0.1 ph.le,mul_le_mul_of_nonneg_left e0.2 ph.le]
  have m := pow_le_pow_left₀ (abs_nonneg _) abs 2
  have f := pow_le_pow_left₀ (abs_nonneg _) pe 2
  rw [sq_abs] at m f
  have n : length2 d e t ≤ 3.26*d^2 := by
    unfold length2
    linarith only [f,pow_le_pow_left₀ pt.le rise 2]
  have g : 0.0117 ≤ b*0.6554-3.26*b^2 := by
    linarith only [mul_nonneg (sub_nonneg.mpr lo) (sub_nonneg.mpr hi),lo]
  have p : 0.6554*d^2≤d^2-(a*d+h*e)^2 := by linarith only [m,sq_nonneg d]
  linarith only [mul_le_mul_of_nonneg_right g (sq_nonneg d),
    mul_le_mul_of_nonneg_left p (show 0≤b by linarith only [lo]),
    mul_le_mul_of_nonneg_right n (sq_nonneg b)]

theorem sector (c : Cross a h x y u p q v)
    (m : Sector a h (p-x) (q-y) (u+v)) :
    wins a h (p-x) (q-y) (u+v) := by
  let d := p-x
  let e := q-y
  let t := u+v
  have pt : 0<t := add_pos c.pu c.pv
  have pd : 0<d := by linarith only [pt,m.rise]
  have top : h≤0.8661 := by nlinarith only [c.l,c.b,sq_nonneg (a-1/2)]
  have l := saved pd m.side c.ph top c.pos.1 m.half pt m.rise m.low m.high
  have s : e^2≤(0.1*d)^2 := by rw [←sq_abs e];exact pow_le_pow_left₀ (abs_nonneg _) m.side 2
  have w : length2 d e t ≤ 3.26*d^2 := by
    unfold length2
    linarith only [s,pow_le_pow_left₀ pt.le m.rise 2]
  have hh := pow_le_pow_left₀ c.ph.le top 2
  have dd := sq_pos_of_pos pd
  refine ⟨Equiv.swap 1 2,?_,?_⟩
  · have f : (∑ i,edge a h i)≤3 := by
      norm_num [Fin.sum_univ_three,edge];linarith only [c.l,c.b]
    have z : 0≤length2 d e t := by unfold length2;positivity
    have b := mul_le_mul f w z (by norm_num)
    have g : d^2 ≤ ∑ i,dot a h d e i ^2 := by
      norm_num [Fin.sum_univ_three,dot]
      nlinarith only [sq_nonneg ((a-1)*d+h*e),sq_nonneg (a*d+h*e)]
    unfold trial
    change _ * length2 d e t * _ < _ * ∑ i,dot a h d e i ^2
    linarith only [b,dd,g]
  have y : h^2*(length2 d e t-trial^2*t^2) ≤ 0.758*d^2 := by
    have g : length2 d e t-trial^2*t^2 ≤ 1.01*d^2 := by
      unfold trial length2
      linarith only [s,sq_nonneg t]
    linarith only [mul_le_mul_of_nonneg_left g (sq_nonneg h),mul_le_mul_of_nonneg_right hh dd.le,dd]
  have eq : (∑ i,extra (edge a h) (dot a h d e) (length2 d e t) (Equiv.swap 1 2) i)=
      (1-a^2-h^2)*(d^2-(a*d+h*e)^2)-length2 d e t*(1-a^2-h^2)^2 := by
    norm_num [extra,Fin.sum_univ_three,dot,edge,Equiv.swap_apply_def];ring
  change (trial^2-1)*h^2*(length2 d e t-trial^2*t^2) <
    trial^2*(∑ i,extra (edge a h) (dot a h d e) (length2 d e t) (Equiv.swap 1 2) i)
  rw [eq]
  unfold trial at y ⊢
  linarith only [l,y,dd]
#print axioms sector
end Five.Gram18
