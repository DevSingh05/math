import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Straight passages in normalized coordinates.
A=(0,0,0), B=(1,0,0), C=(x,h,0), D=(y,h*u,h*v).
Drop the first coordinate in the plug and the third in the host.
-/
namespace Passage
open Real

/-- Membership in the open triangle with vertices (0,0), (1,0), (x,h). -/
def Interior (x h X Y : ℝ) : Prop :=
  ∃ t : ℝ, Y = h*t ∧ 0 < t ∧ x*t < X ∧ X < 1 - (1-x)*t

/-- One rotation and translation for the projected vertices. A and B coincide. -/
def StrictFit (x h u v s : ℝ) : Prop :=
  ∃ c d X Y : ℝ, c^2+d^2 = 1 ∧ Interior x h X Y ∧
    Interior x h (X+s*h*c) (Y+s*h*d) ∧
    Interior x h (X+s*h*(c*u-d*v)) (Y+s*h*(d*u+c*v))

/-- The longest side is L. Relative to its left endpoint the third point
has coordinates (b,a). Both sloping sides have length at most one. -/
def Triangle (L b a : ℝ) : Prop :=
  1 ≤ L ∧ 0 ≤ b ∧ b ≤ L ∧ 0 ≤ a ∧ b^2+a^2 ≤ 1 ∧ (L-b)^2+a^2 ≤ 1

theorem altitude {L b a : ℝ} (ok : Triangle L b a) : 4*a^2 ≤ 3 ∧ L ≤ 2 := by
  obtain ⟨hl,_,_,_,p,r⟩ := ok
  constructor <;> nlinarith [sq_nonneg (2*b-L),sq_nonneg a]

/-- Cost of each sloping face inequality of the translated shadow. -/
def Cost (h s : ℝ) : Prop := ∀ k a z : ℝ,
    k^2+h^2 ≤ 1 → 0 ≤ a → 4*a^2 ≤ 3 → z^2+a^2 ≤ 1 → s*(k*a+h*z)<1

theorem place {x h s L b a : ℝ}
    (hh : 0 < h) (hs : 0 < s)
    (lft : x^2+h^2 ≤ 1) (rgt : (1-x)^2+h^2 ≤ 1)
    (ok : Triangle L b a) (cert : Cost h s) (base : 2*s*h < 1) (vert : 3*s^2 < 4) :
    ∃ X Y : ℝ, Interior x h X Y ∧ Interior x h (X+s*h*L) Y ∧
      Interior x h (X+s*h*b) (Y+s*h*a) := by
  obtain ⟨ha,hL⟩ := altitude ok
  obtain ⟨hl,hb,hb',hp,p,r⟩ := ok
  have h0 : 0 < 1-s*h*L := by nlinarith [mul_le_mul_of_nonneg_left hL (show 0 ≤ s*h by positivity)]
  have h1 : 0 < 1-(1-x)*(s*a)-s*h*b := by linarith [cert (1-x) a b rgt hp ha p]
  have h2 : x*(s*a)-s*h*b < 1-s*h*L := by linarith [cert x a (L-b) lft hp ha r]
  have h3 : x*(s*a)-s*h*b < 1-(1-x)*(s*a)-s*h*b := by
    have m := mul_le_mul_of_nonneg_left ha (sq_nonneg s)
    nlinarith [sq_nonneg (s*a-1)]
  let lo := max 0 (x*(s*a)-s*h*b)
  let hi := min (1-s*h*L) (1-(1-x)*(s*a)-s*h*b)
  have sep : lo < hi := max_lt (lt_min h0 h1) (lt_min h2 h3)
  let e := (hi-lo)/3
  have he : 0 < e := by unfold e; linarith
  have m1 : lo+2*e < 1-s*h*L := by
    unfold e; linarith [show hi ≤ 1-s*h*L from min_le_left _ _]
  have m2 : lo+2*e < 1-(1-x)*(s*a)-s*h*b := by
    unfold e; linarith [show hi ≤ 1-(1-x)*(s*a)-s*h*b from min_le_right _ _]
  have b0 : 0 ≤ lo := le_max_left _ _
  have b1 : x*(s*a)-s*h*b ≤ lo := le_max_right _ _
  have pos := mul_pos (show 0 < s*h by positivity) (show 0 < L by linarith)
  refine ⟨lo+e+x*e,h*e,⟨e,rfl,he,by linarith,by linarith⟩,
    ⟨e,rfl,he,by linarith,by linarith⟩,⟨e+s*a,by ring,by positivity,by linarith,by linarith⟩⟩

theorem fit {x h s u v : ℝ} (hh : 0 < h) (hs : 0 < s)
    (lft : x^2+h^2 ≤ 1) (rgt : (1-x)^2+h^2 ≤ 1)
    (hv : 0 ≤ v) (hd : u^2+v^2 ≤ 1)
    (cert : Cost h s) (base : 2*s*h < 1) (vert : 3*s^2 < 4) : StrictFit x h u v s := by
  by_cases h0 : (1-u)^2+v^2 ≤ 1
  · have ok : Triangle 1 u v :=
      ⟨le_rfl, by nlinarith [sq_nonneg v], by nlinarith [sq_nonneg v], hv, hd, h0⟩
    obtain ⟨X,Y,i,j,k⟩ := place hh hs lft rgt ok cert base vert
    refine ⟨1,0,X,Y,by norm_num,i,?_,?_⟩
    · simpa using j
    · simpa using k
  · let L := √((1-u)^2+v^2)
    have eq : L^2 = (1-u)^2+v^2 := Real.sq_sqrt (by positivity)
    have hL : 1 ≤ L := by nlinarith [show 0 ≤ L from Real.sqrt_nonneg _]
    have pos : 0 < L := by linarith
    let b := (1-u)/L
    let a := v/L
    have hb : 0 ≤ b := div_nonneg (by nlinarith [sq_nonneg v]) pos.le
    have hb' : b ≤ L := (div_le_iff₀ pos).mpr (by nlinarith [sq_nonneg v])
    have ha : 0 ≤ a := div_nonneg hv pos.le
    have rot : b^2+a^2 = 1 := by unfold b a; field_simp; linarith
    have other : (L-b)^2+a^2 ≤ 1 := by
      have g : b*L=1-u := div_mul_cancel₀ _ pos.ne'
      nlinarith
    have ok : Triangle L b a := ⟨hL,hb,hb',ha,rot.le,other⟩
    obtain ⟨X,Y,i,j,k⟩ := place hh hs lft rgt ok cert base vert
    have e : b+(-b*u - -a*v) = L := by unfold b a; field_simp; linarith
    have f : a+(-a*u + -b*v) = 0 := by unfold b a; field_simp; ring
    refine ⟨-b,-a,X+s*h*b,Y+s*h*a,by nlinarith,k,?_,?_⟩
    · simpa only [mul_neg,add_neg_cancel_right] using i
    · rw [add_assoc, ← mul_add, e, add_assoc Y, ← mul_add, f, mul_zero, add_zero]
      exact j

end Passage

namespace Passage
open Real

theorem cap {R a z : ℝ} (hr : R^2 = 3) (r : 0 < R)
    (ha : 4*a^2 ≤ 3) (hz : z^2+a^2 ≤ 1) :
    2*a ≤ R ∧ R*a+z ≤ 2 := by
  constructor
  · nlinarith
  · nlinarith [sq_nonneg (2*a-R), sq_nonneg (2*z-1)]

theorem support {R A H h : ℝ} (hr : R^2 = 3) (r : 0 < R)
    (circ : A^2+H^2 = 1) (p : 0 < A) (hh : 0 < h) (bound : h ≤ H)
    (slope : R*H ≤ A) (k a z : ℝ) (hk : k^2+h^2 ≤ 1) (pa : 0 ≤ a)
    (ha : 4*a^2 ≤ 3) (hz : z^2+a^2 ≤ 1) :
    2*(k*a+h*z) ≤ R*A+H := by
  obtain ⟨u,t⟩ := cap hr r ha hz
  have hp := lt_of_lt_of_le hh bound
  have l : A*k ≤ 1-H*h := by nlinarith [sq_nonneg (A-k),sq_nonneg (H-h)]
  have n : 0 ≤ 1-H*h-R*A*h := by
    have w := mul_le_mul_of_nonneg_left slope p.le
    have m := mul_le_mul_of_nonneg_left bound (show 0 ≤ H+R*A by positivity)
    linarith
  apply le_of_mul_le_mul_left _ p
  linarith only [mul_le_mul_of_nonneg_right l pa, mul_le_mul_of_nonneg_left u n,
    mul_le_mul_of_nonneg_left t (show 0 ≤ A*h by positivity),
    mul_nonneg (sub_nonneg.mpr slope) (sub_nonneg.mpr bound),
    congrArg (fun q => R*q) circ, congrArg (fun q => q*A*h) hr]

theorem uniform {R A H h s : ℝ} (hr : R^2=3) (r : 0 < R)
    (circ : A^2+H^2=1) (p : 0 < A) (hh : 0 < h) (bound : h ≤ H)
    (slope : R*H ≤ A) (hs : 0 < s)
    (capCost : s*(R*A+H)<2) (base : 2*s*H < 1) (vert : 3*s^2 < 4)
    (x u v : ℝ) (left : x^2+h^2 ≤ 1) (right : (1-x)^2+h^2 ≤ 1)
    (hv : 0 ≤ v) (hd : u^2+v^2 ≤ 1) : StrictFit x h u v s := by
  apply fit hh hs left right hv hd _ _ vert
  · intro k a z hk pa ha hz
    have t := support hr r circ p hh bound slope k a z hk pa ha hz
    linarith only [mul_le_mul_of_nonneg_left t hs.le,capCost]
  · linarith only [mul_le_mul_of_nonneg_left bound hs.le,base]

end Passage
