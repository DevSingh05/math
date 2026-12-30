import Core16Map
/-! A second option lets the third equatorial image slide into the
triangle. The movement needed depends on the altitude of the pole
that projects toward the marked edge. -/
noncomputable section
namespace Five.Core16.Slide
open Tetra FourVertex Real Oblique14
set_option maxHeartbeats 5000000
set_option maxRecDepth 28000
variable {a h x y u p q v s k l d e t : ℝ}

def C (t : ℝ) := (1-t^2)/(1+t^2)
def S (t : ℝ) := 2*t/(1+t^2)
def K (t : ℝ) := Ana12.d*S t
def L (t : ℝ) := Ana12.S*C t
def D (t : ℝ) := Ana12.d*C t
def E (t : ℝ) := Ana12.S*S t

lemma lens (t : ℝ) : Lens Ana12.S (K t) (L t) (D t) (E t) := by
  have z : C t^2 + S t^2=1 := by unfold C S;field_simp;ring
  refine ⟨by norm_num [Ana12.S],?_,?_,?_⟩
  · unfold K D Ana12.d Ana12.S
    linarith only [z]
  · unfold L E Ana12.S
    linarith only [z]
  unfold D E K L;ring

structure Gate (a h t : ℝ) : Prop where
  lo : 0.46 ≤ a
  hi : a ≤ 0.5
  base : 0.81 ≤ h
  cap : h ≤ 0.8661
  k : 0.034 ≤ K t ∧ K t ≤ 0.0491
  l : 0.919 ≤ L t ∧ L t ≤ 0.966
  d : 0.109 ≤ D t ∧ D t ≤ 0.116
  e : 0.286 ≤ E t ∧ E t ≤ 0.411
  left : L t-K t*h ≤ (1+L t)*a
  right : (1+L t)*a ≤ 1-K t*h

lemma apex (g : Gate a h t) : Inside a h (K t) (L t) (D t) (E t) a h 0 := by
  have p : 0≤h := by linarith only [g.base]
  have n := mul_nonneg (show 0≤L t by linarith only [g.l]) p
  unfold Inside;dsimp only
  split_ands <;> linarith only [mul_le_mul_of_nonneg_right g.left p,
    mul_le_mul_of_nonneg_right g.right p,n]

lemma point (g : Gate a h t) (xl : 0.47≤x) (xh : x≤0.65)
    (yl : 0≤y) (yh : y≤0.325) {z : ℝ} (zh : z≤0.67)
    (room : 0 ≤ L t*y+E t*z) :
    Inside a h (K t) (L t) (D t) (E t) x y z := by
  have ph : 0≤h := by linarith only [g.base]
  have ae := mul_le_mul g.hi g.e.2 (by linarith only [g.e]) (by norm_num)
  have al := mul_le_mul g.hi g.l.2 (by linarith only [g.l]) (by norm_num)
  have hd := mul_le_mul g.cap g.d.2 (by linarith only [g.d]) (by norm_num)
  have hk := mul_le_mul g.cap g.k.2 (by linarith only [g.k]) (by norm_num)
  have ae1 := mul_le_mul g.lo g.e.1 (by norm_num) (by linarith only [g.lo])
  have al1 := mul_le_mul g.lo g.l.1 (by norm_num) (by linarith only [g.lo])
  have hd1 := mul_le_mul g.base g.d.1 (by norm_num) ph
  have hk1 := mul_le_mul g.base g.k.1 (by norm_num) ph
  have g1 : 0≤a*E t-h*D t := by linarith only [ae1,hd]
  have g2 : a*E t-h*D t ≤ 0.118 := by linarith only [ae,hd1]
  have g3 : 0≤(1-a)*E t+h*D t := by linarith only [g.e,ae,hd1]
  have g4 : (1-a)*E t+h*D t ≤ 0.323 := by
    linarith only [hd,mul_le_mul (by linarith only [g.lo] : 1-a≤0.54) g.e.2
      (by linarith only [g.e]) (by norm_num)]
  have g5 : h*K t+a*L t≤0.526 := by linarith only [hk,al]
  have g6 : (1-a)*L t-h*K t ≤ 0.495 := by
    linarith only [hk1,mul_le_mul (by linarith only [g.lo] : 1-a≤0.54) g.l.2
      (by linarith only [g.l]) (by norm_num)]
  unfold Inside;dsimp only
  refine ⟨room,?_,?_⟩
  · linarith only [mul_le_mul g.base (show 0.35≤1-x by linarith only [xh]) (by norm_num) ph,
      mul_le_mul_of_nonneg_left zh g1,mul_le_mul_of_nonneg_right g5 yl,yh,g2]
  linarith only [mul_le_mul g.base xl (by norm_num) ph,
    mul_le_mul_of_nonneg_left zh g3,mul_le_mul_of_nonneg_right g6 yl,yh,g4]

def Pole (x y u : ℝ) := 0.47≤x ∧ x≤0.65 ∧ 0≤y ∧ y≤0.325 ∧ 0<u ∧ u≤0.67

theorem lower (g : Gate a h t) (a1 : Pole x y u) (b1 : Pole p q v)
    (ok : E t*u ≤ L t*y ∨ E t*v ≤ L t*q) :
    Ana12.S ≤ number (hull (family a h x y u p q v)) := by
  obtain ⟨xl,xh,yl,yh,pu,hu⟩ := a1
  obtain ⟨pl,ph,ql,qh,pv,hv⟩ := b1
  have ll : 0≤L t := by linarith only [g.l]
  have ee : 0≤E t := by linarith only [g.e]
  rcases ok with k|k
  · apply test (lens t) (by linarith only [g.base]) pu (by norm_num : (1:ℝ)^2=1) (apex g)
    · apply point g xl xh yl yh (by linarith)
      linarith only [k]
    apply point g pl ph ql qh (by linarith)
    linarith only [mul_nonneg ll ql,mul_nonneg ee pv.le]
  apply test (lens t) (by linarith only [g.base]) pu (by norm_num : (-1:ℝ)^2=1) (apex g)
  · apply point g xl xh yl yh (by linarith)
    linarith only [mul_nonneg ll yl,mul_nonneg ee pu.le]
  apply point g pl ph ql qh (by linarith)
  linarith only [k]
#print axioms lower
end Five.Core16.Slide
