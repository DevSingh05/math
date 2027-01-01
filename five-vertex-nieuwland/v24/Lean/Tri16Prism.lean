import Tri16Bands
import Grid16
/-! Endpoint inequalities for complete five-coordinate prisms.
All three parameters specifying the crossing and the split are free. -/
noncomputable section
namespace Five.Tri16
open Tetra FourVertex Real Oblique14 Chord15
open Grid16 (Cell I)
set_option maxRecDepth 36000
set_option maxHeartbeats 4900000
variable {a h x y u p q v r t s d e w k l : ℝ} {c : Cell}

def ratio (x y : ℝ) := x/(x+y)

lemma monotone {x y X Y : ℝ} (px : 0≤x) (py : 0≤Y) (pos : 0<x+y)
    (hx : x≤X) (hy : Y≤y) : ratio x y ≤ ratio X Y := by
  unfold ratio
  rcases eq_or_lt_of_le (add_nonneg (px.trans hx) py) with z|z
  · have e : x=0 := by linarith
    rw [e,zero_div,←z,div_zero]
  rw [div_le_div_iff₀ pos z]
  linarith only [mul_le_mul_of_nonneg_right hx py,mul_le_mul_of_nonneg_left hy (px.trans hx)]

lemma nonnegative {x y : ℝ} (a : 0≤x) (b : 0≤y) : 0≤ratio x y :=
  div_nonneg a (add_nonneg a b)

lemma laws (pt : 0<t) (d e : ℝ) :
    W (d/t) (e/t)^2 = ratio (e^2+t^2) (d^2) ∧
    K (e/t)^2 = ratio (t^2) (e^2) ∧
    loss (d/t) (e/t)^2 = ratio (d^2) (e^2+t^2)*ratio (e^2) (t^2) := by
  have pd : Dn (d/t) (e/t)^2=1+(e/t)^2+(d/t)^2 := sq_sqrt (by positivity)
  simp only [W,K,loss,div_pow,mul_pow,sq_abs,me,pd,ratio]
  split_ands <;> field_simp <;> ring

def Limits (c : Cell) (w k l : ℝ) : Prop :=
  0≤w ∧ 0≤k ∧ 0≤l ∧
  ratio (c.Y.ceil2+c.T.ceil2) c.X.floor2 ≤ w^2 ∧
  ratio c.T.ceil2 c.Y.floor2 ≤ k^2 ∧
  ratio c.X.ceil2 (c.Y.floor2+c.T.floor2)*ratio c.Y.ceil2 c.T.floor2 ≤ l^2

lemma limits (g : c.contains a h d e t) (pt : 0<t) (m : Limits c w k l) :
    W (d/t) (e/t)≤w ∧ K (e/t)≤k ∧ loss (d/t) (e/t)≤l := by
  obtain ⟨w0,k0,l0,m1,m2,m3⟩ := m
  obtain ⟨_,_,X,Y,T⟩ := g
  have dx := I.powers X
  have ey := I.powers Y
  have tz := I.powers T
  have n (j : Grid16.I) : 0≤j.floor2 := sq_nonneg _
  have p (j : Grid16.I) : 0≤j.ceil2 := sq_nonneg _
  obtain ⟨b,f,q⟩ := laws pt d e
  refine ⟨le_of_sq_le_sq (b.trans_le ?_) w0,le_of_sq_le_sq (f.trans_le ?_) k0,
    le_of_sq_le_sq (q.trans_le ?_) l0⟩
  · exact (monotone (by positivity) (n _) (by positivity) (add_le_add ey.2 tz.2) dx.1).trans m1
  · exact (monotone (sq_nonneg _) (n _) (by positivity) tz.2 ey.1).trans m2
  apply le_trans _ m3
  exact mul_le_mul (monotone (sq_nonneg _) (add_nonneg (n _) (n _)) (by positivity) dx.2
    (add_le_add ey.1 tz.1)) (monotone (sq_nonneg _) (n _) (by positivity) ey.2 tz.1)
    (nonnegative (sq_nonneg _) (sq_nonneg _))
    (nonnegative (p _) (add_nonneg (n _) (n _)))

def bound (i : Grid16.I) (w k v s : ℝ) :=
  s*(i.lo*w+(1-i.lo)*k+v) ≤ 1 ∧ s*(i.hi*w+(1-i.hi)*k+v) ≤ 1

lemma interpolate {i : Grid16.I} (a0 : i.has a) (b : bound i w k v s) :
    s*(a*w+(1-a)*k+v) ≤ 1 := by
  rcases le_total (s*w) (s*k) with r|r
  · linarith only [b.1,mul_nonneg (sub_nonneg.mpr r) (sub_nonneg.mpr a0.1)]
  linarith only [b.2,mul_nonneg (sub_nonneg.mpr r) (sub_nonneg.mpr a0.2)]

def Priced (c : Cell) (w k l s : ℝ) :=
  Limits c w k l ∧ s*w≤1 ∧ s*k≤1 ∧
   ((c.X.hi≤0 ∧ 0≤c.Y.lo ∨ 0≤c.X.lo ∧ c.Y.hi≤0) ∧ bound c.A w k (c.H.hi*l) s ∨
    (c.X.hi≤0 ∧ c.Y.hi≤0 ∨ 0≤c.X.lo ∧ 0≤c.Y.lo) ∧ bound c.A k w (c.H.hi*l) s)

#print axioms limits
#print axioms interpolate
end Five.Tri16
