import Basic
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Ring

namespace NearGeom
open Real
set_option maxHeartbeats 1600000

structure Layout where
  u : ℝ
  r : ℝ
  o : ℝ
  v : ℝ
  w : ℝ

/-- Squared lengths from the first two vertices to the other two,
followed by the squared opposite length. -/
structure Sides where
  l : ℝ
  m : ℝ
  n : ℝ
  p : ℝ
  d : ℝ

structure Bounded (a : ℝ) (L : Sides) : Prop where
  l0 : a^2 ≤ L.l
  l1 : L.l ≤ 1
  m0 : a^2 ≤ L.m
  m1 : L.m ≤ 1
  n0 : a^2 ≤ L.n
  n1 : L.n ≤ 1
  p0 : a^2 ≤ L.p
  p1 : L.p ≤ 1
  d0 : a^2 ≤ L.d
  d1 : L.d ≤ 1

structure Eqns (k : ℝ) (L : Sides) (x : Layout) : Prop where
  e2 : 2*k*x.u = L.l - L.m
  e3 : 2*k*x.r = L.n - L.p
  e4 : x.w^2 = L.d - (x.u-x.r)^2
  e5 : x.v^2 + (x.o - x.w/2)^2 = (L.l+L.m)/2 - k^2/4 - x.u^2
  e6 : x.v^2 + (x.o + x.w/2)^2 = (L.n+L.p)/2 - k^2/4 - x.r^2

structure Uniform (a : ℝ) (x : Layout) : Prop where
  u : |x.u| ≤ 1.011*(1-a)
  r : |x.r| ≤ 1.011*(1-a)
  w0 : 0.978 ≤ x.w
  w1 : x.w ≤ 1
  o : |x.o| ≤ 1.03*(1-a)
  v0 : 0.65 ≤ x.v
  v1 : x.v ≤ 0.722
  v2 : x.v^2 ≤ 1/2+(1-a)

theorem coord {a k l r u : ℝ} (ha : 0.98 ≤ a) (ha' : a ≤ 1)
    (hk : a ≤ k) (hl : a^2 ≤ l) (hl' : l ≤ 1) (hr : a^2 ≤ r) (hr' : r ≤ 1)
    (eq : 2*k*u=l-r) : |u| ≤ 1.011*(1-a) := by
  have hp : 0 < 2*k := by linarith
  have g : 1-a^2 ≤ 2*k*(1.011*(1-a)) := by
    nlinarith [mul_nonneg (show 0 ≤ 2.022*k-1-a by linarith) (show 0 ≤ 1-a by linarith)]
  apply le_of_mul_le_mul_left _ hp
  rw [← abs_of_pos hp, ← abs_mul, eq, abs_le] -- restore sign on right
  rw [abs_of_pos hp]
  constructor <;> linarith

theorem layout {a k : ℝ} {L : Sides} (ha : 0.98 ≤ a) (ha' : a ≤ 1)
    (hk : a ≤ k) (hk' : k ≤ 1) (h : Bounded a L) :
    ∃ x : Layout, Eqns k L x ∧ Uniform a x := by
  have k0 : 0 < k := by linarith
  let u := (L.l-L.m)/(2*k)
  let r := (L.n-L.p)/(2*k)
  have e2 : 2*k*u=L.l-L.m := mul_div_cancel₀ _ (by positivity)
  have e3 : 2*k*r=L.n-L.p := mul_div_cancel₀ _ (by positivity)
  have hu := coord ha ha' hk h.l0 h.l1 h.m0 h.m1 e2
  have hr := coord ha ha' hk h.n0 h.n1 h.p0 h.p1 e3
  have hu' := abs_le.mp hu
  have hr' := abs_le.mp hr
  let w := √(L.d-(u-r)^2)
  have w2 : 0.978^2 ≤ L.d-(u-r)^2 := by
    have g : (u-r)^2 ≤ 0.041^2 := by
      nlinarith only [mul_nonneg (show 0 ≤ 0.041-(u-r) by linarith)
        (show 0 ≤ 0.041+(u-r) by linarith)]
    nlinarith only [g,h.d0,ha]
  have ew : w^2 = L.d-(u-r)^2 := Real.sq_sqrt (by linarith)
  have hw : 0.978 ≤ w := by nlinarith only [w2,ew,show 0 ≤ w from Real.sqrt_nonneg _]
  have hw' : w ≤ 1 := by nlinarith only [ew,h.d1,sq_nonneg (u-r)]
  have w0 : 0 < w := by linarith
  let o := ((L.n+L.p-L.l-L.m)/2 + u^2-r^2)/(2*w)
  have eo : 2*w*o = (L.n+L.p-L.l-L.m)/2 + u^2-r^2 := mul_div_cancel₀ _ (by positivity)
  have ge : (1-a)^2 ≤ 0.02*(1-a) := by
    nlinarith only [mul_nonneg (show 0 ≤ 1-a by linarith) (show 0 ≤ a-0.98 by linarith)]
  have gu : u^2 ≤ 1.011^2*(1-a)^2 := by nlinarith only [mul_nonneg (sub_nonneg.mpr hu'.2) (show 0 ≤ 1.011*(1-a)+u by linarith)]
  have gr : r^2 ≤ 1.011^2*(1-a)^2 := by nlinarith only [mul_nonneg (sub_nonneg.mpr hr'.2) (show 0 ≤ 1.011*(1-a)+r by linarith)]
  have ho : |o| ≤ 1.03*(1-a) := by
    have gp := mul_nonneg (show 0 ≤ w-0.978 by linarith) (show 0 ≤ 1-a by linarith)
    rw [abs_le]
    constructor <;> apply le_of_mul_le_mul_left _ (show 0 < 2*w by positivity) <;>
      linarith only [eo,ge,gu,gr,sq_nonneg r,sq_nonneg u,h.l0,h.l1,h.m0,h.m1,h.n0,h.n1,h.p0,h.p1,gp,ha']
  let vv := (L.l+L.m)/2 - k^2/4 - u^2 - (o-w/2)^2
  have evv : vv = (L.l+L.m+L.n+L.p)/4 - (k^2+L.d)/4 - ((u+r)/2)^2 - o^2 := by
    unfold vv
    linarith only [eo,ew]
  have go : o^2 ≤ 0.021^2 := by nlinarith only [mul_nonneg (show 0 ≤ 0.021-o by linarith [abs_le.mp ho]) (show 0 ≤ 0.021+o by linarith [abs_le.mp ho])]
  have gh : ((u+r)/2)^2 ≤ 0.021^2 := by nlinarith only [mul_nonneg (show 0 ≤ 0.021-(u+r)/2 by linarith) (show 0 ≤ 0.021+(u+r)/2 by linarith)]
  have h0 : 0.65^2 ≤ vv := by
    nlinarith only [evv,go,gh,h.l0,h.m0,h.n0,h.p0,h.d1,hk',k0,ha]
  have h1 : vv ≤ 1/2+(1-a) := by
    nlinarith only [evv,h.l1,h.m1,h.n1,h.p1,h.d0,hk,ha,sq_nonneg ((u+r)/2),sq_nonneg o,sq_nonneg (1-a)]
  let v := √vv
  have ev : v^2=vv := Real.sq_sqrt (by linarith)
  have hv : 0.65 ≤ v := by nlinarith only [ev,h0,show 0 ≤ v from Real.sqrt_nonneg _]
  have hv' : v ≤ 0.722 := by nlinarith only [ev,h1,ha]
  refine ⟨⟨u,r,o,v,w⟩, ⟨e2,e3,ew,?_,?_⟩, ⟨hu,hr,hw,hw',ho,hv,hv',ev.le.trans h1⟩⟩
  · change v^2 + (o-w/2)^2 = _
    rw [ev]
    unfold vv
    simp only
    ring
  · change v^2 + (o+w/2)^2 = _
    rw [ev]
    unfold vv
    simp only
    linarith only [eo]
end NearGeom
