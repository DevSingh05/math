import In24Bound
/-! The same optimal uniform retention is forced even if the pole chord
crosses the strict interior of the equatorial triangle. The counterexamples
all have the same barycentric coordinates of intersection. -/
noncomputable section
namespace Five.In24
open Tetra FourVertex Tetra.Expansion Real Stack23 Retain24
set_option maxHeartbeats 4800000
set_option maxRecDepth 32000

def guarantee (b c : ℝ) :=
  ∀ (Q : Solid) (A B U V : Space) (a h : ℝ) (W D : Plane) (s : ℝ),
    Meter.Full Q → Passage5.Extreme Q → Ortho2 A B → Ortho2 U V →
    (∀ i, shot A B (Q i) = vertices a h W D i) → 0<h →
    interiorCross a h W D → 1<s →
    Triple22.fit (polygon a h W D) (fun i => shot U V (Q i)) s →
    band a h W D (fun i => shot U V (Q i)) (c*s) b

theorem witness {b c : ℝ} (q : b≤1) (f : (1+b)/2<c) :
    ∃ t : ℝ, 0<t ∧ t≤1/8 ∧ Meter.Full (P t) ∧ Passage5.Extreme (P t) ∧
      (1/2:ℝ) • P t 3+(1/2:ℝ) • P t 4 =
        (1/4:ℝ) • P t 0+(1/4:ℝ) • P t 1+(1/2:ℝ) • P t 2 ∧
      W t+(1/2:ℝ) • D ∈ interior (convexHull ℝ ({(0,0),(1,0),(1/2,t)}:Set Plane)) ∧
      1<scale t ∧ Triple22.fit (K t) (V t) (scale t) ∧
      ¬band (1/2) t (W t) D (V t) (c*scale t) b := by
  let t := min (1/8) ((c-(1+b)/2)/8)
  have a : 0<t := lt_min (by norm_num) (by linarith only [f])
  have k : t≤1/8 := min_le_left _ _
  have j : t≤(c-(1+b)/2)/8 := min_le_right _ _
  have pos : 0<1+6*t := by linarith only [a]
  have be : 1<scale t := (lt_div_iff₀ pos).mpr (by linarith only [k])
  refine ⟨t,a,k,full a,extreme a k,barycentric t,inside a,be,attain a k,?_⟩
  intro g
  have n := upper a g
  rw [scale,←mul_div_assoc,div_le_iff₀ pos] at n
  linarith only [n,j,a,mul_le_mul_of_nonneg_right q a.le,mul_le_mul_of_nonneg_right k a.le]

theorem sharp {b : ℝ} (p : 0≤b) (q : b≤1) :
    IsGreatest {c | guarantee b c} ((1+b)/2) := by
  constructor
  · intro Q A B U V a h W D s _ _ _ _ _ ph r _ g
    exact retain ph p q (weak r) g
  intro c g
  by_contra! f
  obtain ⟨t,a,_,m,n,_,_,be,ok,bad⟩ := witness q f
  obtain ⟨o,u,h,v⟩ := frames t
  have g0 := g (P t) A B B C (1/2) t (W t) D (scale t) m n o u h a (meets a) be
  rw [funext v] at g0
  exact bad (g0 ok)
#print axioms barycentric
#print axioms inside
#print axioms witness
#print axioms sharp
end Five.In24
