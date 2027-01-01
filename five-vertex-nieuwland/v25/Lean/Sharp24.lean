import Swap24Bound
/-! Exact worst-case retention at every spread budget, with a
sharpness sequence of full-dimensional five-vertex polyhedra.
The two frames are held fixed in both fits. -/
noncomputable section
namespace Five.Sharp24
open Tetra FourVertex Tetra.Expansion Real Stack23 Retain24
set_option maxHeartbeats 4600000
set_option maxRecDepth 29000

def guarantee (b c : ℝ) :=
  ∀ (P : Solid) (A B U V : Space) (a h : ℝ) (W D : Plane) (s : ℝ),
    Meter.Full P → Passage5.Extreme P → Ortho2 A B → Ortho2 U V →
    (∀ i, shot A B (P i) = vertices a h W D i) → 0<h →
    meets a h W D → 1<s →
    Triple22.fit (polygon a h W D) (fun i => shot U V (P i)) s →
    band a h W D (fun i => shot U V (P i)) (c*s) b

theorem sharp {b : ℝ} (p : 0≤b) (q : b≤1) :
    IsGreatest {c | guarantee b c} ((1+b)/2) := by
  constructor
  · intro P A B U V a h W D s _ _ _ _ _ ph r _ g
    exact retain ph p q r g
  intro c g
  by_contra! f
  let t := min (1/8) ((c-(1+b)/2)/4)
  have a : 0<t := lt_min (by norm_num) (by linarith)
  have k : t≤1/8 := min_le_left _ _
  have j : t≤(c-(1+b)/2)/4 := min_le_right _ _
  obtain ⟨o,u,h,v⟩ := Swap24.frames t
  have pos : 0<1+t := by linarith
  have be : 1<Swap24.best t := (lt_div_iff₀ pos).mpr (by linarith)
  have eq := funext v
  have g0 := g (Swap24.P t) Swap24.A Swap24.B Swap24.B Swap24.C (1/2) t
    Swap24.W Swap24.D (Swap24.best t) (Swap24.full a) (Swap24.extreme a k) o u h a
    (Swap24.meets a) be
  rw [eq] at g0
  have n := Swap24.upper a (g0 (Swap24.attain a k))
  rw [Swap24.best,←mul_div_assoc,div_le_iff₀ pos] at n
  linarith only [n,j,mul_le_mul_of_nonneg_right q a.le,
    mul_le_mul_of_nonneg_right k a.le,a]
#print axioms sharp
end Five.Sharp24
