import Passage13
/-! Project the poles up and down in the host shadow. The aperture
contains two triangles whose heights can be clipped to three. -/
noncomputable section
namespace Five.Pair14
open Tetra FourVertex Real
set_option maxHeartbeats 3400000
set_option maxRecDepth 24000

def S : ℝ := 1.01
structure Gate (K : Set Plane) (p t : ℝ) : Prop where
  cv : Convex ℝ K
  o : ((0,0):Plane) ∈ K
  e : ((1,0):Plane) ∈ K
  neg : (p,(-3:ℝ)) ∈ K
  pos : (t,(3:ℝ)) ∈ K
  p0 : 0 ≤ p
  p1 : p ≤ 1
  t0 : 0 ≤ t
  t1 : t ≤ 1

variable {K : Set Plane} {p t a h : ℝ}

lemma fit (g : Gate K p t) (x y : ℝ)
    (lo : -p*y ≤ 3*x) (up : t*y ≤ 3*x)
    (r : 3*x-(1-p)*y ≤ 3) (s : 3*x+(1-t)*y ≤ 3) : (x,y) ∈ K := by
  rcases le_total 0 y with k|k
  · apply Diamond9.top g.cv g.o g.e g.pos (by norm_num) k
    unfold Diamond9.band
    constructor <;> linarith only [up,s]
  apply Diamond9.bottom g.cv g.o g.e g.neg (by norm_num) k
  unfold Diamond9.band
  constructor <;> linarith only [lo,r]

lemma spread (a1 : a≤1/2) (hh : (1-a)^2+h^2 ≤ 1) :
    h≤0.867 ∧ h + 0.7*(1-a)/3 ≤ 0.984 := by
  have k : (1-a) ≥ 0.5 := by linarith
  constructor
  · nlinarith only [k,hh]
  linarith only [hh,sq_nonneg (h-0.866),sq_nonneg (a-0.5),a1]

lemma untilted (g : Gate K p t) (a0 : 0≤a) (a1 : a≤1/2)
    (hh : (1-a)^2+h^2 ≤ 1) (h0 : 0<h)
    (sm : p≤0.7) (tm : t≤0.7) :
    ∃ x : ℝ, (x,-S*a) ∈ K ∧ (x,S*(1-a)) ∈ K ∧ (x+S*h,(0:ℝ)) ∈ K := by
  let x := S*(0.7*(1-a)/3)
  have l : S*a ≤ S*(1-a) := by unfold S;linarith
  have u : 0≤S*a := by unfold S;linarith
  have w : 3*x = 0.7*(S*(1-a)) := by unfold x;ring
  have v : x+S*h ≤ 1 := by
    have k := (spread a1 hh).2
    unfold x S;linarith only [k]
  have small : 3*x+S*(1-a) ≤ 3 := by unfold x S;linarith
  refine ⟨x,?_,?_,?_⟩
  · apply fit g <;> linarith only [u,l,w,small,mul_le_mul_of_nonneg_right sm u,
        mul_nonneg g.p0 u,mul_nonneg g.t0 u,mul_le_of_le_one_left u g.t1]
  · have z := u.trans l
    apply fit g <;> linarith only [u,l,w,small,mul_le_mul_of_nonneg_right tm z,
        mul_nonneg g.t0 z,mul_nonneg g.p0 z,mul_le_of_le_one_left z g.p1]
  have k : 0≤S*h := by unfold S;linarith
  apply fit g <;> linarith only [w,v,u,l,k]
#print axioms untilted
end Five.Pair14
