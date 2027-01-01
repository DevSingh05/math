import Pair14Aperture
noncomputable section
namespace Five.Pair14
open Tetra FourVertex Real
set_option maxHeartbeats 4800000
set_option maxRecDepth 24000
variable {K : Set Plane} {p t a h : ℝ}

def root (p : ℝ) := √(9+p^2)
lemma pd (p : ℝ) : 0 < root p := by unfold root;positivity
lemma sqd (p : ℝ) : root p ^2=9+p^2 := Real.sq_sqrt (by positivity)

lemma size (p0 : 0.7≤p) (p1 : p≤1) (a1 : a≤1/2) (hb : h≤0.867) :
    S*((9-p+p^2)*h+3*a) ≤ 3*root p := by
  have r : 3+0.16*p^2≤root p := by
    apply le_of_sq_le_sq _ (pd p).le
    have m : p^2 ≤ 1 := by nlinarith
    linarith only [sqd p,mul_le_mul_of_nonneg_left m (sq_nonneg p),sq_nonneg p]
  have k := mul_le_mul_of_nonneg_left hb (by nlinarith : 0 ≤ 9-p+p^2)
  have m := mul_nonneg (sub_nonneg.mpr p0) (sub_nonneg.mpr p1)
  unfold S
  linarith only [p0,p1,r,k,m,a1]

lemma turn (g : Gate K p t) (a0 : 0≤a) (a1 : a≤1/2)
    (hh : (1-a)^2+h^2 ≤ 1) (h0 : 0<h) (pt : 0.7≤p) :
    (S*(p/root p),S*(-(3/root p))) ∈ K ∧
    (S*(p/root p*a+3/root p*h),S*(-(3/root p)*a+p/root p*h)) ∈ K := by
  have d := pd p
  have r : 3≤root p := le_of_sq_le_sq (by linarith [sqd p,sq_nonneg p]) d.le
  have t0 := g.t0
  have t1 := g.t1
  have p0 := g.p0
  have p1 := g.p1
  have hb := (spread a1 hh).1
  constructor
  · have u : S/root p ≤ 1 := (div_le_one d).mpr (by unfold S;linarith)
    have v : 0 ≤ S/root p := div_nonneg (by norm_num [S]) d.le
    have k := g.cv g.neg g.o v (sub_nonneg.mpr u) (by ring)
    convert k using 1
    ext <;> simp <;> ring
  have lower := size pt p1 a1 hb
  let x := p*a+3*h
  let y := -3*a+p*h
  have l : -p*y ≤ 3*x := by
    unfold x y
    linarith only [h0,mul_nonneg (sq_nonneg p) h0.le]
  have u : t*y ≤ 3*x := by
    have z := mul_le_of_le_one_left h0.le p1
    unfold x y
    linarith only [h0,mul_nonneg p0 a0,mul_nonneg t0 a0,
      mul_le_of_le_one_left (mul_nonneg p0 h0.le) t1,z]
  have w : S*(3*x-(1-p)*y) ≤ 3*root p := by
    unfold x y
    linarith only [lower]
  have z : S*(3*x+(1-t)*y) ≤ 3*root p := by
    rcases le_total 0 y with b|b
    · have q := mul_nonneg t0 b
      unfold x y S at *
      linarith only [q,hb,r,mul_le_of_le_one_left h0.le p1,mul_le_of_le_one_left a0 p1]
    unfold S at *
    linarith only [w,b,mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr t1) b,
      mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr p1) b]
  apply fit g
  all_goals dsimp only [x,y,S] at l u w z ⊢;field_simp;linarith only [l,u,w,z]
#print axioms turn
end Five.Pair14
