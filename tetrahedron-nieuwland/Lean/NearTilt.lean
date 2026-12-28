import NearCore
import NearView

noncomputable section
namespace NearGeom
open Real Tetra
set_option maxHeartbeats 3000000

def t : ℝ := 3 - 2*√2

theorem constants :
    0.171 ≤ t ∧ t ≤ 0.172 ∧ 1.014 ≤ goal ∧ goal ≤ 1.015 ∧
    goal^2 = 6*t ∧ goal^2 = 1+t^2 ∧ goal^2*2/3 = (1-t)^2 := by
  have e2 := Real.sq_sqrt (show (0:ℝ) ≤ 2 by norm_num)
  have h2 := Real.sqrt_nonneg 2
  have e3 := Real.sq_sqrt (show (0:ℝ) ≤ 3 by norm_num)
  have h3 := Real.sqrt_nonneg 3
  have e6 := Real.sq_sqrt (show (0:ℝ) ≤ 6 by norm_num)
  have h6 := Real.sqrt_nonneg 6
  have e : √3 * √6 = 3*√2 := by
    have sq : (√3*√6)^2 = (3*√2)^2 := by rw [mul_pow,mul_pow,e3,e6,e2]; norm_num
    exact (sq_eq_sq₀ (by positivity) (by positivity)).mp sq
  have lower : (1.4142135:ℝ) ≤ √2 := by nlinarith only [e2,h2]
  have upper : √2 ≤ 1.4142136 := by nlinarith only [e2,h2]
  have ge : goal^2 = 6*t := by unfold goal t; linarith only [e3,e6,e]
  have pos : 0 < goal := by unfold goal; nlinarith only [e3,e6,h3,h6]
  unfold t at *
  exact ⟨by linarith only [upper],by linarith only [lower],
    by nlinarith only [pos,ge,upper],by nlinarith only [ge,lower],ge,
    by linarith only [ge,e2],by linarith only [ge,e2]⟩

structure Tilt (a h : ℝ) (x : Layout) (z R s B : ℝ) : Prop where
  e : z = t - 10/3*(1-a) + (x.u-x.r)
  z0 : 0.104 ≤ z
  z1 : z/a ≤ 0.172
  R0 : 0 < R
  R1 : R ≤ goal
  R2 : R^2 = 1 + z^2
  s0 : goal+(1-a)/3700 ≤ s
  sA : s*a = R
  hb : B*h = s
  B0 : 1.17 ≤ B
  B1 : B ≤ 1.23

theorem getTilt {e : Edges} {a j h : ℝ} {u v w : Row} {x : Layout}
    (ha : 0.98 ≤ a) (ha' : a ≤ 1) (hh : Host e a j h u v w)
    (hx : Uniform a x) (hsk : x.r ≤ x.u) :
    ∃ z R s B : ℝ, Tilt a h x z R s B := by
  obtain ⟨t0,t1,q0,q1,qe,qf,_⟩ := constants
  let z := t - 10/3*(1-a) + (x.u-x.r)
  have z0 : 0.104 ≤ z := by unfold z; linarith only [t0,ha,hsk]
  have zt : z ≤ a*t := by
    unfold z
    have g := mul_nonneg (sub_nonneg.mpr ha') (sub_nonneg.mpr t1)
    linarith only [g,ha',abs_le.mp hx.u,abs_le.mp hx.r]
  have a0 : 0 < a := by linarith
  have h0 := hh.hh
  have zt' : z ≤ t := zt.trans (mul_le_of_le_one_left (by linarith) ha')
  have z1 : z/a ≤ 0.172 := (div_le_iff₀ a0).mpr (by nlinarith only [zt,t1,a0])
  let R := √(1+z^2)
  have R0 : 0 < R := by unfold R; positivity
  have R2 : R^2 = 1+z^2 := Real.sq_sqrt (by positivity)
  have R1 : R ≤ goal := by
    apply (sq_le_sq₀ R0.le (by linarith)).mp
    rw [R2,qf]
    gcongr
  let s := R/a
  let B := s/h
  have sA : s*a = R := div_mul_cancel₀ _ a0.ne'
  have hb : B*h = s := div_mul_cancel₀ _ h0.ne'
  have qpos : 0 < goal := by linarith
  have tilt := Near.tilt goal t R z (1-a) qe qf R2 (by linarith) (by linarith)
    (by unfold z; linarith only [hsk]) (by positivity)
  have sc : goal*(9-5*(1-a)) ≤ 9*R := by
    apply le_of_mul_le_mul_left _ qpos
    linarith only [tilt]
  have s0 : goal+(1-a)/3700 ≤ s := by
    apply le_of_mul_le_mul_right _ a0
    linarith only [sA,sc,ha',mul_nonneg (sub_nonneg.mpr ha') (sub_nonneg.mpr q0),sq_nonneg (1-a)]
  have b0 : 1.17 ≤ B := by
    apply le_of_mul_le_mul_right _ h0
    rw [hb]
    have hi : h ≤ 0.8661 := by nlinarith only [hh.hh1]
    linarith only [hi,q0,s0,ha']
  have b1 : B ≤ 1.23 := by
    apply le_of_mul_le_mul_right _ h0
    rw [hb]
    apply le_of_mul_le_mul_right _ a0
    rw [sA]
    have lo : 0.8425 ≤ h := by nlinarith only [hh.hh0,ha,h0]
    nlinarith only [lo,ha,R1,q1]
  exact ⟨z,R,s,B,rfl,z0,z1,R0,R1,R2,s0,sA,hb,b0,b1⟩

theorem ratio {a h v : ℝ} (ha : 0.98 ≤ a) (ha' : a ≤ 1)
    (h0 : 0 < h) (h1 : 3/4-2*(1-a) ≤ h^2)
    (v0 : 0 ≤ v) (v1 : v^2 ≤ 1/2+(1-a)) :
    goal*v ≤ (1-t)*(1+5*(1-a)/2)*h := by
  obtain ⟨_,t1,q0,_,_,_,qe⟩ := constants
  let d := 1-a
  have d0 : 0 ≤ d := sub_nonneg.mpr ha'
  have d1 : d ≤ 1/50 := by unfold d; linarith
  have p : 0 ≤ 4-85*d-200*d^2 := by nlinarith only [d0,d1]
  have r : 1+2*d ≤ (1+5*d/2)^2*(1-8*d/3) := by
    linarith only [Near.ratio_identity d,mul_nonneg d0 p]
  have e : goal^2*(1/2+d) ≤ ((1-t)*(1+5*d/2))^2*(3/4-2*d) := by
    have h₁ := mul_le_mul_of_nonneg_left r (sq_nonneg goal)
    have h₂ := congrArg (fun x => x*(1+5*d/2)^2*(3/4-2*d)) qe
    linarith only [h₁,h₂]
  apply (sq_le_sq₀ (mul_nonneg (by linarith) v0)
    (mul_nonneg (mul_nonneg (by linarith) (by linarith)) h0.le)).mp
  rw [mul_pow,mul_pow _ h]
  exact (mul_le_mul_of_nonneg_left v1 (sq_nonneg goal)).trans
    (e.trans (mul_le_mul_of_nonneg_left h1 (sq_nonneg _)))
end NearGeom
