import SpikeGrid
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.LinearCombination

noncomputable section
namespace Tetra.Spike
set_option maxHeartbeats 4000000
set_option maxRecDepth 12000

namespace Root
variable {m : ℝ} (h : Root m)
include h in
theorem pos : 0 < m := by linarith [h.lo]
include h in
theorem less : m < 1 := by linarith [h.hi]
include h in
theorem den_pos : 0 < 4-m := by linarith [h.hi]
include h in
theorem metric_pos : 0 < 6-2*m := by linarith [h.hi]
include h in
theorem cubic : m^3 = 8*m^2-16*m+4 := by linarith only [h.eq]
include h in
theorem quartic : m^4 = 48*m^2-124*m+32 := by
  linarith only [h.cubic,congrArg (fun z => z*m) h.cubic]

theorem strict {a b : ℝ} (ha : 0 ≤ a) (ua : a ≤ 1) (hb : 0 ≤ b) (ub : b ≤ 1)
    (h : a*(4-a)^2 < b*(4-b)^2) : a < b := by
  by_contra! e
  have p : 0 ≤ a^2+a*b+b^2-8*(a+b)+16 := by
    nlinarith [sq_nonneg a,sq_nonneg b,mul_nonneg ha hb]
  linarith only [h,mul_nonneg (sub_nonneg.mpr e) p]

include h in
theorem narrow : (Cub.low:ℝ) ≤ (Cub.den:ℝ)*m ∧
    (Cub.den:ℝ)*m ≤ (Cub.low:ℝ)+1 := by
  let l : ℝ := (Cub.low:ℝ)/(Cub.den:ℝ)
  let u : ℝ := ((Cub.low:ℝ)+1)/(Cub.den:ℝ)
  have d : 0 < (Cub.den:ℝ) := by norm_num [Cub.den]
  have lower : l < m :=
    strict (by norm_num [l,Cub.low,Cub.den]) (by norm_num [l,Cub.low,Cub.den]) h.pos.le h.less.le
      (by rw [h.eq]; norm_num [l,Cub.low,Cub.den])
  have upper : m < u :=
    strict h.pos.le h.less.le (by norm_num [u,Cub.low,Cub.den]) (by norm_num [u,Cub.low,Cub.den])
      (by rw [h.eq]; norm_num [u,Cub.low,Cub.den])
  rw [mul_comm (Cub.den:ℝ)]
  exact ⟨((div_lt_iff₀ d).mp lower).le, ((lt_div_iff₀ d).mp upper).le⟩
end Root

namespace Cub
def value (m : ℝ) (x : Cub) : ℝ := x.a + x.b*m + x.c*m^2
theorem value_add (m : ℝ) (u v : Cub) : value m (u+v)=value m u+value m v := by
  change value m (add u v) = _
  simp [value,add]
  ring
theorem value_sub (m : ℝ) (u v : Cub) : value m (u-v)=value m u-value m v := by
  change value m (sub u v) = _
  simp [value,sub]
  ring
theorem value_neg (m : ℝ) (u : Cub) : value m (-u)= -value m u := by
  change value m (neg u) = _
  simp [value,neg]
  ring
theorem value_sc (m : ℝ) (a : Int) (u : Cub) : value m (sc a u) = a*value m u := by
  simp [value,sc]
  ring
theorem value_mul {m : ℝ} (h : Root m) (u v : Cub) :
    value m (u*v)=value m u*value m v := by
  change value m (mul u v) = _
  simp [value,mul]
  linear_combination -((u.b:ℝ)*v.c+(u.c:ℝ)*v.b)*h.cubic - ((u.c:ℝ)*v.c)*h.quartic

theorem error (x t bound : ℝ) (t0 : 0 ≤ t) (t1 : t ≤ bound) :
    -|x| *bound ≤ x*t := by
  have h1 := mul_le_mul_of_nonpos_left t1 (neg_nonpos.mpr (abs_nonneg x))
  exact h1.trans (mul_le_mul_of_nonneg_right (neg_abs_le x) t0)

theorem value_lower {m : ℝ} (h : Root m) (u : Cub) :
    (lower u:ℝ) ≤ (den:ℝ)^2 * value m u := by
  obtain ⟨a,b⟩ := h.narrow
  let l := (low:ℝ)
  let d := (den:ℝ)
  have hl : 0 ≤ l := by norm_num [l,low]
  have hd : 0 ≤ d := by norm_num [d,den]
  have h1 : 0 ≤ d*(d*m-l) := mul_nonneg hd (sub_nonneg.mpr a)
  have h2 : d*(d*m-l) ≤ d := mul_le_of_le_one_right hd (by unfold d l; linarith)
  have h3 : 0 ≤ (d*m)^2-l^2 := sub_nonneg.mpr (sq_le_sq₀ hl (mul_nonneg hd h.pos.le) |>.mpr a)
  have h4 : (d*m)^2-l^2 ≤ 2*l+1 := by
    have aux : (d*m)^2 ≤ (l+1)^2 :=
       (sq_le_sq₀ (mul_nonneg hd h.pos.le) (by positivity)).mpr b
    linarith
  have e1 := error u.b _ _ h1 h2
  have e2 := error u.c _ _ h3 h4
  unfold d l at e1 e2
  simp only [lower,value,Int.cast_sub,Int.cast_add,Int.cast_mul,Int.cast_abs,Int.cast_ofNat,
     Int.cast_one]
  linarith only [e1,e2]
end Cub
end Tetra.Spike
