import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Tactic
namespace Barrier

theorem cost {b q t : ℝ} (hb : 1 ≤ b) (hq : 0 < q) (ht : 1 ≤ t) :
    2*Real.sqrt 2*Real.sqrt (q*t) + 3*Real.pi*b*Real.sqrt (q*t) +
    Real.pi*b*Real.sqrt q/3 ≤ 14*b*Real.sqrt (q*t) := by
  have hbp : 0 ≤ b := by linarith
  have he : Real.sqrt 2 ≤ 3/2 := by
    nlinarith [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)]
  have hp : Real.pi ≤ 33/10 := by linarith [Real.pi_lt_d20]
  have hh : Real.sqrt q ≤ Real.sqrt (q*t) :=
    Real.sqrt_le_sqrt (by nlinarith)
  have hh' := mul_le_mul_of_nonneg_left hh (mul_nonneg Real.pi_pos.le hbp)
  have hp' := mul_le_mul_of_nonneg_right hp (mul_nonneg hbp (Real.sqrt_nonneg (q*t)))
  have he' := mul_le_mul_of_nonneg_right he (Real.sqrt_nonneg (q*t))
  have hb' := mul_le_mul_of_nonneg_right hb (Real.sqrt_nonneg (q*t))
  linarith only [hh',hp',he',hb']

theorem nuisance {s b q N L : ℝ} (hs : 0 < s) (hb : 0 ≤ b)
    (hq : 0 < q) (hN : N ≤ Real.pi/(2*Real.sqrt (q*s)))
    (hL : 3/s ≤ L) :
    2*b*Real.sqrt (q*s)*N/L ≤ Real.pi*b*s/3 := by
  have hr := mul_le_mul_of_nonneg_left hN
      (show 0 ≤ 2*b*Real.sqrt (q*s) by positivity)
  have hp : 0 < L := lt_of_lt_of_le (by positivity) hL
  rw [div_le_iff₀ hp]
  apply hr.trans
  calc
    _ = Real.pi*b := by field_simp
    _ = Real.pi*b*s/3 * (3/s) := by field_simp
    _ ≤ _ := mul_le_mul_of_nonneg_left hL (by positivity)

#print axioms cost
#print axioms nuisance
end Barrier
