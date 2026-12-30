import Mathlib.Tactic

/-! Entropy loss and inversion for Missing. The scalar hypotheses
correspond to the cover and probability bounds in the text. -/
namespace RowLoss
open Real

theorem overlap {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    (a+b)*min a b ≤ 2*a*b := by
  rcases le_total a b with h|h
  · rw [min_eq_left h]
    nlinarith
  · rw [min_eq_right h]
    nlinarith

theorem cover {v a t : ℝ} (hv : 0 ≤ v) (hv2 : v ≤ 2)
    (total : v/(8*16384) ≤ a) (union : a-(v/16384)^2 ≤ t) :
    v/(16*16384) ≤ t := by
  nlinarith

theorem common_mass {v t x : ℝ} (hv : 0 ≤ v)
    (ht : v/(16*16384) ≤ t) (hx : x ≤ 10*v/16384^2) : x ≤ t/8 := by
  linarith

theorem lower {t b D : ℝ} (ht : 0 ≤ t) (ht' : t ≤ 1)
    (hb : b ≤ t/8) (hd : -b - log (1-t+t*exp (-1)) ≤ D) :
    t/4 ≤ D := by
  have he : exp (-1) ≤ 1/2 := by
    rw [exp_neg,inv_eq_one_div]
    exact one_div_le_one_div_of_le (by norm_num) (by linarith [add_one_le_exp (1 : ℝ)])
  have hpos : 0 < 1-t+t*exp (-1) := by
    nlinarith [exp_pos (-1)]
  have := log_le_sub_one_of_pos hpos
  nlinarith

theorem compression {z v u : ℝ} (hz : 0 ≤ z) (hu : 0 ≤ u)
    (hv : 0 ≤ v) (h : v ≤ z*exp u) :
    log (1+v) ≤ z+u := by
  have h1 : 1+v ≤ (1+z)*exp u := by linarith [add_one_le_exp u]
  have e := log_le_log (show 0 < 1+v by linarith) h1
  rw [log_mul (by positivity) (by positivity),log_exp] at e
  linarith [log_le_sub_one_of_pos (by positivity : 0 < 1+z)]

theorem inverse {K D R c : ℝ} (hk : 0 < K) (hd : 0 ≤ D)
    (hr : 0 < R) (hc : 0 < c) (gain : c*log (R/K) ≤ K*D) :
    log (1+R*D) ≤ K*D+K*D/c := by
  have g := exp_le_exp.mpr ((le_div_iff₀' hc).mpr gain)
  rw [exp_log (by positivity)] at g
  refine compression (by positivity) (by positivity) (by positivity) ?_
  have e := (div_le_iff₀ hk).mp g
  nlinarith [mul_le_mul_of_nonneg_right e hd]

theorem small_range {K D R a : ℝ} (hd : 0 ≤ D) (hr : 0 ≤ R)
    (h : R ≤ a*K) : log (1+R*D) ≤ a*K*D := by
  linarith [mul_le_mul_of_nonneg_right h hd,
    log_le_sub_one_of_pos (by positivity : 0 < 1+R*D)]

#print axioms overlap
#print axioms cover
#print axioms common_mass
#print axioms lower
#print axioms compression
#print axioms inverse
#print axioms small_range
end RowLoss
