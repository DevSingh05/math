import Mathlib.Analysis.Normed.Group.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.MetricSpace.Contracting
import Polarization

section SharpPart

/-! Exact response from the scaled estimates, including the fixed point. -/
open Set Metric
open scoped NNReal
noncomputable section
namespace VacuumRate.Sharp
variable {V W : Type*} [NormedAddCommGroup V]

theorem powers {a : ℕ} (ha : 40 ≤ a) {t : ℝ} (ht : 0 < t) (ht1 : t ≤ 1) :
    (t ^ (a-12))^2 / t = t ^ (2*a-25) ∧
    t ^ (2*a-25) ≤ t ^ (a-3) * t := by
  constructor
  · rw [← pow_mul,div_eq_iff ht.ne', ← pow_succ]
    congr 1
    omega
  · rw [← pow_succ]
    exact pow_le_pow_of_le_one ht.le ht1 (by omega)

theorem surject [CompleteSpace V] {E : V → V} {R : ℝ} (hR : 0 ≤ R)
    (hz : E 0 = 0) (hl : ∀ x ∈ closedBall (0:V) R, ∀ y ∈ closedBall (0:V) R,
      ‖E x - E y‖ ≤ (1/2 : ℝ) * ‖x-y‖)
    {v : V} (hv : ‖v‖ ≤ R/2) :
    ∃ x ∈ closedBall (0:V) R, x + E x = v := by
  let F := fun x => v - E x
  have h0 : (0:V) ∈ closedBall 0 R := mem_closedBall_self hR
  have hm : MapsTo F (closedBall 0 R) (closedBall 0 R) := by
    intro x hx
    have he := hl x hx 0 h0
    rw [hz, sub_zero, sub_zero] at he
    apply mem_closedBall_zero_iff.mpr
    exact (norm_sub_le _ _).trans (by linarith [mem_closedBall_zero_iff.mp hx])
  have hc : ContractingWith (1/2 : ℝ≥0) (hm.restrict F _ _) := by
    refine ⟨by norm_num, LipschitzWith.of_dist_le_mul fun x y => ?_⟩
    change dist (v - E x) (v - E y) ≤ _ * dist (x : V) (y : V)
    rw [dist_eq_norm,dist_eq_norm,sub_sub_sub_cancel_left,norm_sub_rev]
    simpa using hl x x.property y y.property
  obtain ⟨x,hx,hfix,_⟩ := ContractingWith.exists_fixedPoint' isClosed_closedBall.isComplete
    hm hc h0 (edist_ne_top _ _)
  exact ⟨x,hx,(sub_eq_iff_eq_add.mp (show v - E x = x from hfix)).symm⟩

theorem response [CompleteSpace V] (p : W → ℝ) (band : W → Prop)
    (L F : W → V) (J : V → W) {C r q ε : ℝ}
    (hc : 0 < C) (hr : 0 ≤ r) (hq : 0 < q) (hsmall : ε * C ≤ q / 2)
    (hband : ∀ x, band (J x)) (hzero : F (J 0) = 0)
    (hj : ∀ x, p (J x) ≤ C / q * ‖x‖) (hinv : ∀ x, L (J x) = x)
    (hl : ∀ x y, p (J x) ≤ r → p (J y) ≤ r →
      ‖(F (J x) - L (J x)) - (F (J y) - L (J y))‖ ≤ ε * (C / q * ‖x-y‖))
    (hu : ∀ w, p w ≤ r → ‖L w‖ ≤ C * q * r)
    (herr : ∀ w, p w ≤ r → ‖F w - L w‖ ≤ ε * r) :
    (∀ v, ‖v‖ ≤ (r * q / C) / 2 → ∃ w, band w ∧ p w ≤ r ∧ F w = v) ∧
    (∀ w, p w ≤ r → ‖F w‖ ≤ (C * q + ε) * r) := by
  have bound : ∀ x ∈ closedBall (0:V) (r*q/C), p (J x) ≤ r := by
    intro x hx
    apply (hj x).trans
    apply (mul_le_mul_of_nonneg_left (mem_closedBall_zero_iff.mp hx)
      (div_nonneg hc.le hq.le)).trans
    exact le_of_eq (by field_simp)
  constructor
  · intro v hv
    let E := fun x => F (J x) - L (J x)
    have he0 : E 0 = 0 := by simp [E,hzero,hinv]
    have hcon : ∀ x ∈ closedBall (0:V) (r*q/C), ∀ y ∈ closedBall (0:V) (r*q/C),
        ‖E x - E y‖ ≤ 1/2 * ‖x-y‖ := by
      intro x hx y hy
      apply (hl x y (bound x hx) (bound y hy)).trans
      rw [← mul_assoc, ← mul_div_assoc]
      apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
      exact (div_le_iff₀ hq).mpr (by linarith)
    obtain ⟨x,hx,heq⟩ := surject (by positivity) he0 hcon hv
    exact ⟨J x,hband x,bound x hx, by simpa [E,hinv] using heq⟩
  · intro w hw
    rw [add_mul]
    exact (norm_le_norm_sub_add (F w) (L w)).trans
      ((add_le_add (herr w hw) (hu w hw)).trans_eq (add_comm _ _))

#print axioms powers
#print axioms surject
#print axioms response
end VacuumRate.Sharp

end
end SharpPart

section AttainmentPart

/-! Combine the packet estimates with the nonlinear remainder. For q=t^(a-3)
the data budget r gives an attainable scaled ball of radius r q/(2C).
The parameter s stands for the positive square root of t. -/
noncomputable section
open VacuumRate.Polarization VacuumRate.Scaled

namespace VacuumRate.Attainment
variable {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]

theorem balls (F : W → V) (L : W →ₗ[ℝ] V) (Z : Fin 5 → W)
    (band : W → Prop) {s κ d C r q ε : ℝ}
    (hs : 0 < s) (hk : 0 < κ) (hd : κ ≤ d) (hd' : d ≤ 1)
    (hc : 0 < C) (hr : 0 ≤ r) (hq : 0 < q) (he : 0 ≤ ε)
    (hsmall : ε * C ≤ q / 2)
    (hband : ∀ x, band (combine Z x))
    (size : ∀ i, ‖Z i‖ ≤ κ^2 * (C/q) / 20)
    (cols : ∀ i, ‖scale s (L (Z i) - targets (κ*s) d i)‖ ≤ κ^2 / 20)
    (zero : F 0 = 0)
    (lin : ∀ w, ‖w‖ ≤ r → ‖scale s (L w)‖ ≤ C * q * r)
    (err : ∀ x y, ‖x‖ ≤ r → ‖y‖ ≤ r →
      ‖(scale s (F x) - scale s (L x)) - (scale s (F y) - scale s (L y))‖ ≤ ε * ‖x-y‖) :
    (∀ v : V, ‖v‖ ≤ (r * q / C) / 2 → ∃ w, band w ∧ ‖w‖ ≤ r ∧ scale s (F w) = v) ∧
    (∀ w, ‖w‖ ≤ r → ‖scale s (F w)‖ ≤ (C * q + ε) * r) := by
  obtain ⟨J,hJ⟩ := scaled_inverse hs hk hd hd' Z L cols
  let H := (combine Z).comp J
  have hj (x : V) : ‖H x‖ ≤ C/q * ‖x‖ := by
    apply le_of_mul_le_mul_left _ (sq_pos_of_pos hk)
    have h := (hJ x).2 _ size
    change κ^2 * ‖H x‖ ≤ _ at h
    exact h.trans_eq (by ring)
  apply Sharp.response (fun w : W => ‖w‖) band (fun w => scale s (L w))
    (fun w => scale s (F w)) H hc hr hq hsmall (fun x => hband (J x))
    (by simp [zero]) hj (fun x => (hJ x).1) _ lin
  · intro w hw
    have h := err w 0 hw (by simpa using hr)
    simp only [zero,map_zero,sub_zero] at h
    exact h.trans (mul_le_mul_of_nonneg_left hw he)
  · intro x y hx hy
    apply (err _ _ hx hy).trans
    apply mul_le_mul_of_nonneg_left _ he
    rw [← map_sub]
    exact hj _

#print axioms balls

/-- The scalar result for a ball sandwich. Both readings use the same
rotation at the base, including when evaluating the perturbed future. -/
theorem scalar {X : Type*} (F : X → V) (ok : X → Prop) {s x y z r R : ℝ}
    (hs : 0 < s) (ht : s^2 ≤ 1) (h : x^2 + y^2 + z^2 = 1)
    (hr : 0 ≤ r)
    (inner : ∀ v : V, ‖v‖ ≤ r → ∃ w, ok w ∧ scale s (F w) = v)
    (outer : ∀ w, ok w → ‖scale s (F w)‖ ≤ R) :
    let u : Axis := ![x,y,z]
    let val := fun w => dotProduct u ((tensor (F w)).mulVec u)
    (∃ w, ok w ∧ r * (x^2+y^2+s^2)/4 ≤ val w) ∧
    (∀ w, ok w → |val w| ≤ 5 * (x^2+y^2+s^2) * R) := by
  dsimp only
  obtain ⟨v,hv,he⟩ := dual_attained (dual s x y z)
  obtain ⟨lo,hi⟩ := dual_size ht h
  have hrv : ‖r • v‖ ≤ r := by
    rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg hr]
    exact mul_le_of_le_one_right hr hv
  obtain ⟨w,hw,hw'⟩ := inner _ hrv
  constructor
  · refine ⟨w,hw,?_⟩
    rw [scalar_formula hs,hw']
    have hm := mul_le_mul_of_nonneg_left lo hr
    rw [← he,Finset.mul_sum] at hm
    rw [← mul_div_assoc] at hm
    refine hm.trans_eq ?_
    apply Finset.sum_congr rfl
    intro i _
    simp only [Pi.smul_apply,smul_eq_mul]
    ring
  · intro a ha
    rw [scalar_formula hs]
    exact (dual_bound _ _).trans
      (mul_le_mul hi (outer _ ha) (norm_nonneg _) (by positivity))

#print axioms scalar
end VacuumRate.Attainment

end
end AttainmentPart
