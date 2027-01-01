import Mathlib.Topology.MetricSpace.Contracting
import Mathlib.Analysis.Normed.Group.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Exact response from the scaled estimates, including the fixed point. -/
open Set Metric
open scoped NNReal
noncomputable section
namespace Weyl.Sharp
variable {V W : Type*} [NormedAddCommGroup V]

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

#print axioms surject
#print axioms response
end Weyl.Sharp
