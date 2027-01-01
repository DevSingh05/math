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

#print axioms surject
end Weyl.Sharp
