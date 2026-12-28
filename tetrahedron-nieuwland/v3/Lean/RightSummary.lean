import SharpRight
import RightCases
import LocalDefs

/-! Application of the right-hand secant bound to normalized edge data. -/
noncomputable section
namespace Tetra.Spike
open Real
set_option maxHeartbeats 2400000

private def residualMass (E : Edges) (m : ℝ) :=
  (M-m)+(1-E 0 3)+(1-E 1 3)+(1-E 2 3)+(E 0 2-m)+(E 1 2-m)

private theorem residual_zero {m : ℝ} {E : Edges}
    (d : LocalData E m) (h : m ≤ M) (he : residualMass E m ≤ 0) : atPeak E := by
  unfold residualMass at he
  refine ⟨Equiv.refl _,?_⟩
  change E 0 3 = 1 ∧ E 1 3 = 1 ∧ E 2 3 = 1 ∧ E 0 1 = M ∧ E 0 2 = M ∧ E 1 2 = M
  refine ⟨?_,?_,?_,?_,?_,?_⟩ <;>
    linarith only [he,h,d.base,d.side.1,d.other.1,d.u.2,d.v.2,d.w.2]

private theorem spoke_range {x : ℝ} (hx : 0.99 ≤ x ∧ x ≤ 1) :
    0 ≤ 1-x ∧ 1-x ≤ 0.01 := by
  constructor <;> linarith only [hx.1,hx.2]

theorem right_branch {m : ℝ} {E : Edges} (ge : Good E) (d : LocalData E m)
    (h : m ≤ M) : Attains E (√m) := by
  let a := M-m
  let y := E 0 2-m
  let z := E 1 2-m
  have ha : 0 ≤ a ∧ a ≤ 0.01 := by
    unfold a
    exact ⟨sub_nonneg.mpr h,by linarith only [d.range.1,(coarse M_root).2]⟩
  have hy : 0 ≤ y ∧ y ≤ 0.01 := by
    unfold y
    exact ⟨sub_nonneg.mpr d.side.1,by linarith only [d.side.2]⟩
  have hz : 0 ≤ z ∧ z ≤ 0.01 := by
    unfold z
    exact ⟨sub_nonneg.mpr d.other.1,by linarith only [d.other.2]⟩
  have lower : target (√m) ≤ SharpRight.scale M a := right_target M_root d.range.1 h
  have eq : M-a=m := by unfold a; ring
  have ey : E 0 2=M-a+y := by rw [eq]; unfold y; ring
  have ez : E 1 2=M-a+z := by rw [eq]; unfold z; ring
  have eb : E 0 1=M-a := d.base.trans eq.symm
  rcases d.long with x|x
  · have ok := SharpRight.caseA M_root.lo.le M_root.hi.le M_root.eq ha
      (spoke_range d.v) (spoke_range d.w) hy hz
    obtain ⟨S,fit,le,strict⟩ := SharpRight.fitsA ge x
      (show E 1 3=1-(1-E 1 3) by ring) (show E 2 3=1-(1-E 2 3) by ring)
      eb ey ez ok
    refine ⟨S,fit,lower.trans le,?_⟩
    intro ht
    apply residual_zero d h
    by_contra! more
    apply (not_lt.mpr (ht.trans lower))
    apply strict
    unfold residualMass at more
    linarith only [more,x]
  · have ok := SharpRight.caseB M_root.lo.le M_root.hi.le M_root.eq ha
      (spoke_range d.u) (spoke_range d.v) hy hz
    obtain ⟨S,fit,le,strict⟩ := SharpRight.fitsBC ge
      (show E 0 3=1-(1-E 0 3) by ring) (show E 1 3=1-(1-E 1 3) by ring) x
      eb ey ez ok
    refine ⟨S,fit,lower.trans le,?_⟩
    intro ht
    apply residual_zero d h
    by_contra! more
    apply (not_lt.mpr (ht.trans lower))
    apply strict
    unfold residualMass at more
    linarith only [more,x]

#print axioms right_branch
end Tetra.Spike
