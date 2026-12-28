import SharpRightDefs
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Tactic.FunProp

/-! A zero of the contact expression gives the parameter used for the
tilt. To bound the two barycentric coordinates only endpoint values are
needed. -/
noncomputable section
namespace SharpRight
open Real

set_option maxHeartbeats 1500000

theorem good_of_signs {s w r : ℝ} {strict : Prop} {d : Data}
    (ht : 0 < d.t) (hl : 0 < d.L) (hz : 0 < d.Z) (hj : 0 < d.J) (hs : 0 < s)
    (hw : 0 ≤ w) (wr : w ≤ r) (scaleW : s^2*d.t ≤ 1+w^2)
    (lo : 0 ≤ d.Y w) (strong : strict → 0 < d.Y w) (hi : d.Y r ≤ 0)
    (a0 : 0 ≤ d.alpha r) (a1 : d.alpha w ≤ 1) (b1 : d.beta r ≤ 1) :
    Good s d strict := by
  have cont : Continuous d.Y := by unfold Data.Y; fun_prop
  obtain ⟨W,bounds,zero⟩ := intermediate_value_Icc' wr cont.continuousOn
    (show (0 : ℝ) ∈ Set.Icc (d.Y r) (d.Y w) from ⟨hi,lo⟩)
  have wW := bounds.1
  have Wr := bounds.2
  have W0 := hw.trans wW
  have rt : 0 < √d.t := Real.sqrt_pos_of_pos ht
  have m : ∀ {u v : ℝ}, u ≤ v → d.alpha v ≤ d.alpha u := by
    intro u v uv
    exact sub_le_sub_left (div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_right uv hl.le) rt.le) _
  refine ⟨ht,hl,hz,hj,hs,W,W0,a0.trans (m Wr),(m wW).trans a1,?_,?_,zero,?_,?_⟩
  · unfold Data.beta
    positivity
  · refine le_trans ?_ b1
    apply div_le_div_of_nonneg_right _ (by positivity)
    exact mul_le_mul_of_nonneg_left
      (Real.sqrt_le_sqrt (by nlinarith only [W0,Wr])) (by positivity)
  · exact le_trans scaleW (by nlinarith only [hw,wW])
  · intro h
    have lt : w < W := lt_of_le_of_ne wW (by
      intro same
      have pos := strong h
      rw [same,zero] at pos
      exact (lt_irrefl _) pos)
    exact lt_of_le_of_lt scaleW (by nlinarith only [hw,lt])

#print axioms good_of_signs
end SharpRight
