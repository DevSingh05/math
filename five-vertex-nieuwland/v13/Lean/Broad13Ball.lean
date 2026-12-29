import Broad13Slab
import Mathlib.Analysis.InnerProductSpace.Dual

noncomputable section
namespace Five.Broad13
open Tetra Metric Real Rod
open scoped RealInnerProductSpace
set_option maxHeartbeats 3800000

theorem support_ball {P : Solid} (h : thick P 0.0086) {w : Data}
    (sum : ∑ i,w i=1) {d : ℝ} (pd : 0<d) (lo : ∀ i, 117*d ≤ w i) :
    closedBall (∑ i,w i • P i) d ⊆ hull P := by
  intro y hy
  by_contra bad
  obtain ⟨f,t,u,v⟩ := geometric_hahn_banach_closed_point
    (convex_convexHull ℝ (Set.range P)) ((Set.finite_range P).isCompact_convexHull ℝ).isClosed bad
  have host (i) := u _ (subset_convexHull ℝ _ (Set.mem_range_self (f:=P) i))
  have nf : f ≠ 0 := by
    intro eq
    have r := host 0
    rw [eq] at v r
    exact (lt_asymm v r)
  have pos := norm_pos_iff.mpr nf
  let n := (InnerProductSpace.toDual ℝ Space).symm f
  have norm : ‖n‖=‖f‖ := by simp [n]
  have eval (x : Space) : ⟪n,x⟫=f x := by
    change InnerProductSpace.toDual ℝ Space n x=_
    simp [n]
  have unit : ⟪‖f‖⁻¹ • n,‖f‖⁻¹ • n⟫=1 := by
    rw [real_inner_self_eq_norm_sq,norm_smul,Real.norm_eq_abs,abs_of_pos (by positivity),
      norm,inv_mul_cancel₀ pos.ne',one_pow]
  obtain ⟨a,b,e⟩ := h _ unit
  rw [real_inner_smul_left,real_inner_smul_left,eval,eval,←mul_sub,lt_inv_mul_iff₀ pos] at e
  have le : d*‖f‖ ≤ w b*(t-f (P b)) := by
    have q : ‖f‖*0.0086 ≤ t-f (P b) := by linarith only [e,host a]
    have r := mul_le_mul (lo b) q (by positivity) (by linarith only [lo b,pd])
    linarith only [r,mul_pos pd pos]
  have m := Finset.single_le_sum (s:=Finset.univ) (f:=fun i => w i*(t-f (P i)))
    (fun i _ => mul_nonneg (show 0≤w i by linarith only [pd,lo i]) (sub_nonneg.mpr (host i).le))
    (Finset.mem_univ b)
  have g := le.trans m
  simp only [mul_sub,Finset.sum_sub_distrib,←Finset.sum_mul,sum,one_mul] at g
  have s := (f.le_opNorm (y-∑ i,w i • P i)).trans
    (mul_le_mul_of_nonneg_left (show ‖y-∑ i,w i • P i‖ ≤ d from by
      rwa [←dist_eq_norm,←mem_closedBall]) pos.le)
  rw [Real.norm_eq_abs] at s
  have k := (abs_le.mp s).2
  simp only [map_sub,map_sum,map_smul,smul_eq_mul] at k
  linarith only [v,k,g]
#print axioms support_ball
end Five.Broad13
