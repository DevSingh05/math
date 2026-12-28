import TrapDefs

/-! Reserve 4/5 of the barycentric mass for the equator and use the
two remaining weights to match the longitudinal coordinate. -/
noncomputable section
namespace Five.Trap
open Tetra FourVertex Real Cells
set_option maxHeartbeats 2000000
set_option maxRecDepth 12000

theorem reserve {r : ℝ} (hr : 0.44 ≤ r) :
    Metric.closedBall (!₂[1/2,0,0] : Space) (1/10:ℝ) ⊆ hull (geom (chartR r)) := by
  intro x hx
  let c : Space := !₂[1/2,0,0]
  have small (i : Fin 3) : |x i - c i| ≤ 1/10 := by
    have h := (show Space from x-c).norm_apply_le i
    rw [Real.norm_eq_abs] at h
    rw [Metric.mem_closedBall,dist_eq_norm] at hx
    exact h.trans hx
  have a : |x 0-1/2| ≤ 1/10 := small 0
  have b : |x 1| ≤ 1/10 := by simpa [c] using small 1
  have d : |x 2| ≤ 1/10 := by simpa [c] using small 2
  let s := √3*r/2
  have hs : (1:ℝ)/3 ≤ s := by
    have g : 1.7 ≤ √3 := Real.le_sqrt_of_sq_le (by norm_num)
    unfold s;nlinarith
  let u := x 1/r
  let v := x 2/s
  have p : 0 < r := by linarith
  have q : 0 < s := by linarith
  have i : |u| ≤ 1/4 := by
    unfold u
    rw [abs_div,abs_of_pos p,div_le_iff₀ p];linarith
  have j : |v| ≤ 3/10 := by
    unfold v
    rw [abs_div,abs_of_pos q,div_le_iff₀ q];linarith
  let w : Vertex → ℝ := ![3/5-x 0,x 0-2/5,(4/5+2*u)/3,(4/5-u)/3+v/2,(4/5-u)/3-v/2]
  have total : ∑ n, w n = 1 := by
    simp [w,Fin.sum_univ_five];ring
  have nn (n : Vertex) (_ : n ∈ Finset.univ) : 0 ≤ w n := by
    fin_cases n <;> norm_num [w] <;> linarith only [abs_le.mp a,abs_le.mp i,abs_le.mp j]
  have eq : (∑ n, w n • geom (chartR r) n) = x := by
    have uy : u*r=x 1 := div_mul_cancel₀ _ p.ne'
    have vz : v*s=x 2 := div_mul_cancel₀ _ q.ne'
    unfold s at vz
    ext k
    fin_cases k <;> norm_num [w,geom,data,chartR,Fin.sum_univ_five] <;> linarith only [uy,vz]
  rw [←eq]
  exact (convex_convexHull ℝ _).sum_mem nn total fun n _ => subset_convexHull _ _ (Set.mem_range_self n)

theorem ball : Metric.closedBall (!₂[1/2,0,0] : Space) (1/10:ℝ) ⊆ hull model := reserve rb.1
theorem ball_widened : Metric.closedBall (!₂[1/2,0,0] : Space) (1/10:ℝ) ⊆ hull widened :=
  reserve wb.1

#print axioms ball
#print axioms ball_widened
end Five.Trap
