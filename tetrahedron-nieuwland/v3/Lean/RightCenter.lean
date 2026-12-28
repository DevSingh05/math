import SharpRightDefs
import Mathlib.Tactic.Positivity

/-! Exact contact at the equilateral-base spike. -/
noncomputable section
namespace SharpRight
open Real
set_option maxHeartbeats 2000000

/-- The defining cubic makes the upper spoke touch the target edge for
each of the three choices of the ordering at the center. -/
theorem center_zero {M : ℝ} (lo : 0.29072 ≤ M) (hi : M ≤ 0.29073)
    (root : M*(4-M)^2 = 4) :
    (Data.mk 1 1 1 M M M 1 M).Y (√((scale M 0)^2*1-1)) = 0 := by
  let d : Data := ⟨1,1,1,M,M,M,1,M⟩
  let P := (2-M)/2
  have m0 : 0 < M := by linarith
  have r0 : 0 < 4-M := by linarith
  have l2 : d.L^2 = M*(4-M)/4 := by
    have e : d.L = √(M*(4-M)/4) := by
      simp only [d,Data.L]
      congr 1
      ring
    rw [e,Real.sq_sqrt (by positivity)]
  have j : d.J = √(M*(4-M)) := by
    simp [d,Data.J]
    congr 1
    ring
  have j0 : 0 < d.J := by rw [j]; positivity
  have j2 : d.J^2 = M*(4-M) := by rw [j,Real.sq_sqrt (by positivity)]
  have jl : d.J = 2*d.L := by
    have l0 : 0 ≤ d.L := Real.sqrt_nonneg _
    nlinarith only [l0,j0,l2,j2]
  have sc : scale M 0 = d.J := by
    have eq : 4/(4-M) = M*(4-M) := (div_eq_iff r0.ne').mpr (by linarith only [root])
    rw [scale,zero_div,add_zero,j,eq]
  have w : √((scale M 0)^2*1-1) = M/d.J := by
    have equal : (scale M 0)^2*1-1=(M/d.J)^2 := by
      rw [sc,div_pow,j2]
      field_simp
      linarith only [root]
    rw [equal,Real.sqrt_sq (by positivity)]
  have wn : √(1+(M/d.J)^2) = d.J := by
    rw [← w,Real.sq_sqrt (by rw [sc,j2]; nlinarith),mul_one,add_sub_cancel,
        Real.sqrt_sq (by rw [sc]; exact j0.le),sc]
  have p : d.P = P := by norm_num [d,Data.P,P]
  have b : d.B = 2*P := by unfold P d Data.B; dsimp; ring
  have q : d.Q = M*P/d.J := by
    have l0 : 0 < d.L := by linarith only [jl,j0]
    rw [jl]
    change ((M+M-M)/2-((1-1+M)/2)*((1-1+M)/2)/1)/d.L = M*P/(2*d.L)
    unfold P
    field_simp
    ring
  have q2 : d.Q^2 = M*P^2/(4-M) := by
    rw [q,div_pow,j2]
    field_simp
  have z : d.Z = (2-M)/(4-M) := by
    have rad : M-(M/2)^2-d.Q^2 = M*(3-M)/(4-M) := by
      rw [q2]
      unfold P
      field_simp
      ring
    have eq : M*(3-M)/(4-M) = ((2-M)/(4-M))^2 := by
      field_simp
      linarith only [root]
    change √(M - ((1-1+M)/2)^2/1 - d.Q^2) = (2-M)/(4-M)
    rw [sub_self,zero_add,div_one,rad,eq,Real.sqrt_sq (div_nonneg (by linarith) r0.le)]
  have qw : d.Q*(M/d.J) = M*P/(4-M) := by
    rw [q,div_mul_div_comm,← sq,j2]
    field_simp
  change d.Y _ = 0
  rw [w,Data.Y,p,qw,z,b,wn]
  field_simp
  ring

#print axioms center_zero
end SharpRight
