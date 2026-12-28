import SharpNumber
noncomputable section
namespace Tetra.Spike
open Real
set_option maxHeartbeats 900000

/-- Squared altitude in units of the equator circumradius squared. -/
def heightSq : ℝ := 3/M-1
def cubic (H : ℝ) : ℝ := 4*H^3-36*H^2-12*H+1
def formula (H : ℝ) :=
  (2*√((H+1)/(4*H+1))-(2*√3-√6))/(1-√(3/(H+1)))

theorem height_interval : 9 < heightSq ∧ heightSq < 10 := by
  have m : 0 < M := by linarith [M_root.lo]
  change 9 < 3/M-1 ∧ 3/M-1 < 10
  rw [lt_sub_iff_add_lt,lt_div_iff₀ m,sub_lt_iff_lt_add,div_lt_iff₀ m]
  constructor <;> linarith [M_root.lo,M_root.hi]

theorem height_relation : 3/(heightSq+1) = M := by
  have m : M ≠ 0 := ne_of_gt (by linarith [M_root.lo])
  unfold heightSq
  field_simp
  ring

theorem height_cubic : cubic heightSq = 0 := by
  have one : heightSq+1 ≠ 0 := ne_of_gt (by linarith [height_interval.1])
  have h := M_root.eq
  rw [← height_relation] at h
  field_simp at h
  unfold cubic
  linarith only [h]

theorem height_unique (H : ℝ) (h : 9 < H) (e : cubic H=0) : H=heightSq := by
  have i : 9 < heightSq := height_interval.1
  have w : 0 < 4*(H^2+H*heightSq+heightSq^2)-36*(H+heightSq)-12 := by
    nlinarith only [h,i,sq_nonneg (H-heightSq),mul_pos (sub_pos.mpr h) (sub_pos.mpr i)]
  have p : (H-heightSq)*(4*(H^2+H*heightSq+heightSq^2)-36*(H+heightSq)-12)=0 := by
    have eq := height_cubic
    unfold cubic at eq e
    linarith only [eq,e]
  exact sub_eq_zero.mp ((mul_eq_zero.mp p).resolve_right w.ne')

theorem exact_formula : formula heightSq = C := by
  have h1 : 0 < heightSq+1 := by linarith [height_interval.1]
  have h2 : 0 < 4*heightSq+1 := by linarith [height_interval.1]
  have q : 2*√((heightSq+1)/(4*heightSq+1)) = scale M := by
    unfold scale
    rw [← height_relation]
    have he : 4/(4-3/(heightSq+1)) = 2^2*((heightSq+1)/(4*heightSq+1)) := by
      have hp : 0 < 4-3/(heightSq+1) := by rw [height_relation]; linarith [M_root.hi]
      rw [div_eq_iff hp.ne', ← mul_div_assoc, div_mul_eq_mul_div,
        eq_div_iff h2.ne']
      field_simp
      ring
    rw [he, Real.sqrt_mul (by norm_num : (0:ℝ) ≤ 2^2), Real.sqrt_sq (by norm_num : (0:ℝ) ≤ 2)]
  unfold formula
  rw [height_relation,q]
  rfl

theorem exists_unique_height : ∃! H : ℝ, 9 < H ∧ H < 10 ∧ cubic H = 0 :=
  ⟨heightSq,⟨height_interval.1,height_interval.2,height_cubic⟩,fun y hy => height_unique y hy.1 hy.2.2⟩

#print axioms exact_formula
#print axioms exists_unique_height
end Tetra.Spike
