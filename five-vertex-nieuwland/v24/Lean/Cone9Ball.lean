import GlobalAttempt

/-! An explicit inscribed ball at every positive axial parameter. The polar
distance is one. The equatorial circumradius is 1/(sqrt(2) t). -/
noncomputable section
namespace Five.Cone9
open Tetra FourVertex Real Cells Metric
set_option maxHeartbeats 3000000
set_option maxRecDepth 16000

def center (t : ℝ) : Solid := geom (Trap.chartR (1/(√2*t)))
def mid : Space := !₂[1/2,0,0]
def radius (t : ℝ) : ℝ := 1 / (2*√(1+2*t^2))

theorem rad_pos (t : ℝ) : 0 < radius t := by unfold radius; positivity

private theorem weights_bound {b x y z : ℝ}
    (e : 4*(1+b^2)*(x^2+y^2+z^2) ≤ 1) :
    0 ≤ 1-2*|x|+2*(b*y) ∧ 0 ≤ 1-2*|x|-(b*y)+√3*(b*z) ∧
    0 ≤ 1-2*|x|-(b*y)-√3*(b*z) := by
  have hi : |x| ≤ 1/2 := by
    apply le_of_sq_le_sq _ (by norm_num)
    rw [sq_abs]
    linarith only [e,sq_nonneg y,sq_nonneg z,mul_nonneg (sq_nonneg b)
      (show 0 ≤ x^2+y^2+z^2 by positivity)]
  let a := 1-2*|x|
  have p : 0 ≤ a := by unfold a;linarith only [hi]
  have k : 4*((b*y)^2+(b*z)^2) ≤ a^2 := by
    apply (mul_le_mul_iff_right₀ (by positivity : 0 < 1+b^2)).mp
    have e' : 4*(1+b^2)*(|x|^2+y^2+z^2) ≤ 1 := by rwa [sq_abs]
    unfold a
    linarith only [sq_nonneg (2*(1+b^2)*|x|-1),
      mul_le_mul_of_nonneg_left e' (sq_nonneg b)]
  have base : -(2*(b*y)) ≤ a := le_of_sq_le_sq
    (by linarith only [k,sq_nonneg (b*z)]) p
  have both (j : ℝ) (hj : j^2 = 3) : b*y+j*(b*z) ≤ a := by
    apply le_of_sq_le_sq _ p
    linarith only [k,sq_nonneg (j*(b*y)-b*z),
      congrArg (fun α : ℝ => α*((b*y)^2+(b*z)^2)) hj]
  have plus := both (√3) (sq_sqrt (by norm_num))
  have neg := both (-√3) (by rw [neg_sq,sq_sqrt (by norm_num : (0:ℝ) ≤ 3)])
  unfold a at base plus neg
  split_ands <;> linarith only [base,plus,neg]

theorem inscribed {t : ℝ} (pt : 0 < t) :
    closedBall mid (radius t) ⊆ hull (center t) := by
  intro v hv
  let x := v 0-1/2
  let b := √2*t
  let u := b*v 1
  let w := b*v 2
  have e : 4*(1+b^2)*(x^2+(v 1)^2+(v 2)^2) ≤ 1 := by
    have h := pow_le_pow_left₀ dist_nonneg (mem_closedBall.mp hv) 2
    rw [EuclideanSpace.dist_sq_eq,Fin.sum_univ_three] at h
    norm_num [Real.dist_eq,sq_abs,mid,radius,div_pow,mul_pow,Real.sq_sqrt (show 0 ≤ 1+2*t^2 by positivity)] at h
    rw [show b^2 = 2*t^2 by rw [show b=√2*t by rfl,mul_pow,Real.sq_sqrt (by norm_num : (0:ℝ)≤2)]]
    unfold x
    rw [mul_comm]
    rw [show (1+2*t^2)⁻¹*(1/4) = 1/(4*(1+2*t^2)) by field_simp] at h
    exact (le_div_iff₀ (by positivity : 0 < 4*(1+2*t^2))).mp h
  obtain ⟨hi,hj,hk⟩ := weights_bound e
  let a : Vertex → ℝ := ![|x|-x, |x|+x, (1-2*|x|+2*u)/3,
    (1-2*|x|-u+√3*w)/3, (1-2*|x|-u-√3*w)/3]
  have sum : ∑ i, a i = 1 := by simp only [Fin.sum_univ_five,a];norm_num;ring
  have nneg : ∀ i ∈ Finset.univ, 0 ≤ a i := by
    intro i _
    fin_cases i
    · exact sub_nonneg.mpr (le_abs_self x)
    · change 0 ≤ |x|+x
      linarith only [neg_le_abs x]
    · exact div_nonneg hi (by norm_num)
    · exact div_nonneg hj (by norm_num)
    · exact div_nonneg hk (by norm_num)
  have eq : ∑ i, a i • center t i = v := by
    ext k
    fin_cases k
    · norm_num [Fin.sum_univ_five,center,Trap.chartR,geom,data,a,x]
      ring
    · norm_num [Fin.sum_univ_five,center,Trap.chartR,geom,data,a,u,b]
      field_simp
      ring
    · norm_num [Fin.sum_univ_five,center,Trap.chartR,geom,data,a,w,b]
      field_simp
      ring_nf
      norm_num
      ring
  rw [←eq]
  exact (convex_convexHull ℝ _).sum_mem nneg sum fun i _ => subset_convexHull _ _ (Set.mem_range_self i)

#print axioms inscribed
end Five.Cone9
