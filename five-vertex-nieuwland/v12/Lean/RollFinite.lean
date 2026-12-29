import RollEvent

/-! A finite test over ordered pairs, with no trigonometric or
square-root operations in the test itself. -/
noncomputable section
namespace Five.Roll11
set_option maxHeartbeats 4400000
set_option maxRecDepth 28000

def ray (A : Fan) (r x y : ℝ) : Prop :=
  0 < x^2+y^2 ∧ ∀ i j k, charge A x y i j k ≤ 0 ∨
    charge A x y i j k ^ 2 ≤ r^2*(x^2+y^2)

def finiteTest (A : Fan) (r : ℝ) : Prop :=
  ∃ e i j, ray A r ((A e i).2-(A e j).2) ((A e j).1-(A e i).1)

lemma radial (A : Fan) (x y d : ℝ) (i j k : Vertex) :
    charge A (d*x) (d*y) i j k = d * charge A x y i j k := by
  simp only [charge,scale,mul_add]

lemma candidate {A : Fan} {r s t : ℝ} (u : s^2+t^2=1) (a : budget A r s t)
    {x y : ℝ} (ortho : x*t=y*s) (pos : 0 < s*x+t*y) : ray A r x y := by
  let d := s*x+t*y
  have hx : d*s=x := by unfold d;linear_combination x*u - t*ortho
  have hy : d*t=y := by unfold d;linear_combination y*u + s*ortho
  have n : x^2+y^2=d^2 := by
    rw [←hx,←hy,mul_pow,mul_pow,←mul_add,u,mul_one]
  refine ⟨n.symm ▸ sq_pos_of_pos pos,?_⟩
  intro i j k
  rcases le_or_gt (charge A x y i j k) 0 with h|h
  · exact Or.inl h
  right
  rw [n,←mul_pow]
  apply pow_le_pow_left₀ h.le _ 2
  rw [←hx,←hy,radial,mul_comm r]
  exact mul_le_mul_of_nonneg_left (a i j k) pos.le

theorem finite_iff {A : Fan} {r : ℝ} (pos : positive A) (hr : 0 ≤ r) :
    (∃ s t : ℝ, s^2+t^2=1 ∧ budget A r s t) ↔ finiteTest A r := by
  constructor
  · rintro ⟨p,q,h,g⟩
    obtain ⟨s,t,u,a,e,i,j,d,v⟩ := event pos hr h g
    let x := (A e i).2-(A e j).2
    let y := (A e j).1-(A e i).1
    have z : x*t=y*s := by unfold x y;unfold run at v;linarith only [v]
    rcases lt_trichotomy 0 (s*x+t*y) with k|k|k
    · exact ⟨e,i,j,candidate u a z k⟩
    · have nx : x=0 := by linear_combination -x*u - s*k + t*z
      have ny : y=0 := by linear_combination -y*u - t*k - s*z
      exact (d (Prod.ext (sub_eq_zero.mp ny).symm (sub_eq_zero.mp nx))).elim
    refine ⟨e,j,i,candidate u a ?_ ?_⟩
    · unfold x y at z;linarith only [z]
    unfold x y at k;linarith only [k]
  rintro ⟨e,i,j,g⟩
  let x := (A e i).2-(A e j).2
  let y := (A e j).1-(A e i).1
  let d := Real.sqrt (x^2+y^2)
  have hd : 0 < d := Real.sqrt_pos.mpr g.1
  have n : d^2=x^2+y^2 := Real.sq_sqrt g.1.le
  refine ⟨d⁻¹*x,d⁻¹*y,?_,?_⟩
  · rw [mul_pow,mul_pow,←mul_add,←n,inv_pow,inv_mul_cancel₀ (by positivity)]
  intro a b c
  rw [radial,inv_mul_le_iff₀ hd]
  rcases g.2 a b c with h|h
  · exact h.trans (mul_nonneg hd.le hr)
  apply le_of_sq_le_sq _ (mul_nonneg hd.le hr)
  rw [mul_pow,n,mul_comm]
  exact h

#print axioms finite_iff
end Five.Roll11
