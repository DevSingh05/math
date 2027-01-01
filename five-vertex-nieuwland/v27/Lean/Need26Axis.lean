import Need26Cell
/-! The minimax threshold is one, even if the pair can be chosen
separately for each four-point sample of the parameter domain.
One centered crossing already forces the moving poles apart. -/
noncomputable section
namespace Five.Need26
open Tetra FourVertex Tetra.Expansion Real
open scoped RealInnerProductSpace
set_option maxHeartbeats 5500000
set_option maxRecDepth 33000
variable {h s : ℝ} {A B C D : Space}

theorem unit_fit (P : Solid) (A B : Space) : fits P A B A B 1 := by
  refine ⟨0,?_⟩
  intro i
  rw [one_smul,add_zero]
  exact subset_convexHull ℝ _ (Set.mem_range_self i)

theorem minimax (p : 0<h) (k : h^2≤3/4) :
    IsGreatest {s | ∀ ε : ℝ, 0<ε → ε<1 → fixed h ε s} 1 := by
  constructor
  · intro ε _ _
    have o := (Weights24.frames 1).1
    exact ⟨_,_,_,_,o,o,unit_fit _ _ _,fun _ => unit_fit _ _ _⟩
  intro s f
  by_contra! u
  obtain ⟨ε,e,l,bad⟩ := obstruction p k u
  exact bad (f ε e l)

lemma axis_le (n : Plane) (q : Center23.unit n) (C D : Space) :
    ((axis C D n) 2)^2 ≤ (C 2)^2+(D 2)^2 := by
  have e := congrArg (fun a => a*((C 2)^2+(D 2)^2)) q
  simp only [axis,PiLp.add_apply,PiLp.smul_apply,smul_eq_mul]
  linarith only [e,sq_nonneg (n.2*C 2-n.1*D 2)]

theorem moving_axis (p : 0<h) (k : h^2≤3/4) (ps : 0<s)
    (ab : Ortho2 A B) (cd : Ortho2 C D) (g : fits (center h) A B C D s) :
    s^2-1 ≤ s^2*((C 2)^2+(D 2)^2) := by
  obtain ⟨n,unit,b⟩ := Center23.perp (A 0) (B 0)
  let u := axis A B n
  let v := axis C D n
  have z : u 0=0 := by simpa [u,axis] using b
  have top : max |u 1| |u 2| ≤ 1 := by
    have a : ⟪u,u⟫=1 := Center23.normal ab unit
    rw [Shadow9.dot,z] at a
    apply max_le <;> apply le_of_sq_le_sq _ zero_le_one <;> rw [sq_abs] <;>
      linarith only [a,sq_nonneg (u 1),sq_nonneg (u 2)]
  have ortho : flat v^2+(v 2)^2=1 := by
    have a : ⟪v,v⟫=1 := Center23.normal cd unit
    rw [Shadow9.dot] at a
    rw [flat,Real.sq_sqrt (by positivity)];linarith only [a]
  obtain ⟨i,j,e,_,_⟩ := horizontal p k v
  have l := test g n (center_host p z) (mark i) (mark j)
  change s*(⟪v,center h (mark i)⟫-⟪v,center h (mark j)⟫) ≤ h*max |u 1| |u 2| at l
  rw [center,base,base] at l
  have bound : s*flat v≤1 := by
    apply le_of_mul_le_mul_left _ p
    linarith only [l,mul_le_mul_of_nonneg_left e ps.le,mul_le_mul_of_nonneg_left top p.le]
  have middle : (v 2)^2 ≤ (C 2)^2+(D 2)^2 := axis_le n unit C D
  linarith only [congrArg (fun a => s^2*a) ortho,
    mul_le_mul_of_nonneg_left middle (sq_nonneg s),
    pow_le_pow_left₀ (show 0≤s*flat v by unfold flat;positivity) bound 2]

theorem separation (p : 0<h) (k : h^2≤3/4) (ps : 0<s)
    (ab : Ortho2 A B) (cd : Ortho2 C D) (g : fits (center h) A B C D s) :
    h^2*(s^2-1) ≤ s^2*Add18.sq C D (center h 4-center h 3) := by
  have e (u : Space) : ⟪u,center h 4-center h 3⟫=h*u 2 := by
    rw [inner_sub_right,center,level]
  rw [Add18.sq,e,e]
  linarith only [mul_le_mul_of_nonneg_left (moving_axis p k ps ab cd g) (sq_nonneg h)]

theorem tilted (ps : 1.0072≤s)
    (ab : Ortho2 A B) (cd : Ortho2 C D) (g : fits (center (433/500)) A B C D s) :
    0.103^2 < Add18.sq C D (center (433/500) 4-center (433/500) 3) := by
  have j : 0<s := by linarith
  have z := separation (by norm_num) (by norm_num) j ab cd g
  apply lt_of_mul_lt_mul_left _ (sq_nonneg s)
  linarith only [z,pow_le_pow_left₀ (by norm_num) ps 2]

#print axioms minimax
#print axioms separation
#print axioms tilted
end Five.Need26
