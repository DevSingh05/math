import Need26Points
/-! The centered sample controls a maximum, while the three outer
samples control a sum in the very same projection directions. -/
noncomputable section
namespace Five.Need26
open Tetra FourVertex Tetra.Expansion Real Oblique14
open scoped RealInnerProductSpace
set_option maxHeartbeats 7300000
set_option maxRecDepth 30000
variable {h ε s : ℝ} {A B C D u v : Space}

lemma outer_host (p : 0<h) (le : 0<ε) (he : ε<1) (e : u 0=0)
    (k : Fin 3) (i j : Vertex) :
    ⟪u,outer h ε k i⟫-⟪u,outer h ε k j⟫ ≤ h*(|u 1|+|u 2|) := by
  have r := mul_pos le p
  have t := mul_lt_of_lt_one_left p he
  have b : 0 ≤ (J h ε k).2 ∧ (J h ε k).2≤h := by
    fin_cases k <;> norm_num [J,equator,middle] <;> constructor <;> linarith only [p,r,t]
  let P := outer h ε k
  have box (i : Vertex) :
      (0 ≤ P i 1 ∧ P i 1≤h) ∧ (-ε*h≤P i 2 ∧ P i 2≤(1-ε)*h) := by
    fin_cases i <;> norm_num [P,outer,point,family]
    all_goals split_ands <;> linarith only [p,b,r,t]
  have a : |P i 1-P j 1|≤h := by
    rw [abs_le]; constructor <;> linarith only [box i,box j]
  have c : |P i 2-P j 2|≤h := by
    rw [abs_le]; constructor <;> linarith only [box i,box j]
  change ⟪u,P i⟫-⟪u,P j⟫ ≤ _
  rw [Shadow9.dot,Shadow9.dot,e,zero_mul,zero_mul,zero_add,zero_add,
    add_sub_add_comm,←mul_sub,←mul_sub]
  refine (le_trans (le_abs_self _) (abs_add_le _ _)).trans ?_
  rw [abs_mul,abs_mul]
  linarith only [mul_le_mul_of_nonneg_left a (abs_nonneg (u 1)),
    mul_le_mul_of_nonneg_left c (abs_nonneg (u 2))]

lemma outer_moving (p : 0<h) (k : h^2≤3/4) (le : 0<ε) (he : ε<1) (v : Space) :
    ∃ i : Fin 3, ∃ j l : Vertex, (1-ε)*h*(flat v+|v 2|) ≤
      ⟪v,outer h ε i j⟫-⟪v,outer h ε i l⟫ := by
  obtain ⟨i,j,z,b,t⟩ := horizontal p k v
  have d := mul_le_mul_of_nonneg_left z (sub_nonneg.mpr he.le)
  rcases le_total 0 (v 2) with u|u
  · refine ⟨i,4,mark j,?_⟩
    rw [abs_of_nonneg u,top,outer,base]
    linarith only [d,mul_le_mul_of_nonneg_left b le.le]
  refine ⟨j,mark i,4,?_⟩
  rw [abs_of_nonpos u,top,outer,base]
  linarith only [d,mul_le_mul_of_nonneg_left t le.le]

lemma center_moving (p : 0<h) (k : h^2≤3/4) (v : Space) :
    ∃ i j : Vertex, h*max (flat v) |v 2| ≤ ⟪v,center h i⟫-⟪v,center h j⟫ := by
  rcases le_total |v 2| (flat v) with t|t
  · obtain ⟨i,j,l,_,_⟩ := horizontal p k v
    refine ⟨mark i,mark j,?_⟩
    rw [max_eq_left t,center,base,base]
    exact l
  rw [max_eq_right t]
  rcases le_total 0 (v 2) with u|u
  · exact ⟨4,3,by rw [center,level,abs_of_nonneg u]⟩
  refine ⟨3,4,?_⟩
  rw [center,abs_of_nonpos u]
  linarith only [level v h (middle h) (1/2)]

#print axioms outer_host
#print axioms center_moving
#print axioms outer_moving
end Five.Need26
