import Broad13Width

noncomputable section
namespace Five.Broad13
open Tetra FourVertex Tetra.Expansion Real Rod
open scoped RealInnerProductSpace
set_option maxHeartbeats 4500000
set_option maxRecDepth 26000

def spread (P : Solid) (n : Space) (w : ℝ) :=
  ∀ i j, ⟪n,P i⟫-⟪n,P j⟫ ≤ w

lemma turn (n : Space) (un : ⟪n,n⟫=1) : ∃ p q : ℝ, p^2+q^2=1 ∧
    Ortho2 (!₂[0,p,q] : Space) n := by
  by_cases h : n 1^2+n 2^2=0
  · refine ⟨1,0,by norm_num,?_⟩
    have g : n 1=0 := by nlinarith only [h,sq_nonneg (n 2)]
    exact ⟨by simp only [Five.triple];norm_num,un,by rw [Shadow9.dot]; simp [g]⟩
  let d := √(n 1^2+n 2^2)
  have hd : 0<d := Real.sqrt_pos.mpr (lt_of_le_of_ne (by positivity) (Ne.symm h))
  have u : (n 2/d)^2+(-n 1/d)^2=1 := by
    rw [div_pow,div_pow,neg_sq,←add_div,div_eq_iff (by positivity),one_mul]
    rw [show d^2=n 1^2+n 2^2 from Real.sq_sqrt (by positivity),add_comm]
  refine ⟨_,_,u,?_,un,?_⟩
  · simp only [Five.triple];linarith only [u]
  rw [Shadow9.dot]
  simp
  ring

lemma transversal {X Y Z : Data} {n : Space}
    (h : 0<Y 2) (unit : ⟪n,n⟫=1) (disk : ∀ i, Y i^2+Z i^2 ≤ (Y 2)^2) :
    ∃ c : Space, Ortho2 c n ∧ spread (Flat.geom X Y Z) c (2*Y 2) := by
  obtain ⟨p,q,t,g⟩ := turn n unit
  refine ⟨_,g,?_⟩
  have r (i) : |p*Y i+q*Z i| ≤ Y 2 := by
    apply le_of_sq_le_sq _ h.le
    rw [sq_abs]
    linarith only [disk i,congrArg (fun z => z*(Y i^2+Z i^2)) t,sq_nonneg (p*Z i-q*Y i)]
  intro i j
  simp only [Flat.geom,Five.triple]
  linarith only [abs_le.mp (r i),abs_le.mp (r j)]

theorem planar_axis {P : Solid} {n c : Space} (m : Ortho2 c n)
    (diam : ∀ i j, dist (P i) (P j) ≤ 1) :
    ∃ w : Space, Ortho2 w n ∧ spread P w 0.9510566 := by
  obtain ⟨E,z,u⟩ := Tetra.Expansion.extend m
  let A : Data := fun i => ⟪E 0,P i⟫
  let B : Data := fun i => ⟪E 2,P i⟫
  have disk (i j) : (A i-A j)^2+(B i-B j)^2 ≤ 1 := by
    have k := pow_le_pow_left₀ dist_nonneg (diam i j) 2
    rw [dist_eq_norm,←E.sum_sq_inner_right,Fin.sum_univ_three] at k
    have s := sq_nonneg ⟪E 1,P i-P j⟫
    simp only [inner_sub_right] at k s
    unfold A B
    linarith only [k,s]
  obtain ⟨p,q,t,l⟩ := planar A B disk
  refine ⟨p • E 0 + q • E 2,⟨?_,m.2.1,?_⟩,?_⟩
  · simp only [inner_add_left,inner_add_right,real_inner_smul_left,real_inner_smul_right,E.inner_eq_ite]
    norm_num;linarith only [t]
  · rw [←u]
    simp [inner_add_left,real_inner_smul_left,E.inner_eq_ite]
  intro i j
  simp only [inner_add_left,real_inner_smul_left]
  exact l i j

theorem narrow {X Y Z : Data} {n : Space}
    (m : Meter.Standard X Y Z) (h : 0<Y 2) (unit : ⟪n,n⟫=1) :
    ∃ c : Space, Ortho2 c n ∧ spread (Flat.geom X Y Z) c (min (2*Y 2) 0.9510566) := by
  obtain ⟨_,_,_,_,_,_,_,_,disk,diam⟩ := m
  obtain ⟨c,g,w⟩ := transversal (X:=X) h unit disk
  rcases le_total (2*Y 2) 0.9510566 with e|e
  · rw [min_eq_left e];exact ⟨_,g,w⟩
  rw [min_eq_right e]
  apply planar_axis g
  intro i j
  apply le_of_sq_le_sq _ zero_le_one
  rw [EuclideanSpace.dist_sq_eq,Fin.sum_univ_three,one_pow]
  simp only [Real.dist_eq,sq_abs,Flat.geom]
  exact diam i j

#print axioms narrow
end Five.Broad13
