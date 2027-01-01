import Apart20
/-! Rotate the moving frame inside an open set of strict fits.
A single choice separates all distinct moving vertices at once. -/
noncomputable section
namespace Five.Lift20
open Tetra FourVertex Tetra.Expansion Real Metric
open scoped RealInnerProductSpace
set_option maxHeartbeats 5800000
set_option maxRecDepth 38000

lemma turn_one {U : Set (Space × Space)} (o : IsOpen U) {c d X : Space}
    (h : Ortho2 c d) (u : (c,d)∈U) (ne : X≠0) :
    ∃ a b, Ortho2 a b ∧ (a,b)∈U ∧ 0<Add18.sq a b X := by
  by_cases k : 0<Add18.sq c d X
  · exact ⟨c,d,h,u,k⟩
  obtain ⟨E,g,j⟩ := Tetra.Expansion.extend h
  have l : ⟪c,X⟫=0 := by
    unfold Add18.sq at k
    apply sq_eq_zero_iff.mp
    linarith only [k,sq_nonneg ⟪d,X⟫,sq_nonneg ⟪c,X⟫]
  have p : ⟪E 2,X⟫≠0 := by
    have m := sq_pos_of_pos (norm_pos_iff.mpr ne)
    rw [← E.sum_sq_inner_right X,Fin.sum_univ_three,g,j] at m
    unfold Add18.sq at k
    intro z
    rw [z] at m
    linarith only [m,k]
  let a : ℝ → Space := fun t => cos t • c + sin t • E 2
  have q : IsOpen {t | (a t,d)∈U} := o.preimage
    (show Continuous (fun t => (a t,d)) by unfold a;fun_prop)
  have zero : (0:ℝ)∈{t | (a t,d)∈U} := by simpa [a] using u
  obtain ⟨ε,e,r⟩ := Metric.isOpen_iff.mp q 0 zero
  obtain ⟨t,t0,lt⟩ := exists_between (lt_min e pi_pos)
  have sin0 := sin_pos_of_pos_of_lt_pi t0 (lt_min_iff.mp lt).2
  have norm : Ortho2 (a t) d := by
    have x : ⟪c,E 2⟫=0 := by rw [←g];simp [E.inner_eq_ite]
    have y : ⟪E 2,c⟫=0 := by rw [real_inner_comm];exact x
    have z : ⟪E 2,d⟫=0 := by rw [←j];simp [E.inner_eq_ite]
    refine ⟨?_,h.2.1,?_⟩
    · simp only [a,inner_add_left,inner_add_right,real_inner_smul_left,real_inner_smul_right,
        h.1,x,y,show ⟪E 2,E 2⟫=1 by simp]
      linarith only [sin_sq_add_cos_sq t]
    simp only [a,inner_add_left,real_inner_smul_left,h.2.2,z,mul_zero,add_zero]
  have k1 : ⟪a t,X⟫≠0 := by
    simp only [a,inner_add_left,real_inner_smul_left,l,mul_zero,zero_add]
    exact mul_ne_zero sin0.ne' p
  refine ⟨a t,d,norm,r (show t∈ball 0 ε from ?_),?_⟩
  · rw [mem_ball,dist_zero_right,Real.norm_eq_abs,abs_of_pos t0];exact (lt_min_iff.mp lt).1
  exact add_pos_of_pos_of_nonneg (sq_pos_of_ne_zero k1) (sq_nonneg _)

lemma turn_finite {U : Set (Space × Space)} (o : IsOpen U) {c d : Space}
    (h : Ortho2 c d) (u : (c,d)∈U)
    {α : Type} (X : α → Space) (J : Finset α) :
    ∃ a b, Ortho2 a b ∧ (a,b)∈U ∧ ∀ k∈J, X k≠0 → 0<Add18.sq a b (X k) := by
  classical
  induction J using Finset.induction_on generalizing U c d with
  | empty => exact ⟨c,d,h,u,by simp⟩
  | @insert i J _ ih =>
    by_cases z : X i=0
    · obtain ⟨a,b,j,t,f⟩ := ih o h u
      refine ⟨a,b,j,t,?_⟩
      intro k v e
      rcases Finset.mem_insert.mp v with rfl|v
      · exact (e z).elim
      exact f k v e
    obtain ⟨a,b,j,t,f⟩ := turn_one o h u z
    let V : Set (Space × Space) := {v | 0<Add18.sq v.1 v.2 (X i)}
    have p : IsOpen V := isOpen_lt continuous_const (by unfold Add18.sq; fun_prop)
    obtain ⟨x,y,g,⟨r,w⟩,s⟩ := ih (o.inter p) j ⟨t,f⟩
    refine ⟨x,y,g,r,?_⟩
    intro k v e
    rcases Finset.mem_insert.mp v with rfl|v
    · exact w
    exact s k v e

theorem turn_all {P : Solid} {w : Radon5.Data} {s : ℝ} (f : Meter.Full P)
    (g : Radon5.Relation P w) (ps : 0<s) (hi : s<number (hull P)) :
    ∃ W, Valid P W s (result w W) ∧ ∀ i j, P i≠P j → 0<separation W (result w W) i j := by
  obtain ⟨r,hr,e⟩ := exists_lt_of_lt_csSup
    (show {r | passes (hull P) r}.Nonempty from ⟨1,Open.unit f⟩) hi
  obtain ⟨a,b,c,d,x,y,_,_,_,_,l,h,v⟩ := Box7.rational_positive hr
  let t : Plane := ((x:ℝ),(y:ℝ))
  let U : Set (Space × Space) := {Q | Box7.inView P r ((a,b),Q,t)}
  have o : IsOpen U := (Box7.openView P r).preimage
    (show Continuous (fun Q : Space × Space => ((a,b),Q,t)) by fun_prop)
  have u : (c,d)∈U := v
  let X : Vertex × Vertex → Space := fun ij => P ij.1-P ij.2
  obtain ⟨A,B,j,m,k⟩ := turn_finite o h u X Finset.univ
  have fit : Add18.fits P r A B :=
    ⟨j,a,b,t,l,fun i => Box7.inside_of_signs (Box7.signs_of_positive (m i))⟩
  obtain ⟨W,q,z⟩ := shrink ps e f g fit
  refine ⟨W,q,?_⟩
  intro i j ne
  rw [z]
  exact mul_pos (mul_pos (sq_pos_of_pos (norm_pos_iff.mpr q.2.1)) (sq_pos_of_pos ps))
    (k (i,j) (Finset.mem_univ _) (sub_ne_zero.mpr ne))

theorem turn {P : Solid} {w : Radon5.Data} {s : ℝ} {i j : Vertex} (f : Meter.Full P)
    (g : Radon5.Relation P w) (ps : 0<s) (hi : s<number (hull P)) (ne : P i≠P j) :
    ∃ W, Valid P W s (result w W) ∧ 0<separation W (result w W) i j := by
  obtain ⟨W,u,t⟩ := turn_all f g ps hi
  exact ⟨W,u,t i j ne⟩
#print axioms turn_all
#print axioms turn
end Five.Lift20
