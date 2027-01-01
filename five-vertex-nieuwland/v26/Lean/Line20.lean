import Length20
/-! A finite test for the ten entries to be squared distances on a
line. The all-zero array is included. Squaring pair by pair alone
would not enforce a single choice of the five depths. -/
noncomputable section
namespace Five.Line20
open Tetra FourVertex Tetra.Expansion Real
open scoped RealInnerProductSpace
set_option maxHeartbeats 5500000
set_option maxRecDepth 35000

abbrev Array5 := Vertex → Vertex → ℝ
def along (g : Array5) :=
  (∀ i j,g i j=0) ∨
  ∃ a b, 0<g a b ∧ ∀ i j,
    4*g a b*g i j=(g a i-g b i-g a j+g b j)^2

theorem exact_test (g : Array5) :
    along g ↔ ∃ z : Vertex → ℝ, ∀ i j, g i j=(z i-z j)^2 := by
  constructor
  · rintro (all|⟨a,b,h,e⟩)
    · exact ⟨fun _ => 0,fun i j => by rw [all];norm_num⟩
    let r := √(g a b)
    have p : 0<r := sqrt_pos.mpr h
    have q : r^2=g a b := sq_sqrt h.le
    refine ⟨fun i => (g a i-g b i)/(2*r),fun i j => ?_⟩
    rw [←sub_div,div_pow,eq_div_iff (by positivity),mul_pow,q]
    linarith only [e i j]
  rintro ⟨z,h⟩
  by_cases k : ∀ i j,g i j=0
  · exact Or.inl k
  push Not at k
  obtain ⟨a,b,t⟩ := k
  right
  refine ⟨a,b,lt_of_le_of_ne ((sq_nonneg _).trans_eq (h a b).symm) t.symm,fun i j => ?_⟩
  simp only [h];ring

lemma normal (n : Space) (p : n≠0) :
    ∃ a b, Ortho2 a b ∧ ⟪a,n⟫=0 ∧ ⟪b,n⟫=0 := by
  let m : Space := ‖n‖⁻¹ • n
  have h := norm_pos_iff.mpr p
  have u : ⟪m,m⟫=1 := by
    rw [real_inner_self_eq_norm_sq,norm_smul,Real.norm_eq_abs,abs_of_pos (by positivity),
      inv_mul_cancel₀ h.ne',one_pow]
  obtain ⟨x,y,_,g⟩ := Broad13.turn m u
  obtain ⟨E,a,b⟩ := Tetra.Expansion.extend g
  have z : n=‖n‖ • E 1 := by rw [b];exact (smul_inv_smul₀ h.ne' n).symm
  refine ⟨E 0,E 2,by simp [Ortho2,E.inner_eq_ite],?_,?_⟩
  all_goals rw [z,real_inner_smul_right];simp [E.inner_eq_ite]

lemma depth {a b n : Space} (o : Ortho2 a b) (ha : ⟪a,n⟫=0) (hb : ⟪b,n⟫=0)
    (x : Space) : ‖n‖^2*‖x‖^2=‖n‖^2*Add18.sq a b x+⟪n,x⟫^2 := by
  obtain ⟨E,p,q⟩ := Tetra.Expansion.extend o
  have h := E.sum_sq_inner_right n
  have l := E.sum_sq_inner_right x
  have e := E.sum_inner_mul_inner n x
  rw [Fin.sum_univ_three,p,q,ha,hb] at h
  rw [Fin.sum_univ_three,p,q] at l
  rw [Fin.sum_univ_three,p,q,real_inner_comm a n,real_inner_comm b n,ha,hb,
    zero_mul,zero_mul,zero_add,zero_add,real_inner_comm (E 2) n] at e
  rw [←h,←l,←e,Add18.sq]
  ring
#print axioms exact_test
#print axioms normal
#print axioms depth
end Five.Line20
