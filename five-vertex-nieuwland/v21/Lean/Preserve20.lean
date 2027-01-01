import Distinct20
/-! Changing lifts at fixed projected positions preserves feasibility
and all strict separations if the resultant remains nonzero. -/
noncomputable section
namespace Five.Lift20
open Tetra FourVertex Tetra.Expansion Real
open scoped RealInnerProductSpace
set_option maxHeartbeats 5600000
variable {P W Y : Solid} {w : Radon5.Data} {a b n : Space} {s : ℝ}

def shadow (a b : Space) : Space →ₗ[ℝ] Plane :=
  (innerₗ Space a).prod (innerₗ Space b)

lemma normal_again (h : ∀ i, shadow a b (Y i)=shadow a b (W i))
    (ha : ⟪a,result w W⟫=0) (hb : ⟪b,result w W⟫=0) :
    ⟪a,result w Y⟫=0 ∧ ⟪b,result w Y⟫=0 := by
  have z : shadow a b (result w Y)=shadow a b (result w W) := by
    simp only [result,map_sum,map_smul,h]
  exact ⟨(congrArg Prod.fst z).trans ha,(congrArg Prod.snd z).trans hb⟩

lemma factor (o : Ortho2 a b) (ha : ⟪a,n⟫=0) (hb : ⟪b,n⟫=0) (i j : Vertex) :
    gap P W s n i j= ‖n‖^2*(s^2*‖P i-P j‖^2-Add18.sq a b (W i-W j)) ∧
    separation W n i j= ‖n‖^2*Add18.sq a b (W i-W j) := by
  unfold gap separation
  have q := Line20.depth o ha hb (W i-W j)
  constructor <;> linarith only [q]

theorem preserve (v : Valid P W s (result w W))
    (o : Ortho2 a b) (ha : ⟪a,result w W⟫=0) (hb : ⟪b,result w W⟫=0)
    (m : ∀ i,Y i∈hull P) (k : ∀ i, shadow a b (Y i)=shadow a b (W i)) (nz : result w Y≠0) :
    Valid P Y s (result w Y) ∧ ∀ i j,
      0<separation W (result w W) i j → 0<separation Y (result w Y) i j := by
  have e (i j) : Add18.sq a b (Y i-Y j)=Add18.sq a b (W i-W j) := by
    have q (u) : ⟪a,Y u⟫=⟪a,W u⟫ := congrArg Prod.fst (k u)
    have r (u) : ⟪b,Y u⟫=⟪b,W u⟫ := congrArg Prod.snd (k u)
    simp only [Add18.sq,inner_sub_right,q,r]
  obtain ⟨x,y⟩ := normal_again k ha hb
  refine ⟨⟨m,nz,?_⟩,?_⟩
  · obtain ⟨z,p⟩ := (Line20.exact_test _).mp v.2.2
    have nn := norm_ne_zero_iff.mpr v.2.1
    apply (Line20.exact_test _).mpr
    refine ⟨fun i => (‖result w Y‖/‖result w W‖)*z i,fun i j => ?_⟩
    rw [←mul_sub,mul_pow,div_pow,←p,
      (factor o x y i j).1,(factor o ha hb i j).1,e]
    field_simp
  intro i j u
  rw [(factor (P:=P) (s:=s) o ha hb i j).2] at u
  rw [(factor (P:=P) (s:=s) o x y i j).2,e]
  exact mul_pos (sq_pos_of_pos (norm_pos_iff.mpr nz)) (pos_of_mul_pos_right u (sq_nonneg _))

lemma stays (m : ∀ i, w i*⟪result w W,W i⟫≤w i*⟪result w W,Y i⟫)
    (nz : result w W≠0) : result w Y≠0 := by
  have a := Finset.sum_le_sum (s:=Finset.univ) (fun i _ => m i)
  have k : ⟪result w W,result w W⟫ ≤ ⟪result w W,result w Y⟫ := by
    simpa only [result,inner_sum,real_inner_smul_right] using a
  intro zero
  rw [zero,inner_zero_right,real_inner_self_eq_norm_sq] at k
  exact (sq_pos_of_pos (norm_pos_iff.mpr nz)).not_ge k
#print axioms preserve
#print axioms stays
end Five.Lift20
