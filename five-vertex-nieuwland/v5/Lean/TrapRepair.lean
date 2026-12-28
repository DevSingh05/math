import TrapLocal
import MeshFlex

/-! The slightly enlarged equator causes a missed test at fixed scale.
One rational adjustment of the squared scale covers a whole neighborhood. -/
noncomputable section
namespace Five.Trap
open Tetra Real
open Nieuwland.Other.LowestNuTriangularBipyramid
set_option maxRecDepth 14000
set_option maxHeartbeats 2200000

private def relabel : Equiv.Perm Vertex :=
  ⟨![2,3,4,0,1],![3,4,0,1,2],by intro i;fin_cases i <;>rfl,
    by intro i;fin_cases i <;>rfl⟩

private lemma repaired {Q : Solid} (d : dist Q widened < 0.0000001)
    (i j : Vertex) (y : ℝ)
    (h : |0.9999963*(12*theta^2*edgeClass wideR (relabel i) (relabel j))-y| ≤ 0.000111) :
    Flex.edge 0.9999963 Q relabel i j y := by
  have e := perturb d (relabel i) (relabel j) (diam _ _)
  rw [widened,measured] at e
  rw [abs_le] at e h
  rw [Flex.edge,abs_le]
  constructor <;> linarith only [e,h]

theorem rescued {Q : Solid} (d : dist Q widened < 0.0000001) : Flex.test Q := by
  have p : theta ≠ 0 := by linarith only [Origin.verified.height.1]
  have v : (√2)^2 = 2 := Real.sq_sqrt (by norm_num)
  have t : theta^2*wideR^2 = 1.000004^2/2 := by
    rw [wideR,radius,mul_pow,div_pow,mul_pow,v]
    field_simp
  have eq : |0.9999963*(12*theta^2*(3*wideR^2))-18| ≤ 0.000111 := by
    rw [abs_le];constructor <;> linarith only [t]
  have mixed : |0.9999963*(12*theta^2*(1/4+wideR^2))-(6+3*theta^2)| ≤ 0.000111 := by
    rw [abs_le];constructor <;> linarith only [t,theta_sq.1,theta_sq.2]
  have last : |0.9999963*(12*theta^2*1)-12*theta^2| ≤ 0.000111 := by
    rw [abs_le];constructor <;> linarith only [theta_sq.1,theta_sq.2]
  refine ⟨0.9999963,by norm_num,by norm_num,relabel,?_,?_,?_,?_,?_,?_⟩
  · exact repaired d _ _ _ eq
  · exact repaired d _ _ _ eq
  · exact repaired d _ _ _ eq
  · intro i;fin_cases i <;> apply repaired d <;> exact mixed
  · intro i;fin_cases i <;> apply repaired d <;> exact mixed
  · exact repaired d _ _ _ last

#print axioms rescued
end Five.Trap
