import TrapDefs
noncomputable section
namespace Five.Trap
open Cells Tetra FourVertex Real
open Nieuwland.Other.LowestNuTriangularBipyramid
set_option maxRecDepth 14000
set_option maxHeartbeats 4000000

def edgeClass (r : ℝ) (i j : Vertex) : ℝ :=
  if i=j then 0
  else if i < 2 ∧ j < 2 then 1
  else if (2:Vertex) ≤ i ∧ (2:Vertex) ≤ j then 3*r^2
  else 1/4+r^2

theorem measured (r : ℝ) (i j : Vertex) :
    dist (geom (chartR r) i) (geom (chartR r) j)^2 = edgeClass r i j := by
  have h := sq_sqrt (by norm_num : (0:ℝ) ≤ 3)
  rw [EuclideanSpace.dist_sq_eq,Fin.sum_univ_three]
  simp only [Real.dist_eq,sq_abs]
  fin_cases i <;> fin_cases j <;>
    norm_num [edgeClass,geom,chartR,data] <;>
    linarith only [congrArg (fun x : ℝ => r^2*x) h]

theorem diam : ∀ i j, dist (widened i) (widened j) ≤ 1 := by
  intro i j
  apply le_of_sq_le_sq _ zero_le_one
  rw [widened,measured,one_pow,edgeClass]
  have u : wideR^2 ≤ 0.451^2 := by nlinarith only [wb.1,wb.2]
  split_ifs <;> linarith only [u]

theorem theta_sq : 2 ≤ theta^2 ∧ theta^2 ≤ 2.5 := by
  obtain ⟨t,u⟩ := Origin.verified.height
  constructor <;> nlinarith only [t,u]

private theorem gap (i j : Vertex) :
    0.00014 < |12*theta^2*dist (widened i) (widened j)^2 - 18| := by
  have p : theta ≠ 0 := by linarith only [Origin.verified.height.1]
  have v : (√2)^2 = 2 := Real.sq_sqrt (by norm_num)
  have t : theta^2*wideR^2 = 1.000004^2/2 := by
    rw [wideR,radius,mul_pow,div_pow,mul_pow,v]
    field_simp
  rw [widened,measured,edgeClass]
  split_ifs <;> rw [lt_abs]
  · right;linarith
  · left;linarith only [theta_sq.1]
  · left;linarith only [t]
  · right;linarith only [theta_sq.2,t]

theorem perturb {P Q : Solid} (d : dist P Q < 0.0000001) (i j : Vertex)
    (h : dist (Q i) (Q j) ≤ 1) :
    |12*theta^2*dist (Q i) (Q j)^2 - 12*theta^2*dist (P i) (P j)^2| ≤ 0.00002 := by
  have k := (dist_pi_lt_iff (by norm_num : (0:ℝ)<0.0000001)).mp d
  have l : |dist (Q i) (Q j)-dist (P i) (P j)| ≤ 0.0000002 := by
    have a := dist_triangle (Q i) (P i) (Q j)
    have b := dist_triangle (P i) (P j) (Q j)
    have c := dist_triangle (P i) (Q i) (P j)
    have g := dist_triangle (Q i) (Q j) (P j)
    rw [dist_comm (Q i) (P i)] at a
    rw [dist_comm (Q j) (P j)] at g
    rw [abs_le]
    constructor <;> linarith only [a,b,c,g,k i,k j]
  rw [←mul_sub,abs_mul,sq_sub_sq,abs_of_nonneg (by positivity : 0 ≤ 12*theta^2),abs_mul,
    abs_of_nonneg (show 0 ≤ dist (Q i) (Q j)+dist (P i) (P j) by positivity)]
  have u : dist (Q i) (Q j)+dist (P i) (P j) ≤ 3 := by linarith only [h,abs_le.mp l]
  have s : 12*theta^2 ≤ 30 := by linarith only [theta_sq.2]
  exact (mul_le_mul s (mul_le_mul u l (abs_nonneg _) (by norm_num))
    (by positivity) (by norm_num)).trans (by norm_num)

theorem outside {Q : Solid} (d : dist Q widened < 0.0000001) :
    ¬ Five.Mesh.localTest Q := by
  rintro ⟨σ,h,_⟩
  unfold Five.Mesh.localEdge at h
  have e := perturb d (σ 1) (σ 0) (diam _ _)
  have t := abs_sub_le (12*theta^2*dist (widened (σ 1)) (widened (σ 0))^2)
    (12*theta^2*dist (Q (σ 1)) (Q (σ 0))^2) 18
  linarith only [e,h,t,gap (σ 1) (σ 0)]
#print axioms outside
#print axioms diam
end Five.Trap
