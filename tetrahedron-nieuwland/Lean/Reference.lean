import Basic
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.LinearAlgebra.UnitaryGroup
import Mathlib.Analysis.Convex.Combination
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

/-! The regular-coordinate identities use the classical four sign vectors. -/
noncomputable section
open Real Matrix
namespace Tetra

def unitEdges : Edges := fun i j => if i=j then 0 else 1
def regularEdges (r : ℝ) : Edges := fun i j => if i=j then 0 else r
namespace Upper
set_option maxHeartbeats 3000000

lemma scale_view {e : Edges} {x y z : Row} (f : View e x y z) (r : ℝ) :
    View (fun i j => r^2*e i j) (fun i => r*x i) (fun i => r*y i) (fun i => r*z i) := by
  intro i j
  dsimp only
  rw [← f]
  ring

theorem scale_fit {e : Edges} {s : ℝ} (f : Fits e s) (r : ℝ) :
    Fits (fun i j => r^2*e i j) s := by
  obtain ⟨x,y,z,u,v,w,host,plug,h⟩ := f
  refine ⟨_,_,_,_,_,_,scale_view host r,scale_view plug r,?_⟩
  intro i
  obtain ⟨a,pa,X,Y⟩ := h i
  refine ⟨a,pa,?_,?_⟩
  · simp_rw [mul_left_comm (a _) r, ← Finset.mul_sum, X]
    ring
  · simp_rw [mul_left_comm (a _) r, ← Finset.mul_sum, Y]
    ring

theorem fit_iff {r : ℝ} (hr : 0 < r) (s : ℝ) :
    Fits (regularEdges r) s ↔ Fits unitEdges s := by
  constructor
  · intro h
    have eq : (fun i j => (√r)⁻¹^2*regularEdges r i j) = unitEdges := by
      funext i j
      simp only [unitEdges,regularEdges,inv_pow,Real.sq_sqrt hr.le]
      split <;> simp [hr.ne']
    rw [← eq]
    exact scale_fit h _
  · intro h
    have eq : (fun i j => (√r)^2*unitEdges i j) = regularEdges r := by
      funext i j
      simp only [unitEdges,regularEdges,Real.sq_sqrt hr.le]
      split <;> simp
    rw [← eq]
    exact scale_fit h _

abbrev Point := Fin 3 → ℝ
abbrev Rot := Matrix (Fin 3) (Fin 3) ℝ

/-- Vertex order and unscaled geometry of Hervay's Platonic tetrahedron. -/
def tetra : I → Point :=
  ![![1,-1,1], ![1,1,-1], ![-1,1,1], ![-1,-1,-1]]

def coeff (x : Row) : Point :=
  ![(x 0+x 1-x 2-x 3)/4, (-x 0+x 1+x 2-x 3)/4, (x 0-x 1+x 2-x 3)/4]

def center (x : Row) : ℝ := (x 0+x 1+x 2+x 3)/4
def frame (x y z : Row) : Rot := Matrix.of ![coeff x,coeff y,coeff z]

lemma recover (x : Row) (i : I) : dotProduct (coeff x) (tetra i) = x i - center x := by
  fin_cases i <;> norm_num [coeff,tetra,center,dotProduct,Fin.sum_univ_three] <;> ring

lemma orthogonal {x y z : Row} (v : View (regularEdges 8) x y z) :
    frame x y z ∈ orthogonalGroup (Fin 3) ℝ := by
  have h1 := v 0 1
  have h2 := v 0 2
  have h3 := v 0 3
  have h4 := v 1 2
  have h5 := v 1 3
  have h6 := v 2 3
  norm_num [regularEdges] at h1 h2 h3 h4 h5 h6
  rw [mem_orthogonalGroup_iff']
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [Matrix.mul_apply, Fin.sum_univ_three, Matrix.one_apply, frame, coeff] <;>
    linarith

end Upper
end Tetra
