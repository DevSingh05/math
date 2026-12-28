import TrapDefs

/-! Recover the exact five-point model by changing to an orthonormal
frame whose first direction is the polar axis and scaling the diameter to one. -/

noncomputable section
namespace Five.Trap
open Cells Tetra FourVertex Real
open Nieuwland.Other.LowestNuTriangularBipyramid
set_option maxHeartbeats 3600000
set_option maxRecDepth 15000

private def frame : Space →ₗ[ℝ] Space where
  toFun v := !₂[(v 0+v 1+v 2)/√3, (2*v 0-v 1-v 2)/(√3 * √2), (v 1-v 2)/√2]
  map_add' x y := by
    ext i
    fin_cases i <;> norm_num <;> ring
  map_smul' a x := by
    ext i
    fin_cases i <;> norm_num <;> ring

private lemma isometry (v : Space) : ‖frame v‖ = ‖v‖ := by
  rw [EuclideanSpace.norm_eq,EuclideanSpace.norm_eq,Fin.sum_univ_three,Fin.sum_univ_three]
  congr 1
  norm_num [frame,Real.norm_eq_abs,sq_abs,div_pow,mul_pow]
  ring

private def rotation : Space →ₗᵢ[ℝ] Space := ⟨frame,isometry⟩
private def align : Motion :=
  (rotation.toLinearIsometryEquiv rfl).toAffineIsometryEquiv.trans
    (AffineIsometryEquiv.constVAdd ℝ Space !₂[1/2,0,0])

private def order : Equiv.Perm Vertex where
  toFun := ![2,3,4,1,0]
  invFun := ![4,3,0,1,2]
  left_inv i := by fin_cases i <;> rfl
  right_inv i := by fin_cases i <;> rfl

private def ratio : ℝ := 1/(2*√3*theta)
private lemma theta_pos : 0 < theta := by linarith only [Origin.verified.height.1]

private lemma placed (i : Vertex) :
    align (ratio • Axial.solid theta i) = model (order i) := by
  change !₂[1/2,0,0]+frame (ratio • Axial.solid theta i) = _
  rw [map_smul]
  have t := theta_pos.ne'
  ext k
  fin_cases i <;> fin_cases k <;>
    norm_num [ratio,Axial.solid,frame,model,order,geom,data,chartR,radius] <;>
    field_simp <;> ring_nf <;> norm_num

theorem identify : FourVertex.number (Five.hull model) =
    Nieuwland.Other.LowestNuTriangularBipyramid.polyhedron.nieuwland := by
  have e : (fun i => align (ratio • Axial.solid theta i)) = model ∘ order := funext placed
  have nn : ratio ≠ 0 := by
    have p := theta_pos
    unfold ratio
    positivity
  rw [Label.original,Label.identified,← Move.rebase align nn (Axial.solid theta),
    e,Meter.reindex]

#print axioms identify
end Five.Trap
