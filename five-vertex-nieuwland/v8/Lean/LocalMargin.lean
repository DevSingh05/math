import Resolution
import Adaptive
noncomputable section
namespace Five.SecondTrial
open Cells Tetra FourVertex Real Trap Passage5
open Nieuwland.Other.LowestNuTriangularBipyramid
set_option maxHeartbeats 4500000
set_option maxRecDepth 24000

def height : ℝ := theta / 1.000008
private lemma hp : 0 < height := by
  exact div_pos (by linarith only [Origin.verified.height.1]) (by norm_num)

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

private def ratio : ℝ := 1/(2*√3*height)
private lemma theta_pos : 0 < theta := by linarith only [Origin.verified.height.1]

private lemma placed (i : Vertex) :
    align (ratio • Axial.solid height i) = trial (order i) := by
  change !₂[1/2,0,0]+frame (ratio • Axial.solid height i) = _
  rw [map_smul]
  have t := hp.ne'
  have pt := theta_pos.ne'
  ext k
  fin_cases i <;> fin_cases k <;>
    norm_num [ratio,Axial.solid,frame,trial,order,geom,data,chartR,trialR,Trap.radius,height] <;>
    field_simp <;> ring_nf <;> norm_num

theorem strict : Origin.scale < number (hull trial) := by
  have e : (fun i => align (ratio • Axial.solid height i)) = trial ∘ order := funext placed
  have nn : ratio ≠ 0 := by
    have p := hp
    unfold ratio
    positivity
  have lo := (family height hp).2 (by intro e; rw [height,div_eq_iff (by norm_num : (1.000008:ℝ) ≠ 0)] at e;linarith only [e,theta_pos])
  rw [Label.identified,← Move.rebase align nn (Axial.solid height),e,Meter.reindex] at lo
  exact lo

theorem neighborhood (n : ℕ) (hn : 17.4 < (n:ℝ))
    (h : 17.4 * (number (hull trial) + Origin.scale) <
      (n:ℝ) * (number (hull trial) - Origin.scale)) :
    ∀ Q : Solid, dist Q trial ≤ 0.87/(n:ℝ) → Adaptive.cover n Q := by
  intro Q d
  have pn : 0 < (n:ℝ) := by linarith
  have v : (17.4:ℝ)/n < 1 := (div_lt_one pn).mpr hn
  refine ⟨trial,!₂[1/2,0,0],1/10,17.4/n,by norm_num,by positivity,v,reserve tb.1,?_,?_⟩
  · rw [show 17.4/(n:ℝ)*(1/10) = 0.87/n+0.87/n by ring]
    exact add_le_add_left d _
  · rw [div_le_iff₀ (sub_pos.mpr v)]
    field_simp
    linarith only [h]

theorem eventually_covered :
    ∃ N : ℕ, ∀ n : ℕ, N ≤ n → ∀ Q : Solid,
      dist Q trial ≤ 0.87/(n:ℝ) → Adaptive.cover n Q := by
  let k := number (hull trial)
  have u : 0 < k-Origin.scale := sub_pos.mpr strict
  obtain ⟨N,h⟩ := exists_nat_gt (max 17.4 (17.4*(k+Origin.scale)/(k-Origin.scale)))
  refine ⟨N,?_⟩
  intro n hn
  obtain ⟨t,r⟩ := max_lt_iff.mp (h.trans_le (show (N:ℝ) ≤ n by exact_mod_cast hn))
  exact neighborhood n t ((div_lt_iff₀ u).mp r)

#print axioms strict
#print axioms neighborhood
#print axioms eventually_covered
end Five.SecondTrial
