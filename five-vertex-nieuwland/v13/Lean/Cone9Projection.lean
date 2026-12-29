import Cone9Ball

/-! Transfer an axial witness at a height-dependent scale to the
whole perturbation ball. All distances are in pole-distance units. -/
noncomputable section
namespace Five.Cone9
open Tetra FourVertex Real Cells Metric Meter
set_option maxHeartbeats 3400000
set_option maxRecDepth 18000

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


private lemma placed {t : ℝ} (p : 0 < t) (i : Vertex) :
    align ((1/(2*√3*t)) • Axial.solid t i) = center t (order i) := by
  change !₂[1/2,0,0]+frame ((1/(2*√3*t)) • Axial.solid t i) = _
  rw [map_smul]
  ext k
  fin_cases i <;> fin_cases k <;>
    norm_num [Axial.solid,frame,center,order,geom,data,Trap.chartR] <;>
    field_simp <;> ring_nf <;> norm_num

lemma model {t : ℝ} (p : 0 < t) :
    number (hull (center t)) = number (hull (Axial.solid t)) := by
  have e : (fun i => align ((1/(2*√3*t)) • Axial.solid t i)) = center t ∘ order :=
    funext (placed p)
  have nn : (1/(2*√3*t)) ≠ 0 := by positivity
  rw [← Move.rebase align nn (Axial.solid t),e,Meter.reindex]

def Strong (P : Solid) := Full P ∧ 1.007223825343 ≤ number (hull P)

theorem Strong.strict {P : Solid} (h : Strong P) :
    Origin.scale < number (hull P) :=
  lt_of_lt_of_le (by linarith only [Origin.scale_interval.2]) h.2

theorem Strong.rigid {P : Solid} (h : Strong P) : Box7.rigid P :=
  ⟨h.strict.le,fun u => (h.strict.not_ge u).elim⟩

theorem perturb {t g r : ℝ} (p : 0 < t) (pg : 0 < g) (ug : g < 1)
    (h : 1.007223825343*(1+g) < r*(1-g)) (w : Witness (Axial.solid t) r)
    {P : Solid} (d : dist P (center t) < g*radius t) : Strong P := by
  have f : Full (center t) := ⟨_,mem_interior_iff_mem_nhds.mpr
    (Filter.mem_of_superset (closedBall_mem_nhds _ (rad_pos t)) (inscribed p))⟩
  have s : 1.007223825343*(1+g)/(1-g) < r := (div_lt_iff₀ (sub_pos.mpr ug)).mpr h
  have pr : 0 < r := lt_trans (by have := sub_pos.mpr ug; positivity) s
  have k : r ≤ number (hull (center t)) := by
    rw [model p]
    exact Five.lower (Axial.interior_axial p) pr w
  obtain ⟨a,b⟩ := Bracket.persist pg ug (ball_subset_closedBall.trans (inscribed p)) d
  have dim := Bracket.inflate (sub_pos.mpr ug) f a
  have passage := Bracket.nested f (sub_pos.mpr ug) (by positivity : 0 < 1+g)
    a b (by norm_num : (0:ℝ) < 1.007223825343) (s.trans_le k)
  exact ⟨dim,le_csSup (bdd dim) passage⟩

theorem slab {t g : ℝ} {l u a : ℤ} (p : 0 < t) (pg : 0 < g) (ug : g < 1)
    (h : 1.007223825343*(1+g) < ((a:ℝ)/Axial.D)*(1-g))
    (w : Axial.Span l u a) (lo : l ≤ (Axial.D:ℝ)*t) (hi : (Axial.D:ℝ)*t ≤ u)
    {P : Solid} (d : dist P (center t) < g*radius t) : Strong P :=
  perturb p pg ug h (w t lo hi) d

#print axioms model
#print axioms perturb
end Five.Cone9
