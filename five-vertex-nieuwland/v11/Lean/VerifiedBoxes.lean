import VerifiedBoxes55
import VerifiedBoxes70

/-! All independent changes of size up to 0.07 in the chart centered at
(0.48, 0.61, 0.25, 0.18, 0.35, 0.60, 0.10, -0.21).
The box has nonempty interior in the eight coordinates. -/
noncomputable section
namespace Five.VerifiedBoxes
open Tetra FourVertex CornerHull Box7 Box7.Pack
set_option maxHeartbeats 3000000
set_option maxRecDepth 25000

theorem witness40 {P : Solid} (h : Enclosed 1000000000000 root40 P) :
    Witness P 1.00722384 := by
  have e := cover40 P h
  norm_num [target] at e ⊢
  exact e

theorem strict40 {P : Solid} (h : Enclosed 1000000000000 root40 P)
    (f : Meter.Full P) :
    Origin.scale < number (hull P) ∧ passes (hull P) Origin.scale :=
  above_target f (cover40 P h)

theorem independent_base {P : Solid} {B : Box}
    (h : Enclosed denom B P) (m : 0 < gridQ denom B.lo 2 1)
    (z : 0 < gridQ denom B.lo 3 2) : Meter.Full P := by
  let Q : I → Space := ![P 0,P 1,P 2,P 3]
  have p : 0 < Q 2 1 := (Rat.cast_pos.mpr m).trans_le (h 2 1).1
  have t : 0 < Q 3 2 := (Rat.cast_pos.mpr z).trans_le (h 3 2).1
  have a (i : Fin 3) : Q 0 i = 0 := by
    have g := h 0 i
    fin_cases i <;> norm_num [Q,gridQ,Cells.data] at g ⊢ <;> linarith only [g]
  have b (i : Fin 3) : Q 1 i = (![1,0,0] : Fin 3 → ℝ) i := by
    have g := h 1 i
    fin_cases i <;> norm_num [Q,gridQ,Cells.data] at g ⊢ <;> linarith only [g]
  have d : Q 2 2 = 0 := by
    have g := h 2 2
    norm_num [Q,gridQ,Cells.data] at g ⊢
    linarith only [g]
  have ind : AffineIndependent ℝ Q := by
    rw [affineIndependent_iff_of_fintype]
    intro w h0 eq
    rw [Finset.weightedVSub_eq_linear_combination _ h0,Fin.sum_univ_four] at eq
    rw [Fin.sum_univ_four] at h0
    have r (j : Fin 3) := congrArg (fun v : Space => v j) eq
    simp only [PiLp.add_apply,PiLp.smul_apply,PiLp.zero_apply,smul_eq_mul,a,b,
      mul_zero,zero_add] at r
    have w3 : w 3=0 := by
      have k := r 2
      norm_num [d] at k
      exact k.resolve_right t.ne'
    have w2 : w 2=0 := by
      have k := r 1
      norm_num [w3] at k
      exact k.resolve_right p.ne'
    have w1 := r 0
    norm_num [w2,w3] at w1
    intro j
    fin_cases j <;> simp [w1,w2,w3]; linarith
  have u : Set.range Q ⊆ Set.range P := by
    rintro _ ⟨i,rfl⟩
    exact ⟨i.castSucc,by fin_cases i <;> rfl⟩
  exact Set.Nonempty.mono (interior_mono (convexHull_mono u))
    (interior_convexHull_nonempty_iff_affineSpan_eq_top.mpr (Tetra.full ind))

theorem all40 {P : Solid} (h : Enclosed 1000000000000 root40 P) :
    Meter.Full P ∧ Origin.scale < number (hull P) ∧ passes (hull P) Origin.scale := by
  have f := independent_base h (by decide +kernel) (by decide +kernel)
  exact ⟨f,strict40 h f⟩

theorem witness55 {P : Solid} (h : Enclosed 1000000000000 root55 P) :
    Witness P 1.00722384 := by
  have e := cover55 P h
  norm_num [target] at e ⊢
  exact e

theorem strict55 {P : Solid} (h : Enclosed 1000000000000 root55 P)
    (f : Meter.Full P) :
    Origin.scale < number (hull P) ∧ passes (hull P) Origin.scale :=
  above_target f (cover55 P h)

theorem all55 {P : Solid} (h : Enclosed 1000000000000 root55 P) :
    Meter.Full P ∧ Origin.scale < number (hull P) ∧ passes (hull P) Origin.scale := by
  have f := independent_base h (by decide +kernel) (by decide +kernel)
  exact ⟨f,strict55 h f⟩


theorem witness70 {P : Solid} (h : Enclosed 1000000000000 root70 P) :
    Witness P 1.00722384 := by
  have e := cover70 P h
  norm_num [target] at e ⊢
  exact e

theorem strict70 {P : Solid} (h : Enclosed 1000000000000 root70 P)
    (f : Meter.Full P) :
    Origin.scale < number (hull P) ∧ passes (hull P) Origin.scale :=
  above_target f (cover70 P h)

theorem all70 {P : Solid} (h : Enclosed 1000000000000 root70 P) :
    Meter.Full P ∧ Origin.scale < number (hull P) ∧ passes (hull P) Origin.scale := by
  have f := independent_base h (by decide +kernel) (by decide +kernel)
  exact ⟨f,strict70 h f⟩

/-- Every shape in this real box also has strict clearance at the
scale required for a mesh with denominator 10^12. -/
theorem margin70 {P : Solid} (h : Enclosed 1000000000000 root70 P) :
    Origin.scale + 13000/1000000000000 < number (hull P) ∧
    passes (hull P) (Origin.scale + 13000/1000000000000) := by
  have f := (all70 h).1
  have cmp : Origin.scale + 13000/1000000000000 < (1.00722384:ℝ) := by
    linarith only [Passage5.endpoints.2]
  have hi := cmp.trans_le (lower f (by norm_num) (witness70 h))
  exact ⟨hi,Uniform.passes_below f (by linarith only [Passage5.endpoints.1]) hi⟩

#print axioms all40
#print axioms all55
#print axioms witness70
#print axioms strict70
#print axioms all70
#print axioms margin70
end Five.VerifiedBoxes
