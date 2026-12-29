import Bulk12Pair

/-! The positive comparison uses the exact same opening and the same
space coordinates as the common-direction obstruction. -/
noncomputable section
namespace Five.Bulk12Pair
open Tetra FourVertex Tetra.Expansion Cells Box7 Box7.Pack Atlas
open scoped RealInnerProductSpace
set_option maxHeartbeats 5000000
set_option maxRecDepth 36000

def fits (b : Bool) (U V : Space) (s : ℝ) :=
    ∃ t w : ℝ, ∀ i,
      0 ≤ s*⟪V,P b i⟫+w ∧
      0.45*(s*⟪V,P b i⟫+w) ≤ 0.021*(s*⟪U,P b i⟫+t) ∧
      0.021*(s*⟪U,P b i⟫+t)+0.55*(s*⟪V,P b i⟫+w) ≤ 0.021

theorem adapts (b : Bool) :
    ∃ U V : Space, Ortho2 U V ∧ fits b U V 1.00722384 := by
  let f := frame b
  refine ⟨embed f.u,embed f.v,(orthoQ_iff _ _).mp (checked b).1,?_⟩
  have mem : Cam.region (block b) (grid N (sample b)) := by
    apply Passage11.gridRegion
    intro i
    simp [block]
  have price : ∀ x, Aperture11.bill (block x) (frame x) 0.45 0.021 := by decide +kernel
  have c := Aperture11.cost mem (price b)
  obtain ⟨t,w,k⟩ := (EndView.shift (by norm_num : 0 < ((0.021:ℚ):ℝ))).mp c
  refine ⟨t,w,fun i => ?_⟩
  specialize k i
  norm_num [Aperture11.val,P,f,R] at k ⊢
  exact k

theorem no_one_row :
    ¬ ∃ V : Space, ⟪V,V⟫=1 ∧ ∀ b, ∃ (U : Space) (s e : ℝ),
      0.77 ≤ s ∧ e^2=1 ∧ fits b U (e • V) s := by
  rintro ⟨V,n,h⟩
  apply separation
  refine ⟨V,n,fun b => ?_⟩
  obtain ⟨U,s,e,l,f,t,w,k⟩ := h b
  refine ⟨s,w,e,l,f,fun i => ?_⟩
  specialize k i
  rw [real_inner_smul_left] at k
  constructor <;> linarith only [k]
#print axioms adapts
#print axioms no_one_row
end Five.Bulk12Pair
