import Passage
import Mathlib.Analysis.InnerProductSpace.NormDet

/-!
The formula in Bence Hervay, "First Hypernopert, smallest canonical Nopert,
etc.", section "Definitions", restated with determinant-one linear isometries.
No theorem from the author's separate development is imported.
-/
noncomputable section
namespace FourVertex
open Tetra Real
abbrev E := EuclideanSpace ℝ (Fin 3)
abbrev Rotation := E ≃ₗᵢ[ℝ] E
def xy (p : E) : ℝ × ℝ := (p 0,p 1)

def passes (K : Set E) (s : ℝ) : Prop :=
  0 < s ∧ ∃ (H G : Rotation) (t : ℝ × ℝ),
    LinearMap.det H.toLinearMap = 1 ∧ LinearMap.det G.toLinearMap = 1 ∧
    (fun p => s • xy (G p) + t) '' K ⊆ interior ((fun p => xy (H p)) '' K)
def number (K : Set E) := sSup {s : ℝ | passes K s}

theorem unit_det (f : Motion) (p : Proper f) :
    LinearMap.det f.linearIsometryEquiv.toLinearMap = 1 := by
  have eq := f.linearIsometryEquiv.toLinearIsometry.normDet_eq_one
  rw [LinearMap.normDet_eq_abs_det] at eq
  exact (abs_of_pos p).symm.trans eq

theorem decompose (f : Motion) (p : E) :
    proj (f p) = xy (f.linearIsometryEquiv p) + proj (f 0) := by
  have eq : f p = f.linearIsometryEquiv p + f 0 := by
    simpa using f.map_vadd (0:E) p
  rw [eq, map_add]
  rfl

theorem image_eq (P : I → E) (f : Motion) :
    shadow P f = (Homeomorph.addRight (proj (f 0))) ''
      ((fun p => xy (f.linearIsometryEquiv p)) '' body P) := by
  unfold shadow
  rw [Set.image_image, Set.image_image]
  congr 1
  funext p
  exact decompose f p

theorem passes_iff (P : I → E) (s : ℝ) :
    passes (convexHull ℝ (Set.range P)) s ↔ PassageAt P s := by
  constructor
  · rintro ⟨sp,H,G,t,hd,gd,fits⟩
    refine ⟨sp,H.toAffineIsometryEquiv,G.toAffineIsometryEquiv,t,?_,?_,?_⟩
    · change 0 < LinearMap.det H.toLinearMap
      rw [hd]; norm_num
    · change 0 < LinearMap.det G.toLinearMap
      rw [gd]; norm_num
    · rintro _ ⟨_,⟨p,hp,rfl⟩,rfl⟩
      unfold shadow
      rw [Set.image_image]
      exact fits ⟨p,hp,rfl⟩
  · rintro ⟨sp,f,g,t,hf,hg,fits⟩
    refine ⟨sp,f.linearIsometryEquiv,g.linearIsometryEquiv,
      s • proj (g 0) + t - proj (f 0), unit_det f hf,unit_det g hg,?_⟩
    rintro _ ⟨p,hp,rfl⟩
    have k := fits _ ⟨_,⟨p,hp,rfl⟩,rfl⟩
    rw [image_eq, ← Homeomorph.image_interior, decompose g p,smul_add] at k
    obtain ⟨v,hv,he⟩ := k
    change v + proj (f 0) = _ at he
    have j := eq_sub_of_add_eq he
    dsimp only
    rw [← add_sub_assoc,← add_assoc,← j]
    exact hv

theorem number_eq (P : I → E) :
    number (convexHull ℝ (Set.range P)) = nieuwland P := by
  unfold number nieuwland
  simp_rw [passes_iff]

theorem radical : √(18-12*√2) = goal := by
  rw [← goal_square, Real.sqrt_sq (by linarith [target_positive])]

theorem four_vertex_minimum :
    IsLeast {n : ℝ | ∃ P : Fin 4 → E, AffineIndependent ℝ P ∧
      number (convexHull ℝ (Set.range P)) = n} (√(18-12*√2)) := by
  simp_rw [number_eq, radical]
  exact sharp_minimum

theorem equality_case (P : Fin 4 → E) (ind : AffineIndependent ℝ P) :
    number (convexHull ℝ (Set.range P)) = √(18-12*√2) ↔
      ∀ i j k l, i ≠ j → k ≠ l → dist (P i) (P j) = dist (P k) (P l) := by
  rw [number_eq,radical]
  refine ⟨fun eq => ?_,fun eq => ?_⟩
  · have reg := (minimum_iff P ind).mp eq
    intro i j k l a b
    exact (reg i j a).trans (reg k l b).symm
  · apply (minimum_iff P ind).mpr
    intro i j a
    obtain ⟨k,l,n,h⟩ := max_real P
    exact (eq i j k l a n).trans h

#print axioms passes_iff
#print axioms four_vertex_minimum
#print axioms equality_case
end FourVertex
