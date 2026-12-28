import Sanity
import Sharp

/-!
# The tetrahedron minimum conjecture

The quantity being minimized is the supremum over strict, straight passages.
All four points are arbitrary points of real Euclidean three-space.
No result about the optimality of a particular tetrahedron is assumed.
-/
noncomputable section
namespace Tetra
open Real

/-- Exact value at the minimum, with a characterization by edge lengths. -/
theorem minimum_iff (P : I → Space) (ind : AffineIndependent ℝ P) :
    nieuwland P = 2*√3 - √6 ↔
      ∀ i j, i ≠ j → dist (P i) (P j) = longest P := by
  exact ⟨equality_requires_regular P ind,fun reg =>
    le_antisymm (regular_upper P ind reg) (tetrahedron_conjecture P ind)⟩

theorem example_regular : IsRegular Sanity.regular := by
  intro i j h
  rw [Sanity.regular_lengths.2, ← Sanity.regular_side h, Real.sqrt_sq dist_nonneg]

theorem minimum_attained : nieuwland Sanity.regular = 2*√3 - √6 :=
  (minimum_iff Sanity.regular Sanity.regular_independent).mpr example_regular

/-- A minimum of an inhabited set, not just a lower bound or an infimum. -/
theorem sharp_minimum :
    IsLeast {r : ℝ | ∃ P : Fin 4 → EuclideanSpace ℝ (Fin 3),
      AffineIndependent ℝ P ∧ nieuwland P = r} (2*√3 - √6) := by
  refine ⟨⟨Sanity.regular,Sanity.regular_independent,minimum_attained⟩,?_⟩
  rintro r ⟨P,ind,rfl⟩
  exact tetrahedron_conjecture P ind

/-- Exactly which scales pass through every tetrahedron with clearance? -/
theorem uniform_transit (s : ℝ) :
    (∀ P : Fin 4 → EuclideanSpace ℝ (Fin 3), AffineIndependent ℝ P →
      Sanity.Transit P s) ↔ 0 < s ∧ s < 2*√3 - √6 := by
  constructor
  · intro h
    have v := (Sanity.transit_iff Sanity.regular_independent).mp
      (h Sanity.regular Sanity.regular_independent)
    exact ⟨v.1,v.2.trans_eq minimum_attained⟩
  · rintro ⟨pos,lt⟩ P ind
    exact (Sanity.transit_iff ind).mpr ⟨pos,lt.trans_le (tetrahedron_conjecture P ind)⟩

/-- The endpoint distinguishes nonregular shapes from regular ones. -/
theorem endpoint_iff (P : I → Space) (ind : AffineIndependent ℝ P) :
    Sanity.Transit P (2*√3 - √6) ↔ ¬IsRegular P := by
  rw [Sanity.transit_iff ind]
  constructor
  · rintro ⟨_,lt⟩ reg
    exact lt.ne ((minimum_iff P ind).mpr reg).symm
  · intro notreg
    exact ⟨lt_trans zero_lt_one target_positive,
      lt_of_le_of_ne (tetrahedron_conjecture P ind)
        (fun eq => notreg ((minimum_iff P ind).mp eq.symm))⟩

#print axioms minimum_iff
#print axioms minimum_attained
#print axioms sharp_minimum
#print axioms uniform_transit
#print axioms endpoint_iff
#print axioms stability
end Tetra
