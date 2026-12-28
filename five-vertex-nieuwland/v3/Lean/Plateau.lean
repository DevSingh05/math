import BumpUpper
import BumpLower

/-! The regular tetrahedron and a genuine five-vertex extension
bound an interval of inclusions with one exact passage number. -/
noncomputable section
namespace Five.Bump
open Tetra FourVertex Passage5
set_option maxHeartbeats 1500000

theorem sub : body Sanity.regular ⊆ hull body5 := by
  apply convexHull_mono
  rintro _ ⟨i,rfl⟩
  fin_cases i
  · exact ⟨0,rfl⟩
  · exact ⟨1,rfl⟩
  · exact ⟨2,rfl⟩
  · exact ⟨3,rfl⟩

theorem plateau {K : Set Space} (sm : body Sanity.regular ⊆ K) (lg : K ⊆ hull body5) :
    number K = 2*Real.sqrt 3 - Real.sqrt 6 := by
  obtain ⟨l,pass⟩ := uniform_lower sm lg
  exact le_antisymm (upper_general sm lg ⟨1,pass 1 zero_lt_one target_positive⟩) l

theorem example5 : Meter.Full body5 ∧ Extreme body5 ∧
    number (hull body5) = 2*Real.sqrt 3 - Real.sqrt 6 :=
  ⟨solid,extreme,plateau sub (Set.Subset.refl _)⟩

theorem minimum_exists :
    ∃ m : ℝ, 1 < m ∧ m ≤ 2*Real.sqrt 3 - Real.sqrt 6 ∧
      IsLeast {r : ℝ | ∃ P : Solid, Meter.Full P ∧ Extreme P ∧ number (hull P) = r} m := by
  obtain ⟨m,u,k⟩ := TightBox.five_extreme solid extreme upper
  exact ⟨m,u,k.2 ⟨_,example5⟩,k⟩
#print axioms plateau
#print axioms example5
#print axioms minimum_exists
end Five.Bump
