import SharpStability
import Definitions.Rupertness

/-!
Optional comparison with Bence Hervay's actual definitions at commit
6e5b9fbf5f24845b10e50ae981332e99f04acc06. Neither a result theorem
nor an optimality certificate from that repository is needed.
-/
namespace Original
open FourVertices Nieuwland Real

theorem same_fit (A B : Polyhedron) :
    fitsThrough A.vertices B.vertices ↔ A.FitsThrough B := by rfl

theorem same_number (A : Polyhedron) :
    matrixNumber A.vertices = A.nieuwland := by rfl

theorem four_vertex_conjecture :
    IsLeast {n : ℝ | ∃ T : Polyhedron, T.vertices.card = 4 ∧
      (interior T.hull).Nonempty ∧ T.nieuwland = n} (√(18-12*√2)) ∧
    (∀ T : Polyhedron, T.vertices.card = 4 → (interior T.hull).Nonempty →
       (T.nieuwland = √(18-12*√2) ↔ equilateral T.vertices)) := by
  obtain ⟨⟨⟨S,c,i,n⟩,minim⟩,unique⟩ := matrix_minimum
  refine ⟨⟨⟨⟨S⟩,c,i,n⟩,?_⟩,fun T ht hi => unique T.vertices ht hi⟩
  rintro r ⟨T,c,i,e⟩
  exact minim ⟨T.vertices,c,i,e⟩

/-- Optimality in the unmodified external definition, with the six
edge lengths computed directly from the finite vertex set. -/
theorem original_sharp :
    IsGreatest {c : ℝ | ∀ T : Polyhedron, T.vertices.card = 4 →
      (interior T.hull).Nonempty →
      √(18-12*√2) + c*(1-sInf (sides T.vertices)/sSup (sides T.vertices)) ≤
        T.nieuwland} Tetra.Spike.C := by
  constructor
  · exact fun T card full => Tetra.sharp_in_matrix_coordinates.1 T.vertices card full
  · intro c h
    exact Tetra.sharp_in_matrix_coordinates.2
      (show c ∈ FourVertices.coefficients from fun S card full => h ⟨S⟩ card full)

#print axioms original_sharp
#print axioms same_fit
#print axioms same_number
#print axioms four_vertex_conjecture
end Original
