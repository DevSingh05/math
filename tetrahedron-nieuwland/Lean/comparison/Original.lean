import MatrixAudit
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

#print axioms same_fit
#print axioms same_number
#print axioms four_vertex_conjecture
end Original
