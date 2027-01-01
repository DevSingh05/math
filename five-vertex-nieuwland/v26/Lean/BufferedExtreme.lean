import BufferedSolid
import BufferedGap
/-! All five vertices remain exposed in the closed box. Three
coordinate functionals and two of their negatives suffice. -/
noncomputable section
namespace Five.BufferedRecord
open Tetra FourVertex Tetra.Expansion Halo Box7
open scoped RealInnerProductSpace
set_option maxHeartbeats 6000000
set_option maxRecDepth 40000
variable {Q : Solid}

theorem extreme (h : neighborhood (center q) Q (3/100000)) : Passage5.Extreme Q := by
  let N : Vertex → Space := ![!₂[-1,0,0],!₂[1,0,0],!₂[0,1,0],!₂[0,0,1],!₂[0,0,-1]]
  let f := fun i => innerₗ Space (N i)
  let R : Vertex → ℝ := ![-1/4,3/4,1/2,1/2,1/2]
  have sep (i : Vertex) : R i < f i (Q i) := by
    have x := abs_le.mp (h i 0)
    have y := abs_le.mp (h i 1)
    have z := abs_le.mp (h i 2)
    change _ < ⟪N i,Q i⟫
    simp only [Shadow9.dot]
    fin_cases i <;> norm_num [N,R,center,q,Cells.geom,Cells.grid,Cells.data] at x y z ⊢ <;>
      linarith only [x,y,z]
  have bound (i j : Vertex) (k : j≠i) : f i (Q j) ≤ R i := by
    have x := abs_le.mp (h j 0)
    have y := abs_le.mp (h j 1)
    have z := abs_le.mp (h j 2)
    change ⟪N i,Q j⟫ ≤ _
    simp only [Shadow9.dot]
    fin_cases j <;> norm_num [center,q,Cells.geom,Cells.grid,Cells.data] at x y z <;>
      fin_cases i <;> (first | contradiction | norm_num [N,R]) <;> linarith only [x,y,z]
  intro i hi
  have r : convexHull ℝ (Set.range (Q ∘ i.succAbove)) ⊆ {x | f i x ≤ R i} := by
    apply convexHull_min _ (convex_halfSpace_le (f i).isLinear _)
    rintro _ ⟨j,rfl⟩
    exact bound i _ (Fin.succAbove_ne i j)
  exact (not_le_of_gt (sep i)) (r hi)

theorem whole (h : neighborhood (center q) Q (3/100000)) :
    Meter.Full Q ∧ Passage5.Extreme Q ∧
    1.00722384 ≤ number (hull Q) ∧
    Triple22.fit (panel Q (embed card.a) (embed card.b)) (shot (embed card.c) (embed card.d) ∘ Q)
      1.00722384 ∧
    ¬StableWeights.restricted Q (embed card.a) (embed card.b) (embed card.c) (embed card.d)
      1.00722384 (19/20) :=
  ⟨full h,extreme h,together h (full h)⟩
#print axioms extreme
#print axioms whole
end Five.BufferedRecord
