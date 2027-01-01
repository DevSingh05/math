import Need27Sharp
/-! Strict corner tests with identical frames and a common translation
do not suffice. Even a fresh translation cannot rescue the center. -/
noncomputable section
namespace Five.Need27
open Tetra FourVertex Tetra.Expansion Real Oblique14
open Prism26 (V Tet)
open scoped RealInnerProductSpace
set_option maxHeartbeats 9000000
set_option maxRecDepth 32000

def path : Fin 4 → Vertex := ![0,3,1,4]
def next : Fin 4 → Fin 4 := ![1,2,3,0]
def gap (p : V) (a : Fin 4) (k : Vertex) : Plane :=
  shot A B (solid p (path a))-((1.008:ℝ) • shot C D (solid p k)+offset)

theorem corners (i a : Fin 4) (k : Vertex) :
    0 < Box7.area (gap (verts i) a k) (gap (verts i) (next a) k) := by
  simp only [gap,shot,Shadow9.dot]
  fin_cases i <;> fin_cases a <;> fin_cases k <;>
    norm_num [Box7.area,path,next,A,B,C,D,
      solid,verts,Need26.point,family,offset]

/-- The symmetrized cross term for the host side from 1 to 4,
the moving point 4 and the pair of parameter vertices 2 and 1. -/
theorem mixed :
    Box7.area (gap (verts 2) 2 4) (gap (verts 1) 3 4) +
    Box7.area (gap (verts 1) 2 4) (gap (verts 2) 3 4)
      = -47016685530971/937984000000000 := by
  simp only [gap,shot,Shadow9.dot]
  norm_num [Box7.area,path,A,B,C,D,solid,verts,Need26.point,family,offset]

theorem placed (i : Fin 4) (k : Vertex) :
    (1.008:ℝ) • shot C D (solid (verts i) k)+offset ∈ panel (solid (verts i)) A B := by
  let idx : Vertex → Fin 4 := ![0,1,2,3,0]
  let H (a : Vertex) := shot A B (solid (verts i) (path (idx a)))
  have sub : convexHull ℝ (Set.range H) ⊆ panel (solid (verts i)) A B :=
    convexHull_mono (Set.range_subset_iff.mpr fun j => ⟨path (idx j),rfl⟩)
  apply sub
  apply Box7.inside_of_signs
  intro a
  fin_cases a
  · exact Or.inr ⟨1,corners i 0 k⟩
  · exact Or.inr ⟨2,corners i 1 k⟩
  · exact Or.inr ⟨3,corners i 2 k⟩
  · exact Or.inr ⟨0,corners i 3 k⟩
  · exact Or.inr ⟨1,corners i 0 k⟩

theorem obstruction :
    Ortho2 A B ∧ Ortho2 C D ∧
    (∀ p ∈ convexHull ℝ (Set.range verts), Need26.sample (solid p)) ∧
    (∀ i, Need26.fits (solid (verts i)) A B C D 1.008) ∧
    center ∈ convexHull ℝ (Set.range verts) ∧
    (∀ s : ℝ, 1≤s → ¬Need26.fits (solid center) A B C D s) := by
  refine ⟨frames.1,frames.2,fun _ => genuine,fun i => ⟨offset,placed i⟩,member,?_⟩
  intro s b k
  linarith only [b,cap k]
#print axioms corners
#print axioms mixed
#print axioms placed
#print axioms obstruction
end Five.Need27
