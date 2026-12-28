import PullShape
import ModelEdges
/-! The real parameter t in screen and good is the mesh size 1/n. -/
noncomputable section
namespace Five.Box7
open Tetra FourVertex Meter Cells Passage5 Real
open Nieuwland.Other.LowestNuTriangularBipyramid
set_option maxRecDepth 20000
set_option maxHeartbeats 2800000

def edge (w : ℝ) (P : Solid) (σ : Equiv.Perm Vertex) (i j : Vertex) (y : ℝ) : Prop :=
  |12*theta^2 * dist (P (σ i)) (P (σ j))^2 - y| < w

def localBox (w : ℝ) (P : Solid) : Prop :=
  ∃ σ : Equiv.Perm Vertex,
    edge w P σ 1 0 18 ∧ edge w P σ 2 0 18 ∧ edge w P σ 2 1 18 ∧
    (∀ i : Fin 3, edge w P σ 3 i.castSucc.castSucc (6+3*theta^2)) ∧
    (∀ i : Fin 3, edge w P σ 4 i.castSucc.castSucc (6+3*theta^2)) ∧
    edge w P σ 3 4 (12*theta^2)

def rigid (P : Solid) : Prop :=
  Origin.scale ≤ number (hull P) ∧ (number (hull P) ≤ Origin.scale → SameShape P)

def Sharp : Prop := ∀ P : Solid, Full P → rigid P

def Stable (w : ℝ) : Prop :=
  ∀ P Q : Solid, dist Q P < 0.0000001 → localBox w Q → rigid P

def screen (x : Cells.E) (t : ℝ) : Prop :=
  1/260 ≤ x 1 + 0.87*t ∧ (∃ i, 1/530 ≤ |ix x 2 i|+0.87*t) ∧
  (∀ i j : Vertex, dist (geom x i) (geom x j) ≤ 1+1.74*t)

def good (w : ℝ) (x : Cells.E) (t : ℝ) : Prop :=
  localBox w (geom x) ∨ passes (hull (geom x)) (Origin.scale+13000*t)

def level (w : ℝ) (n : ℕ) : Prop :=
  ∀ q : Fin 8 → ℤ, (∀ i, |q i| ≤ (n:ℤ)) →
    screen (grid n q) (1/n) → good w (grid n q) (1/n)

theorem finite_inputs (n : ℕ) :
    {q : Fin 8 → ℤ | (∀ i, |q i| ≤ (n:ℤ)) ∧ screen (grid n q) (1/n)}.Finite := by
  let R := Finset.Icc (-(n:ℤ)) (n:ℤ)
  apply (Set.finite_range (fun f : Fin 8 → ↥R => fun i => (f i).val)).subset
  intro q h
  exact ⟨fun i => ⟨q i,Finset.mem_Icc.mpr (abs_le.mp (h.1 i))⟩,rfl⟩

theorem sharp_iff :
    Sharp ↔ Target ∧ ∀ P : Solid, Full P → number (hull P) ≤ Origin.scale → SameShape P :=
  ⟨fun h => ⟨target_iff_all.mpr (fun P f => (h P f).1),fun P f => (h P f).2⟩,
    fun h P f => ⟨target_iff_all.mp h.1 P f,h.2 P f⟩⟩

theorem fixed_iff (fixed : polyhedron.nieuwland ≤ Origin.scale) :
    Sharp ↔ OriginalClaim ∧ ∀ P : Solid, Full P →
      number (hull P) ≤ polyhedron.nieuwland → SameShape P := by
  rw [identifies_target fixed,le_antisymm fixed fixed_lower]
  exact sharp_iff
#print axioms fixed_iff
end Five.Box7
