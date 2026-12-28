import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.LinearAlgebra.AffineSpace.Independent
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.FieldSimp

noncomputable section
namespace Tetra

abbrev I := Fin 4
abbrev Edges := I → I → ℝ
abbrev Row := I → ℝ
abbrev Space := EuclideanSpace ℝ (Fin 3)

def View (e : Edges) (x y z : Row) : Prop :=
  ∀ i j, (x i-x j)^2 + (y i-y j)^2 + (z i-z j)^2 = e i j

def Bary (w : Row) : Prop := (∀ i, 0 ≤ w i) ∧ ∑ i, w i = 1

def Inside (x y : Row) (u v : ℝ) : Prop :=
  ∃ w : Row, Bary w ∧ (∑ i, w i * x i) = u ∧ (∑ i, w i * y i) = v

def Fits (e : Edges) (s : ℝ) : Prop :=
  ∃ x y z u v w : Row, View e x y z ∧ View e u v w ∧
    ∀ i, Inside x y (s * u i) (s * v i)

def energy (e : Edges) (a : Row) : ℝ :=
  - (∑ i, ∑ j, a i * a j * e i j) / 2
def push (M : I → Row) (a : Row) : Row :=
  fun j => ∑ i, a i * M i j

def Expands (e : Edges) (k : ℝ) : Prop :=
  ∃ (M : I → Row) (p q : Row), (∀ i, Bary (M i)) ∧ (∑ i, p i) = 0 ∧ (∑ i, q i) = 0 ∧
  ∀ x y : ℝ, (x ≠ 0 ∨ y ≠ 0) →
    let a : Row := fun i => x*p i+y*q i
    k * energy e a < energy e (push M a)

def Realizes (e : Edges) (P : I → Space) : Prop :=
  ∀ i j, dist (P i) (P j) ^ 2 = e i j

def Thin (e : Edges) : Prop :=
  ∀ i : I, i = 2 ∨ i = 3 →
     e 0 i - ((1 + e 0 i - e 1 i)/2)^2 < 1/16

def Impossible (e : Edges) : Prop :=
  ∃ a : Row, (∑ i, a i) = 0 ∧ energy e a < 0

def RegularData (e : Edges) : Prop :=
  (∀ i, e i i = 0) ∧ ∀ i j, e i j = e j i

def ordered (e : Edges) (σ : Equiv.Perm I) : Edges :=
  fun i j => e (σ i) (σ j)

def goal : ℝ := 2*Real.sqrt 3 - Real.sqrt 6

end Tetra
