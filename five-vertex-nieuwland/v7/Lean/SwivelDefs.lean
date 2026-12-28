import GlobalFive
noncomputable section
namespace Five.Swivel
open Tetra FourVertex Metric Real

def Setup (P : Solid) (A : Finset Vertex) (g : Space) (m : ℝ) : Prop :=
  A.Nonempty ∧ g 2=1 ∧ (∀ i ∈ A, P i 2=0) ∧
  ∀ i ∉ A, ∃ t : ℝ, |t| * √(1+(g 0)^2+(g 1)^2) ≤ 1.01 ∧
    closedBall (P i - t • g) m ⊆ hull P

def target (m : ℝ) : ℝ := 1+m^2/3240000
end Five.Swivel
