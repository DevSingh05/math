import GlobalFive
noncomputable section
namespace Five.Waist
open Tetra FourVertex Metric

def Setup (P : Solid) (A : Finset Vertex) (c g : Space) (m e : ℝ) : Prop :=
  (∀ i : Vertex, ‖P i‖ ≤ 1) ∧
  closedBall c (1/10^15) ⊆ hull P ∧ A.Nonempty ∧
  g 2 = 1 ∧ |g 0| ≤ 10^20 ∧ |g 1| ≤ 10^20 ∧
  (∀ i ∈ A, |P i 2| ≤ e) ∧
  (∀ i ∉ A, ∃ t : ℝ, |t| ≤ 2 ∧ closedBall (P i - t • g) m ⊆ hull P)

def target : ℝ := 1 + 1/10^5000
end Five.Waist
