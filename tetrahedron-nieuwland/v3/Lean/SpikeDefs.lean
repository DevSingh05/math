import Variance
noncomputable section
namespace Tetra.Spike

def F (m : ℝ) (z : Row) :=
  (z 0-z 3)^2 + (z 1-z 3)^2 + (z 2-z 3)^2 +
    ((m-2)/(6-2*m))*((z 0-z 3)+(z 1-z 3)+(z 2-z 3))^2

def grows (m : ℝ) (W : I → Row) (u v : Row) : Prop :=
  ∀ a b : ℝ, (a ≠ 0 ∨ b ≠ 0) →
    let z : Row := fun i => a*u i+b*v i
    4/(4-m)*F m z < F m (mv W z)

structure Root (m : ℝ) : Prop where
  eq : m*(4-m)^2=4
  lo : 0.29072<m
  hi : m<0.29073

end Tetra.Spike
