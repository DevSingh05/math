import Basic
noncomputable section
namespace Tetra
def active (W : I → Row) : Finset (I × I) :=
  Finset.univ.filter fun p : I × I => 0 < W p.1 p.2
def stochastic (W : I → Row) := ∀ i : I, Bary (W i)
def mv (W : I → Row) (x : Row) : Row := fun i => ∑ j, W i j * x j
def variance (v : Row) : ℝ := 4*(∑ i, (v i)^2) - (∑ i, v i)^2
def grows (W : I → Row) (u v : Row) : Prop :=
  ∀ a b : ℝ, (a ≠ 0 ∨ b ≠ 0) →
    let z : Row := fun i => a*u i+b*v i
    (18-12*Real.sqrt 2) * variance z < variance (mv W z)
end Tetra
