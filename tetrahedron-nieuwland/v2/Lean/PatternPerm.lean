import Variance
noncomputable section
namespace Tetra

/-- Barycentric row supported on an edge, with the weight of i first. -/
def edgeRow (i j : I) (a : ℝ) : Row :=
  fun t => if t=i then a else if t=j then 1-a else 0

theorem variance_perm (x : Row) (σ : Equiv.Perm I) :
    variance (x ∘ σ) = variance x := by
  unfold variance
  simp only [Function.comp_apply]
  rw [Equiv.sum_comp σ (fun i => x i ^ 2),Equiv.sum_comp σ x]

theorem permute_grows {W : I → Row} {u v : Row} (g : grows W u v) (σ τ : Equiv.Perm I) :
    grows (fun i j => W (σ i) (τ j)) (u ∘ τ) (v ∘ τ) := by
  intro a b nz
  let z : Row := fun i => a*u i+b*v i
  have ee : mv (fun i j => W (σ i) (τ j)) (z ∘ τ) = (mv W z) ∘ σ := by
    funext i
    exact Equiv.sum_comp τ (fun j => W (σ i) j * z j)
  change (18-12*Real.sqrt 2)*variance (z ∘ τ) <
    variance (mv (fun i j => W (σ i) (τ j)) (z ∘ τ))
  rw [ee,variance_perm,variance_perm]
  exact g a b nz

end Tetra
