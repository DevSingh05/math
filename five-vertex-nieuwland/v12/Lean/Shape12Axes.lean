import Shape12Ordered
import Shape12Ball
import Shape12Slab

/-! Select directions away from both coordinate degeneracies of every
waist chord, using only seven candidate offsets. -/
noncomputable section
namespace Five.Shape12
open Tetra Five.Swivel
open scoped RealInnerProductSpace
set_option maxHeartbeats 3600000
set_option maxRecDepth 28000

lemma near {a b p q d : ℝ} (pd : 0 < d) (u : |a-p| ≤ 0.77*d) (v : |b-q| ≤ 0.6*d) :
    dist (G a b) (G p q) ≤ 0.98*d := by
  apply le_of_sq_le_sq _ (by positivity)
  rw [EuclideanSpace.dist_sq_eq,Fin.sum_univ_three]
  simp only [Real.dist_eq,sq_abs]
  change (a-p)^2+(b-q)^2+((1:ℝ)-1)^2 ≤ _
  have l := sq_le_sq.mpr (u.trans (le_abs_self _))
  have r := sq_le_sq.mpr (v.trans (le_abs_self _))
  linarith only [l,r,sq_nonneg d]

theorem chooseAxes (P : Solid) (I : Finset Vertex) (few : I.card ≤ 4)
    (p q m : ℝ) (pm : 0 < m) (sm : m ≤ 1/1000) :
    ∃ a b : ℝ, dist (G a b) (G p q) ≤ 0.98*(weight p q*m) ∧
    (m/2)^2 ≤ a^2+b^2 ∧ ∀ i ∈ I, ∀ j ∈ I,
      let x := ⟪X a b, P i - P j⟫
      let y := ⟪Y a b, P i - P j⟫
      (m/15)^2*(1+(a^2+b^2))*x^2 ≤ (a^2+b^2)*y^2 ∧
      (m/15)^2*(1+(a^2+b^2))*y^2 ≤ (a^2+b^2)*x^2 := by
  have w := mul_pos (weight_pos p q) pm
  have same (a b : ℝ) (i j : Vertex) :
      ⟪X a b, P i - P j⟫ = a*(P i 1-P j 1)-b*(P i 0-P j 0) ∧
      ⟪Y a b, P i - P j⟫ = a*(P i 0-P j 0)+b*(P i 1-P j 1) := by
    simp [X,Y,EuclideanSpace.inner_eq_star_dotProduct,dotProduct,Fin.sum_univ_three]
    constructor <;> ring
  rcases le_total |q| |p| with l|l
  · obtain ⟨a,b,x,y,z,h⟩ := Test.ordered I few p q m pm sm l (fun i => P i 0) (fun i => P i 1)
    refine ⟨a,b,near w x y,z,?_⟩
    intro i hi j hj
    dsimp only
    rw [(same a b i j).1,(same a b i j).2]
    exact h i hi j hj
  obtain ⟨a,b,x,y,z,h⟩ := Test.ordered I few q p m pm sm l (fun i => P i 1) (fun i => P i 0)
  rw [weight_symm q p] at x y
  refine ⟨b,a,?_,by linarith only [z],?_⟩
  · have g := near w x y
    have e : dist (G b a) (G p q) = dist (G a b) (G q p) := by
      apply (sq_eq_sq₀ dist_nonneg dist_nonneg).mp
      rw [EuclideanSpace.dist_sq_eq,EuclideanSpace.dist_sq_eq,Fin.sum_univ_three,Fin.sum_univ_three]
      simp only [Real.dist_eq,sq_abs]
      change (b-p)^2+(a-q)^2+((1:ℝ)-1)^2 = (a-q)^2+(b-p)^2+((1:ℝ)-1)^2
      ring
    rwa [e]
  intro i hi j hj
  dsimp only
  rw [(same b a i j).1,(same b a i j).2]
  have g := h i hi j hj
  unfold Test.angle at g
  rw [show b*(P i 1-P j 1)-a*(P i 0-P j 0)= -(a*(P i 0-P j 0)-b*(P i 1-P j 1)) by ring,
    neg_sq,add_comm (b*(P i 0-P j 0)),add_comm (b^2)]
  exact g
#print axioms chooseAxes
end Five.Shape12
