import FitGrowth
import SparseCases
import UpperHard
import Patterns
import Symmetries

noncomputable section
namespace Tetra
open Real Orbit
set_option maxHeartbeats 1800000

private theorem closed_0101 : Closed 0 1 0 1 := by
  intro u v a b ha ha' hb hb'
  have h : W 0 1 0 1 a b = ![![1,0,0,0],![0,1,0,0],![a,1-a,0,0],![b,1-b,0,0]] := by
    funext i j
    fin_cases i <;> fin_cases j <;> rfl
  rw [h]
  exact block_0101 u v a b ha ha' hb hb'

private theorem closed_0102 : Closed 0 1 0 2 := by
  intro u v a b ha ha' hb hb'
  have h : W 0 1 0 2 a b = ![![1,0,0,0],![0,1,0,0],![a,1-a,0,0],![b,0,1-b,0]] := by
    funext i j
    fin_cases i <;> fin_cases j <;> rfl
  rw [h]
  exact block_0102 u v a b ha ha' hb hb'

private theorem closed_0123 : Closed 0 1 2 3 := by
  intro u v a b ha ha' hb hb'
  have h : W 0 1 2 3 a b = ![![1,0,0,0],![0,1,0,0],![a,1-a,0,0],![0,0,b,1-b]] := by
    funext i j
    fin_cases i <;> fin_cases j <;> rfl
  rw [h]
  exact block_0123 u v a b ha ha' hb hb'

private theorem closed_0202 : Closed 0 2 0 2 := by
  intro u v a b ha ha' hb hb'
  have h : W 0 2 0 2 a b = ![![1,0,0,0],![0,1,0,0],![a,0,1-a,0],![b,0,1-b,0]] := by
    funext i j
    fin_cases i <;> fin_cases j <;> rfl
  rw [h]
  exact block_0202 u v a b ha ha' hb hb'

private theorem closed_0203 : Closed 0 2 0 3 := by
  intro u v a b ha ha' hb hb'
  have h : W 0 2 0 3 a b = ![![1,0,0,0],![0,1,0,0],![a,0,1-a,0],![b,0,0,1-b]] := by
    funext i j
    fin_cases i <;> fin_cases j <;> rfl
  rw [h]
  exact block_0203 u v a b ha ha' hb hb'

private theorem closed_0212 : Closed 0 2 1 2 := by
  intro u v a b ha ha' hb hb'
  have h : W 0 2 1 2 a b = ![![1,0,0,0],![0,1,0,0],![a,0,1-a,0],![0,b,1-b,0]] := by
    funext i j
    fin_cases i <;> fin_cases j <;> rfl
  rw [h]
  exact block_0212 u v a b ha ha' hb hb'

private theorem closed_0213 : Closed 0 2 1 3 := by
  intro u v a b ha ha' hb hb'
  have h : W 0 2 1 3 a b = ![![1,0,0,0],![0,1,0,0],![a,0,1-a,0],![0,b,0,1-b]] := by
    funext i j
    fin_cases i <;> fin_cases j <;> rfl
  rw [h]
  exact block_0213 u v a b ha ha' hb hb'

private theorem closed_0223 : Closed 0 2 2 3 := by
  intro u v a b ha ha' hb hb'
  have h : W 0 2 2 3 a b = ![![1,0,0,0],![0,1,0,0],![a,0,1-a,0],![0,0,b,1-b]] := by
    funext i j
    fin_cases i <;> fin_cases j <;> rfl
  rw [h]
  exact block_0223 u v a b ha ha' hb hb'

private theorem closed_2323 : Closed 2 3 2 3 := by
  intro u v a b ha ha' hb hb'
  have h : W 2 3 2 3 a b = ![![1,0,0,0],![0,1,0,0],![0,0,a,1-a],![0,0,b,1-b]] := by
    funext i j
    fin_cases i <;> fin_cases j <;> rfl
  rw [h]
  exact block_2323 u v a b ha ha' hb hb'

/-- No stochastic assignment of the four vertices increases the variance
by a factor greater than q² on an entire two-dimensional space. -/
theorem no_growth (W : I → Row) (u v : Row) (h : stochastic W) : ¬ grows W u v := by
  intro g
  obtain ⟨M,hm,cnt,big⟩ := sparsify W u v h g
  rcases patterns M u v hm cnt big with ⟨T,x,y,t,p,k⟩ | ⟨x,y,z,k⟩ |
      ⟨x,y,a,b,i,j,k,l,ha,ha',hb,hb',ij,kl,hg⟩
  · exact block_repeated x y T t p k
  · exact block_distinct x y z k
  · exact all_cases closed_0101 closed_0102 closed_0123 closed_0202 closed_0203 closed_0212 closed_0213 closed_0223 closed_2323 i j k l ij kl
      x y a b ha ha' hb hb' hg

theorem unit_upper (s : ℝ) (h : Fits unitEdges s) : s ≤ goal := by
  by_contra! gt
  obtain ⟨W,u,v,p,g⟩ := growth_of_fit h gt
  exact no_growth W u v p g

def IsRegular (P : I → Space) : Prop :=
  ∀ i j, i ≠ j → dist (P i) (P j) = longest P

theorem regular_upper (P : I → Space) (hp : AffineIndependent ℝ P)
    (reg : IsRegular P) : nieuwland P ≤ goal := by
  have pd := (lengths_pos hp).1.trans_le (lengths_pos hp).2
  have e : eucl P = regularEdges ((longest P)^2) := by
    funext i j
    unfold eucl regularEdges
    split
    · subst j; simp
    · rw [reg i j (by assumption)]
  have spec : PassageAt P (1/2) := by
    have one : Fits (eucl P) 1 := by
      refine ⟨fun i => P i 0,fun i => P i 1,fun i => P i 2,
        fun i => P i 0,fun i => P i 1,fun i => P i 2,?_,?_,?_⟩
      · intro i j; simp [eucl,EuclideanSpace.dist_sq_eq,Fin.sum_univ_three,Real.dist_eq]
      · intro i j; simp [eucl,EuclideanSpace.dist_sq_eq,Fin.sum_univ_three,Real.dist_eq]
      · intro i
        refine ⟨(fun j => if j=i then 1 else 0),⟨?_,?_⟩,?_,?_⟩
        · intro j; dsimp; split <;> norm_num
        all_goals simp
    exact shrink hp (weak_of_fit hp (e:=eucl P) (fun _ _ => rfl) one) (by norm_num) (by norm_num)
  refine csSup_le ⟨1/2,spec⟩ ?_
  intro s hs
  have fit := fit_of_passage (P:=P) (s:=s) hs
  rw [e] at fit
  exact unit_upper s ((Upper.fit_iff (sq_pos_of_pos pd) s).mp fit)

#print axioms no_growth
#print axioms unit_upper
#print axioms regular_upper
end Tetra
