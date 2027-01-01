import Passage14
noncomputable section
namespace Five.Drift15
open Tetra FourVertex Box7 Real
open Nieuwland.Other.LowestNuTriangularBipyramid
open Ana12 (A B T model t_sq)
open Five.LargerMetric (Nine Near)
set_option maxHeartbeats 5800000
set_option maxRecDepth 31000

def localSize (a h : ℝ) :=
    (a ≤ 0.00009 ∧ 1.11757 ≤ h ∧ h ≤ 1.11765)

lemma read {x y h a j k : ℝ} (pa : 0≤a) (sz : localSize a h)
    (p : x^2+y^2 ≤ a^2) (z : j^2+k^2=1) :
    |6*((x-j)^2+(y-k)^2+h^2)-(6+3*theta^2)| ≤ 0.002 := by
  have u := Ana12.cauchy pa (by norm_num : (0:ℝ)≤1) p (show j^2+k^2≤(1:ℝ)^2 by linarith only [z])
  have l := Ana12.cauchy pa (by norm_num : (0:ℝ)≤1) p
    (show (-j)^2+(-k)^2 ≤ (1:ℝ)^2 by linarith only [z])
  obtain ⟨e,f⟩ := Origin.verified.height
  rw [abs_le]
  obtain ⟨a1,h0,h1⟩ := sz; constructor <;>
    nlinarith only [u,l,e,f,a1,h0,h1,p,z,pa,sq_nonneg x,sq_nonneg y]

lemma near {x y h u v b a : ℝ}
    (pa : 0≤a) (sz1 : localSize a h) (sz2 : localSize a b)
    (rad : x^2+y^2 ≤ a^2) (oth : u^2+v^2 ≤ a^2) :
    rigid (model 1 x y h u v b) := by
  let P := model 1 x y h u v b
  let Q := fun i => Real.sqrt 6 • P i
  have rp : 0 < Real.sqrt 6 := by positivity
  have eq : number (hull Q) = number (hull P) :=
    Move.rebase (AffineIsometryEquiv.refl ℝ Space) rp.ne' P
  have z (i j : Vertex) : dist (Q i) (Q j)^2=6*dist (P i) (P j)^2 := by
    simp only [Q,dist_smul₀,Real.norm_eq_abs,abs_of_pos rp,mul_pow,Real.sq_sqrt (by norm_num : (0:ℝ)≤6)]
  have t (i : Fin 3) :
      P i.castSucc.castSucc 0 ^2 + P i.castSucc.castSucc 1^2=1 ∧ P i.castSucc.castSucc 2=0 := by
    fin_cases i <;> norm_num [P,model,A,B,Ana12.C] <;> linarith only [t_sq]
  have m : Nine Q theta := by
    refine ⟨?_,?_,?_,?_,?_⟩
    · rw [Near,z,EuclideanSpace.dist_sq_eq,Fin.sum_univ_three]
      norm_num [P,model,A,B,Real.dist_eq,sq_abs,abs_le]
      constructor <;> linarith only [t_sq]
    · rw [Near,z,EuclideanSpace.dist_sq_eq,Fin.sum_univ_three]
      norm_num [P,model,A,Ana12.C,Real.dist_eq,sq_abs,abs_le]
      constructor <;> linarith only [t_sq]
    · rw [Near,z,EuclideanSpace.dist_sq_eq,Fin.sum_univ_three]
      norm_num [P,model,B,Ana12.C,Real.dist_eq,sq_abs,abs_le]
      constructor <;> linarith only [t_sq]
    · intro i
      rw [Near,z,EuclideanSpace.dist_sq_eq,Fin.sum_univ_three,(t i).2]
      simp only [Real.dist_eq,sq_abs,sub_zero]
      change |6*((x-_)^2+(y-_)^2+(-1*h)^2)-_| ≤ _
      rw [neg_one_mul,neg_sq]
      exact read pa sz1 rad (t i).1
    intro i
    rw [Near,z,EuclideanSpace.dist_sq_eq,Fin.sum_univ_three,(t i).2]
    simp only [Real.dist_eq,sq_abs,sub_zero]
    change |6*((u-_)^2+(v-_)^2+(1*b)^2)-_| ≤ _
    rw [one_mul]
    exact read pa sz2 oth (t i).1
  refine ⟨(Passage5.distance_nine _ m).1.trans_eq eq,fun r => ?_⟩
  exact Box7.pull _ _ rp (AffineIsometryEquiv.refl ℝ Space) (Equiv.refl Vertex)
    (Passage5.metric_nine _ m (eq.trans_le r)).1
#print axioms near
end Five.Drift15
