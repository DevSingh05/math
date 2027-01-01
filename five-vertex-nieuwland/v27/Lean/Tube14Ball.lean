import Passage13
/-! Balls about points on the, possibly very asymmetric, pole axis.
Treating both sloping faces avoids any lower bound on the shorter height. -/
noncomputable section
namespace Five.Tube14
open Tetra FourVertex Real Metric
open Shape13 (body)
open Ana12 (T t_sq)
set_option maxRecDepth 25000
set_option maxHeartbeats 5200000

lemma guard {x y z u v s w a : ℝ}
    (size : x^2+y^2+z^2 ≤ w^2) (n : u^2+v^2 ≤ 4)
    (p : 0 ≤ a) (edge : (4*s^2+1)*w^2 ≤ a^2) : s*(u*x+v*y)+z ≤ a := by
  have h : (u*x+v*y)^2 ≤ 4*(x^2+y^2) := by
    linarith only [mul_le_mul_of_nonneg_right n (show 0 ≤ x^2+y^2 by positivity),
      sq_nonneg (u*y-v*x)]
  apply le_of_sq_le_sq _ p
  linarith only [edge,mul_le_mul_of_nonneg_left size (show 0 ≤ 4*s^2+1 by positivity),
    mul_le_mul_of_nonneg_left h (show 0≤s^2+1/4 by positivity),
    sq_nonneg ((u*x+v*y)/2-2*s*z)]

def pole (c : ℝ) : Space := !₂[0,0,c]

theorem core_ball {h b c w : ℝ} (ph : 0<h) (pb : 0<b)
    (a : 0≤h+c) (d : 0≤b-c)
    (low : (4*h^2+1)*w^2 ≤ (h+c)^2) (high : (4*b^2+1)*w^2 ≤ (b-c)^2) :
    closedBall (pole c) w ⊆ hull (body h b) := by
  intro z m
  have len := pow_le_pow_left₀ dist_nonneg (mem_closedBall.mp m) 2
  rw [EuclideanSpace.dist_sq_eq,Fin.sum_univ_three] at len
  norm_num [Real.dist_eq,sq_abs,pole] at len
  let α := max 0 (-(z 2))/h
  let β := max 0 (z 2)/b
  have sum : α*(-h)+β*b=z 2 := by
    unfold α β
    rw [mul_neg,div_mul_cancel₀ _ ph.ne',div_mul_cancel₀ _ pb.ne']
    rcases le_total 0 (z 2) with p|p
    · rw [max_eq_left (by linarith),max_eq_right p];ring
    rw [max_eq_right (by linarith),max_eq_left p];ring
  let k := 1-α-β
  have form (u v : ℝ) (n : u^2+v^2 ≤ 4) : u*z 0+v*z 1 ≤ k := by
    rcases le_total 0 (z 2) with p|p
    · have s := guard len n d high
      unfold k α β
      rw [max_eq_left (by linarith),zero_div,max_eq_right p]
      apply le_of_mul_le_mul_right _ pb
      rw [sub_mul, div_mul_cancel₀ _ pb.ne']
      linarith only [s]
    have s := guard (x:=z 0) (y:=z 1) (z:= -(z 2-c)) (by rw [neg_sq];exact len) n a low
    unfold k α β
    rw [max_eq_right (by linarith),max_eq_left p,zero_div,sub_zero]
    apply le_of_mul_le_mul_right _ ph
    rw [sub_mul,div_mul_cancel₀ _ ph.ne']
    linarith only [s]
  let f : Vertex → ℝ := ![(k-z 1-T*z 0)/3,(k-z 1+T*z 0)/3,(k+2*z 1)/3,α,β]
  have tot : ∑ i, f i = 1 := by norm_num [Fin.sum_univ_five,f,k];ring
  have nn : ∀ i ∈ Finset.univ, 0 ≤ f i := by
    intro i _
    fin_cases i <;> norm_num [f]
    · linarith only [form T 1 (by linarith only [t_sq])]
    · linarith only [form (-T) 1 (by linarith only [t_sq])]
    · linarith only [form 0 (-2) (by norm_num)]
    · exact div_nonneg (le_max_left _ _) ph.le
    exact div_nonneg (le_max_left _ _) pb.le
  have eq : ∑ i, f i • body h b i=z := by
    ext j
    fin_cases j <;> norm_num [Fin.sum_univ_five,f,Shape13.body,Ana12.model,Ana12.A,Ana12.B,Ana12.C]
    · linear_combination (z 0/3)*t_sq
    · ring
    linarith only [sum]
  rw [←eq]
  exact (convex_convexHull ℝ _).sum_mem nn tot (fun i _ => subset_convexHull _ _ (Set.mem_range_self i))

theorem wide {h b w : ℝ} (ph : 0<h) (pb : 0<b) (pw : 0 < w)
    (enough : 2*w ≤ (1-2*w)*(h+b)) :
    ∃ z, closedBall z w ⊆ hull (body h b) := by
  let c := w*(1+2*h)-h
  have p : w*(1+2*h) ≤ h+c := by unfold c;linarith
  have q : w*(1+2*b) ≤ b-c := by unfold c;linarith only [enough]
  refine ⟨_,core_ball (c:=c) ph pb (by linarith [mul_pos pw ph]) (by linarith [mul_pos pw pb]) ?_ ?_⟩
  · linarith only [pow_le_pow_left₀ (by positivity) p 2,mul_nonneg ph.le (sq_nonneg w)]
  linarith only [pow_le_pow_left₀ (by positivity) q 2,mul_nonneg pb.le (sq_nonneg w)]

theorem main_ball {h b : ℝ} (ph : 1.095 ≤ h) (o : h ≤ b) :
    closedBall (pole 0) 0.45 ⊆ hull (body h b) := by
  apply core_ball (by linarith) (by linarith) (by linarith) (by linarith)
  · nlinarith only [ph]
  nlinarith only [show 1.095 ≤ b from ph.trans o]
#print axioms wide
#print axioms main_ball
end Five.Tube14
