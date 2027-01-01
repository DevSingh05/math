import Passage16
/-! Direct coordinate estimates for all nine squared distances.
Separate bounds on the two horizontal coordinates avoid charging a
vertical change for the full displacement of the equatorial apex. -/
noncomputable section
namespace Five.Tip17
open Tetra FourVertex Real Box7 Cells Trial16 LargerMetric
open Nieuwland.Other.LowestNuTriangularBipyramid
set_option maxRecDepth 32000
set_option maxHeartbeats 5200000

def small (x : Cells.E) : Prop :=
  ∀ i : Fin 8, i≠0 → i≠1 → |x i-tip i|≤0.00001

lemma interval {x l r : ℝ} (p : 0≤l) (a : l≤x) (b : x≤r) : l^2≤x^2 ∧ x^2≤r^2 :=
  ⟨pow_le_pow_left₀ p a 2,pow_le_pow_left₀ (p.trans a) b 2⟩

theorem upper {x : Cells.E} (b : allowed x) (g : small x) (h : 0.8659954≤x 1) :
    rigid (geom x) := by
  obtain ⟨l,r,_⟩ := b
  have a0 : 0.499948≤x 0 ∧ x 0≤0.500052 := by
    constructor <;> nlinarith only [l,r,h,sq_nonneg (x 0-0.500052),sq_nonneg (x 0-0.499948),
      pow_le_pow_left₀ (by norm_num : (0:ℝ)≤0.8659954) h 2]
  have high : x 1≤0.86602541 := by nlinarith only [l,r,sq_nonneg (x 0-1/2)]
  have h0 := interval (by norm_num : (0:ℝ)≤0.499948) a0.1 a0.2
  have h1 := interval (by norm_num : (0:ℝ)≤0.8659954) h high
  have f0 := interval (x:=1-x 0) (by norm_num : (0:ℝ)≤0.499948)
    (show 0.499948≤1-x 0 by linarith only [a0.2]) (show 1-x 0≤0.500052 by linarith only [a0.1])
  have pole (i : Vertex) (j : Fin 3)
      (m : |geom x i 0-0.5|≤0.00001)
      (n : |geom x i 1-0.288675135|≤0.00001)
      (p : abs (abs (geom x i 2)-0.64525335)≤0.00001) :
      Near (18*dist (geom x i) (geom x j.castSucc.castSucc)^2) (6+3*theta^2) := by
    obtain ⟨e,f⟩ := Origin.verified.height
    have z1 := pow_le_pow_left₀ (by norm_num : (0:ℝ)≤1.580541467906) e 2
    have z2 := pow_le_pow_left₀ (by linarith : 0≤theta) f 2
    rw [abs_le] at m n p
    let X := geom x i 0
    let Y := geom x i 1
    have l0 := interval (x:=X) (l:=0.49999) (r:=0.50001) (by norm_num)
      (by unfold X;linarith only [m.1]) (by unfold X;linarith only [m.2])
    have l1 := interval (x:=1-X) (l:=0.49999) (r:=0.50001) (by norm_num)
      (by unfold X;linarith only [m.2]) (by unfold X;linarith only [m.1])
    have l2 := interval (x:=Y) (l:=0.288665135) (r:=0.288685135) (by norm_num)
      (by unfold Y;linarith only [n.1]) (by unfold Y;linarith only [n.2])
    have z := interval (x:=|geom x i 2|) (l:=0.64524335) (r:=0.64526335) (by norm_num)
      (by linarith only [p.1]) (by linarith only [p.2])
    rw [sq_abs] at z
    have yc := interval (x:=x 1-Y) (l:=0.577310265) (r:=0.577360275) (by norm_num)
      (by unfold Y;linarith only [h,n.2]) (by unfold Y;linarith only [high,n.1])
    have xc : (X-x 0)^2≤0.000062^2 := by
      rw [←sq_abs]
      apply pow_le_pow_left₀ (abs_nonneg _)
      rw [abs_le];constructor <;> unfold X <;> linarith only [a0,m]
    rw [Near,abs_le,EuclideanSpace.dist_sq_eq,Fin.sum_univ_three]
    simp only [Real.dist_eq,sq_abs]
    fin_cases j
    · change -0.002≤18*((X-0)^2+(Y-0)^2+(geom x i 2-0)^2)-(6+3*theta^2) ∧
        18*((X-0)^2+(Y-0)^2+(geom x i 2-0)^2)-(6+3*theta^2)≤0.002
      constructor <;> linarith only [l0,l2,z,z1,z2]
    · change -0.002≤18*((X-1)^2+(Y-0)^2+(geom x i 2-0)^2)-(6+3*theta^2) ∧
        18*((X-1)^2+(Y-0)^2+(geom x i 2-0)^2)-(6+3*theta^2)≤0.002
      constructor <;> linarith only [l1,l2,z,z1,z2]
    change -0.002≤18*((X-x 0)^2+(Y-x 1)^2+(geom x i 2-0)^2)-(6+3*theta^2) ∧
      18*((X-x 0)^2+(Y-x 1)^2+(geom x i 2-0)^2)-(6+3*theta^2)≤0.002
    constructor <;> linarith only [xc,sq_nonneg (X-x 0),yc,z,z1,z2]
  let Q := fun i => Real.sqrt 18 • geom x i
  have rp : 0 < Real.sqrt 18 := by positivity
  have eq : number (hull Q) = number (hull (geom x)) :=
    Move.rebase (AffineIsometryEquiv.refl ℝ Space) rp.ne' (geom x)
  have z (i j : Vertex) : dist (Q i) (Q j)^2=18*dist (geom x i) (geom x j)^2 := by
    simp only [Q,dist_smul₀,Real.norm_eq_abs,abs_of_pos rp,mul_pow,Real.sq_sqrt (by norm_num : (0:ℝ)≤18)]
  have d (i : Fin 8) (p : i≠0) (q : i≠1) : |x i-tip i|≤0.00001 := g i p q
  have m : Nine Q theta := by
    refine ⟨?_,?_,?_,?_,?_⟩
    · rw [z,Near,EuclideanSpace.dist_sq_eq,Fin.sum_univ_three]
      norm_num [geom,data,Real.dist_eq,sq_abs]
    · rw [z,Near,EuclideanSpace.dist_sq_eq,Fin.sum_univ_three]
      norm_num [geom,data,Real.dist_eq,sq_abs,abs_le]
      constructor <;> linarith only [h0,h1,l]
    · rw [z,Near,EuclideanSpace.dist_sq_eq,Fin.sum_univ_three]
      norm_num [geom,data,Real.dist_eq,sq_abs,abs_le]
      constructor <;> linarith only [f0,h1,r]
    · intro j;rw [z]
      refine pole _ _ (d 2 (by decide) (by decide)) (d 3 (by decide) (by decide)) ?_
      have k := d 4 (by decide) (by decide)
      change |x 4-0.64525335|≤0.00001 at k
      change abs (abs (x 4)-0.64525335)≤0.00001
      rw [abs_of_pos (show 0<x 4 by linarith only [(abs_le.mp k).1])]
      exact k
    intro j;rw [z]
    refine pole _ _ (d 5 (by decide) (by decide)) (d 6 (by decide) (by decide)) ?_
    have k := d 7 (by decide) (by decide)
    change |x 7- -0.64525335|≤0.00001 at k
    change abs (abs (x 7)-0.64525335)≤0.00001
    rw [abs_of_neg (show x 7<0 by linarith only [(abs_le.mp k).2]),abs_le]
    constructor <;> linarith only [abs_le.mp k]
  refine ⟨(Passage5.distance_nine _ m).1.trans_eq eq,fun r => ?_⟩
  exact Box7.pull _ _ rp (AffineIsometryEquiv.refl ℝ Space) (Equiv.refl Vertex)
    (Passage5.metric_nine _ m (eq.trans_le r)).1
#print axioms upper
end Five.Tip17
