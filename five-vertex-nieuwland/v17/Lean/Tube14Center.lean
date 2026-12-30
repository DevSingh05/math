import Passage13
/-! Compare nine squared lengths against the shorter reference height
and the pole separation directly against the critical height. -/
noncomputable section
namespace Five.Tube14
open Tetra FourVertex Box7 Real LargerMetric Shape13
open Nieuwland.Other.LowestNuTriangularBipyramid
set_option maxHeartbeats 6500000
set_option maxRecDepth 32000

lemma move_dist {P W : Solid} (d : dist W P ≤ 0.00001) (i j : Vertex) :
    |dist (P i) (P j)-dist (W i) (W j)| ≤ 0.00002 := by
  have t (v : Vertex) : dist (W v) (P v) ≤ 0.00001 := (dist_le_pi_dist _ _ v).trans d
  have a := dist_triangle (P i) (W i) (P j)
  have b := dist_triangle (W i) (W j) (P j)
  have c := dist_triangle (W i) (P i) (W j)
  have v := dist_triangle (P i) (P j) (W j)
  rw [dist_comm (P i) (W i)] at a
  rw [dist_comm (P j) (W j)] at v
  rw [abs_le]
  constructor <;> linarith only [a,b,c,v,t i,t j]

lemma move_sq {P W : Solid} (d : dist W P ≤ 0.00001) (i j : Vertex)
    (m : dist (P i) (P j)^2 ≤ 5) :
    |6*dist (P i) (P j)^2-6*dist (W i) (W j)^2| ≤ 0.00054 := by
  let a := dist (P i) (P j)
  let b := dist (W i) (W j)
  have h : |a-b| ≤ 0.00002 := move_dist d i j
  have g : a ≤ 2.24 := by nlinarith only [show a^2 ≤ 5 from m]
  have t : |a+b| ≤ 4.5 := by
    rw [abs_le];constructor <;> linarith only [g,abs_le.mp h,
      show 0 ≤ a from dist_nonneg,show 0 ≤ b from dist_nonneg]
  have k := mul_le_mul h t (abs_nonneg _) (by norm_num)
  rw [←abs_mul,abs_le] at k
  change |6*a^2-6*b^2| ≤ _
  rw [abs_le];constructor <;> linarith only [k]

theorem central {h b : ℝ} (lo : 1.11727 ≤ h) (hi : h ≤ 1.11773)
    (ord : h ≤ b) (same : b-h ≤ 0.0001)
    {W : Solid} (d : dist W (body h b) ≤ 0.00001) : rigid W := by
  let Q := fun i => Real.sqrt 6 • W i
  have rp : 0 < Real.sqrt 6 := by positivity
  have eq : number (hull Q) = number (hull W) :=
    Move.rebase (AffineIsometryEquiv.refl ℝ Space) rp.ne' W
  let t := Real.sqrt (2*h^2)
  have ht : 1.58 < t := Real.lt_sqrt_of_sq_lt (by nlinarith only [lo])
  have t2 : t^2=2*h^2 := Real.sq_sqrt (by positivity)
  have tu : t^2 ≤ 2.5 := by nlinarith only [lo,hi,t2]
  have z (i j : Vertex) : dist (Q i) (Q j)^2=6*dist (W i) (W j)^2 := by
    simp only [Q,dist_smul₀,Real.norm_eq_abs,abs_of_pos rp,mul_pow,Real.sq_sqrt (by norm_num : (0:ℝ)≤6)]
  have e {i j : Vertex} {a : ℝ}
      (m : dist (body h b i) (body h b j)^2 ≤ 5)
      (k : |6*dist (body h b i) (body h b j)^2-a| ≤ 0.00145) :
      Near (dist (Q i) (Q j)^2) a := by
    rw [Near,z,abs_le]
    constructor <;> linarith only [abs_le.mp k,abs_le.mp (move_sq d i j m)]
  have f : 0 ≤ b^2-h^2 ∧ b^2-h^2 ≤ 0.000224 := by
    constructor
    · nlinarith only [ord,lo]
    have a := mul_le_mul_of_nonneg_right same (by linarith : 0 ≤ b+h)
    linarith only [a,hi,same]
  have m : Nine Q t := by
    refine ⟨?_,?_,?_,?_,?_⟩
    all_goals try (intro i; fin_cases i)
    all_goals
      apply e
      all_goals
        rw [EuclideanSpace.dist_sq_eq,Fin.sum_univ_three]
        norm_num [Shape13.body,Ana12.model,Ana12.A,Ana12.B,Ana12.C,Real.dist_eq,sq_abs,abs_le]
        first | linarith only [Ana12.t_sq,t2,f,tu] | (constructor <;> linarith only [Ana12.t_sq,t2,f,tu])
  have pole : |dist (Q 3) (Q 4)^2-12*theta^2| ≤ 0.019 := by
    have u : dist (body h b 3) (body h b 4)^2=(h+b)^2 := by
      rw [EuclideanSpace.dist_sq_eq,Fin.sum_univ_three]
      norm_num [Shape13.body,Ana12.model,Real.dist_eq,sq_abs];ring
    have l : 2.23454 ≤ h+b := by linarith
    have r : h+b ≤ 2.23556 := by linarith
    have v := pow_le_pow_left₀ (by norm_num) l 2
    have w := pow_le_pow_left₀ (by linarith) r 2
    have k := move_sq d 3 4 (by rw [u];linarith)
    rw [u] at k
    obtain ⟨a,c⟩ := Origin.verified.height
    rw [z,abs_le]
    constructor <;> nlinarith only [a,c,v,w,abs_le.mp k]
  have pass := Cone9.Pivot.comparison ht tu m pole
  refine ⟨pass.1.trans_eq eq,fun r => ?_⟩
  exact Box7.pull W _ rp (AffineIsometryEquiv.refl ℝ Space) (Equiv.refl Vertex)
    (pass.2 (eq.trans_le r))
#print axioms central
end Five.Tube14
