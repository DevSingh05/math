import LargerPole
noncomputable section
namespace Five.LargerMetric
open Tetra Real FourVertex Eight
set_option maxHeartbeats 2000000
variable {a b z t : ℝ} {u v : Space}

/-- The two pole readings have opposite sensitivity to a shift of
their midpoint. The centered errors and the mean difference share
the same three errors on each side. They cannot attain all their
individual worst cases simultaneously. -/
lemma shared {A B x y : ℝ}
    (a : |x| ≤ 0.002001) (b : |y| ≤ 0.002001)
    (u : |3*A-x| ≤ 0.004002) (v : |3*B-y| ≤ 0.004002) :
    |A+B-x-y| + (2/3)* |A-B| ≤ 0.005336 := by
  rw [abs_le] at a b u v
  rcases le_total 0 (A+B-x-y) with s|s <;> rcases le_total 0 (A-B) with q|q
  · rw [abs_of_nonneg s,abs_of_nonneg q];linarith only [a,b,u,v]
  · rw [abs_of_nonneg s,abs_of_nonpos q];linarith only [a,b,u,v]
  · rw [abs_of_nonpos s,abs_of_nonneg q];linarith only [a,b,u,v]
  · rw [abs_of_nonpos s,abs_of_nonpos q];linarith only [a,b,u,v]

theorem axial_sum (k : Base a b z) (p : Readings u a b z t) (q : Readings v a b z t)
    (lo : 1.58 < t) (hu : |axis u-(-t)| ≤ 0.0004) (hv : |axis v-t| ≤ 0.0004) :
    9 * |axis u+axis v| ≤ |avg u a b z t-avg v a b z t|+0.00000108 := by
  have d : 3 ≤ |axis u-axis v| :=
    le_trans (by linarith only [lo,abs_le.mp hu,abs_le.mp hv]) (neg_le_abs _)
  have sq : 3 * |axis u+axis v| ≤ |(axis u)^2 - (axis v)^2| := by
    rw [sq_sub_sq,abs_mul,mul_comm |axis u+axis v|]
    exact mul_le_mul_of_nonneg_right d (abs_nonneg _)
  have s : |radial u-radial v| ≤ 0.00000108 := by
    rw [abs_le]
    constructor <;> linarith only [p.square k,q.square k]
  have e : 3*((axis u)^2 - (axis v)^2) =
      avg u a b z t-avg v a b z t - (radial u-radial v) := by
    unfold avg;ring
  have f := abs_sub (avg u a b z t-avg v a b z t) (radial u-radial v)
  rw [←e,abs_mul,abs_of_pos (by norm_num : (0:ℝ)<3)] at f
  linarith only [sq,f,s]

theorem midpoint (k : Base a b z) (p : Readings u a b z t) (q : Readings v a b z t)
    (lo : 1.58 < t) (hu : |axis u-(-t)| ≤ 0.0004) (hv : |axis v-t| ≤ 0.0004)
    (i : Fin 3) : |(u i + v i)/2| ≤ 0.0006 := by
  have d := axial_sum k p q lo hu hv
  have f := shared (p i) (q i) (p.residual i) (q.residual i)
  have seg := abs_le.mp (diagonal k i)
  have b1 := abs_le.mp (p.cross k i)
  have b2 := abs_le.mp (q.cross k i)
  have r := reading u a b z t i
  have s := reading v a b z t i
  have m : |6*(axis u+axis v)| +
      |avg u a b z t + avg v a b z t-error u a b z t i-error v a b z t i| ≤ 0.005337 := by
    rw [abs_mul,abs_of_pos (by norm_num : (0:ℝ)<6)]
    linarith only [d,f]
  have g := abs_add_le (6*(axis u+axis v))
    (avg u a b z t + avg v a b z t-error u a b z t i-error v a b z t i)
  have h := abs_le.mp (g.trans m)
  unfold orth at r s
  rw [abs_le]
  constructor <;> linarith only [h,seg,r,s,b1,b2]

theorem coordinates_bound (k : Base a b z) (p : Readings u a b z t) (q : Readings v a b z t)
    (lo : 1.58 < t) (hu : |axis u-(-t)| ≤ 0.0004) (hv : |axis v-t| ≤ 0.0004) :
    ‖Polar.coordinates t a b u v‖ ≤ 0.0006 := by
  have shift (i : Fin 3) : |(orth v i-orth u i)/2| ≤ 0.0006 := by
    rw [abs_le];constructor <;> linarith only [abs_le.mp (p.small k i),abs_le.mp (q.small k i)]
  have normh : |(axis v-axis u)/2-t| ≤ 0.0006 := by
    rw [abs_le];constructor <;> linarith only [abs_le.mp hu,abs_le.mp hv]
  have tilt (i : Fin 3) : |(v i-u i)/2 - ((v 0-u 0)/2+(v 1-u 1)/2+(v 2-u 2)/2)/3| ≤
      0.0006 := by
    rw [show (v i-u i)/2 - ((v 0-u 0)/2+(v 1-u 1)/2+(v 2-u 2)/2)/3 =
      (orth v i-orth u i)/2 by unfold orth axis;ring]
    exact shift i
  apply (pi_norm_le_iff_of_nonneg (by norm_num : (0:ℝ) ≤ 0.0006)).mpr
  intro i
  rw [Real.norm_eq_abs]
  fin_cases i
  · exact k.fa.trans (by norm_num)
  · exact k.fb.trans (by norm_num)
  · exact midpoint k p q lo hu hv 0
  · exact midpoint k p q lo hu hv 1
  · exact midpoint k p q lo hu hv 2
  · exact tilt 0
  · exact tilt 1
  · change |((v 0-u 0)/2+(v 1-u 1)/2+(v 2-u 2)/2)/3-t| ≤ _
    rw [show ((v 0-u 0)/2+(v 1-u 1)/2+(v 2-u 2)/2)/3-t = (axis v-axis u)/2-t by
      unfold axis;ring]
    exact normh

theorem separate {c : ℝ} (k : Base a b z) (p : Readings u a b z t) (q : Readings v a b z t)
    (hu : |axis u-c| ≤ 0.0004) (hv : |axis v-c| ≤ 0.0004) :
    dist u v ^ 2 < 1 := by
  have f (i : Fin 3) : (u i-v i)^2 ≤ 0.01 := by
    have h := abs_le.mp (p.small k i)
    have l := abs_le.mp (q.small k i)
    unfold orth at h l
    have a : |u i-v i| ≤ 0.1 := by
      rw [abs_le];constructor <;> linarith only [h,l,abs_le.mp hu,abs_le.mp hv]
    nlinarith only [a,abs_nonneg (u i-v i),sq_abs (u i-v i)]
  rw [EuclideanSpace.dist_sq_eq,Fin.sum_univ_three]
  simp only [Real.dist_eq,sq_abs]
  linarith only [f 0,f 1,f 2]
#print axioms midpoint
#print axioms coordinates_bound
end Five.LargerMetric
