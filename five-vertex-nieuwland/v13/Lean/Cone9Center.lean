import Cone9Pivot
/-! In pole-distance units the normalized equator side is below 0.78.
Transferring the nine distances at a floating reference height allows
larger transverse movements near the two ends of the local interval. -/
noncomputable section
namespace Five.Cone9
open Tetra FourVertex Cells Real Box7 LargerMetric
open Nieuwland.Other.LowestNuTriangularBipyramid
set_option maxHeartbeats 3000000
set_option maxRecDepth 22000

private lemma move_dist {P W : Solid} (d : dist W P ≤ 0.000021) (i j : Vertex) :
    |dist (P i) (P j)-dist (W i) (W j)| ≤ 0.000042 := by
  have t (v : Vertex) : dist (W v) (P v) ≤ 0.000021 := (dist_le_pi_dist _ _ v).trans d
  have a := dist_triangle (P i) (W i) (P j)
  have b := dist_triangle (W i) (W j) (P j)
  have c := dist_triangle (W i) (P i) (W j)
  have v := dist_triangle (P i) (P j) (W j)
  rw [dist_comm (P i) (W i)] at a
  rw [dist_comm (P j) (W j)] at v
  rw [abs_le]
  constructor <;> linarith only [a,b,c,v,t i,t j]

private lemma adjusted {a b z y : ℝ} (pa : 0 ≤ a) (pb : 0 ≤ b)
    (p : 0 < z) (u : z ≤ 30) (w : y ≤ 18)
    (k : z*a^2=y) (d : |a-b| ≤ 0.000042) :
    Near (z*b^2) y := by
  have f := mul_le_mul u (k.trans_le w) (by positivity) (by norm_num : (0:ℝ) ≤ 30)
  have ax : z*a ≤ 23.3 := by nlinarith only [f,sq_nonneg (z*a-23.3)]
  have bx : z*b ≤ 23.4 := by
    linarith only [ax,mul_le_mul_of_nonneg_left (abs_le.mp d).1 p.le,u]
  rw [Near,←k,←mul_sub,sq_sub_sq,←mul_assoc,abs_mul,abs_of_nonneg (mul_nonneg p.le (add_nonneg pb pa)),
    abs_sub_comm]
  exact (mul_le_mul (show z*(b+a) ≤ 47 by linarith only [ax,bx]) d
    (abs_nonneg _) (by norm_num)).trans (by norm_num)

theorem sliding {t : ℝ} (h : |t-theta| ≤ 0.00049)
    {W : Solid} (d : dist W (center t) ≤ 0.000021)
    (budget : 38.04*|t-theta| + 60.1*|1-dist (W 0) (W 1)| ≤ 0.019) :
    rigid W := by
  have pt : 1.58 < t := by linarith only [abs_le.mp h,Origin.verified.height.1]
  have bt : t ≤ 1.5811 := by linarith only [abs_le.mp h,Origin.verified.height.2]
  have ut : t^2 ≤ 2.5 := by nlinarith only [pt,bt]
  let g := 12*t^2
  have p : 0 < g := by unfold g;nlinarith only [pt]
  have l : g ≤ 30 := by unfold g; linarith only [ut]
  let σ := Stress.labeling
  let r := 1/(√2*t)
  let Q : Solid := fun i => Real.sqrt g • W (σ i)
  have rp := Real.sqrt_pos.mpr p
  have edge (i j : Vertex) (y : ℝ) (m : y ≤ 18)
      (k : g*Trap.edgeClass r (σ i) (σ j)=y) :
      Near (dist (Q i) (Q j)^2) y := by
    dsimp only [Q]
    rw [dist_smul₀,Real.norm_eq_abs,abs_of_pos rp,mul_pow,Real.sq_sqrt p.le]
    rw [← Trap.measured] at k
    exact adjusted dist_nonneg dist_nonneg p l m k (move_dist d _ _)
  have id : t^2*r^2 = 1/2 := by
    have pn : 0<t := by linarith only [pt]
    unfold r
    rw [div_pow,mul_pow,Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)]
    field_simp
  have low : g*(3*r^2)=18 := by unfold g;linarith only [id]
  have mix : g*(1/4+r^2)=6+3*t^2 := by unfold g;linarith only [id]
  have side : 6+3*t^2 ≤ 18 := by linarith only [ut]
  have w : Nine Q t := by
    refine ⟨edge _ _ _ le_rfl low,edge _ _ _ le_rfl low,edge _ _ _ le_rfl low,?_,?_⟩
    · intro i;fin_cases i <;> apply edge _ _ _ side <;> exact mix
    · intro i;fin_cases i <;> apply edge _ _ _ side <;> exact mix
  have pole : |dist (Q 3) (Q 4)^2-12*theta^2| ≤ 0.019 := by
    dsimp only [Q]
    rw [dist_smul₀,Real.norm_eq_abs,abs_of_pos rp,mul_pow,Real.sq_sqrt p.le]
    let a := dist (W 0) (W 1)
    have close : |1-a| ≤ 0.000042 := by
      have z := move_dist d 0 1
      rw [center,Box7.diameter] at z
      exact z
    have hi : |a+1| ≤ 2.001 := by rw [abs_le];constructor <;> linarith only [abs_le.mp close]
    have f : |g*a^2-g| ≤ 60.1*|1-a| := by
      rw [show g*a^2-g = g*(a+1)*(a-1) by ring,abs_mul,abs_mul g,abs_of_pos p,abs_sub_comm a]
      exact mul_le_mul_of_nonneg_right
        ((mul_le_mul l hi (abs_nonneg _) (by norm_num)).trans (by norm_num)) (abs_nonneg _)
    have q : |g-12*theta^2| ≤ 38.04*|t-theta| := by
      have x : |t+theta| ≤ 3.17 := by
        rw [abs_le]
        constructor <;> linarith only [pt,bt,Origin.verified.height.1,Origin.verified.height.2]
      rw [show g-12*theta^2 = 12*(t+theta)*(t-theta) by unfold g;ring,abs_mul,abs_mul]
      exact mul_le_mul_of_nonneg_right
        ((mul_le_mul_of_nonneg_left x (abs_nonneg (12:ℝ))).trans (by norm_num)) (abs_nonneg _)
    change |g*a^2-12*theta^2| ≤ _
    exact (abs_sub_le _ g _).trans ((add_le_add f q).trans (by rw [add_comm];exact budget))
  obtain ⟨lo,eq⟩ := Pivot.comparison pt ut w pole
  have eqn : number (hull Q) = number (hull (W ∘ σ)) :=
    Move.rebase (AffineIsometryEquiv.refl ℝ Space) rp.ne' (W ∘ σ)
  rw [Meter.reindex W σ] at eqn
  exact ⟨lo.trans_eq eqn,fun low => pull W _ rp (AffineIsometryEquiv.refl ℝ Space) σ
    (eq (eqn.trans_le low))⟩

theorem near {t : ℝ} (h : |t-theta| ≤ 0.00043)
    {W : Solid} (d : dist W (center t) ≤ 0.000021) : rigid W := by
  have z := move_dist d 0 1
  rw [center,Box7.diameter] at z
  exact sliding (by linarith only [h]) d (by linarith only [h,z])

theorem anchored {t : ℝ} (h : |t-theta| ≤ 0.00049)
    {x : Cells.E} (d : dist (geom x) (center t) ≤ 0.000021) : rigid (geom x) := by
  apply sliding h d
  rw [Box7.diameter,sub_self,abs_zero]
  linarith only [h]
#print axioms near
#print axioms anchored
end Five.Cone9

noncomputable section
namespace Five.Cone9
open Tetra FourVertex Cells Real Box7
open Nieuwland.Other.LowestNuTriangularBipyramid
set_option maxHeartbeats 2300000
set_option maxRecDepth 18000

private lemma translate {δ : ℝ} (h : |δ| ≤ 0.000309) :
    |theta/(1+δ)-theta| ≤ 1.582*|δ| ∧ center (theta/(1+δ)) = RadialTube.center δ := by
  have p : 0 < 1+δ := by linarith only [abs_le.mp h]
  have a : 0 < theta := by linarith only [Origin.verified.height.1]
  constructor
  · rw [show theta/(1+δ)-theta = -(theta/(1+δ))*δ by field_simp;ring,
      abs_mul,abs_neg,abs_of_pos (div_pos a p)]
    apply mul_le_mul_of_nonneg_right _ (abs_nonneg _)
    rw [div_le_iff₀ p]
    linarith only [Origin.verified.height.2,abs_le.mp h]
  · rw [center,RadialTube.center,Trap.radius]
    rw [show 1/(√2*(theta/(1+δ))) = (1+δ)*(1/(√2*theta)) by field_simp]

theorem radial {δ : ℝ} (h : |δ| ≤ 0.00027) {W : Solid}
    (d : dist W (RadialTube.center δ) ≤ 0.000021) : rigid W := by
  obtain ⟨l,e⟩ := translate (δ:=δ) (by linarith only [h])
  rw [←e] at d
  exact near (by linarith only [l,h]) d

theorem prism {δ : ℝ} (h : |δ| ≤ 0.000309) {x : Cells.E}
    (a : ∀ i, |x i - Trap.chartR ((1+δ)*Trap.radius) i| ≤ 0.000012) : rigid (geom x) := by
  obtain ⟨l,e⟩ := translate h
  apply anchored (t:=theta/(1+δ)) (by linarith only [l,h])
  rw [e]
  apply (dist_pi_le_iff (by norm_num : (0:ℝ) ≤ 0.000021)).mpr
  intro i
  have d (j : Fin 3) : |geom x i j-RadialTube.center δ i j| ≤ 0.000012 := by
    norm_num at a
    fin_cases i <;> fin_cases j <;> norm_num [RadialTube.center,geom,data] <;> exact a _
  have u (j : Fin 3) : dist (geom x i j) (RadialTube.center δ i j)^2 ≤ (0.000012:ℝ)^2 := by
    rw [Real.dist_eq]
    exact pow_le_pow_left₀ (abs_nonneg _) (d j) _
  apply le_of_sq_le_sq _ (by norm_num)
  rw [EuclideanSpace.dist_sq_eq,Fin.sum_univ_three]
  linarith only [u 0,u 1,u 2]
#print axioms radial
#print axioms prism
end Five.Cone9
