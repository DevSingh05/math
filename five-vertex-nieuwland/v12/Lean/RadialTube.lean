import RadialBoxMetric

/-! The common multiplier balances the two edge classes exactly.
This leaves a linear budget for arbitrary displacements of the five
vertices, with no test on the inter-pole edge. -/
noncomputable section
namespace Five.RadialTube
open Tetra Real FourVertex Cells Trap Box7 Passage5 RadialBox.Window
open Nieuwland.Other.LowestNuTriangularBipyramid
set_option maxHeartbeats 2600000
set_option maxRecDepth 24000

def center (δ : ℝ) := geom (chartR ((1+δ)*Trap.radius))

private def denom (δ : ℝ) : ℝ := 24*(1+δ)^2+3*theta^2
private def balance (δ : ℝ) : ℝ := (24+3*theta^2)/denom δ
private def scale (δ : ℝ) : ℝ := 12*theta^2*balance δ

private lemma normalized {δ : ℝ} (h : |δ| ≤ 0.000234) :
    0 < scale δ ∧ scale δ ≤ 30.1 ∧
    |scale δ*(3*((1+δ)*Trap.radius)^2)-18| ≤ 8.59*|δ| ∧
    |scale δ*(1/4+((1+δ)*Trap.radius)^2)-(6+3*theta^2)| ≤ 8.59*|δ| := by
  have tlo : 2.49 ≤ theta^2 := by nlinarith only [Origin.verified.height.1]
  have thi := theta_sq.2
  have q : (1-0.000234)^2 ≤ (1+δ)^2 :=
    pow_le_pow_left₀ (by norm_num) (by linarith only [abs_le.mp h]) _
  have b : 31.45 ≤ denom δ := by unfold denom;linarith only [q,tlo]
  have p : 0 < denom δ := by linarith only [b]
  have pb : 0 < balance δ := div_pos (by positivity) p
  have ub : balance δ ≤ 1.002 := by
    rw [balance,div_le_iff₀ p]
    linarith only [b,thi]
  have z : 0 < 12*theta^2 := by linarith only [tlo]
  refine ⟨mul_pos z pb, (mul_le_mul (show 12*theta^2 ≤ 30 by linarith only [thi]) ub
    pb.le (by norm_num)).trans (by norm_num),?_⟩
  have r : theta^2*((1+δ)*Trap.radius)^2 = (1+δ)^2/2 := by
    have e : theta ≠ 0 := by linarith only [Origin.verified.height.1]
    rw [Trap.radius,mul_pow,div_pow,mul_pow,sq_sqrt (by norm_num : (0:ℝ) ≤ 2)]
    field_simp
  have eq0 : balance δ * denom δ = 24+3*theta^2 := div_mul_cancel₀ _ p.ne'
  have v : |54*theta^2*δ*(2+δ)| ≤ 8.59*|δ| * denom δ := by
    rw [abs_mul,abs_mul,abs_of_nonneg (show 0 ≤ 54*theta^2 by positivity),
      abs_of_nonneg (show 0 ≤ 2+δ by linarith only [abs_le.mp h])]
    have g : 54*theta^2*(2+δ) ≤ 8.59*denom δ := by
      have u := mul_le_mul (show 54*theta^2 ≤ 135 by linarith only [thi])
        (show 2+δ ≤ 2.000234 by linarith only [abs_le.mp h])
        (by linarith only [abs_le.mp h]) (by norm_num : (0:ℝ) ≤ 135)
      linarith only [b,u]
    linarith only [mul_le_mul_of_nonneg_right g (abs_nonneg δ)]
  have main : |balance δ*(18*(1+δ)^2)-18| ≤ 8.59*|δ| := by
    apply (mul_le_mul_iff_left₀ p).mp
    rw [←abs_of_pos p, ←abs_mul,abs_of_pos p]
    have eq : (balance δ*(18*(1+δ)^2)-18)*denom δ = 54*theta^2*δ*(2+δ) := by
      rw [sub_mul,mul_right_comm,eq0,denom]
      ring
    rwa [eq]
  have mix : balance δ*(3*theta^2+6*(1+δ)^2)-(6+3*theta^2) =
      -(balance δ*(18*(1+δ)^2)-18) := by
    unfold denom at eq0
    linarith only [eq0]
  rw [show scale δ*(3*((1+δ)*Trap.radius)^2) = balance δ*(18*(1+δ)^2) by
        unfold scale; linarith only [congrArg (balance δ * ·) r],
      show scale δ*(1/4+((1+δ)*Trap.radius)^2) = balance δ*(3*theta^2+6*(1+δ)^2) by
        unfold scale; linarith only [congrArg (balance δ * ·) r],
      mix,abs_neg]
  exact ⟨main,main⟩

private lemma transfer {a b z y ε t : ℝ} (pa : 0 ≤ a) (pb : 0 ≤ b)
    (p : 0 < z) (u : z ≤ 30.1) (w : y ≤ 18)
    (k : |z*a^2-y| ≤ t) (d : |a-b| ≤ 2*ε)
    (e : ε ≤ 0.000022) (budget : t+94*ε ≤ 0.00200077) :
    Close (z*b^2) y := by
  have ep : 0 ≤ ε := by linarith only [d,abs_nonneg (a-b)]
  have f := mul_le_mul u (show z*a^2 ≤ 18.003 by linarith only [w,abs_le.mp k,budget,ep])
    (by positivity) (by norm_num : (0:ℝ) ≤ 30.1)
  have ax : z*a ≤ 23.3 := by nlinarith only [f,sq_nonneg (z*a-23.3)]
  have bx : z*b ≤ 23.4 := by
    linarith only [ax,mul_le_mul_of_nonneg_left (abs_le.mp d).1 p.le,
      mul_le_mul u e ep (by norm_num)]
  have r : |z*a^2-z*b^2| ≤ 47*(2*ε) := by
    rw [←mul_sub,sq_sub_sq,←mul_assoc,abs_mul,abs_of_nonneg (mul_nonneg p.le (add_nonneg pa pb))]
    exact mul_le_mul (by linarith only [ax,bx]) d (abs_nonneg _) (by norm_num)
  rw [Close,abs_le]
  constructor <;> linarith only [abs_le.mp k,abs_le.mp r,budget]

theorem tube {δ ε : ℝ} (h : |δ| ≤ 0.000234) (e : ε ≤ 0.000022)
    (u : 8.59*|δ|+94*ε ≤ 0.00200077) {W : Solid} (d : dist W (center δ) ≤ ε) :
    rigid W := by
  obtain ⟨p,l,a,b⟩ := normalized h
  let g := scale δ
  let σ := Stress.labeling
  let P := center δ
  let Q : Solid := fun i => Real.sqrt g • W (σ i)
  have rp : 0 < Real.sqrt g := Real.sqrt_pos.mpr p
  have edge (i j : Vertex) (y : ℝ) (m : y ≤ 18)
      (k : |scale δ*edgeClass ((1+δ)*Trap.radius) (σ i) (σ j)-y| ≤ 8.59*|δ|) :
      Close (dist (Q i) (Q j)^2) y := by
    have t (v : Vertex) : dist (W v) (P v) ≤ ε := (dist_le_pi_dist _ _ v).trans d
    have r : |dist (P (σ i)) (P (σ j))-dist (W (σ i)) (W (σ j))| ≤ 2*ε := by
      have a := dist_triangle (P (σ i)) (W (σ i)) (P (σ j))
      have b := dist_triangle (W (σ i)) (W (σ j)) (P (σ j))
      have c := dist_triangle (W (σ i)) (P (σ i)) (W (σ j))
      have v := dist_triangle (P (σ i)) (P (σ j)) (W (σ j))
      rw [dist_comm (P (σ i)) (W (σ i))] at a
      rw [dist_comm (P (σ j)) (W (σ j))] at v
      rw [abs_le]
      constructor <;> linarith only [a,b,c,v,t (σ i),t (σ j)]
    dsimp only [Q]
    rw [dist_smul₀,Real.norm_eq_abs,abs_of_pos rp,mul_pow,Real.sq_sqrt p.le]
    rw [← Trap.measured] at k
    exact transfer dist_nonneg dist_nonneg p l m k r e u
  have side : 6+3*theta^2 ≤ 18 := by linarith only [theta_sq.2]
  have n : NineBounds Q theta := by
    refine ⟨edge _ _ _ le_rfl a,edge _ _ _ le_rfl a,edge _ _ _ le_rfl a,?_,?_⟩
    · intro i;fin_cases i <;> apply edge _ _ _ side <;> exact b
    · intro i;fin_cases i <;> apply edge _ _ _ side <;> exact b
  have eq : number (hull Q) = number (hull (W ∘ σ)) :=
    Move.rebase (AffineIsometryEquiv.refl ℝ Space) rp.ne' (W ∘ σ)
  rw [Meter.reindex W σ] at eq
  exact ⟨(RadialBox.Window.distance _ n).1.trans_eq eq,fun low =>
    pull W _ rp (AffineIsometryEquiv.refl ℝ Space) σ (rigidity _ n (eq.trans_le low)).1⟩

theorem thick {δ : ℝ} (h : |δ| ≤ 0.0002)
    {W : Solid} (d : dist W (center δ) ≤ 0.0000029) : rigid W :=
  tube (by linarith only [h]) (by norm_num) (by linarith only [h]) d

theorem extended {δ : ℝ} (h : |δ| ≤ 0.00022)
    {W : Solid} (d : dist W (center δ) ≤ 1/1000000) : rigid W :=
  tube (by linarith only [h]) (by norm_num) (by linarith only [h]) d

theorem cube {δ : ℝ} (h : |δ| ≤ 0.0002)
    {x : Cells.E} (a : ∀ i, |x i-chartR ((1+δ)*Trap.radius) i| ≤ 0.00000167) :
    rigid (geom x) := by
  apply thick h
  apply (dist_pi_le_iff (by norm_num : (0:ℝ) ≤ 0.0000029)).mpr
  intro i
  have d (j : Fin 3) : |geom x i j-center δ i j| ≤ 0.00000167 := by
    norm_num at a
    fin_cases i <;> fin_cases j <;> norm_num [center,geom,data] <;> exact a _
  have u (j : Fin 3) : dist (geom x i j) (center δ i j)^2 ≤ (0.00000167:ℝ)^2 := by
    rw [Real.dist_eq]
    exact pow_le_pow_left₀ (abs_nonneg _) (d j) _
  apply le_of_sq_le_sq _ (by norm_num)
  rw [EuclideanSpace.dist_sq_eq,Fin.sum_univ_three]
  linarith only [u 0,u 1,u 2]

theorem previous {δ : ℝ} (l : 0.000053 ≤ δ) (r : δ ≤ 0.0001)
    {x : Cells.E} (a : ∀ i, |x i-chartR ((1+δ)*Trap.radius) i| ≤ 0.000000002) :
    rigid (geom x) :=
  cube (δ:=δ) (by rw [abs_le];constructor <;>linarith only [l,r])
    (fun i => (a i).trans (by norm_num))
#print axioms tube
#print axioms thick
#print axioms extended
#print axioms cube
#print axioms previous
end Five.RadialTube
