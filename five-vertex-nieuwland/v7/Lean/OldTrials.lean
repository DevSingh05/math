import RatLocal

/-! A whole interval of radial perturbations includes both former
obstructions. Every admissible rounding of each perturbation passes
the rational nine-edge test, including arbitrary choices at ties. -/
noncomputable section
namespace Five.Box7.OldTrials
open Tetra Cells Real Trap
open Nieuwland.Other.LowestNuTriangularBipyramid
set_option maxRecDepth 18000
set_option maxHeartbeats 1800000

private def relabel : Equiv.Perm Vertex :=
  ⟨![2,3,4,0,1],![3,4,0,1,2],by intro i; fin_cases i <;> rfl,
    by intro i; fin_cases i <;> rfl⟩

private lemma check {r : ℝ} {Q : Solid}
    (d : dist Q (geom (chartR r)) < 0.0000001)
    (h : ∀ i j, dist (geom (chartR r) i) (geom (chartR r) j) ≤ 1)
    (i j : Vertex) (y : ℝ)
    (b : |12*theta^2*edgeClass r (relabel i) (relabel j) - y| < 0.00194) :
    edge 0.00196 Q relabel i j y := by
  have e := perturb d (relabel i) (relabel j) (h _ _)
  rw [measured,abs_le] at e
  rw [abs_lt] at b
  rw [edge,abs_lt]
  constructor <;> linarith only [e,b]

private lemma radial {a : ℝ} (ha : |a-1| ≤ 0.00005388)
    {Q : Solid} (d : dist Q (geom (chartR (a*Trap.radius))) < 0.0000001)
    (h : ∀ i j, dist (geom (chartR (a*Trap.radius)) i) (geom (chartR (a*Trap.radius)) j) ≤ 1) :
    localBox 0.00196 Q := by
  let r := a*Trap.radius
  have p : theta ≠ 0 := by linarith only [Origin.verified.height.1]
  have t : theta^2*r^2 = a^2/2 := by
    rw [show r = a*Trap.radius by rfl,Trap.radius,mul_pow,div_pow,mul_pow,
      Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)]
    field_simp
  have v : (1-0.00005388)^2 ≤ a^2 ∧ a^2 ≤ (1+0.00005388)^2 := by
    rw [abs_le] at ha
    constructor <;> apply pow_le_pow_left₀ <;> linarith only [ha]
  have eq : |12*theta^2*(3*r^2)-18| < 0.00194 := by
    rw [abs_lt]
    constructor <;> linarith only [t,v]
  have mixed : |12*theta^2*(1/4+r^2)-(6+3*theta^2)| < 0.00194 := by
    rw [abs_lt]
    constructor <;> linarith only [t,v]
  refine ⟨relabel,check d h _ _ _ eq,check d h _ _ _ eq,check d h _ _ _ eq,?_,?_,?_⟩
  · intro i; fin_cases i <;> apply check d h <;> exact mixed
  · intro i; fin_cases i <;> apply check d h <;> exact mixed
  · apply check d h
    change |12*theta^2*1-12*theta^2| < 0.00194
    norm_num

theorem neighborhood {δ : ℝ} (hδ : |δ| ≤ 0.00005388)
    {Q : Solid} (d : dist Q (geom (chartR ((1+δ)*Trap.radius))) < 0.0000001) :
    localBox 0.00196 Q := by
  apply radial (a:=1+δ) (by simpa only [add_sub_cancel_left] using hδ) d
  intro i j
  apply le_of_sq_le_sq _ zero_le_one
  rw [measured,one_pow,edgeClass]
  rw [abs_le] at hδ
  have u : ((1+δ)*Trap.radius)^2 ≤ 0.451^2 := by
    apply pow_le_pow_left₀
    · exact mul_nonneg (by linarith only [hδ]) (by linarith only [rb.1])
    · exact (mul_le_mul (show 1+δ ≤ 1.00005388 by linarith only [hδ]) rb.2
        (by linarith only [rb.1]) (by norm_num)).trans (by norm_num)
  split_ifs <;> linarith only [u]

theorem widened_box {Q : Solid} (d : dist Q widened < 0.0000001) :
    localBox 0.00196 Q :=
  radial (a:=1.000004) (by norm_num) d Trap.diam

theorem trial_box {Q : Solid} (d : dist Q SecondTrial.trial < 0.0000001) :
    localBox 0.00196 Q :=
  radial (a:=1.000008) (by norm_num) d SecondTrial.diam

variable {n : ℕ} {q : Fin 8 → ℤ}

private lemma small (hn : 8700000 ≤ n) :
    0.87/(n:ℝ) ≤ 0.0000001 := by
  have h : (8700000:ℝ) ≤ n := by exact_mod_cast hn
  rw [div_le_iff₀ (by linarith only [h] : 0 < (n:ℝ))]
  linarith only [h]

theorem all_roundings (hn : 8700000 ≤ n) {δ : ℝ} (hδ : |δ| ≤ 0.00005388)
    (d : dist (geom (grid n q)) (geom (chartR ((1+δ)*Trap.radius))) < 0.87/(n:ℝ)) :
    localQ n q :=
  localQ_of (neighborhood hδ (d.trans_le (small hn)))

theorem both (hn : 8700000 ≤ n)
    (d : dist (geom (grid n q)) widened < 0.87/(n:ℝ) ∨
      dist (geom (grid n q)) SecondTrial.trial < 0.87/(n:ℝ)) :
    localQ n q := by
  rcases d with d|d
  · exact localQ_of (widened_box (d.trans_le (small hn)))
  · exact localQ_of (trial_box (d.trans_le (small hn)))


/-- The metric criterion includes every choice of a nearest integer in
each coordinate, with no restriction on the direction of tie breaking. -/
theorem nearest_dist {x : Cells.E} (p : 0 < (n:ℝ))
    (err : ∀ i, |(q i:ℝ) - x i*n| ≤ 1/2) :
    dist (geom (grid n q)) (geom x) < 0.87/(n:ℝ) := by
  have e (i : Fin 8) : |grid n q i - x i| ≤ (1/2)/(n:ℝ) := by
    rw [grid,div_sub' p.ne',abs_div,abs_of_pos p]
    apply div_le_div_of_nonneg_right _ p.le
    simpa only [mul_comm (n:ℝ)] using err i
  apply (dist_pi_lt_iff (by positivity : 0 < 0.87/(n:ℝ))).mpr
  intro i
  have d (j : Fin 3) : |geom (grid n q) i j-geom x i j| ≤ (1/2)/(n:ℝ) := by
    fin_cases i <;> fin_cases j <;> norm_num [geom,data] <;>
      first | positivity | exact e _
  have b (j : Fin 3) : dist (geom (grid n q) i j) (geom x i j)^2 ≤ ((1/2)/(n:ℝ))^2 := by
    rw [Real.dist_eq]
    exact pow_le_pow_left₀ (abs_nonneg _) (d j) _
  apply lt_of_pow_lt_pow_left₀ 2 (by positivity)
  rw [EuclideanSpace.dist_sq_eq,Fin.sum_univ_three]
  have u : 3*((1/2)/(n:ℝ))^2 < (0.87/(n:ℝ))^2 := by
    rw [div_pow (1/2:ℝ) (n:ℝ),div_pow (0.87:ℝ) (n:ℝ),←mul_div_assoc]
    apply div_lt_div_of_pos_right _ (by positivity)
    norm_num
  linarith only [b 0,b 1,b 2,u]

theorem nearest (hn : 8700000 ≤ n) {δ : ℝ} (hδ : |δ| ≤ 0.00005388)
    (err : ∀ i, |(q i:ℝ)-chartR ((1+δ)*Trap.radius) i*n| ≤ 1/2) :
    localQ n q :=
  all_roundings hn hδ (nearest_dist (by exact_mod_cast (show 0<n by omega)) err)

/-- Nonvacuity at every allowed resolution. -/
theorem exists_rounding (hn : 8700000 ≤ n) {δ : ℝ} (hδ : |δ| ≤ 0.00005388) :
    ∃ q : Fin 8 → ℤ, (∀ i, |q i| ≤ (n:ℤ)) ∧
      dist (geom (grid n q)) (geom (chartR ((1+δ)*Trap.radius))) < 0.87/(n:ℝ) ∧
      localQ n q := by
  have p : 0 < (n:ℝ) := by exact_mod_cast (show 0<n by omega)
  have hx : ‖chartR ((1+δ)*Trap.radius)‖ ≤ 1 := by
    rw [abs_le] at hδ
    have lo : 0 ≤ (1+δ)*Trap.radius :=
      mul_nonneg (by linarith only [hδ]) (by linarith only [rb.1])
    have hi : (1+δ)*Trap.radius ≤ 0.451 :=
      (mul_le_mul (show 1+δ ≤ 1.00005388 by linarith only [hδ]) rb.2
        (by linarith only [rb.1]) (by norm_num)).trans (by norm_num)
    have sq : √3 ≤ 2 := Real.sqrt_le_iff.mpr (by norm_num)
    have u := mul_le_mul sq hi lo (by norm_num : (0:ℝ) ≤ 2)
    have h := mul_nonneg (sqrt_nonneg 3) lo
    apply (pi_norm_le_iff_of_nonneg zero_le_one).mpr
    intro i
    rw [Real.norm_eq_abs,abs_le]
    fin_cases i <;> norm_num [chartR] <;> constructor <;> linarith only [lo,hi,h,u]
  obtain ⟨q,b,d⟩ := Mesh.rounded p hx
  exact ⟨q,b,d,all_roundings hn hδ d⟩

#print axioms nearest
#print axioms exists_rounding
#print axioms neighborhood
#print axioms all_roundings
#print axioms both
end Five.Box7.OldTrials
