import FlexGrid
import TrapWitness
import TrapRepair

/-! Supplement to the fifth edition. A lower limit on the resolution
of a sufficient test. No upper bound at the candidate is required for
the comparison with the *actual* fixed-solid value. -/
noncomputable section
namespace Five.SecondTrial
open Cells Tetra FourVertex Real Mesh Meter Trap Passage5
open Nieuwland.Other.LowestNuTriangularBipyramid
set_option maxHeartbeats 4000000
set_option maxRecDepth 28000

def trialR : ℝ := 1.000008 * Trap.radius
def trial : Solid := geom (chartR trialR)
lemma tb : 0.44 ≤ trialR ∧ trialR ≤ 0.451 := by
  unfold trialR
  constructor <;> linarith [rb.1,rb.2]

theorem in_box : ‖chartR trialR‖ ≤ 1 := by
  have sq : √3 ≤ 2 := Real.sqrt_le_iff.mpr (by norm_num)
  have lo : 0 ≤ √3 := Real.sqrt_nonneg _
  have u := mul_le_mul sq tb.2 (by linarith [tb.1]) (by norm_num : (0:ℝ) ≤ 2)
  have h := mul_nonneg lo (by linarith [tb.1] : 0 ≤ trialR)
  apply (pi_norm_le_iff_of_nonneg zero_le_one).mpr
  intro i;rw [Real.norm_eq_abs,abs_le]
  fin_cases i <;> norm_num [chartR] <;> constructor <;> linarith [tb.1,tb.2]

theorem close : dist trial model < 0.0000037 := by
  have j : |trialR-Trap.radius| ≤ 0.0000036 := by
    rw [trialR,abs_le]; constructor <;> linarith [rb.1,rb.2]
  have k := pow_le_pow_left₀ (abs_nonneg _) j 2
  rw [sq_abs] at k
  have t : (√3*trialR/2-√3*Trap.radius/2)^2 = 3*(trialR-Trap.radius)^2/4 := by
    rw [show √3*trialR/2-√3*Trap.radius/2=√3*(trialR-Trap.radius)/2 by ring,div_pow,mul_pow,
      Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 3)]
    ring
  apply (dist_pi_lt_iff (by norm_num : (0:ℝ)<0.0000037)).mpr
  intro i
  apply lt_of_pow_lt_pow_left₀ 2 (by norm_num)
  rw [EuclideanSpace.dist_sq_eq,Fin.sum_univ_three]
  fin_cases i <;> norm_num [Real.dist_eq,trial,model,geom,data,chartR,sq_abs] <;>
    linarith only [t,k]

theorem misses_nodes {Q : Solid} (d : dist Q trial < 0.0000001) : ¬nearNode Q := by
  rintro ⟨s,_,b⟩
  have l := (dist_triangle trial Q (geom (grid 5 (unshape s)))).trans_lt
    (show dist trial Q + dist Q (geom (grid 5 (unshape s))) < 0.01 by
      rw [dist_comm trial Q];linarith)
  have a := (dist_le_pi_dist _ _ 2).trans_lt l
  rw [dist_eq_norm] at a
  have v := ((trial 2 - geom (grid 5 (unshape s)) 2).norm_apply_le 0).trans_lt a
  rw [Real.norm_eq_abs,abs_lt] at v
  norm_num [trial,geom,grid,data,chartR,unshape] at v
  have m : (2:ℝ) < s.1 := by linarith
  have n : (s.1 : ℝ) < 3 := by linarith
  have u : (2:ℤ) < s.1 := by exact_mod_cast m
  have z : s.1 < (3:ℤ) := by exact_mod_cast n
  omega

theorem diam : ∀ i j, dist (trial i) (trial j) ≤ 1 := by
  intro i j
  apply le_of_sq_le_sq _ zero_le_one
  rw [trial,measured,one_pow,edgeClass]
  have u : trialR^2 ≤ 0.451^2 := by nlinarith only [tb.1,tb.2]
  split_ifs <;> linarith only [u]

theorem escape {Q : Solid} (d : dist Q trial < 0.0000001) : ¬Flex.test Q := by
  rintro ⟨t,pt,ut,σ,f,_,_,_,_,g⟩
  have pair (i j : Vertex) (y : ℝ) (h : Flex.edge t Q σ i j y) :
      |t*(12*theta^2*dist (trial (σ i)) (trial (σ j))^2)-y| ≤ 0.000154 := by
    have e := perturb d (σ i) (σ j) (diam _ _)
    unfold Flex.edge at h
    rw [abs_le] at e h ⊢
    constructor <;> linarith only [h,ut,mul_le_mul_of_nonneg_left e.1 pt.le,mul_le_mul_of_nonneg_left e.2 pt.le]
  have e := pair 3 4 _ g
  have near : 0.9999935 < t := by
    have z : 12*theta^2*dist (trial (σ 3)) (trial (σ 4))^2 ≤ 12*theta^2 :=
      mul_le_of_le_one_right (by positivity) (pow_le_one₀ dist_nonneg (diam (σ 3) (σ 4)))
    by_contra! low
    linarith only [(abs_le.mp e).1,mul_le_mul_of_nonneg_left z pt.le,
      mul_le_mul_of_nonneg_right low (by positivity : (0:ℝ) ≤ 12*theta^2),theta_sq.1]
  have h := pair 1 0 _ f
  have p : theta ≠ 0 := by linarith only [Origin.verified.height.1]
  have r : theta^2*trialR^2 = 1.000008^2/2 := by
    rw [trialR,Trap.radius,mul_pow,div_pow,mul_pow,Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)]
    field_simp
  have y : 0.9999935*2 < t*theta^2 :=
    mul_lt_mul_of_pos_right near (by norm_num : (0:ℝ) < 2) |>.trans_le (mul_le_mul_of_nonneg_left theta_sq.1 pt.le)
  have z := mul_le_mul_of_nonneg_left theta_sq.2 pt.le
  have k := congrArg (fun w : ℝ => t*w) r
  rw [trial,measured,edgeClass,abs_le] at h
  split_ifs at h <;> linarith only [h,y,z,k,ut,near]


/-- Without assuming the proposed value at the candidate, the new grid
contains a shape below the required multiplicative margin relative to
that candidate. This statement concerns the margin only. -/
theorem witness (n : ℕ) (hn : 8700000 ≤ (n:ℝ)) (hi : (n:ℝ) ≤ 160000000) :
    ∃ q : Fin 8 → ℤ, (∀ i, |q i| ≤ (n:ℤ)) ∧ Full (geom (grid n q)) ∧
      diameterTest n (geom (grid n q)) ∧ ¬Flex.test (geom (grid n q)) ∧
      ¬nearNode (geom (grid n q)) ∧
      number (hull (geom (grid n q))) <
        polyhedron.nieuwland * (1+loss n)/(1-loss n) := by
  have pn : 0 < (n:ℝ) := by linarith
  have lo : (0.000038:ℝ) < loss n := (lt_div_iff₀ pn).mpr (by linarith)
  have up : loss n < 1 := (div_lt_one pn).mpr (by linarith)
  obtain ⟨q,b,m⟩ := rounded pn in_box
  let Q := geom (grid n q)
  have d : dist Q trial < 0.0000001 :=
    m.trans_le ((div_le_iff₀ pn).mpr (by linarith))
  have g : dist Q model < 0.000038 * (1/10:ℝ) :=
    (dist_triangle Q trial model).trans_lt (by linarith only [d,close])
  have f : Full model := ⟨_,mem_interior_iff_mem_nhds.mpr
    (Filter.mem_of_superset (_root_.Metric.closedBall_mem_nhds _ (by norm_num : (0:ℝ)<1/10)) Trap.ball)⟩
  obtain ⟨i,j⟩ := Bracket.persist (by norm_num : (0:ℝ) < 0.000038) (by norm_num)
    (_root_.Metric.ball_subset_closedBall.trans Trap.ball) g
  have full := Bracket.inflate (by norm_num : (0:ℝ) < 1-0.000038) f i
  have u := Bracket.ceiling f full (by norm_num) (by norm_num) i j
  refine ⟨q,b,full,diameter_test diam m,escape d,misses_nodes d,u.trans_lt ?_⟩
  have ps := zero_lt_one.trans (Uniform.above_one model f)
  rw [← identify,div_lt_div_iff₀ (by norm_num) (sub_pos.mpr up)]
  linarith only [mul_lt_mul_of_pos_left lo ps]

theorem limit (fixed : polyhedron.nieuwland ≤ Origin.scale) (n : ℕ)
    (hn : 8700000 ≤ (n:ℝ)) (hi : (n:ℝ) ≤ 160000000) : ¬ Flex.exterior n := by
  intro cert
  obtain ⟨q,b,f,m,e,t,k⟩ := witness n hn hi
  have p : 0 < loss n := div_pos (by norm_num) (by linarith)
  have u : loss n < 1 := (div_lt_one (by linarith : 0 < (n:ℝ))).mpr (by linarith)
  exact k.not_ge ((div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right fixed
    (by linarith : 0 ≤ 1+loss n)) (sub_nonneg.mpr u.le)).trans (cert q b f m e t))

#print axioms escape
#print axioms witness
#print axioms limit
end Five.SecondTrial
