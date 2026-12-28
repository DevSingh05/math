import GlobalFive

/-! Rounding every free coordinate to its nearest grid point displaces
each spatial vertex by at most √3/(2n), strictly less than 0.87/n. -/
noncomputable section
namespace Five.Mesh
open Cells Tetra FourVertex Meter
set_option maxHeartbeats 1600000

theorem rounded {n : ℕ} (p : 0 < (n:ℝ)) {x : Cells.E} (hx : ‖x‖ ≤ 1) :
    ∃ q : Fin 8 → ℤ, (∀ i, |q i| ≤ (n:ℤ)) ∧
      dist (Cells.geom (Cells.grid n q)) (Cells.geom x) < 0.87/(n:ℝ) := by
  let q : Fin 8 → ℤ := fun i => ⌊x i*(n:ℝ)+1/2⌋
  have err (i : Fin 8) : |(q i:ℝ) - x i*n| ≤ 1/2 := by
    have low := Int.floor_le (x i*(n:ℝ)+1/2)
    have high := Int.lt_floor_add_one (x i*(n:ℝ)+1/2)
    rw [abs_le]
    unfold q
    constructor <;> linarith only [low,high]
  have bound (i : Fin 8) : |q i| ≤ (n:ℤ) := by
    have h := (pi_norm_le_iff_of_nonneg zero_le_one).mp hx i
    rw [Real.norm_eq_abs] at h
    have u : |(q i:ℝ)| < (n:ℝ)+1 := by
      have e := abs_add_le ((q i:ℝ)-x i*n) (x i*n)
      rw [sub_add_cancel,abs_mul (x i),abs_of_pos p] at e
      linarith only [e,err i,mul_le_mul_of_nonneg_right h p.le]
    have v : |q i| < (n:ℤ)+1 := by exact_mod_cast u
    omega
  refine ⟨q,bound,?_⟩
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
#print axioms rounded
end Five.Mesh
