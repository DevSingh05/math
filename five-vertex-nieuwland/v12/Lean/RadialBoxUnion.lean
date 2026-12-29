import RadialBoxExamples
import RadialBoxOptimum
import RadialBoxSamples

/-! Continuous regions covered by the stress input checks. -/
namespace Five.RadialBox
open Box7 Box7.Pack Cells Stress
set_option maxHeartbeats 2600000
set_option maxRecDepth 23000

private theorem close {b : ℕ} {x : Cells.E} (a : ∀ i,
    |x i - grid 1000000000000 (Bench.sample b) i| ≤ 0.0000000031) :
    dist (Bench.center b) (geom x) ≤ 0.00000000539 := by
  rw [dist_comm]
  apply (dist_pi_le_iff (by norm_num : (0:ℝ) ≤ 0.00000000539)).mpr
  intro i
  have d (j : Fin 3) : |geom x i j-Bench.center b i j| ≤ 0.0000000031 := by
    norm_num at a
    fin_cases i <;> fin_cases j <;> norm_num [Bench.center,geom,data] <;> exact a _
  have u (j : Fin 3) : dist (geom x i j) (Bench.center b i j)^2 ≤ (0.0000000031:ℝ)^2 := by
    rw [Real.dist_eq]
    exact pow_le_pow_left₀ (abs_nonneg _) (d j) _
  apply le_of_sq_le_sq _ (by norm_num)
  rw [EuclideanSpace.dist_sq_eq,Fin.sum_univ_three]
  linarith only [u 0,u 1,u 2]

theorem every_cube {b : ℕ} (h : b ∈ Bench.samples) {x : Cells.E}
    (a : ∀ i, |x i-grid 1000000000000 (Bench.sample b) i| ≤ 0.0000000031) :
    rigid (geom x) := Bench.continuous h ((close a).trans (by norm_num))

theorem every_block {b : ℕ} (h : b ∈ Bench.samples) {q : Node} {P : Solid}
    (a : InBox q (block (Bench.sample b) 3100))
    (e : dist (geom (grid 1000000000000 q)) P < 0.87/(1000000000000:ℝ)) :
    rigid P := by
  apply Bench.continuous h
  have v : ∀ i, |grid 1000000000000 q i-grid 1000000000000 (Bench.sample b) i| ≤
      0.0000000031 := by
    intro i
    have t : (Bench.sample b i:ℝ)-3100 ≤ q i ∧ (q i:ℝ) ≤ Bench.sample b i + 3100 := by
      exact_mod_cast (show Bench.sample b i - 3100 ≤ q i ∧ q i ≤ Bench.sample b i + 3100 from a i)
    norm_num [grid,abs_le]
    constructor <;> linarith only [t]
  apply (dist_triangle _ (geom (grid 1000000000000 q)) _).trans
  linarith only [close v,e]

private theorem full_cube {c : Node} {k : ℤ} {x : Cells.E}
    (a : ∀ i, |x i - grid 1000000000000 c i| ≤ (k:ℝ)/1000000000000)
    (u : test 1000000000000 (block c k) labeling) :
    rigid (geom x) := by
  let q : Node := fun i => ⌊x i*(1000000000000:ℝ)+1/2⌋
  have err (i) : |(q i:ℝ) - x i*1000000000000| ≤ 1/2 := by
    have lo := Int.floor_le (x i*(1000000000000:ℝ)+1/2)
    have hi := Int.lt_floor_add_one (x i*(1000000000000:ℝ)+1/2)
    rw [abs_le]
    unfold q
    constructor <;> linarith only [lo,hi]
  have v : InBox q (block c k) := by
    intro i
    have t := a i
    norm_num [grid,abs_le] at t
    have low : (c i:ℝ)-(k:ℝ)-1 < q i := by linarith only [t,abs_le.mp (err i)]
    have hi : (q i:ℝ) < c i+(k:ℝ)+1 := by linarith only [t,abs_le.mp (err i)]
    have jl : c i-k-1 < q i := by exact_mod_cast low
    have jh : q i < c i+k+1 := by exact_mod_cast hi
    change c i-k ≤ q i ∧ q i ≤ c i+k
    omega
  apply sound_any v u
  exact OldTrials.nearest_dist (by norm_num) (by simpa only [Nat.cast_ofNat] using err)

theorem larger_cubes {x : Cells.E}
    (a : (∀ i, |x i-grid 1000000000000 fixedQ i| ≤ 0.000018482703) ∨
      (∀ i, |x i-grid 1000000000000 freeQ i| ≤ 0.000015019023)) :
    rigid (geom x) := by
  rcases a with a|a
  · exact full_cube (fun i => (a i).trans (by norm_num)) fixed
  · exact full_cube (fun i => (a i).trans (by norm_num)) free
#print axioms every_cube
#print axioms every_block
#print axioms larger_cubes
end Five.RadialBox
