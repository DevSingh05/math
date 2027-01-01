import Cone9Center

/-! A second argument in the limit of a long polar axis keeps an
absolute radius in pole-distance units, even as the inradius vanishes. -/
noncomputable section
namespace Five.Cone9
open Tetra FourVertex Meter Polar Real Cells
set_option maxHeartbeats 2800000
set_option maxRecDepth 16000

private lemma slender {W : Solid} (hw : Full W) (o : W 0 = O) (e : W 1 = A)
    (bound : ∀ i, i ≠ 0 → i ≠ 1 → dist (W i) O ≤ 0.500014 ∧ dist (W i) A ≤ 0.500014) :
    1.0073 ≤ number (hull W) := by
  obtain ⟨i,pi⟩ := not_flat hw
  obtain ⟨k,_,big⟩ := Finset.exists_max_image Finset.univ (fun i => rad (W i)) Finset.univ_nonempty
  have pos : 0 < rad (W k) := lt_of_lt_of_le (show 0 < rad (W i) by
    exact add_pos_of_pos_of_nonneg (sq_pos_of_ne_zero pi) (sq_nonneg _)) (big i (Finset.mem_univ _))
  have k0 : (0:Vertex) ≠ k := by rintro rfl; norm_num [o,O,rad] at pos
  have k1 : (1:Vertex) ≠ k := by rintro rfl; norm_num [e,A,rad] at pos
  let s := Equiv.swap 2 k
  have s0 : s 0=0 := Equiv.swap_apply_of_ne_of_ne (by decide) k0
  have s1 : s 1=1 := Equiv.swap_apply_of_ne_of_ne (by decide) k1
  have s2 : s 2=k := Equiv.swap_apply_left _ _
  let u := √(rad (W k))
  have pu : 0 < u := sqrt_pos.mpr pos
  have eu : u^2 = rad (W k) := sq_sqrt pos.le
  let p : Space := !₂[W k 0,u,0]
  have r : rad p = rad (W k) := by
    change u^2+(0:ℝ)^2 = _
    rw [eu];ring
  have a : dist (W k) O = dist p O := by
    apply (sq_eq_sq₀ dist_nonneg dist_nonneg).mp
    rw [d0,d0,r];rfl
  have b : dist (W k) A = dist p A := by
    apply (sq_eq_sq₀ dist_nonneg dist_nonneg).mp
    rw [d1,d1,r];rfl
  obtain ⟨f,g0,g1,eq⟩ := carry O A (W k) O A p rfl a b
  let Q := fun i => f ((1:ℝ) • W (s i))
  have w (i) : Q i = f (W (s i)) := by simp [Q]
  have hh : Full (W ∘ s) := by unfold Full;rw [reindex];exact hw

  have j : Q 2=p := by rw [w,s2,eq]
  have q0 : Q 0=O := by rw [w,s0,o,g0]
  have q1 : Q 1=A := by rw [w,s1,e,g1]
  have xr (i) : 0 ≤ Q i 0 ∧ Q i 0 ≤ 1 := by
    by_cases l : s i=0
    · rw [w,l,o,g0];norm_num [O]
    by_cases h : s i=1
    · rw [w,h,e,g1];norm_num [A]
    obtain ⟨aa,bb⟩ := bound (s i) l h
    have m := pow_le_pow_left₀ dist_nonneg aa 2
    have n := pow_le_pow_left₀ dist_nonneg bb 2
    rw [←f.isometry.dist_eq,g0] at m
    rw [←f.isometry.dist_eq,g1] at n
    rw [←w,d0] at m
    rw [←w,d1] at n
    have z : 0 ≤ rad (Q i) := by unfold rad;positivity
    constructor <;> nlinarith only [m,n,z]
  have tiny : u ≤ 1/260 := by
    obtain ⟨aa,bb⟩ := bound k (Ne.symm k0) (Ne.symm k1)
    have m := pow_le_pow_left₀ dist_nonneg aa 2
    have n := pow_le_pow_left₀ dist_nonneg bb 2
    rw [d0] at m
    rw [d1] at n
    apply le_of_sq_le_sq _ (by norm_num)
    linarith only [m,n,eu,sq_nonneg (W k 0-1/2)]
  have max : ∀ i, rad (Q i) ≤ u^2 := by
    intro i
    rw [w,keep f g0 g1,eu];exact big _ (Finset.mem_univ _)
  have eq : number (hull Q) = number (hull W) := by
    rw [show Q=(fun i => f ((1:ℝ) • (W ∘ s) i)) from rfl,Move.rebase f one_ne_zero,reindex]
  have dim : Full Q := full_move (r:=1) hh f zero_lt_one
  let X := fun i => Q i 0
  let Y := fun i => Q i 1
  let Z := fun i => Q i 2
  have geom : Flat.geom X Y Z = Q := by funext i;ext k;fin_cases k <;> rfl
  have y : Y 2=u := by unfold Y;rw [j];rfl
  rw [←eq,←geom]
  apply Rod.Seven.exclude X Y Z
  · simp [X,q0,O]
  · simp [X,q1,A]
  · simp [Y,q0,O]
  · simp [Y,q1,A]
  · simp [Z,q0,O]
  · simp [Z,q1,A]
  · rwa [y]
  · exact fun i => (xr i).1
  · exact fun i => (xr i).2
  · rwa [y]
  · rw [y]; exact max
  · rw [geom]; exact dim

theorem lens {P : Solid} (full : Full P) (pos : 0 < dist (P 1) (P 0))
    (h : ∀ i, i ≠ 0 → i ≠ 1 → ∀ j : Vertex, j < 2 →
      dist (P i) (P j) ≤ 0.500014 * dist (P 1) (P 0)) :
    1.0073 ≤ number (hull P) := by
  let r := (dist (P 1) (P 0))⁻¹
  have pr := inv_pos.mpr pos
  have e : dist (r • P 1) (r • P 0) = dist A O := by
    rw [dist_smul₀,Real.norm_eq_abs,abs_of_pos pr,oa]
    exact inv_mul_cancel₀ pos.ne'
  obtain ⟨f,a,b,_⟩ := carry (r • P 0) (r • P 1) (r • P 1) O A A e e (by simp)
  rw [← Move.rebase f pr.ne' P]
  apply slender (full_move full f pr) a b
  intro i n m
  have u (j : Vertex) (p : j < 2) : dist (r • P i) (r • P j) ≤ 0.500014 := by
    rw [dist_smul₀,Real.norm_eq_abs,abs_of_pos pr]
    exact (mul_le_mul_of_nonneg_left (h i n m j p) pr.le).trans
      (by rw [mul_left_comm,inv_mul_cancel₀ pos.ne',mul_one])
  rw [←a,←b,f.isometry.dist_eq,f.isometry.dist_eq]
  exact ⟨u _ (by decide),u _ (by decide)⟩

theorem far {t : ℝ} (high : 200 ≤ t) {P : Solid} (full : Full P)
    (close : dist P (center t) ≤ 0.0000002) :
    1.0073 ≤ number (hull P) := by
  have d (i j : Vertex) : |dist (P i) (P j)-dist (center t i) (center t j)| ≤ 0.0000004 := by
    have m (i : Vertex) := (dist_le_pi_dist _ _ i).trans close
    have a := dist_triangle (P i) (center t i) (P j)
    have b := dist_triangle (center t i) (center t j) (P j)
    have c := dist_triangle (center t i) (P i) (center t j)
    have u := dist_triangle (P i) (P j) (center t j)
    rw [dist_comm (center t i) (P i)] at c
    rw [dist_comm (center t j) (P j)] at b
    rw [abs_le]
    constructor <;> linarith only [a,b,c,u,m i,m j]
  have z := d 1 0
  rw [center,dist_comm (geom _ 1) (geom _ 0),Box7.diameter] at z
  apply lens full (by linarith only [abs_le.mp z])
  intro i a b j l
  have v : i ≥ 2 := (by decide : ∀ i : Vertex, i ≠ 0 → i ≠ 1 → i ≥ 2) i a b
  have e : dist (center t i) (center t j) ≤ 0.500013 := by
    apply le_of_sq_le_sq _ (by norm_num)
    rw [center,Trap.measured,Trap.edgeClass]
    rw [ite_eq_right (ne_of_gt (l.trans_le v)),ite_eq_right (fun k => v.not_gt k.1),
      ite_eq_right (fun k => l.not_ge k.2)]
    rw [div_pow,mul_pow,Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)]
    have w : 1^2/(2*t^2) ≤ 1/80000 := by
      rw [div_le_iff₀ (by nlinarith : 0 < 2*t^2)]
      nlinarith only [high]
    linarith only [w]
  linarith only [abs_le.mp (d i j),abs_le.mp z,e]
#print axioms lens
#print axioms far
end Five.Cone9
