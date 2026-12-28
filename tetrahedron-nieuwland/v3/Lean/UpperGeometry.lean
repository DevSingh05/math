import SpikeShape

/-! On a spike, the centered coordinate form is a multiple of the
inverse Gram form of the spoke vectors. Each two-row orthogonal view has
the same restriction of this form. -/
noncomputable section
namespace Tetra.Spike
open Real Matrix
set_option maxHeartbeats 3000000

private abbrev Mat := Matrix (Fin 3) (Fin 3) ℝ

private def spokeMatrix (x y z : Row) : Mat :=
  Matrix.of ![![x 0-x 3,y 0-y 3,z 0-z 3],
              ![x 1-x 3,y 1-y 3,z 1-z 3],
              ![x 2-x 3,y 2-y 3,z 2-z 3]]

private def gram (m : ℝ) : Mat := Matrix.of fun i j => if i=j then 1 else 1-m/2

private def dual (m : ℝ) : Mat :=
  Matrix.of fun i j => (if i=j then 1 else 0) + (m-2)/(6-2*m)

private theorem spoke_gram {m : ℝ} {x y z : Row} (h : View (spikeEdges m) x y z) :
    spokeMatrix x y z * (spokeMatrix x y z)ᵀ = gram m := by
  have p0 := h 0 3
  have p1 := h 1 3
  have p2 := h 2 3
  have p01 := h 0 1
  have p02 := h 0 2
  have p12 := h 1 2
  norm_num [spikeEdges] at p0 p1 p2 p01 p02 p12
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [spokeMatrix,gram,Matrix.mul_apply,Fin.sum_univ_three] <;>
    linarith only [p0,p1,p2,p01,p02,p12]

private theorem dual_gram {m : ℝ} (hm : Root m) :
    gram m * dual m = (m/2) • (1 : Mat) := by
  have hden : 0 < 6-2*m := by linarith [hm.hi]
  have eq := div_mul_cancel₀ (m-2) hden.ne'
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [gram,dual,Matrix.mul_apply,Fin.sum_univ_three,Matrix.one_apply] <;>
    linarith only [eq]

private theorem dual_frame {m : ℝ} {x y z : Row} (hm : Root m)
    (h : View (spikeEdges m) x y z) :
    (spokeMatrix x y z)ᵀ * dual m * spokeMatrix x y z = (m/2) • (1 : Mat) := by
  let A := spokeMatrix x y z
  have nz : m/2 ≠ 0 := by linarith [hm.lo]
  have right : A * ((m/2)⁻¹ • (Aᵀ * dual m)) = 1 := by
    rw [Matrix.mul_smul,← mul_assoc,spoke_gram h,dual_gram hm,inv_smul_smul₀ nz]
  have left := mul_eq_one_comm.mp right
  rw [Matrix.smul_mul] at left
  exact (inv_smul_eq_iff₀ nz).mp left

/-- Every view has the same inverse Gram form on the two displayed rows. -/
theorem moment {m : ℝ} {x y z : Row} (hm : Root m)
    (h : View (spikeEdges m) x y z) (a b : ℝ) :
    F m (fun i => a*x i+b*y i) = (m/2)*(a^2+b^2) := by
  have eq := dual_frame hm h
  have xx := congrArg (fun m : Mat => m 0 0) eq
  have yy := congrArg (fun m : Mat => m 1 1) eq
  have xy := congrArg (fun m : Mat => m 0 1) eq
  norm_num [spokeMatrix,dual,Matrix.mul_apply,Fin.sum_univ_three,Matrix.one_apply] at xx yy xy
  unfold F
  linarith only [congrArg (fun t => t*a^2) xx,congrArg (fun t => t*b^2) yy,
    congrArg (fun t => t*(a*b)) xy]

/-- Any pair of weakly nested shadows at a larger scale gives a stochastic
matrix that strictly expands two independent rows in the dual form. -/
theorem growth_of_fits {m s : ℝ} (hm : Root m) (h : Fits (spikeEdges m) s)
    (gt : scale m < s) : ∃ W u v, stochastic W ∧ grows m W u v := by
  obtain ⟨x,y,z,u,v,w,host,plug,incl⟩ := h
  unfold Inside at incl
  choose W hw using incl
  refine ⟨W,x,y,fun i => (hw i).1,?_⟩
  intro a b nz
  dsimp only
  have eq : mv W (fun i => a*x i+b*y i) = fun i => (a*s)*u i+(b*s)*v i := by
    funext i
    unfold mv
    simp_rw [mul_add,mul_left_comm (W i _) a,mul_left_comm (W i _) b,
      Finset.sum_add_distrib,← Finset.mul_sum,(hw i).2.1,(hw i).2.2]
    ring
  rw [eq,moment hm host,moment hm plug]
  have ss : 4/(4-m) < s^2 := by
    have pos : 0 ≤ 4/(4-m) := div_nonneg (by norm_num) (by linarith [hm.hi])
    have hs : 0 ≤ s := (Real.sqrt_nonneg _).trans gt.le
    exact (Real.sqrt_lt pos hs).mp gt
  have ab : 0 < a^2+b^2 := by
    rcases nz with ha|hb
    · exact add_pos_of_pos_of_nonneg (sq_pos_of_ne_zero ha) (sq_nonneg _)
    · exact add_pos_of_nonneg_of_pos (sq_nonneg _) (sq_pos_of_ne_zero hb)
  have m0 : 0 < m := by linarith [hm.lo]
  linarith only [mul_lt_mul_of_pos_right ss (mul_pos (half_pos m0) ab)]

theorem growth_of_passage {m s : ℝ} {P : I → Space} (hm : Root m)
    (he : eucl P = spikeEdges m) (h : PassageAt P s) (gt : scale m < s) :
    ∃ W u v, stochastic W ∧ grows m W u v :=
  growth_of_fits hm (he ▸ fit_of_passage h) gt

/-- Arbitrary labelling and choice of length unit. The shape condition
can be checked on the reordered array of normalized squared distances. -/
theorem growth_of_normalized {m s d : ℝ} {P : I → Space} (hm : Root m)
    (σ : Equiv.Perm I)
    (he : ordered (fun i j => (dist (P i) (P j)/d)^2) σ = spikeEdges m)
    (h : PassageAt P s) (gt : scale m < s) :
    ∃ W u v, stochastic W ∧ grows m W u v := by
  have fit := Upper.scale_fit (fit_of_passage h) d⁻¹
  have eq : ordered (spikeEdges m) σ.symm = fun i j => d⁻¹^2*eucl P i j := by
    rw [← he]
    funext i j
    simp only [ordered,Equiv.apply_symm_apply,eucl,div_eq_mul_inv,mul_pow]
    ring
  rw [← eq] at fit
  exact growth_of_fits hm (reorder fit) gt

#print axioms growth_of_fits
#print axioms growth_of_passage
#print axioms growth_of_normalized
end Tetra.Spike
