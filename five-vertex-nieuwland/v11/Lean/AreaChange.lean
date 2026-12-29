import ShadowArea

noncomputable section
namespace Five.Shadow9
open Tetra Tetra.Expansion FourVertex
open scoped RealInnerProductSpace
set_option maxHeartbeats 3000000
set_option maxRecDepth 21000

lemma size (a b : Space) : ‖wedge a b‖ ≤ ‖a‖*‖b‖ := by
  apply le_of_sq_le_sq _ (by positivity)
  rw [lagrange,mul_pow]
  exact sub_le_self _ (sq_nonneg _)

lemma difference (a b c d : Space) :
    ‖wedge a b-wedge c d‖ ≤ ‖a-c‖*‖b‖ + ‖c‖*‖b-d‖ := by
  have e : wedge a b-wedge c d = wedge (a-c) b + wedge c (b-d) := by
    ext i;fin_cases i <;> simp [wedge] <;> ring
  rw [e]
  exact (norm_add_le _ _).trans (add_le_add (size _ _) (size _ _))

theorem change_bound {P Q : Solid} (d : dist Q P ≤ 0.0005)
    (m : ∀ i j, dist (P i) (P j) ≤ 1) (i j k : Vertex) :
    ‖vec Q i j k-vec P i j k‖ ≤ 0.002001 := by
  have a (l) : ‖(Q l-Q i)-(P l-P i)‖ ≤ 0.001 := by
    rw [show (Q l-Q i)-(P l-P i)=(Q l-P l)-(Q i-P i) by abel]
    have t (u) : ‖Q u-P u‖ ≤ 0.0005 := by
      rw [←dist_eq_norm];exact (dist_le_pi_dist _ _ u).trans d
    exact (norm_sub_le _ _).trans (by linarith only [t l,t i])
  have w (l) : ‖P l-P i‖ ≤ 1 := by rw [←dist_eq_norm];exact m l i
  have h : ‖Q k-Q i‖ ≤ 1.001 := by
    linarith only [a k, w k,norm_sub_norm_le (Q k-Q i) (P k-P i)]
  exact (difference _ _ _ _).trans ((add_le_add
    (mul_le_mul (a j) h (norm_nonneg _) (by norm_num))
    (mul_le_mul (w j) (a k) (norm_nonneg _) (by norm_num))).trans (by norm_num))

theorem exclusion {P Q : Solid} (d : dist Q P ≤ 0.0005)
    (m : ∀ i j, dist (P i) (P j) ≤ 1)
    (M : ∀ i j k, ‖vec P i j k‖ ≤ 0.513)
    (e : vec P 2 3 4 = !₂[0.513,0,0])
    {s : ℝ} (big : 1.0072 ≤ s) {a b c f : Space} {t : Plane}
    (h : Ortho2 a b) (g : Ortho2 c f)
    (inc : ∀ i, s • shot c f (Q i)+t ∈ panel Q a b) :
    |wedge c f 0| < 0.995 := by
  have k := change_bound d m
  have top (i j l : Vertex) : ‖vec Q i j l‖ ≤ 0.515001 := by
    linarith only [M i j l,k i j l,norm_sub_norm_le (vec Q i j l) (vec P i j l)]
  have u := barrier top h inc 2 3 4
  have z := abs_real_inner_le_norm (wedge c f) (vec Q 2 3 4-vec P 2 3 4)
  rw [unit g,one_mul,inner_sub_right] at z
  have shift := z.trans (k 2 3 4)
  have y : |⟪wedge c f,vec P 2 3 4⟫| = |wedge c f 0| * 0.513 := by
    rw [e,dot]
    norm_num [abs_mul]
  have x := abs_sub_le ⟪wedge c f,vec P 2 3 4⟫ ⟪wedge c f,vec Q 2 3 4⟫ 0
  rw [sub_zero,sub_zero,abs_sub_comm,y] at x
  by_contra! no
  have lower : (0.508434:ℝ) ≤ |⟪wedge c f,vec Q 2 3 4⟫| := by
    linarith only [x,shift,no]
  have v := mul_le_mul (pow_le_pow_left₀ (by norm_num) big 2) lower (by norm_num) (sq_nonneg s)
  linarith only [u,v]

#print axioms exclusion
end Five.Shadow9
