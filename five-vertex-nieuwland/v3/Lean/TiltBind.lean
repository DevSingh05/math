import TiltAxes
import TiltRate

noncomputable section
namespace Five.Tilt
open Tetra Metric Real
open scoped RealInnerProductSpace
set_option maxHeartbeats 2000000

lemma close_ray {m a b : ℝ} {g : Space} (p : 0 < m) (g2 : g 2 = 1)
    (ha : |a-g 0| ≤ (1+|g 0|+|g 1|)*m/16)
    (hb : |b-g 1| ≤ (1+|g 0|+|g 1|)*m/16) :
    dist (G a b) g ≤ (1+|g 0|+|g 1|)*m/8 := by
  apply le_of_sq_le_sq _ (by positivity)
  rw [EuclideanSpace.dist_sq_eq,Fin.sum_univ_three]
  simp only [Real.dist_eq,sq_abs]
  change (a-g 0)^2+(b-g 1)^2+((1:ℝ)-g 2)^2 ≤ _
  rw [g2,sub_self]
  have l := sq_le_sq.mpr (ha.trans (le_abs_self _))
  have r := sq_le_sq.mpr (hb.trans (le_abs_self _))
  linarith only [l,r,sq_nonneg ((1+|g 0|+|g 1|)*m)]

lemma link_rate {a b m u v : ℝ} (k : 0<a^2+b^2)
    (h : (m/10^5)^2*(1+a^2+b^2)*u^2 ≤ (a^2+b^2)*v^2) :
    rate a b m * |u| ≤ |v| := by
  apply le_of_sq_le_sq _ (abs_nonneg _)
  rw [mul_pow,sq_abs,sq_abs,rate,norm2,sq_sqrt (by positivity),
    div_mul_eq_mul_div,div_le_iff₀ k]
  linarith only [h]

theorem regularize {P : Solid} {A : Finset Vertex} {c g : Space} {m e : ℝ}
    (s : Setup P A c g m e) (p : 0<m) (u : m ≤ 1/10^6) (v : 1/10^46 ≤ m)
    (r : e * 10^8 ≤ tip m * (1/10^6)) : ∃ a b, Regular P A c a b m e := by
  obtain ⟨l,ballD,nn,hg,hp,hq,k,f⟩ := s
  obtain ⟨a,b,ha,hb,h,t⟩ := chooseAxes P (g 0) (g 1) m p (by linarith) hp hq
  refine ⟨a,b,l,ballD,nn,k,?_,p,u,v,r,?_,?_,?_⟩
  · intro i hi
    obtain ⟨z,zl,d⟩ := f i hi
    have sub : hull P ⊆ closedBall (0:Space) 1 := by
      apply convexHull_min _ (convex_closedBall _ _)
      rintro _ ⟨j,rfl⟩
      simpa using l j
    have norm : ‖P i-z • g‖ ≤ 1 := by
      simpa using sub (d (mem_closedBall_self p.le))
    have zz : ‖z • g‖ ≤ 2 := by
      have r := norm_sub_le (P i) (P i-z • g)
      rw [sub_sub_cancel] at r
      exact r.trans (by linarith only [norm,l i])
    have bnd (j : Fin 3) : |z| * |g j| ≤ 2 := by
      have k := ((z • g).norm_apply_le j).trans zz
      rw [Real.norm_eq_abs,PiLp.smul_apply,smul_eq_mul,abs_mul] at k
      exact k
    have budget : |z| * (1+|g 0|+|g 1|) ≤ 6 := by linarith only [bnd 0,bnd 1,zl]
    refine ⟨z,?_⟩
    apply Set.mem_of_subset_of_mem (interior_mono d)
    apply (interior_maximal ball_subset_closedBall isOpen_ball)
    rw [mem_ball, dist_sub_left,dist_smul₀,Real.norm_eq_abs]
    apply lt_of_le_of_lt (mul_le_mul_of_nonneg_left (close_ray p hg ha hb) (abs_nonneg z))
    linarith only [mul_le_mul_of_nonneg_right budget p.le,p]
  · rw [norm2];linarith only [h]
  · have l1 := abs_add_le (a-g 0) (g 0)
    have l2 := abs_add_le (b-g 1) (g 1)
    rw [sub_add_cancel] at l1 l2
    have z := mul_le_mul_of_nonneg_left u
      (show 0 ≤ 1+|g 0|+|g 1| by positivity)
    have q1 := sq_le_sq.mpr ((show |a| ≤ 2*10^7 by linarith only [l1,ha,hp,hq,z]).trans
      (le_abs_self _))
    have q2 := sq_le_sq.mpr ((show |b| ≤ 2*10^7 by linarith only [l2,hb,hp,hq,z]).trans
      (le_abs_self _))
    rw [norm2]; linarith only [q1,q2]
  · intro i j
    have x : ⟪X a b,P i-P j⟫ = a*(P i 1-P j 1)-b*(P i 0-P j 0) := by
      simp [X,EuclideanSpace.inner_eq_star_dotProduct,dotProduct,Fin.sum_univ_three];ring
    have y : ⟪Y a b,P i-P j⟫ = a*(P i 0-P j 0)+b*(P i 1-P j 1) := by
      simp [Y,EuclideanSpace.inner_eq_star_dotProduct,dotProduct,Fin.sum_univ_three];ring
    have kp : 0<a^2+b^2 := lt_of_lt_of_le (by positivity) h
    dsimp only
    rw [x,y]
    exact ⟨link_rate kp (t i j).1,link_rate kp (t i j).2⟩
#print axioms regularize
end Five.Tilt
