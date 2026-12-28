import LargerMetric

/-! When the two points are on the same side of the equator the reference
shape has a duplicated apex. This is a small perturbation of a single
tetrahedron, and can be handled without measuring the pole-pole distance. -/
noncomputable section
namespace Five.Twin
open Tetra Real FourVertex Meter Metric
open Five.Polar (tri0 tri1 tri2)
set_option maxHeartbeats 2400000

def tip (a : ℝ) : Space := !₂[a,a,a]
def ref (t : ℝ) : I → Space :=
  ![tri0 0 0,tri1 0 0,tri2 0 0,tip t]
def dual (t : ℝ) : Solid :=
  ![tri0 0 0,tri1 0 0,tri2 0 0,tip t,tip t]

lemma same (t : ℝ) : hull (dual t) = body (ref t) := by
  unfold hull body
  congr 1
  ext a
  simp only [Set.mem_range,Fin.exists_fin_succ]
  norm_num [dual,ref]

private lemma scalar {p q r : ℝ} (e : p^2+q^2+r^2 ≤ 0.6^2) :
    |p+q+r| ≤ 1.1 ∧ |(2*p-q-r)/3| ≤ 0.5 := by
  have a : (p+q+r)^2 ≤ 3*(p^2+q^2+r^2) := by
    linarith only [sq_nonneg (p-q),sq_nonneg (q-r),sq_nonneg (r-p)]
  have b : (2*p-q-r)^2 ≤ 6*(p^2+q^2+r^2) := by
    linarith only [sq_nonneg (p+2*q),sq_nonneg (p+2*r),sq_nonneg (q-r)]
  constructor
  · apply le_of_sq_le_sq _ (by norm_num)
    rw [sq_abs];linarith only [a,e]
  · apply le_of_sq_le_sq _ (by norm_num)
    rw [sq_abs];linarith only [b,e]

theorem center_ball {t : ℝ} (h : 1.58 < |t|) :
    closedBall (tip (t/4)) (0.6:ℝ) ⊆ body (ref t) := by
  intro x hx
  let m := (x 0 + x 1 + x 2)/3
  have ell : (x 0-t/4)^2 + (x 1-t/4)^2 + (x 2-t/4)^2 ≤ 0.6^2 := by
    rw [mem_closedBall] at hx
    have k := pow_le_pow_left₀ dist_nonneg hx 2
    rw [EuclideanSpace.dist_sq_eq,Fin.sum_univ_three] at k
    simp only [Real.dist_eq,sq_abs] at k
    exact k
  have ht : 0 < |t| := lt_trans (by norm_num) h
  have nn := abs_pos.mp ht
  have f : |m/t - 1/4| ≤ 1/4 := by
    have g := (scalar ell).1
    rw [show m/t-1/4=(m-t/4)/t by field_simp, abs_div,div_le_iff₀ ht,abs_le]
    unfold m
    constructor <;> linarith only [abs_le.mp g,h]
  have a : |x 0-m| ≤ 0.5 := by
    have g := (scalar ell).2
    unfold m
    rw [abs_le];constructor <;> linarith only [abs_le.mp g]
  have b : |x 1-m| ≤ 0.5 := by
    have g := (scalar (p:=x 1-t/4) (q:=x 2-t/4) (r:=x 0-t/4) (by linarith only [ell])).2
    unfold m
    rw [abs_le];constructor <;> linarith only [abs_le.mp g]
  have c : |x 2-m| ≤ 0.5 := by
    have g := (scalar (p:=x 2-t/4) (q:=x 0-t/4) (r:=x 1-t/4) (by linarith only [ell])).2
    unfold m
    rw [abs_le];constructor <;> linarith only [abs_le.mp g]
  let w : Row := ![(1-m/t+(x 0-m))/3,(1-m/t+(x 1-m))/3,(1-m/t+(x 2-m))/3,m/t]
  have v : Bary w := by
    constructor
    · intro i
      fin_cases i <;> norm_num [w] <;>
        linarith only [abs_le.mp a,abs_le.mp b,abs_le.mp c,abs_le.mp f]
    · simp [w,Fin.sum_univ_four,m]; ring
  have eq : (∑ i, w i • ref t i) = x := by
    have q : m/t*t = m := div_mul_cancel₀ _ nn
    have u : 3*m=x 0 + x 1 + x 2 := by unfold m;ring
    ext i
    fin_cases i <;> norm_num [w,ref,tri0,tri1,tri2,tip,Fin.sum_univ_four] <;>
      linarith only [q,u]
  rw [←eq]
  exact PassageFive.contains v

theorem transfer {t : ℝ} (h : 1.58 < |t|) {P : Solid}
    (small : dist P (dual t) < 0.0018) :
    1.0073 < number (hull P) := by
  have b : closedBall (tip (t/4)) (0.6:ℝ) ⊆ hull (dual t) := by
    rw [same];exact center_ball h
  have f : Full (dual t) := ⟨_,mem_interior_iff_mem_nhds.mpr
    (Filter.mem_of_superset (closedBall_mem_nhds _ (by norm_num : (0:ℝ)<0.6)) b)⟩
  have hi : goal ≤ number (hull (dual t)) := by
    unfold Full at f
    rw [same] at f ⊢
    have a := interior_convexHull_nonempty_iff_affineSpan_eq_top.mp f
    have g := AffineSubspace.vectorSpan_eq_top_of_affineSpan_eq_top ℝ Space Space a
    have ind : AffineIndependent ℝ (ref t) := by
      rw [affineIndependent_iff_finrank_vectorSpan_eq ℝ (ref t) (n:=3) (by decide)]
      rw [g,finrank_top,finrank_euclideanSpace_fin]
    exact (tetrahedron_conjecture (ref t) ind).trans_eq (FourVertex.number_eq _).symm
  obtain ⟨j,k⟩ := Bracket.persist (by norm_num : (0:ℝ)<0.003) (by norm_num)
    (ball_subset_closedBall.trans b) (show dist P (dual t) < 0.003 * 0.6 by linarith only [small])
  have v := Bracket.inflate (by norm_num : (0:ℝ)<1-0.003) f j
  have fit := Bracket.nested f (by norm_num) (by norm_num) j k
    (by norm_num : (0:ℝ)<1.0074) (by linarith only [hi,PassageFive.gap])
  have w : 1.0074 ≤ number (hull P) := le_csSup (bdd v) fit
  linarith only [w]
#print axioms center_ball
#print axioms transfer
end Five.Twin
