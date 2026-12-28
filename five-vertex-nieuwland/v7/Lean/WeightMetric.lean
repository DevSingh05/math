import WeightProof
import LocalMinimum5

/-! The larger coordinate chart also gives a larger neighborhood in
the ten squared pairwise distances. -/
noncomputable section
namespace Five.WeightMetric
open Tetra Real FourVertex Eight
open Five.Polar (rho tri0 tri1 tri2 fit_tri recover tri_sq)
set_option maxHeartbeats 3000000


def Near (x y : ℝ) : Prop := |x-y| ≤ 0.00015
def NearShape (P : Solid) (t : ℝ) : Prop :=
  Near (dist (P 1) (P 0)^2) 18 ∧ Near (dist (P 2) (P 0)^2) 18 ∧
  Near (dist (P 2) (P 1)^2) 18 ∧
  (∀ i : Fin 3, Near (dist (P 3) (P i.castSucc.castSucc)^2) (6+3*t^2)) ∧
  (∀ i : Fin 3, Near (dist (P 4) (P i.castSucc.castSucc)^2) (6+3*t^2)) ∧
  Near (dist (P 3) (P 4)^2) (12*t^2)

lemma short_base {a b z : ℝ} (k : rho a b ≤ 1) (_p : 0 ≤ z)
    (x : |18*(1+rho a b-3*b)-18*z| ≤ z*0.00015)
    (y : |18*(1+rho a b+3*(a+b))-18*z| ≤ z*0.00015)
    (w : |18*(1+rho a b-3*a)-18*z| ≤ z*0.00015) :
    |a| ≤ 0.00000375 ∧ |b| ≤ 0.00000375 ∧ |z-1| ≤ 0.0000084 := by
  rw [abs_le] at x y w
  have h : z ≤ 3 := by linarith
  have ha : |a| ≤ 0.00002 := by rw [abs_le];constructor <;> linarith
  have hb : |b| ≤ 0.00002 := by rw [abs_le];constructor <;> linarith
  have g : a^2 ≤ (0.00002:ℝ)^2 := sq_le_sq.mpr (by rw [abs_of_pos (by norm_num : (0:ℝ)<0.00002)]; exact ha)
  have f : b^2 ≤ (0.00002:ℝ)^2 := sq_le_sq.mpr (by rw [abs_of_pos (by norm_num : (0:ℝ)<0.00002)]; exact hb)
  have nn : 0 ≤ rho a b := by unfold rho; nlinarith [sq_nonneg (a+b)]
  have sm : rho a b ≤ 0.000000004 := by unfold rho; linarith [sq_nonneg (a-b)]
  have zl : z ≤ 1.001 := by linarith
  refine ⟨?_,?_,?_⟩ <;> rw [abs_le] <;> constructor <;> linarith

lemma toEdge {r e u : ℝ} (p : |r^2-1| ≤ 0.0000084)
    (h : Near e u) (lo : 0 ≤ u) (hi : u ≤ 14) :
    |r^2 * e - u| ≤ 0.00027 := by
  have m := mul_le_mul_of_nonneg_left (show |e-u| ≤ 0.00015 from h) (sq_nonneg r)
  have n := mul_le_mul_of_nonneg_right p lo
  rw [← abs_of_nonneg (sq_nonneg r), ← abs_mul, abs_of_nonneg (sq_nonneg r)] at m
  rw [← abs_of_nonneg lo,← abs_mul,abs_of_nonneg lo] at n
  rw [abs_le] at m n p ⊢
  constructor <;> linarith

lemma start {P : Solid} {t : ℝ} (ne : NearShape P t)
    {a b r : ℝ} (f : Motion) (k : rho a b ≤ 1)
    (e0 : f (r • P 0) = tri0 a b) (e1 : f (r • P 1) = tri1 a b)
    (e2 : f (r • P 2) = tri2 a b) :
    |a| ≤ 0.00000375 ∧ |b| ≤ 0.00000375 ∧ |r^2-1| ≤ 0.0000084 := by
  obtain ⟨x,y,w,_⟩ := ne
  obtain ⟨q0,q1,q2⟩ := tri_sq a b
  rw [←e1,←e0,f.isometry.dist_eq,dist_smul₀,Real.norm_eq_abs,mul_pow,sq_abs] at q0
  rw [←e2,←e0,f.isometry.dist_eq,dist_smul₀,Real.norm_eq_abs,mul_pow,sq_abs] at q1
  rw [←e2,←e1,f.isometry.dist_eq,dist_smul₀,Real.norm_eq_abs,mul_pow,sq_abs] at q2
  have aux {s : ℝ} (h : Near s 18) : |r^2*s-18*r^2| ≤ r^2*0.00015 := by
    rw [mul_comm 18,←mul_sub,abs_mul,abs_of_nonneg (sq_nonneg r)]
    exact mul_le_mul_of_nonneg_left h (sq_nonneg r)
  apply short_base k (sq_nonneg r)
  · rw [←q0]; exact aux x
  · rw [←q1]; exact aux y
  · rw [←q2]; exact aux w



theorem small_move {a b : ℝ} (ha : |a| ≤ 0.00000375) (hb : |b| ≤ 0.00000375) :
    dist (tri0 a b) (tri0 0 0) ≤ 0.000028 ∧
    dist (tri1 a b) (tri1 0 0) ≤ 0.000028 ∧
    dist (tri2 a b) (tri2 0 0) ≤ 0.000028 := by
  have g : a^2 ≤ (0.00000375:ℝ)^2 := sq_le_sq.mpr (ha.trans (le_abs_self _))
  have f : b^2 ≤ (0.00000375:ℝ)^2 := sq_le_sq.mpr (hb.trans (le_abs_self _))
  have aux (x y : Space) (h : dist x y ^ 2 ≤ 0.000028 ^ 2) :
      dist x y ≤ 0.000028 := le_of_sq_le_sq h (by norm_num)
  refine ⟨aux _ _ ?_,aux _ _ ?_,aux _ _ ?_⟩ <;>
    norm_num [tri0,tri1,tri2,EuclideanSpace.dist_sq_eq,Real.dist_eq,sq_abs,Fin.sum_univ_three] <;>
    linarith only [g,f,sq_nonneg (a-b)]

theorem unmoved (x y z : Space) (t : ℝ) (ht : t^2 ≤ 2.5)
    (shift : dist y z ≤ 0.000028)
    (h : |dist x y ^ 2 - (6+3*t^2)| ≤ 0.00027) :
    |dist x z ^ 2 - (6+3*t^2)| ≤ 0.0005 := by
  rw [abs_le] at h
  have a := dist_triangle x y z
  have b := dist_triangle x z y
  rw [dist_comm z y] at b
  have l : dist x y ≤ 4 := by nlinarith
  have m : dist x z ≤ 4.1 := by linarith
  rw [abs_le]
  constructor
  · linarith [mul_le_mul_of_nonneg_right (show dist x y-dist x z ≤ 0.000028 by linarith)
      (show 0 ≤ dist x y+dist x z by positivity)]
  · linarith [mul_le_mul_of_nonneg_right (show dist x z-dist x y ≤ 0.000028 by linarith)
      (show 0 ≤ dist x y+dist x z by positivity)]

theorem component {x y z : ℝ} (h : |x-y| ≤ 0.00017)
    (n : x^2+y^2+z^2 ≤ 7.6) : |x^2-y^2| ≤ 0.00068 := by
  rw [sq_sub_sq,abs_mul,mul_comm]
  have g : |x+y| ≤ 4 := by
    rw [abs_le];constructor <;> nlinarith [sq_nonneg (x-y),sq_nonneg z]
  nlinarith [mul_le_mul h g (abs_nonneg _) (by norm_num)]

def Pole (u : Space) (t : ℝ) : Prop :=
  ∀ i, |u i - t| ≤ 0.00038

theorem locate {u : Space} {t : ℝ} (l : 1.58 < t) (h : t^2 ≤ 2.5)
    (a : |dist u (tri0 0 0) ^ 2 - (6+3*t^2)| ≤ 0.0005)
    (b : |dist u (tri1 0 0) ^ 2 - (6+3*t^2)| ≤ 0.0005)
    (c : |dist u (tri2 0 0) ^ 2 - (6+3*t^2)| ≤ 0.0005) :
    Pole u (-t) ∨ Pole u t := by
  norm_num [abs_le,tri0,tri1,tri2,EuclideanSpace.dist_sq_eq,Real.dist_eq,sq_abs,
    Fin.sum_univ_three] at a b c
  have m : |u 0-u 1| ≤ 0.00017 := by rw [abs_le];constructor <;> linarith
  have n : |u 0-u 2| ≤ 0.00017 := by rw [abs_le];constructor <;> linarith
  have k : u 0^2+u 1^2+u 2^2 ≤ 7.6 := by linarith
  have f := component m k
  have g := component n (z:=u 1) (by linarith)
  rw [abs_le] at m n f g
  have q : |u 0^2-t^2| ≤ 0.00063 := by rw [abs_le];constructor <;> linarith
  have e : |(|u 0| - t)| ≤ 0.00021 := by
    have y : |(|u 0| - t)| * (|u 0|+t) ≤ 0.00063 := by
      rw [←abs_of_pos (by linarith [abs_nonneg (u 0)] : 0 < |u 0| + t),
        ← abs_mul,mul_comm,←sq_sub_sq,sq_abs]
      exact q
    have f0 : 1.5 ≤ |u 0| := by
      rw [abs_le] at q
      nlinarith only [q,l,sq_abs (u 0),abs_nonneg (u 0)]
    linarith only [y, mul_le_mul_of_nonneg_right (show 3 ≤ |u 0| + t by linarith only [l,f0]) (abs_nonneg (|u 0|-t))]
  have same (i : Fin 3) : -0.00017 ≤ u 0 - u i ∧ u 0 - u i ≤ 0.00017 := by
    fin_cases i
    · change -0.00017 ≤ u 0 - u 0 ∧ u 0 - u 0 ≤ 0.00017
      norm_num
    · exact m
    · exact n
  rcases le_total (u 0) 0 with w|w
  · rw [abs_of_nonpos w,abs_le] at e
    left; intro i; rw [abs_le]; constructor <;> linarith only [e,same i]
  · rw [abs_of_nonneg w,abs_le] at e
    right; intro i; rw [abs_le]; constructor <;> linarith only [e,same i]


theorem separate {x y : Space} {t : ℝ} (u : Pole x t) (v : Pole y t) :
    dist x y ^ 2 < 1 := by
  have f (i : Fin 3) : (x i-y i)^2 ≤ 0.01 := by
    have p := abs_le.mp (u i)
    have q := abs_le.mp (v i)
    have a : |x i-y i| ≤ 0.1 := by rw [abs_le];constructor <;> linarith
    nlinarith [abs_nonneg (x i-y i),sq_abs (x i-y i)]
  rw [EuclideanSpace.dist_sq_eq,Fin.sum_univ_three]
  simp only [Real.dist_eq,sq_abs]
  linarith [f 0,f 1,f 2]

theorem coordinates_bound {u v : Space} {t a b : ℝ}
    (ha : |a| ≤ 0.00000375) (hb : |b| ≤ 0.00000375)
    (l : Pole u (-t)) (h : Pole v t) :
    ‖Polar.coordinates t a b u v‖ ≤ 0.0006 := by
  have u0 := abs_le.mp (l 0)
  have u1 := abs_le.mp (l 1)
  have u2 := abs_le.mp (l 2)
  have v0 := abs_le.mp (h 0)
  have v1 := abs_le.mp (h 1)
  have v2 := abs_le.mp (h 2)
  rw [abs_le] at ha hb
  apply (pi_norm_le_iff_of_nonneg (by norm_num : (0:ℝ) ≤ 0.0006)).mpr
  intro i
  rw [Real.norm_eq_abs,abs_le]
  fin_cases i <;> norm_num [Polar.coordinates] <;> constructor <;> linarith

theorem near_coordinates {P : Solid} {t : ℝ} (ht : 1.58 < t) (hu : t^2 ≤ 2.5) (n : NearShape P t) :
    ∃ (X : Coord) (r : ℝ) (f : Motion), 0 < r ∧ ‖X‖ ≤ 0.0006 ∧
      Set.range (shape t X) = Set.range (fun i => f (r • P i)) := by
  have h10 : P 1 ≠ P 0 := by
    intro h
    have b := n.1
    norm_num [h,Near] at b
  obtain ⟨a,b,r,f,p,k,e0,e1,e2⟩ := fit_tri P h10
  obtain ⟨ha,hb,hr⟩ := start n f k e0 e1 e2
  obtain ⟨d0,d1,d2⟩ := small_move ha hb
  let W := fun i => f (r • P i)
  have edge (i j : Vertex) (s : ℝ) (lo : 0 ≤ s) (hi : s ≤ 14)
      (h : Near (dist (P i) (P j)^2) s) :
      |dist (W i) (W j)^2-s| ≤ 0.00027 := by
    unfold W
    rw [f.isometry.dist_eq,dist_smul₀,Real.norm_eq_abs,mul_pow,sq_abs]
    exact toEdge hr h lo hi
  have polar (i : Vertex)
      (h : ∀ j : Fin 3, Near (dist (P i) (P j.castSucc.castSucc)^2) (6+3*t^2)) :
      Pole (W i) (-t) ∨ Pole (W i) t := by
    have e (j : Fin 3) := edge i j.castSucc.castSucc (6+3*t^2) (by positivity)
      (by linarith) (h j)
    apply locate ht hu
    · apply unmoved _ _ _ _ hu d0
      rw [←e0];exact e 0
    · apply unmoved _ _ _ _ hu d1
      rw [←e1];exact e 1
    · apply unmoved _ _ _ _ hu d2
      rw [←e2];exact e 2
  obtain ⟨_,_,_,p₃,p₄,d⟩ := n
  have dn : 1 < dist (W 3) (W 4)^2 := by
    have m := abs_le.mp d
    have q := abs_le.mp hr
    unfold W
    rw [f.isometry.dist_eq,dist_smul₀,Real.norm_eq_abs,mul_pow,sq_abs]
    have a4 : 3 ≤ dist (P 3) (P 4)^2 := by nlinarith only [m,ht]
    nlinarith only [a4,q]
  have e : W = ![tri0 a b,tri1 a b,tri2 a b,W 3,W 4] := by
    funext i
    fin_cases i
    · exact e0
    · exact e1
    · exact e2
    · rfl
    · rfl
  rcases polar 3 p₃ with q|q <;> rcases polar 4 p₄ with y|y
  · exact False.elim ((separate q y).not_ge dn.le)
  · refine ⟨_,r,f,p,coordinates_bound ha hb q y,?_⟩
    rw [recover,←e]
  · refine ⟨_,r,f,p,coordinates_bound ha hb y q,?_⟩
    rw [recover]
    change _ = Set.range W
    conv_rhs => rw [e]
    ext z
    simp only [Set.mem_range,Fin.exists_fin_succ]
    norm_num
    tauto
  · exact False.elim ((separate q y).not_ge dn.le)
#print axioms near_coordinates

end Five.WeightMetric

namespace Passage5
open Tetra Real FourVertex Five Five.Eight Five.WeightMetric
open Nieuwland.Other.LowestNuTriangularBipyramid
set_option maxHeartbeats 2000000
set_option maxRecDepth 16000

/-- Ten squared edge-length comparisons suffice. No centering, symmetry,
choice of axes, or alignment of the two apices is assumed. -/
theorem distance_expanded (P : Solid) (h : NearShape P theta) :
    Origin.scale ≤ number (hull P) ∧
    (¬ SameShape P → Origin.scale < number (hull P)) := by
  obtain ⟨ta,tb⟩ := Origin.verified.height
  have l : 1.58 < theta := by linarith
  have u : theta^2 ≤ 2.5 := by nlinarith
  obtain ⟨X,r,f,p,k,e⟩ := near_coordinates l u h
  have eq : number (hull (shape theta X)) = number (hull P) := by
    rw [hull,e];exact Move.rebase f p.ne' P
  rw [←eq]
  refine ⟨le_trans (le_add_of_nonneg_right (div_nonneg (norm_nonneg _) (by norm_num))) (expanded_gain X k),?_⟩
  intro ne
  apply expanded_strict X _ k
  rintro rfl
  exact ne ⟨r,f,p,e⟩

theorem metric_expanded (P : Solid) (h : NearShape P theta)
    (e : number (hull P) ≤ Origin.scale) :
    SameShape P ∧ number (hull P) = Origin.scale := by
  obtain ⟨k,g⟩ := distance_expanded P h
  exact ⟨by by_contra v;exact not_lt_of_ge e (g v),le_antisymm e k⟩

#print axioms distance_expanded
#print axioms metric_expanded
end Passage5
