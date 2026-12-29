import Twin5

/-! No test on the inter-pole distance is required. Opposite sides use
the eight-coordinate theorem. On the same side the two poles are close
to a common apex, where the tetrahedron theorem is stronger. -/
noncomputable section
namespace Five.LargerMetric
open Tetra Real FourVertex Eight
open Five.Polar (rho tri0 tri1 tri2 fit_tri recover tri_sq)
set_option maxHeartbeats 2400000

def Nine (P : Solid) (t : ℝ) : Prop :=
  Near (dist (P 1) (P 0)^2) 18 ∧ Near (dist (P 2) (P 0)^2) 18 ∧
  Near (dist (P 2) (P 1)^2) 18 ∧
  (∀ i : Fin 3, Near (dist (P 3) (P i.castSucc.castSucc)^2) (6+3*t^2)) ∧
  (∀ i : Fin 3, Near (dist (P 4) (P i.castSucc.castSucc)^2) (6+3*t^2))

theorem same_side {u v : Space} {a b z t c : ℝ} (ht : 1.58 < |c|)
    (k : Base a b z) (p : Readings u a b z t) (q : Readings v a b z t)
    (hu : |axis u-c| ≤ 0.0004) (hv : |axis v-c| ≤ 0.0004) :
    1.0073 < number (hull ![tri0 a b,tri1 a b,tri2 a b,u,v]) := by
  have bound (x y : Space) (f : ∀ i, |x i - y i| ≤ 0.001) : dist x y < 0.0018 := by
    have b (i) := sq_le_sq.mpr ((f i).trans (le_abs_self _))
    apply lt_of_pow_lt_pow_left₀ 2 (by norm_num : (0:ℝ) ≤ 0.0018)
    rw [EuclideanSpace.dist_sq_eq,Fin.sum_univ_three]
    simp only [Real.dist_eq,sq_abs]
    linarith only [b 0,b 1,b 2]
  have polar {x : Space} (w : Readings x a b z t) (e : |axis x-c| ≤ 0.0004) :
      dist x (Twin.tip c) < 0.0018 := by
    apply bound
    intro i
    rw [show Twin.tip c i=c by fin_cases i <;> rfl]
    have b := abs_le.mp (w.small k i)
    unfold orth at b
    rw [abs_le];constructor <;> linarith only [b,abs_le.mp e]
  have b0 : dist (tri0 a b) (tri0 0 0) < 0.0018 := by
    apply bound
    intro i
    rw [abs_le]
    fin_cases i <;> norm_num [tri0] <;> constructor <;>
      linarith only [abs_le.mp k.fa,abs_le.mp k.fb]
  have b1 : dist (tri1 a b) (tri1 0 0) < 0.0018 := by
    apply bound
    intro i
    rw [abs_le]
    fin_cases i <;> norm_num [tri1] <;> constructor <;>
      linarith only [abs_le.mp k.fa,abs_le.mp k.fb]
  have b2 : dist (tri2 a b) (tri2 0 0) < 0.0018 := by
    apply bound
    intro i
    rw [abs_le]
    fin_cases i <;> norm_num [tri2] <;> constructor <;>
      linarith only [abs_le.mp k.fa,abs_le.mp k.fb]
  apply Twin.transfer ht
  apply (dist_pi_lt_iff (by norm_num : (0:ℝ)<0.0018)).mpr
  intro i
  fin_cases i
  · exact b0
  · exact b1
  · exact b2
  · exact polar p hu
  · exact polar q hv

private theorem nine_start {P : Solid} {t : ℝ} (ne : Nine P t)
    {a b r : ℝ} (f : Motion) (k : rho a b ≤ 1)
    (e0 : f (r • P 0) = tri0 a b) (e1 : f (r • P 1) = tri1 a b)
    (e2 : f (r • P 2) = tri2 a b) : Base a b (r^2) := by
  obtain ⟨x,y,w,_⟩ := ne
  obtain ⟨q0,q1,q2⟩ := tri_sq a b
  rw [←e1,←e0,f.isometry.dist_eq,dist_smul₀,Real.norm_eq_abs,mul_pow,sq_abs] at q0
  rw [←e2,←e0,f.isometry.dist_eq,dist_smul₀,Real.norm_eq_abs,mul_pow,sq_abs] at q1
  rw [←e2,←e1,f.isometry.dist_eq,dist_smul₀,Real.norm_eq_abs,mul_pow,sq_abs] at q2
  have aux {s : ℝ} (h : Near s 18) : |r^2*s-18*r^2| ≤ r^2*0.002 := by
    rw [mul_comm 18,←mul_sub,abs_mul,abs_of_nonneg (sq_nonneg r)]
    exact mul_le_mul_of_nonneg_left h (sq_nonneg r)
  apply short_base k
  · rw [←q0]; exact aux x
  · rw [←q1]; exact aux y
  · rw [←q2]; exact aux w

theorem nine_alternative {P : Solid} {t : ℝ} (ht : 1.58 < t) (hu : t^2 ≤ 2.5) (n : Nine P t) :
    1.0073 < number (hull P) ∨ ∃ (X : Coord) (r : ℝ) (f : Motion), 0 < r ∧ ‖X‖ ≤ 0.0006 ∧
      Set.range (shape t X) = Set.range (fun i => f (r • P i)) := by
  have h10 : P 1 ≠ P 0 := by
    intro h
    have b := n.1
    norm_num [h,Near] at b
  obtain ⟨a,b,r,f,p,k,e0,e1,e2⟩ := fit_tri P h10
  have base := nine_start n f k e0 e1 e2
  let W := fun i => f (r • P i)
  have polar (i : Vertex)
      (h : ∀ j : Fin 3, Near (dist (P i) (P j.castSucc.castSucc)^2) (6+3*t^2)) :
      Readings (W i) a b (r^2) t := by
    have edge (j : Fin 3) :
        |dist (W i) (W j.castSucc.castSucc)^2 - (r^2)*(6+3*t^2)| ≤ 0.002001 := by
      unfold W
      rw [f.isometry.dist_eq,dist_smul₀,Real.norm_eq_abs,mul_pow,sq_abs,←mul_sub,
          abs_mul,abs_of_nonneg (sq_nonneg r)]
      have h' : |dist (P i) (P j.castSucc.castSucc)^2-(6+3*t^2)| ≤ 0.002 := h j
      exact (mul_le_mul_of_nonneg_left h' (sq_nonneg r)).trans
        (by linarith only [abs_le.mp base.zs])
    intro l
    unfold error
    have w : face a b l = W l.castSucc.castSucc := by
      fin_cases l
      · exact e0.symm
      · exact e1.symm
      · exact e2.symm
    rw [w]
    exact edge l
  obtain ⟨_,_,_,p₃,p₄⟩ := n
  have h₃ := polar 3 p₃
  have h₄ := polar 4 p₄
  have same (c : ℝ) (hc : 1.58 < |c|) (g : |axis (W 3)-c| ≤ 0.0004)
      (l : |axis (W 4)-c| ≤ 0.0004) : 1.0073 < number (hull P) := by
    have y := same_side hc base h₃ h₄ g l
    have j : W = ![tri0 a b,tri1 a b,tri2 a b,W 3,W 4] := by
      funext i
      fin_cases i
      · exact e0
      · exact e1
      · exact e2
      · rfl
      · rfl
    rw [←j,show W=(fun i => f (r • P i)) from rfl,Move.rebase _ p.ne' P] at y
    exact y
  have e : W = ![tri0 a b,tri1 a b,tri2 a b,W 3,W 4] := by
    funext i
    fin_cases i
    · exact e0
    · exact e1
    · exact e2
    · rfl
    · rfl
  rcases h₃.align base ht hu with q|q <;> rcases h₄.align base ht hu with y|y
  · exact Or.inl (same (-t) (by rw [abs_neg];exact ht.trans_le (le_abs_self _)) q y)
  · right; refine ⟨_,r,f,p,coordinates_bound base h₃ h₄ ht q y,?_⟩
    rw [recover,←e]
  · right; refine ⟨_,r,f,p,coordinates_bound base h₄ h₃ ht y q,?_⟩
    rw [recover]
    change _ = Set.range W
    conv_rhs => rw [e]
    ext z
    simp only [Set.mem_range,Fin.exists_fin_succ]
    norm_num
    tauto
  · exact Or.inl (same t (ht.trans_le (le_abs_self _)) q y)
#print axioms nine_alternative

end Five.LargerMetric

namespace Passage5
open Tetra Real FourVertex Five Five.Eight Five.LargerMetric
open Nieuwland.Other.LowestNuTriangularBipyramid
set_option maxHeartbeats 2000000
set_option maxRecDepth 16000

/-- Nine squared edge-length comparisons suffice. No centering, symmetry,
choice of axes, or alignment of the two apices is assumed. -/
theorem distance_nine (P : Solid) (h : Nine P theta) :
    Origin.scale ≤ number (hull P) ∧
    (¬ SameShape P → Origin.scale < number (hull P)) := by
  obtain ⟨ta,tb⟩ := Origin.verified.height
  have l : 1.58 < theta := by linarith
  have u : theta^2 ≤ 2.5 := by nlinarith
  rcases nine_alternative l u h with b|⟨X,r,f,p,k,e⟩
  · have z : Origin.scale < number (hull P) := by linarith only [b,Origin.scale_interval.2]
    exact ⟨z.le,fun _ => z⟩
  have eq : number (hull (shape theta X)) = number (hull P) := by
    rw [hull,e];exact Move.rebase f p.ne' P
  rw [←eq]
  refine ⟨le_trans (le_add_of_nonneg_right (div_nonneg (norm_nonneg _) (by norm_num))) (expanded_gain X k),?_⟩
  intro ne
  apply expanded_strict X _ k
  rintro rfl
  exact ne ⟨r,f,p,e⟩

theorem metric_nine (P : Solid) (h : Nine P theta)
    (e : number (hull P) ≤ Origin.scale) :
    SameShape P ∧ number (hull P) = Origin.scale := by
  obtain ⟨k,g⟩ := distance_nine P h
  exact ⟨by by_contra v;exact not_lt_of_ge e (g v),le_antisymm e k⟩

#print axioms distance_nine
#print axioms metric_nine
end Passage5
