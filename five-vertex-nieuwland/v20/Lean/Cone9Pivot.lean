import Cone9Profile

/-! Use a floating reference height for the six mixed lengths. Only
the axial chart coordinate is sensitive to the reference shift. Recover
that coordinate directly from the actual inter-pole distance and the
small transverse tilt. -/
noncomputable section
namespace Five.Cone9.Pivot
open Tetra FourVertex Eight Real LargerMetric Passage5
open Five.Polar (rho tri0 tri1 tri2 fit_tri recover tri_sq)
open Nieuwland.Other.LowestNuTriangularBipyramid
set_option maxHeartbeats 1400000
set_option maxRecDepth 5000

private theorem axial {a b z t τ : ℝ} (low : 1.58 < τ) {u v : Space}
    (k : Base a b z) (p : Readings u a b z t) (q : Readings v a b z t)
    (ht : 1.58 < t) (l : |axis u-(-t)| ≤ 0.0004) (h : |axis v-t| ≤ 0.0004)
    (sep : |dist u v ^ 2-12*τ^2| ≤ 0.0225) :
    ‖Polar.coordinates τ a b u v‖ ≤ 0.0006 := by
  let w := (axis v-axis u)/2
  have pre : 1.57 ≤ w := by unfold w;linarith only [abs_le.mp l,abs_le.mp h,ht]
  have sum : 3.15 ≤ w+τ := by linarith only [pre,low]
  let d := fun i => (orth u i-orth v i)^2
  have lo (i) : 0 ≤ d i := sq_nonneg _
  have hi (i) : d i ≤ 0.00000144 := by
    have a : |orth u i-orth v i| ≤ 0.0012 :=
      (abs_sub _ _).trans ((add_le_add (p.small k i) (q.small k i)).trans (by norm_num))
    exact (sq_le_sq.mpr (a.trans (le_abs_self _))).trans (by norm_num)
  have eq : dist u v ^ 2 = 12*w^2+d 0+d 1+d 2 := by
    rw [EuclideanSpace.dist_sq_eq,Fin.sum_univ_three]
    simp only [Real.dist_eq,sq_abs,d,orth,w,axis]
    ring
  have diff : |w-τ| ≤ 0.0006 := by
    have m : (w+τ)*|w-τ| ≤ 0.00188 := by
      rw [←abs_of_pos (by linarith only [sum] : 0 < w+τ),←abs_mul,←sq_sub_sq]
      rw [abs_le]
      constructor <;> linarith only [abs_le.mp sep,eq,lo 0,lo 1,lo 2,hi 0,hi 1,hi 2]
    linarith only [m,mul_le_mul_of_nonneg_right sum (abs_nonneg (w-τ))]
  have shift (i : Fin 3) : |(orth v i-orth u i)/2| ≤ 0.0006 := by
    rw [abs_le];constructor <;> linarith only [abs_le.mp (p.small k i),abs_le.mp (q.small k i)]
  have tilt (i : Fin 3) : |(v i-u i)/2 - ((v 0-u 0)/2+(v 1-u 1)/2+(v 2-u 2)/2)/3| ≤
      0.0006 := by
    rw [show (v i-u i)/2 - ((v 0-u 0)/2+(v 1-u 1)/2+(v 2-u 2)/2)/3 =
      (orth v i-orth u i)/2 by unfold orth axis;ring]
    exact shift i
  apply (pi_norm_le_iff_of_nonneg (by norm_num : (0:ℝ) ≤ 0.0006)).mpr
  intro i
  rw [Real.norm_eq_abs]
  fin_cases i
  · exact k.fa.trans (by norm_num)
  · exact k.fb.trans (by norm_num)
  · exact midpoint k p q ht l h 0
  · exact midpoint k p q ht l h 1
  · exact midpoint k p q ht l h 2
  · exact tilt 0
  · exact tilt 1
  · change |((v 0-u 0)/2+(v 1-u 1)/2+(v 2-u 2)/2)/3-τ| ≤ _
    rw [show ((v 0-u 0)/2+(v 1-u 1)/2+(v 2-u 2)/2)/3-τ = (axis v-axis u)/2-τ by
      unfold axis;ring]
    exact diff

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

theorem comparison {P : Solid} {t : ℝ} (ht : 1.58 < t) (hu : t^2 ≤ 2.5)
    (n : Nine P t) (pole : |dist (P 3) (P 4)^2-12*theta^2| ≤ 0.019) :
    Box7.rigid P := by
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

  have sep : |dist (W 3) (W 4)^2-12*theta^2| ≤ 0.0225 := by
    have sd : dist (P 3) (P 4)^2 ≤ 30.019 := by
      linarith only [Trap.theta_sq.2,abs_le.mp pole]
    have k : |(r^2-1)*dist (P 3) (P 4)^2| ≤ 0.0035 := by
      rw [abs_mul,abs_of_nonneg (sq_nonneg (dist _ _))]
      exact (mul_le_mul base.zs sd (sq_nonneg _) (by norm_num)).trans (by norm_num)
    unfold W
    rw [f.isometry.dist_eq,dist_smul₀,Real.norm_eq_abs,mul_pow,sq_abs,abs_le]
    constructor <;> linarith only [abs_le.mp k,abs_le.mp pole]
  have huge : 1 < dist (W 3) (W 4)^2 := by linarith only [abs_le.mp sep,Trap.theta_sq.1]
  have conclude (X : Coord) (small : ‖X‖ ≤ 0.0006)
      (matchX : Set.range (shape theta X) = Set.range W) : Box7.rigid P := by
    have id : number (hull (shape theta X)) = number (hull P) := by
      rw [hull,matchX];exact Move.rebase f p.ne' P
    refine ⟨?_,?_⟩
    · rw [←id]
      exact (le_add_of_nonneg_right (div_nonneg (norm_nonneg _) (by norm_num))).trans
        (expanded_gain X small)
    intro low
    have z : X=0 := by
      by_contra h
      exact (expanded_strict _ h small).not_ge (id.trans_le low)
    subst X
    exact ⟨r,f,p,matchX⟩
  have e : W = ![tri0 a b,tri1 a b,tri2 a b,W 3,W 4] := by
    funext i
    fin_cases i
    · exact e0
    · exact e1
    · exact e2
    · rfl
    · rfl
  have low : 1.58 < theta := by linarith only [Origin.verified.height.1]
  rcases h₃.align base ht hu with q|q <;> rcases h₄.align base ht hu with y|y
  · exact (huge.not_ge (separate base h₃ h₄ q y).le).elim
  · apply conclude _ (axial low base h₃ h₄ ht q y sep)
    rw [recover,←e]
  · rw [dist_comm] at sep
    apply conclude _ (axial low base h₄ h₃ ht y q sep)
    rw [recover]
    conv_rhs => rw [e]
    ext z
    simp only [Set.mem_range,Fin.exists_fin_succ]
    norm_num
    tauto
  · exact (huge.not_ge (separate base h₃ h₄ q y).le).elim
#print axioms comparison
end Five.Cone9.Pivot
