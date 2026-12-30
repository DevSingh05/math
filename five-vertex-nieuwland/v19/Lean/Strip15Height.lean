import Strip15Sign
import Strip15Thickness
/-! The two-sign estimate depends on the separation of the pole feet
along the unit edge, never on their absolute location. A separate
width inequality removes even that dependence. -/
noncomputable section
namespace Five.Strip15
open Tetra Tetra.Expansion FourVertex Real Oblique14
open scoped RealInnerProductSpace
set_option maxHeartbeats 4200000
set_option maxRecDepth 24000

variable {a h x y u p q v W D s : ℝ}

def price (T W D : ℝ) := W/T + bill T (D*W/T)

theorem fit (b : Strip h u v y q W) (sep : |p-x| ≤ D) :
    1 / price (u+v) W D ≤ number (hull (family a h x y u p q v)) := by
  let P := family a h x y u p q v
  let m := (p-x)/(u+v)
  have w := b.pos
  have t := add_pos b.pu b.pv
  have d0 : 0 ≤ D := (abs_nonneg _).trans sep
  have r0 : 0 ≤ D*W/(u+v) := by positivity
  have bound : |m| * W ≤ D*W/(u+v) := by
    rw [show m = (p-x)/(u+v) from rfl, abs_div, abs_of_pos t,div_mul_eq_mul_div]
    exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right sep w.le) t.le
  obtain ⟨e,se,width⟩ := switch (a:=a) (x:=x) (p:=p) b bound
  let H := bill (u+v) (D*W/(u+v))
  have pos : 0<H := lt_of_lt_of_le (by positivity : 0 < u+v+D*W/(u+v)/2) (le_max_left _ _)
  have pk : 0 < W/(u+v) := by positivity
  have ps : 0<price (u+v) W D := add_pos pk pos
  have hh : Ortho2 F (G 1) := by simp only [Ortho2,F,G,triple];norm_num
  let L : Space := !₂[0,e,0]
  have plug : Ortho2 (G 1) L := by
    simp only [Ortho2,L,G,triple];norm_num [←sq,se]
  have z (i : Vertex) : shot F (G 1) (P i) ∈ panel P F (G 1) := Five.corner i
  have o : ((0,0):Plane) ∈ panel P F (G 1) := by simpa [P,F,G,family,shot,triple] using z 0
  have r : ((1,0):Plane) ∈ panel P F (G 1) := by
    have g := z 1
    change shot F (G 1) F ∈ _ at g
    simp only [shot,F,G,triple] at g
    norm_num at g
    exact g
  have lo : (x,-u) ∈ panel P F (G 1) := by simpa [P,F,G,family,shot,triple] using z 3
  have hi : (x+m*(u+v),-u+(u+v)) ∈ panel P F (G 1) := by
    rw [show x+m*(u+v)=p by unfold m;rw [div_mul_cancel₀ _ t.ne'];ring,show -u+(u+v)=v by ring]
    simpa [P,F,G,family,shot,triple] using z 4
  refine Five.lower (full b.ph b.pu) (one_div_pos.mpr ps)
    (into P F (G 1) (G 1) L x (-u) (u+v) m H (W/(u+v)) _ hh plug o r lo hi t pos pk
      (one_div_pos.mpr ps) (one_div_mul_cancel ps.ne').le ?_ ?_)
  · intro i j
    simp [L,G,Shadow9.dot]
    simpa [P,H] using width i j
  intro i j
  rw [div_mul_cancel₀ _ t.ne']
  simp [L,Shadow9.dot]
  rcases sq_eq_one_iff.mp se with s|s
  · simpa [s,P] using (show P i 1-P j 1 ≤ W from b.gap i j)
  · rw [s]
    linarith only [show P j 1-P i 1 ≤ W from b.gap j i]

lemma small_separation (b : Strip h u v y q W)
    (low : number (hull (family a h x y u p q v)) < 1.0073) :
    |p-x| ≤ W/0.0086 := by
  let P := family a h x y u p q v
  obtain ⟨i,j,g⟩ := lower_width (full b.ph b.pu) low 4 3 Y
    (by simp only [Y,triple];norm_num)
  have span : 0.0086*dist (P 4) (P 3) < W := by
    change 0.0086*dist (P 4) (P 3) < ⟪Y,P i⟫-⟪Y,P j⟫ at g
    simp [Y,Shadow9.dot] at g
    exact g.trans_le (b.gap i j)
  have d : |p-x| ≤ dist (P 4) (P 3) := by
    apply le_of_sq_le_sq _ dist_nonneg
    rw [EuclideanSpace.dist_sq_eq,Fin.sum_univ_three,sq_abs]
    simp only [Real.dist_eq,sq_abs]
    have e : (P 4 0-P 3 0)^2=(p-x)^2 := rfl
    linarith only [e,sq_nonneg (P 4 1-P 3 1),sq_nonneg (P 4 2-P 3 2)]
  rw [le_div_iff₀ (by norm_num : (0:ℝ)<0.0086)]
  linarith only [span,d]

theorem unrestricted (b : Strip h u v y q W) :
    min 1.0073 (1 / price (u+v) W (W/0.0086)) ≤ number (hull (family a h x y u p q v)) := by
  rcases lt_or_ge (number (hull (family a h x y u p q v))) 1.0073 with low|hi
  · exact min_le_of_right_le (fit b (small_separation b low))
  exact min_le_of_left_le hi

#print axioms fit
#print axioms unrestricted
end Five.Strip15
