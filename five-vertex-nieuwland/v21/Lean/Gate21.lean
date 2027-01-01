import Uniform21
/-! A necessary condition for a single moving frame to handle all
crossings into the equatorial triangle. The support norm dominates
the Euclidean norm because the longest equatorial edge has length one. -/
noncomputable section
namespace Five.Gate21
open Tetra FourVertex Real Tetra.Expansion Oblique14 Chord15 Support21 Tilt21
open scoped RealInnerProductSpace
set_option maxHeartbeats 3800000
set_option maxRecDepth 26000

variable {a h x y u p q v L : ℝ} {c f : Space}

lemma disk (m : Cross a h x y u p q v) {X Y : ℝ}
    (one : |Y|≤L) (left : |a*Y-h*X|≤L) (right : |(1-a)*Y+h*X|≤L) :
    h^2*(X^2+Y^2)≤L^2 := by
  let b := min a (1-a)
  have pb : 0≤b := le_min m.pos.1 (sub_nonneg.mpr m.pos.2)
  have q : (1-b)^2+h^2≤1 := by
    unfold b;rw [min_def];split
    · exact m.b
    linarith only [m.l]
  have e : |h*X| ≤ L-b*|Y| := by
    have l := abs_le.mp left
    have r := abs_le.mp right
    have z1 := mul_le_mul_of_nonneg_right (show b≤a from min_le_left _ _) (abs_nonneg Y)
    have z2 := mul_le_mul_of_nonneg_right (show b≤1-a from min_le_right _ _) (abs_nonneg Y)
    rw [abs_le]
    rcases le_total 0 Y with t|t
    · rw [abs_of_nonneg t] at z1 z2 ⊢
      constructor <;> linarith only [l,r,z1,z2]
    rw [abs_of_nonpos t] at z1 z2 ⊢
    constructor <;> linarith only [l,r,z1,z2]
  have d := pow_le_pow_left₀ (abs_nonneg _) e 2
  rw [sq_abs,mul_pow] at d
  have z := mul_le_mul_of_nonneg_right q (sq_nonneg |Y|)
  have g := mul_le_mul_of_nonneg_left one (mul_nonneg pb (abs_nonneg Y))
  linarith only [z,d,g,congrArg (fun z => h^2*z) (sq_abs Y)]

lemma three {X Y Z U V W : ℝ} (b : X+Y+Z=0) (d : U+V+W=0) {i j k : ℝ}
    (l : X≤ i ∧ Y≤j ∧ Z≤k) (r : U≤ i ∧ V≤j ∧ W≤k) :
    |X-U|≤ i+j+k ∧ |Y-V|≤ i+j+k ∧ |Z-W|≤ i+j+k := by
  simp only [abs_le];split_ands <;> linarith only [b,d,l,r]

def width (a h : ℝ) (c f : Space) :=
  let A : Space := !₂[1,0,0]
  let B : Space := !₂[a,h,0]
  peak A B (-f)+peak A B (first a h c f)+peak A B (second a h c f)

lemma base_size (m : Cross a h x y u p q v) (o : Ortho2 c f) :
    h^2 ≤ width a h c f := by
  let A : Space := !₂[1,0,0]
  let B : Space := !₂[a,h,0]
  let E := ({0,A,B}:Set Space)
  let P := family a h x y u p q v
  let G := first a h c f
  let H := second a h c f
  let L := width a h c f
  have pL : 0≤L := add_nonneg (add_nonneg (le_max_left _ _) (le_max_left _ _)) (le_max_left _ _)
  have mem (i) (hi : i∈base) : P i ∈ E := by
    simp only [base,Finset.mem_insert,Finset.mem_singleton] at hi
    rcases hi with rfl|rfl|rfl
    · exact Or.inl Lift20.zero_point
    · exact Or.inr (Or.inl rfl)
    exact Or.inr (Or.inr rfl)
  have ub (i) (hi : i∈base) (w : Space) : ⟪w,P i⟫≤peak A B w :=
    equator (subset_convexHull ℝ E (mem i hi)) w
  have z (i) : ⟪-f,P i⟫+⟪G,P i⟫+⟪H,P i⟫=0 := by
    rw [←inner_add_left,←inner_add_left,show -f+G+H=0 from balance c f a h,inner_zero_left]
  obtain ⟨n,t,rn⟩ := Add18.pythag o
  obtain ⟨r,t',un,ort⟩ := Chord15.along n
  let U : Space := !₂[r,t',0]
  have ud : ‖U‖=1 := by
    apply (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp
    rw [←real_inner_self_eq_norm_sq,show U=_ from rfl,Five.triple];linarith only [un]
  have w (i) (hi : i∈base) (j) (hj : j∈base) : |⟪U,P i-P j⟫|≤L/h := by
    let D := P i-P j
    have g := three (z i) (z j) ⟨ub i hi _,ub i hi _,ub i hi _⟩ ⟨ub j hj _,ub j hj _,ub j hj _⟩
    simp only [←inner_sub_right] at g
    simp only [inner_neg_left,abs_neg,G,H,first,second,inner_sub_left,inner_add_left,
      real_inner_smul_left] at g
    have k : h^2*Add18.sq c f D≤L^2 := disk m g.1 g.2.1 g.2.2
    rw [←evaluate ort]
    apply (abs_real_inner_le_norm _ _).trans
    rw [ud,one_mul,le_div_iff₀ m.ph]
    have e (V : Space) : ‖perp n V‖^2 = Add18.sq c f V := by
      rw [perp,←real_inner_self_eq_norm_sq]
      simp only [inner_sub_left,inner_sub_right,real_inner_smul_left,real_inner_smul_right,
        rn]
      rw [real_inner_self_eq_norm_sq,real_inner_comm n V]
      linarith only [t V]
    apply le_of_sq_le_sq _ pL
    change (‖perp n D‖*h)^2≤L^2
    rw [mul_pow,e,mul_comm];exact k
  have hL : h≤L/h := by
    apply Chord15.any_angle m.ph m.pos m.l m.b un
    · simpa [U,P,Shadow9.dot,family] using w 1 (by decide) 0 (by decide)
    · simpa [U,P,Shadow9.dot,family,mul_comm] using w 2 (by decide) 0 (by decide)
    · simpa [U,P,Shadow9.dot,family,mul_comm] using w 2 (by decide) 1 (by decide)
  rw [sq]
  exact (le_div_iff₀ m.ph).mp hL
#print axioms base_size
end Five.Gate21
