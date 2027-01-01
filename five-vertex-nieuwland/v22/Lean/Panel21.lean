import Passage20
/-! A support test for a moving image in the equatorial triangle.
Only the moving frame is prescribed. The translation is recovered
from the three supporting lines. -/
noncomputable section
namespace Five.Panel21
open Tetra FourVertex Tetra.Expansion Real Oblique14 Chord15
open scoped RealInnerProductSpace
set_option maxHeartbeats 4800000
set_option maxRecDepth 33000
variable {a h x y u p q v s L U V B : ℝ} {c d : Space} {P : Solid}

def pays (P : Solid) (a h : ℝ) (c d : Space) (B : ℝ) : Prop :=
  ∃ L U V : ℝ, L+U+V ≤ B ∧ ∀ i,
    -⟪d,P i⟫ ≤ L ∧ a*⟪d,P i⟫-h*⟪c,P i⟫ ≤ U ∧
      (1-a)*⟪d,P i⟫+h*⟪c,P i⟫ ≤ V

lemma inside (m : Cross a h x y u p q v) {z : Plane}
    (lo : 0≤z.2) (l : a*z.2≤h*z.1) (r : (1-a)*z.2+h*z.1≤h) :
    z ∈ panel (family a h x y u p q v) F Oblique14.Y := by
  let P := family a h x y u p q v
  let H := panel P F Oblique14.Y
  have w (i) : (P i 0,P i 1) ∈ H := by
    simpa [H,shot,Shadow9.dot,F,Oblique14.Y] using Five.corner (P:=P) (a:=F) (b:=Oblique14.Y) i
  have w0 : ((0,0):Plane) ∈ H := w 0
  have w1 : ((1,0):Plane) ∈ H := w 1
  have w2 : (a,h) ∈ H := w 2
  apply Five.triangle (convex_convexHull ℝ _) _ _ _ w0 w1 w2
  · simpa [area] using m.ph
  · simpa [area] using lo
  · simp only [area];linarith only [r]
  simp only [area];linarith only [l]

lemma pose (m : Cross a h x y u p q v) (o : Ortho2 c d) (ps : 0<s)
    (g : pays (family a h x y u p q v) a h c d B) (k : s*B≤h) :
    Add18.fits (family a h x y u p q v) s c d := by
  obtain ⟨L,U,V,b,f⟩ := g
  refine ⟨o,F,Oblique14.Y,(s*(U+a*L)/h,s*L),?_,?_⟩
  · simp only [F,Oblique14.Y,Ortho2,Five.triple];norm_num
  intro i
  obtain ⟨r,t,z⟩ := f i
  have e := mul_div_cancel₀ (s*(U+a*L)) m.ph.ne'
  apply inside m
  · simp only [shot,Prod.snd_add,Prod.smul_snd,smul_eq_mul]
    linarith only [mul_le_mul_of_nonneg_left r ps.le]
  · simp only [shot,Prod.snd_add,Prod.smul_snd,Prod.fst_add,Prod.smul_fst,smul_eq_mul]
    linarith only [mul_le_mul_of_nonneg_left t ps.le,e]
  simp only [shot,Prod.snd_add,Prod.smul_snd,Prod.fst_add,Prod.smul_fst,smul_eq_mul]
  linarith only [mul_le_mul_of_nonneg_left z ps.le,e,k,mul_le_mul_of_nonneg_left b ps.le]

def separate (P : Solid) (s T : ℝ) := ∃ c d, Add18.fits P s c d ∧
    T^2 ≤ Add18.sq c d (P 4-P 3)

theorem lift (k : separate P s B) :
    ∃ W n, Lift20.Valid P W s n ∧
      ‖n‖^2*s^2*B^2 ≤ Lift20.separation W n 4 3 := by
  obtain ⟨c,d,⟨plug,A,D,t,host,e⟩,pos⟩ := k
  obtain ⟨E,x,y⟩ := Tetra.Expansion.extend host
  have nz : E 2≠0 := by
    intro z
    have l : ⟪E 2,E 2⟫=1 := by simp
    rw [z] at l;simp at l
  have n1 : ⟪A,E 2⟫=0 := by rw [←x];simp [E.inner_eq_ite]
  have n2 : ⟪D,E 2⟫=0 := by rw [←y];simp [E.inner_eq_ite]
  choose W mem pr using fun i => Contact13.lift_point P A D (e i)
  have z : Lift20.Mapped P W s A D c d t := pr
  refine ⟨W,_,⟨mem,nz,Lift20.pack z host plug n1 n2⟩,?_⟩
  rw [Lift20.projects z host n1 n2]
  exact mul_le_mul_of_nonneg_left pos (mul_nonneg (sq_nonneg _) (sq_nonneg _))
#print axioms pose
#print axioms lift
end Five.Panel21
