import Tri16Tie
/-! A four-variable family on which the pole position and both absolute
heights drop out. The direction ratios are taken per unit total height. -/
noncomputable section
namespace Five.Tri16
open Tetra FourVertex Tetra.Expansion Real Oblique14 Chord15
open scoped RealInnerProductSpace
set_option maxRecDepth 32000
set_option maxHeartbeats 4600000
variable {a h x y u p q v r t s : ℝ}

def M (t : ℝ) := √(1+t^2)
def Dn (r t : ℝ) := √(1+t^2+r^2)
def W (r t : ℝ) := M t / Dn r t
def K (t : ℝ) := 1 / M t
def B (a h r t : ℝ) := a*W r t - h*r*t/(M t*Dn r t)
def dir (r t : ℝ) : Space := !₂[r,t,1]
def U (r t : ℝ) : Space := unit (along (dir r t) F) (Dn r t*M t)
def V (r t : ℝ) : Space := unit (Shadow9.wedge (dir r t) F) (M t)

lemma mp (t : ℝ) : 0<M t := by unfold M;positivity
lemma dp (r t : ℝ) : 0<Dn r t := by unfold Dn;positivity
lemma me (t : ℝ) : M t ^2 = 1+t^2 := sq_sqrt (by positivity)

lemma camera (r t : ℝ) : Ortho2 (U r t) (V r t) := by
  have d : size (dir r t) = Dn r t ^2 := by
    rw [size,Shadow9.dot,Dn,sq_sqrt (by positivity)];simp [dir];ring
  have f : cross (dir r t) F = M t ^2 := by
    rw [cross,me,size,size,Shadow9.dot,Shadow9.dot,Shadow9.dot]
    simp [F,dir];ring
  simpa only [one_smul,U,V] using plug (dp r t) (mp t) d f
    (by norm_num : (1:ℝ)^2=1) (by norm_num : (1:ℝ)^2=1)

lemma perpendicular (r t : ℝ) : ⟪U r t,dir r t⟫=0 ∧ ⟪V r t,dir r t⟫=0 := by
  unfold U V
  rw [eval,eval,along_dot,zero_div]
  simp [Shadow9.dot,dir,F,Shadow9.wedge]

lemma on_base (r t X Y : ℝ) :
    ⟪U r t,(!₂[X,Y,0]:Space)⟫=B X Y r t ∧
    ⟪V r t,(!₂[X,Y,0]:Space)⟫=K t*Y := by
  have m := mp t
  have d := dp r t
  rw [U,V,eval,eval,along,inner_sub_left,real_inner_smul_left,real_inner_smul_left,size]
  simp only [Shadow9.dot]
  simp [B,W,K,F,Shadow9.wedge,dir]
  constructor <;> field_simp;linarith only [congrArg (fun z => X*z) (me t)]

def feeOK (a w k b s : ℝ) : Prop :=
  s*w≤1 ∧ s*k≤1 ∧ s*(b+(1-a)*k)≤1 ∧ s*(w-b+a*k)≤1

def sides (a h s X Y A : ℝ) :=
  0≤s*Y ∧ a*(s*Y)≤h*(s*X+A) ∧ h*(s*X+A)+(1-a)*(s*Y)≤h

lemma horizontal {a w k b s h : ℝ} (ph : 0<h) (pw : 0<w) (pk : 0<k) (ps : 0<s) :
    feeOK a w k b s ↔ ∃ A,
       sides a h s 0 0 A ∧ sides a h s w 0 A ∧ sides a h s b (k*h) A := by
  have lower (X Y A : ℝ) : sides a h s X (Y*h) A ↔
      0≤Y ∧ a*(s*Y)≤s*X+A ∧ s*X+A+(1-a)*(s*Y)≤1 := by
    unfold sides
    rw [←mul_assoc s Y h,←mul_assoc a, mul_comm h (s*X+A), ←mul_assoc (1-a),←add_mul,
      mul_nonneg_iff_of_pos_right ph,mul_nonneg_iff_of_pos_left ps,
      mul_le_mul_iff_left₀ ph, mul_le_iff_le_one_left ph]
  have z (x A : ℝ) : sides a h s x 0 A ↔ 0≤s*x+A ∧ s*x+A≤1 := by
    simpa only [zero_mul,mul_zero,add_zero,le_refl,true_and] using lower x 0 A
  simp only [z,lower b k,mul_zero,zero_add,feeOK,pk.le,true_and]
  constructor
  · rintro ⟨o,l,e,f⟩
    refine ⟨max 0 (a*(s*k)-s*b),?_⟩
    rcases le_total 0 (a*(s*k)-s*b) with t|t
    · rw [max_eq_right t];split_ands <;> linarith only [t,o,l,e,f,mul_pos ps pw]
    rw [max_eq_left t];split_ands <;> linarith only [t,o,l,e,f,mul_pos ps pw]
  rintro ⟨v,lo,top,side⟩
  split_ands <;> linarith only [lo,top,side]
#print axioms camera
#print axioms horizontal
end Five.Tri16
