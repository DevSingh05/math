import Face18Fit
import Tilt18Tripod
/-! A normalized form of the triangular fit. The orientation of the
host edge may be reversed without changing the moving view. -/
noncomputable section
namespace Five.Face18
open Tetra FourVertex Real Chord15
open Tilt18 (Moving)
open Shadow9 (wedge)
open Tri16 (size cross along)
open scoped RealInnerProductSpace
set_option maxHeartbeats 4900000
set_option maxRecDepth 33000
variable {P : Solid} {d : Space} {M B T H f L A D s U : ℝ}

def Host (P : Solid) (L A H : ℝ) :=
  ∃ i j k : Vertex, size (P j-P i)=L ∧ cross (P j-P i) (P k-P i)=H^2 ∧
    ⟪P j-P i,P k-P i⟫=A

lemma flip (a : Host P L A H) : Host P L (L-A) H := by
  obtain ⟨i,j,k,l,q,r⟩ := a
  refine ⟨j,i,k,?_,?_,?_⟩
  · rw [←neg_sub (P j),size,inner_neg_left,inner_neg_right,neg_neg];exact l
  · rw [←neg_sub (P j),show P k-P j=P k-P i-(P j-P i) by abel,←q]
    generalize P j-P i = b, P k-P i = c
    simp only [cross,size,inner_neg_left,inner_neg_right,inner_sub_left,inner_sub_right,real_inner_comm c b]
    ring
  rw [←neg_sub (P j),show P k-P j=P k-P i-(P j-P i) by abel,
    inner_neg_left,inner_sub_right,←l,r,size]
  ring

def Pay (L A M B T D s : ℝ) :=
  s^2*(M/D^2)≤L ∧ s^2*L*T^2≤M ∧
  s*(B/D^2+(L-A)*(T/D)) ≤ √(L*(M/D^2)) ∧
  s*((M-B)/D^2+A*(T/D)) ≤ √(L*(M/D^2))

lemma den (pl : 0<L) (pm : 0<M) (pd : 0<D) (_pt : 0<T) (_ps : 0<s)
    (q : Pay L A M B T D s) : bill L A M B T D (D*√(L*M)) s := by
  obtain ⟨x,y,b,c⟩ := q
  have r := sq_sqrt (show 0≤L*M by positivity)
  have t : √(L*(M/D^2))=√(L*M)/D := by
    rw [←mul_div_assoc,Real.sqrt_div (by positivity),Real.sqrt_sq pd.le]
  rw [t] at b c
  refine ⟨?_,?_,?_,?_⟩
  · apply le_of_sq_le_sq _ (by positivity)
    rw [mul_pow,mul_pow,r]
    rw [←mul_div_assoc,div_le_iff₀ (by positivity)] at x
    linarith only [mul_le_mul_of_nonneg_left x pm.le]
  · apply le_of_sq_le_sq _ (by positivity)
    rw [mul_pow,mul_pow,mul_pow,mul_pow,r]
    linarith only [mul_le_mul_of_nonneg_left y (show 0≤D^2*L by positivity)]
  · field_simp at b
    linarith only [b]
  field_simp at c
  rw [mul_comm M L] at c
  linarith only [c]

theorem use_view (m : Meets P) (ax : P 4-P 3=d) (v : Moving P d M B (H*T))
    (a : Host P L A H) (pd : 0<D) (ph : 0<H) (pt : 0<T) (ps : 0<s) (pl : 0<L)
    (pm : 0<M) (nd : size d=D^2) (q : Pay L A M B T D s) : Witness P s := by
  obtain ⟨i,j,k,e,u,t,h⟩ := v
  obtain ⟨x,y,z,l,n,f⟩ := a
  let E := P j-P i
  obtain ⟨w,c,b⟩ : ∃ w : ℝ, w^2=1 ∧ w*⟪wedge d E,P k-P i⟫=T*H := by
    change |⟪wedge d E,P k-P i⟫|=_ at h
    rcases le_total 0 ⟪wedge d E,P k-P i⟫ with r|r
    · rw [abs_of_nonneg r] at h;exact ⟨1,by norm_num,by rw [one_mul,h,mul_comm]⟩
    rw [abs_of_nonpos r] at h
    exact ⟨-1,by norm_num,by linarith only [h]⟩
  have w0 : View P d E i j k M B T H w := by
    refine ⟨e,?_,t,?_,b⟩
    · exact (Tri16.along_dot' d E).trans u
    change w*⟪wedge d E,E⟫=0
    have eq : ⟪wedge d E,E⟫=0 := by simp [Shadow9.dot,wedge];ring
    rw [eq,mul_zero]
  exact fit m ax w0 x y z c ps pd ph pt pl pm (by positivity) nd u l n f
    (sq_sqrt (by positivity)) (den pl pm pd pt ps q)
#print axioms use_view
end Five.Face18
