import Tilt18Frame
/-! The support difference on a three-point shadow is the maximum
of three signed costs. The moving edge is independent of the host. -/
noncomputable section
namespace Five.Tilt18
open Tetra FourVertex Tetra.Expansion Real Chord15
open Shadow9 (wedge)
open Tri16 (size along cross)
open scoped RealInnerProductSpace
set_option maxHeartbeats 5700000
set_option maxRecDepth 35000
variable {P : Solid} {U : Space} {L H D R s g V M B J : ℝ}

def Moving (P : Solid) (U : Space) (M B V : ℝ) :=
  ∃ i j k : Vertex, (∀ n ∈ base, n=i ∨ n=j ∨ n=k) ∧
    cross U (P j-P i)=M ∧ ⟪along U (P j-P i),P k-P i⟫=B ∧
      |⟪wedge U (P j-P i),P k-P i⟫|=V

def Opening (P : Solid) (l k g : ℝ) :=
  ∃ i j a b : Vertex, size (P b-P a)=l ∧ cross (P b-P a) (P j-P i)=k ∧ ⟪P b-P a,P j-P i⟫=g

def place (M B g c : ℝ) := max M (max (B-g*c) (M-B+g*c))

lemma ranges {i j k : Vertex} (f : ∀ n ∈ base, n=i ∨ n=j ∨ n=k)
    (Z : Space) {X Y w : ℝ} (b : ⟪Z,P j-P i⟫=X) (z : ⟪Z,P k-P i⟫=Y)
    (l : |X|≤w) (y : |Y|≤w) (x : |X-Y|≤w) :
    ∀ a ∈ base, ∀ b ∈ base, ⟪Z,P a-P b⟫ ≤ w := by
  have g (a : Vertex) (ha : a ∈ base) :
      ⟪Z,P a⟫-⟪Z,P i⟫=0 ∨ ⟪Z,P a⟫-⟪Z,P i⟫=X ∨ ⟪Z,P a⟫-⟪Z,P i⟫=Y := by
    rw [←inner_sub_right]
    rcases f a ha with e|e|e <;> rw [e] <;> simp [b,z]
  intro a ha u hu
  rw [inner_sub_right]
  have t := abs_le.mp l
  have p := abs_le.mp y
  have s := abs_le.mp x
  rcases g a ha with m|m|m <;> rcases g u hu with n|n|n <;> linarith only [m,n,t,p,s]

theorem exact_fit (meet : Meets P) (pole : P 4-P 3=U)
    (d : 0<D) (r : 0<R) (l : 0<L) (h : 0<H) (ps : 0<s)
    (ed : size U=D^2) (ew : Opening P (L^2) (H^2) g) (e : Moving P U (R^2) B V)
    {sg : ℝ} (se : sg^2=1)
    (cost : s*(place (R^2) B (sg*g) (V*D/H) + L^2*(V*D/H)) ≤ L*D*R) :
    Witness P s := by
  obtain ⟨a,b,o,p,el,eh,eg⟩ := ew
  obtain ⟨i,j,k,f,er,eb,z⟩ := e
  let E := P j-P i
  obtain ⟨t,st,w⟩ : ∃ t : ℝ, t^2=1 ∧ t*⟪wedge U E,P k-P i⟫=sg*V := by
    rcases le_total 0 ⟪wedge U E,P k-P i⟫ with v|v
    · exact ⟨sg,se,by rw [←z,abs_of_nonneg v]⟩
    exact ⟨-sg,by rw [neg_sq,se],by rw [←z,abs_of_nonpos v];ring⟩
  let A := t • wedge U E
  let Y := along U E-(g*D/H) • A
  let X := B-sg*g*(V*D/H)
  have t0 : ⟪A,P j-P i⟫=0 := by
    have u : ⟪wedge U E,E⟫=0 := by simp [Shadow9.dot,wedge];ring
    change ⟪t • wedge U E,E⟫=0
    rw [real_inner_smul_left,u,mul_zero]
  have t1 : ⟪A,P k-P i⟫=sg*V := by rw [real_inner_smul_left,w]
  have y0 : ⟪Y,P j-P i⟫=R^2 := by
    rw [inner_sub_left,real_inner_smul_left,t0,mul_zero,sub_zero]
    exact (Tri16.along_dot' U E).trans er
  have y1 : ⟪Y,P k-P i⟫=X := by
    rw [inner_sub_left,real_inner_smul_left,t1,show ⟪along U E,P k-P i⟫=B from eb]
    unfold X;ring
  have sv : |sg*V|=V := by
    have one : |sg|=1 := (sq_eq_sq₀ (abs_nonneg _) zero_le_one).mp (by rw [sq_abs,se,one_pow])
    rw [abs_mul,one,one_mul,←z,abs_abs]
  refine frames meet l h d r ps a b o p rfl rfl pole el eh eg ed er st ?_ ?_ cost
  · have v0 : 0≤V := by rw [←z];exact abs_nonneg _
    have g0 := ranges f A t0 t1 (show |(0:ℝ)|≤V by simpa)
      sv.le (by rw [zero_sub,abs_neg,sv])
    simpa only [A,real_inner_smul_left] using g0
  let T := place (R^2) B (sg*g) (V*D/H)
  have n : R^2≤T := le_max_left _ _
  have j1 : X≤T := le_trans (le_max_left _ _) (le_max_right _ _)
  have j2 : R^2-X≤T := by
    have a : R^2-B+sg*g*(V*D/H) ≤ T := le_trans (le_max_right _ _) (le_max_right _ _)
    unfold X;linarith only [a]
  have b2 := sq_nonneg R
  have g0 := ranges f Y y0 y1 (show |R^2|≤T by rw [abs_of_nonneg b2];exact n)
    (by rw [abs_le];constructor <;> linarith only [n,j1,j2,b2])
    (by rw [abs_le];constructor <;> linarith only [n,j1,j2,b2])
  simpa only [Y,A,inner_sub_left,real_inner_smul_left] using g0
#print axioms exact_fit
end Five.Tilt18
