import Chord15Plane
/-! Width and shear estimates in the projection normal to the pole line. -/
noncomputable section
namespace Five.Chord15
open Tetra FourVertex Tetra.Expansion Real
open scoped RealInnerProductSpace
set_option maxHeartbeats 5000000
set_option maxRecDepth 27000
variable {P : Solid} {n c u : Space} {i j : Vertex} {L Z D : ℝ}

lemma sum_bound (f : Frame P n c u i j L Z) (x : Space) :
    ⟪c,x⟫^2 + ⟪u,x⟫^2 ≤ ‖perp n x‖^2 := by
  let y := perp n x
  have pos := real_inner_self_nonneg (x:=y-⟪c,x⟫ • c-⟪u,x⟫ • u)
  have h : ⟪c,u⟫=0 := by rw [real_inner_comm,f.uc.2.2]
  have t : ⟪y,c⟫=⟪c,x⟫ := by rw [real_inner_comm];exact evaluate f.cn.2.2 _
  have s : ⟪y,u⟫=⟪u,x⟫ := by rw [real_inner_comm];exact evaluate f.un _
  have a : ⟪u,y⟫=⟪u,x⟫ := evaluate f.un _
  have b : ⟪c,y⟫=⟪c,x⟫ := evaluate f.cn.2.2 _
  simp only [inner_sub_left,inner_sub_right,real_inner_smul_left,real_inner_smul_right,h,
    f.uc.2.2,f.uc.1,f.cn.1,t,s,a,b] at pos
  rw [real_inner_self_eq_norm_sq] at pos
  change _ ≤ ‖y‖^2
  linarith only [pos]

lemma disk (f : Frame P n c u i j L Z) (a : Vertex) (ha : a ∈ base)
    (b : Vertex) (hb : b ∈ base) :
    (⟪c,P a⟫-⟪c,P b⟫)^2+(⟪u,P a⟫-⟪u,P b⟫)^2 ≤ L^2 := by
  rw [←inner_sub_right,←inner_sub_right]
  exact (sum_bound f _).trans (pow_le_pow_left₀ (norm_nonneg _) (f.major b hb a ha) 2)

def R := √3/2
lemma rpos : 0<R := by unfold R;positivity
lemma rsq : R^2=3/4 := by unfold R;rw [div_pow,Real.sq_sqrt (by norm_num)];norm_num
lemma rtop : R ≤ 0.866026 := by apply le_of_sq_le_sq _ (by norm_num);rw [rsq];norm_num

lemma altitude (f : Frame P n c u i j L Z) (a : Vertex) (h : a∈base) :
    |⟪u,P a⟫-⟪u,P i⟫| ≤ R*L := by
  have first := disk f a h i f.first
  have last := disk f a h j f.last
  have x : ⟪c,P j⟫-⟪c,P i⟫=L := congrArg Prod.fst f.edge
  rw [f.flat,show ⟪c,P j⟫=L+⟪c,P i⟫ from sub_eq_iff_eq_add.mp x] at last
  apply le_of_sq_le_sq _ (mul_nonneg rpos.le f.len.le)
  rw [sq_abs,mul_pow,rsq]
  linarith only [first,last,sq_nonneg (2*(⟪c,P a⟫-⟪c,P i⟫)-L)]

lemma cases3 : ∀ i ∈ base, ∀ j ∈ base, i≠j → ∀ a ∈ base, ∀ b ∈ base,
    a=b ∨ a=i ∨ a=j ∨ b=i ∨ b=j := by decide +kernel

lemma narrow (f : Frame P n c u i j L Z) (a : Vertex) (ha : a ∈ base)
    (b : Vertex) (hb : b ∈ base) : ⟪u,P a⟫-⟪u,P b⟫ ≤ R*L := by
  have x : ⟪c,P j⟫-⟪c,P i⟫=L := congrArg Prod.fst f.edge
  have ij : i≠j := by rintro rfl;linarith only [x,f.len]
  have e := abs_le.mp (altitude f a ha)
  have g := abs_le.mp (altitude f b hb)
  rcases cases3 i f.first j f.last ij a ha b hb with h|h|h|h|h <;>
    rw [h] <;> linarith only [e,g,f.flat,mul_pos rpos f.len]

lemma cost (f : Frame P n c u i j L Z) (m : Meets P) (ax : P 4-P 3=D • n)
    (a b : Vertex) :
    (L*⟪c,P a⟫-Z*⟪u,P a⟫)-(L*⟪c,P b⟫-Z*⟪u,P b⟫) ≤ dist (P j) (P i)*L := by
  let v := L • c - Z • u
  have o : ⟪v,n⟫=0 := by
    simp [v,inner_sub_left,real_inner_smul_left,f.cn.2.2,f.un]
  have vn : ‖v‖ = dist (P j) (P i) := by
    apply (sq_eq_sq₀ (norm_nonneg v) dist_nonneg).mp
    rw [←real_inner_self_eq_norm_sq,←f.sq]
    have h : ⟪c,u⟫=0 := by rw [real_inner_comm,f.uc.2.2]
    simp only [v,inner_sub_left,inner_sub_right,real_inner_smul_left,real_inner_smul_right,
      f.uc.1,f.cn.1,f.uc.2.2,h]
    ring
  have g : ∀ x ∈ base, ∀ y ∈ base, ⟪v,P x⟫-⟪v,P y⟫ ≤ dist (P j) (P i)*L := by
    intro x k y z
    rw [←inner_sub_right,←evaluate o,←vn]
    exact (le_abs_self _).trans ((abs_real_inner_le_norm _ _).trans
      (mul_le_mul_of_nonneg_left (f.major y z x k) (norm_nonneg v)))
  simpa only [v,inner_sub_left,real_inner_smul_left] using lift_span m ax o g a b
#print axioms narrow
#print axioms cost
end Five.Chord15
