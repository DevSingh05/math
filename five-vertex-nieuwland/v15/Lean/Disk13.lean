import Sim13
/-! Two scalar parameters per viewing plane. A point in the closed
unit disk specifies the upper hemisphere representative of its normal.
All remaining frame choices are rotations and one possible reflection. -/
noncomputable section
namespace Five.Disk13
open Tetra Tetra.Expansion FourVertex Submodule
open scoped RealInnerProductSpace
set_option maxHeartbeats 4800000
set_option maxRecDepth 29000
abbrev Disk := {p : Plane // p.1^2+p.2^2 ≤ 1}
def ex : Space := !₂[1,0,0]
def ey : Space := !₂[0,1,0]
def ez : Space := !₂[0,0,1]
def axis (d : Disk) : Space :=
  !₂[d.val.1,d.val.2,Real.sqrt (1-(d.val.1^2+d.val.2^2))]
def flip (d : Disk) : Space ≃ₗᵢ[ℝ] Space := (ℝ ∙ (axis d-ez))ᗮ.reflection
def U (d : Disk) := (flip d).symm ex
def V (d : Disk) := (flip d).symm ey

lemma plane (d : Disk) : Ortho2 (U d) (V d) := by
  simp only [U,V,Ortho2,(flip d).symm.inner_map_map,ex,ey,Five.triple]
  norm_num

lemma representative {a b : Space} (o : Ortho2 a b) :
    ∃ d : Disk, (flip d a) 2=0 ∧ (flip d b) 2=0 := by
  obtain ⟨B,h0,h1⟩ := Tetra.Expansion.extend o
  have n : ⟪B 2,B 2⟫ = 1 := by simp
  have p : ⟪a,B 2⟫ = 0 := by rw [←h0];simp [B.inner_eq_ite]
  have q : ⟪b,B 2⟫ = 0 := by rw [←h1];simp [B.inner_eq_ite]
  obtain ⟨v,z,r,s,t⟩ : ∃ v : Space, 0 ≤ v 2 ∧ ⟪v,v⟫=1 ∧ ⟪a,v⟫=0 ∧ ⟪b,v⟫=0 := by
    rcases le_total 0 (B 2 2) with e|e
    · exact ⟨B 2,e,n,p,q⟩
    exact ⟨-B 2,by simpa using e,by simp,by simp [p],by simp [q]⟩
  have sum : (v 0)^2+(v 1)^2+(v 2)^2=1 := by rw [Shadow9.dot] at r;linarith only [r]
  let d : Disk := ⟨(v 0,v 1),by dsimp;linarith only [sum,sq_nonneg (v 2)]⟩
  have f : axis d=v := by
    have l : Real.sqrt (1-(v 0^2+v 1^2)) = v 2 := by
      rw [show 1-(v 0^2+v 1^2)=v 2^2 by linarith only [sum],Real.sqrt_sq z]
    ext i;fin_cases i <;> simp [axis,d,l]
  have h : ‖v‖=‖ez‖ := by
    apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    rw [←real_inner_self_eq_norm_sq,←real_inner_self_eq_norm_sq,r]
    simp only [ez,Five.triple];norm_num
  have k : flip d (axis d) = ez := reflection_sub (by rw [f];exact h)
  rw [f] at k
  have g (x : Space) (m : ⟪x,v⟫=0) : (flip d x) 2=0 := by
    have y := (flip d).inner_map_map x v
    rw [m,k,Shadow9.dot] at y
    simpa [ez] using y
  exact ⟨d,g a s,g b t⟩

lemma turn {a b : Space} (o : Ortho2 a b) {p q e : ℝ}
    (unit : p^2+q^2=1) (sg : e^2=1) :
    Ortho2 (p • a + q • b) (e • (p • b-q • a)) := by
  obtain ⟨x,y,z⟩ := o
  have w : ⟪b,a⟫=0 := by rw [real_inner_comm,z]
  simp only [Ortho2,inner_add_left,inner_add_right,inner_sub_left,inner_sub_right,
    real_inner_smul_left,real_inner_smul_right,x,y,z,w]
  refine ⟨by linarith only [unit],?_,by ring⟩
  linarith only [congrArg (fun t => e^2*t) unit,sg]

theorem reduce {a b : Space} (o : Ortho2 a b) :
    ∃ d : Disk, ∃ p q e : ℝ, p^2+q^2=1 ∧ e^2=1 ∧
      a=p • U d + q • V d ∧ b=e • (p • V d - q • U d) := by
  obtain ⟨d,ha,hb⟩ := representative o
  let A := flip d a
  let B := flip d b
  have m : Ortho2 A B := by
    simpa only [Ortho2,A,B,(flip d).inner_map_map] using o
  change A 2=0 at ha
  change B 2=0 at hb
  obtain ⟨x,y,z⟩ := m
  rw [Shadow9.dot,ha] at x
  rw [Shadow9.dot,hb] at y
  rw [Shadow9.dot,ha] at z
  let e := A 0*B 1-A 1*B 0
  have v : A 0^2+A 1^2=1 := by linarith only [x]
  have w : B 0^2+B 1^2=1 := by linarith only [y]
  have l : A 0*B 0+A 1*B 1=0 := by linarith only [z]
  have g : e^2=1 := by
    unfold e
    linear_combination (B 0^2+B 1^2)*v+w-(A 0*B 0+A 1*B 1)*l
  have r : e*(-A 1)=B 0 := by unfold e;linear_combination B 0*v - A 0*l
  have t : e*A 0=B 1 := by unfold e;linear_combination B 1*v - A 1*l
  refine ⟨d,A 0,A 1,e,v,g,?_,?_⟩
  · apply (flip d).injective
    rw [map_add,map_smul,map_smul,U,V,LinearIsometryEquiv.apply_symm_apply,
      LinearIsometryEquiv.apply_symm_apply]
    change A = _
    ext i;fin_cases i <;> simp [ex,ey,ha]
  apply (flip d).injective
  rw [map_smul,map_sub,map_smul,map_smul,U,V,LinearIsometryEquiv.apply_symm_apply,
    LinearIsometryEquiv.apply_symm_apply]
  change B = _
  ext i;fin_cases i <;> simp [ex,ey,hb] <;> linarith only [r,t]
#print axioms reduce
end Five.Disk13
