import Passage19
/-! Congruence of labelled configurations, without a rank or
independence assumption. Reflections fix every point already matched. -/
noncomputable section
namespace Five.Length20
open Tetra FourVertex Tetra.Expansion Real Submodule
open scoped RealInnerProductSpace
set_option maxHeartbeats 4800000
set_option maxRecDepth 34000

lemma carry {P Q : Solid} (n : ∀ i, ‖P i‖=‖Q i‖)
    (d : ∀ i j, ‖P i-P j‖=‖Q i-Q j‖) (S : Finset Vertex) :
    ∃ f : Rotation, ∀ i∈S, f (P i)=Q i := by
  induction S using Finset.induction_on with
  | empty => exact ⟨LinearIsometryEquiv.refl ℝ Space,by simp⟩
  | @insert i S _ ih =>
    obtain ⟨f,u⟩ := ih
    let x := f (P i)
    have e : ‖x‖=‖Q i‖ := (f.norm_map _).trans (n i)
    let g : Rotation := (ℝ ∙ (x-Q i))ᗮ.reflection
    have gx : g x=Q i := reflection_sub e
    refine ⟨f.trans g,?_⟩
    intro j h
    rcases Finset.mem_insert.mp h with rfl|z
    · exact gx
    have m := u j z
    have t : ‖x-Q j‖=‖Q i-Q j‖ := by
      unfold x;rw [←m,←map_sub,f.norm_map,m,d]
    change g (f (P j))=Q j
    rw [m]
    apply reflection_mem_subspace_eq_self
    rw [mem_orthogonal_singleton_iff_inner_right,inner_sub_left]
    have k := congrArg (fun r : ℝ => r^2) t
    rw [norm_sub_sq_real x (Q j),norm_sub_sq_real (Q i) (Q j),e] at k
    linarith only [k]

lemma centered {P Q : Solid} (d : ∀ i j, ‖P i-P j‖^2=‖Q i-Q j‖^2) :
    ∃ f : Rotation, ∀ i, f (P i-P 0)=Q i-Q 0 := by
  have e (i j) : ‖P i-P j‖=‖Q i-Q j‖ :=
    (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp (d i j)
  obtain ⟨f,h⟩ := carry (P:=fun i => P i-P 0) (Q:=fun i => Q i-Q 0)
    (fun i => e i 0) (fun i j => by
      rw [sub_sub_sub_cancel_right,sub_sub_sub_cancel_right];exact e i j) Finset.univ
  exact ⟨f,fun i => h i (Finset.mem_univ _)⟩

def ex : Space := !₂[1,0,0]
def ey : Space := !₂[0,1,0]

theorem realize {P : Solid} {s : ℝ} {V : Vertex → Plane} {z : Vertex → ℝ}
    (d : ∀ i j, s^2*‖P i-P j‖^2 =
      ((V i).1-(V j).1)^2+((V i).2-(V j).2)^2+(z i-z j)^2) :
    ∃ c f : Space, Ortho2 c f ∧ ∃ w : Plane, ∀ i, s • shot c f (P i)+w=V i := by
  let Y : Solid := fun i => !₂[(V i).1,(V i).2,z i]
  have h (i j) : ‖s • P i-s • P j‖^2=‖Y i-Y j‖^2 := by
    rw [←smul_sub,norm_smul,Real.norm_eq_abs,mul_pow,sq_abs,d,
      ←real_inner_self_eq_norm_sq,Shadow9.dot]
    simp [Y];ring
  obtain ⟨R,r⟩ := centered (P:=fun i => s • P i) (Q:=Y) h
  let c := R.symm ex
  let f := R.symm ey
  have o : Ortho2 c f := by
    simp only [Ortho2,c,f,LinearIsometryEquiv.inner_map_map,ex,ey,Five.triple];norm_num
  have unit (u v : Space) : ⟪R.symm u,v⟫=⟪u,R v⟫ := by
    rw [←R.inner_map_map (R.symm u) v,R.apply_symm_apply]
  refine ⟨c,f,o,V 0-s • shot c f (P 0),?_⟩
  intro i
  have eq (u : Space) :
      s*⟪R.symm u,P i⟫-s*⟪R.symm u,P 0⟫=⟪u,Y i-Y 0⟫ := by
    rw [←real_inner_smul_right,←real_inner_smul_right,←inner_sub_right,unit,r]
  have a := eq ex
  have b := eq ey
  simp [Shadow9.dot,ex,ey,Y] at a b
  ext <;> simp only [c,f,shot,Prod.fst_add,Prod.snd_add,Prod.fst_sub,Prod.snd_sub,
    Prod.smul_fst,Prod.smul_snd,smul_eq_mul,ex,ey,Shadow9.dot] <;> linarith only [a,b]
#print axioms centered
#print axioms realize
end Five.Length20
