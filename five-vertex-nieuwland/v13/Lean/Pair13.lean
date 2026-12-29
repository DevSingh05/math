import Disk13
/-! A complete finite search for each pair of unoriented planes.
The Boolean flag chooses the relative handedness. -/
noncomputable section
namespace Five.Disk13
open Tetra Tetra.Expansion FourVertex Set Panel13 Vertex13
open scoped RealInnerProductSpace
set_option maxHeartbeats 5100000
set_option maxRecDepth 30000

theorem backward {a b : Space} (o : Ortho2 a b) :
    ∃ d : Disk, ∃ p q e : ℝ, p^2+q^2=1 ∧ e^2=1 ∧
      U d=p • a + q • b ∧ V d=e • (p • b - q • a) := by
  obtain ⟨d,p,q,e,t,m,r,s⟩ := reduce o
  refine ⟨d,p,-e*q,e,by rw [mul_pow,neg_sq,m,one_mul];exact t,m,?_,?_⟩
  · rw [r,s]
    ext i
    simp only [PiLp.add_apply,PiLp.sub_apply,PiLp.smul_apply,smul_eq_mul]
    linear_combination -(U d i)*t + (q*(p*(V d i)-q*(U d i)))*m
  rw [r,s]
  ext i
  simp only [PiLp.add_apply,PiLp.sub_apply,PiLp.smul_apply,smul_eq_mul]
  linear_combination -(V d i)*t - (p^2+q^2)*(V d i)*m

def rot (p q e : ℝ) : Plane →ₗ[ℝ] Plane :=
  let x := LinearMap.fst ℝ ℝ ℝ
  let y := LinearMap.snd ℝ ℝ ℝ
  (p • x + q • y).prod (e • (p • y - q • x))

lemma transform (a b : Space) (p q e : ℝ) (x : Space) :
    rot p q e (shot a b x) = shot (p • a + q • b) (e • (p • b-q • a)) x := by
  change (p*⟪a,x⟫+q*⟪b,x⟫,e*(p*⟪b,x⟫-q*⟪a,x⟫))=_
  simp only [shot,real_inner_smul_left,inner_add_left,inner_sub_left]

def sign (b : Bool) : ℝ := if b then -1 else 1
lemma sign_sq (b : Bool) : sign b ^ 2=1 := by cases b <;> norm_num [sign]
def H (P : Solid) (h : Disk) := Panel13.image P (U h) (V h)
def Q (P : Solid) (d : Disk) (b : Bool) := Panel13.image P (U d) (sign b • V d)
lemma right (d : Disk) (b : Bool) : Ortho2 (U d) (sign b • V d) := by
  obtain ⟨h,k,l⟩ := plane d
  unfold Ortho2
  rw [real_inner_smul_left,real_inner_smul_right,real_inner_smul_right,k,l,mul_one,
    ←sq,sign_sq,mul_zero]
  exact ⟨h,rfl,rfl⟩

theorem remove (P : Solid) {s : ℝ} (fit : Witness P s) :
    ∃ h d b z, fits (H P h) (Q P d b) z ∧ sqr z=s^2 := by
  obtain ⟨a,v,c,l,t,k,m,f⟩ := fit
  obtain ⟨h,p,q,e,unit,sg,ha,hv⟩ := backward k
  obtain ⟨d,r,w,j,g,n,kc,kl⟩ := reduce (turn m unit sg)
  obtain ⟨b,eb⟩ : ∃ b, j=sign b := by
    rcases mul_eq_zero.mp (show (j-1)*(j+1)=0 by nlinarith only [n]) with u|u
    · exact ⟨false,by simp [sign];linarith⟩
    exact ⟨true,by simp [sign];linarith⟩
  let y := rot p q e t
  let z : Vec := ![s*r,s*w*j,y.1,y.2]
  refine ⟨h,d,b,z,?_,?_⟩
  · intro i
    let L := rot p q e
    have mem : L (s • shot c l (P i)+t) ∈ L '' panel P a v :=
      ⟨_,f i,rfl⟩
    have eq : L '' panel P a v = convexHull ℝ (range (H P h)) := by
      rw [panel,LinearMap.image_convexHull,←Set.range_comp]
      have hh : L ∘ (fun i => shot a v (P i))=H P h := by
        funext i
        simp only [Function.comp_apply,L,transform,H,Panel13.image,ha,hv]
      rw [hh]
    rw [eq,map_add,map_smul,show L=rot p q e from rfl,transform,kc,kl] at mem
    suffices m : send z (Q P d b i) =
        s • shot (r • U d + w • V d) (j • (r • V d - w • U d)) (P i) + y by
      rw [m];exact mem
    ext <;> simp [Q,Panel13.image,send,z,shot,real_inner_smul_left,inner_add_left,
      inner_sub_left,←eb] <;> first | ring1 | linear_combination s*w*⟪V d,P i⟫*n
  · simp [sqr,z,mul_pow,n,g,←mul_add]
#print axioms remove
end Five.Disk13
