import Chord15Line
/-! Select a longest projected edge from the three equatorial vertices. -/
noncomputable section
namespace Five.Chord15
open Tetra FourVertex Tetra.Expansion Real
open scoped RealInnerProductSpace
set_option maxHeartbeats 4400000
set_option maxRecDepth 30000

def perp (n x : Space) := x - ⟪n,x⟫ • n
def span (P : Solid) (n : Space) (i j : Vertex) := ‖perp n (P j-P i)‖

lemma evaluate {n u : Space} (o : ⟪u,n⟫=0) (x : Space) :
    ⟪u,perp n x⟫=⟪u,x⟫ := by
  simp [perp,inner_sub_right,real_inner_smul_right,o]

lemma axis {P : Solid} (pd : 0<dist (P 4) (P 3)) :
    ∃ n : Space, ⟪n,n⟫=1 ∧ P 4-P 3 = dist (P 4) (P 3) • n := by
  let n := (dist (P 4) (P 3))⁻¹ • (P 4-P 3)
  have d : ‖n‖=1 := by
    rw [show n=_ from rfl,norm_smul,Real.norm_eq_abs,abs_of_pos (by positivity),
       ←dist_eq_norm,inv_mul_cancel₀ pd.ne']
  exact ⟨n,by rw [real_inner_self_eq_norm_sq,d,one_pow],(smul_inv_smul₀ pd.ne' _).symm⟩

lemma select {P : Solid} (full : Meter.Full P) (m : Meets P) {n : Space} {D : ℝ}
    (un : ⟪n,n⟫=1) (ax : P 4-P 3=D • n) :
    ∃ i ∈ base, ∃ j ∈ base, 0<span P n i j ∧
      ∀ a ∈ base, ∀ b ∈ base, span P n a b ≤ span P n i j := by
  obtain ⟨⟨i,j⟩,k,z⟩ := Finset.exists_max_image (base ×ˢ base)
    (fun u => span P n u.1 u.2) (by exact ⟨(0,1),by decide⟩)
  obtain ⟨p,q⟩ := Finset.mem_product.mp k
  have top : ∀ a ∈ base, ∀ b ∈ base, span P n a b ≤ span P n i j :=
    fun a f b g => z (a,b) (Finset.mem_product.mpr ⟨f,g⟩)
  refine ⟨i,p,j,q,?_,top⟩
  by_contra! neg
  obtain ⟨s,t,_,unit⟩ := Broad13.turn n un
  apply nonflat full unit.1
  apply lift_span m ax unit.2.2
  intro a f b g
  have e : perp n (P a-P b)=0 := norm_le_zero_iff.mp ((top b g a f).trans neg)
  rw [← inner_sub_right,←evaluate unit.2.2,e,inner_zero_right]

structure Frame (P : Solid) (n c u : Space) (i j : Vertex) (L Z : ℝ) : Prop where
  first : i ∈ base
  last : j ∈ base
  len : 0<L
  cn : Ortho2 c n
  uc : Ortho2 u c
  un : ⟪u,n⟫=0
  edge : shot c n (P j)-shot c n (P i)=(L,Z)
  flat : ⟪u,P j⟫=⟪u,P i⟫
  major : ∀ a ∈ base, ∀ b ∈ base, span P n a b ≤ L
  sq : L^2+Z^2= dist (P j) (P i)^2

lemma chart {P : Solid} (full : Meter.Full P) (m : Meets P) {n : Space} {D : ℝ}
    (un : ⟪n,n⟫=1) (ax : P 4-P 3=D • n) :
    ∃ c u i j L Z, Frame P n c u i j L Z := by
  obtain ⟨i,a,j,b,g,t⟩ := select full m un ax
  let e := P j-P i
  let L := ‖perp n e‖
  change 0<L at g
  let c := L⁻¹ • perp n e
  have cn : Ortho2 c n := by
    refine ⟨?_,un,?_⟩
    · have l : ‖c‖=1 := by
        rw [show c = L⁻¹ • perp n e from rfl,norm_smul,Real.norm_eq_abs,abs_of_pos (by positivity)]
        exact inv_mul_cancel₀ g.ne'
      rw [real_inner_self_eq_norm_sq,l,one_pow]
    rw [real_inner_comm]
    simp only [c,perp,real_inner_smul_right,inner_sub_right,un,mul_one,sub_self,mul_zero]
  obtain ⟨E,p,q⟩ := Tetra.Expansion.extend cn
  let u := E 2
  have uc : Ortho2 u c := by
    rw [←p]
    simp [Ortho2,u,E.inner_eq_ite]
  have ort : ⟪u,n⟫=0 := by rw [←q];simp [u,E.inner_eq_ite]
  have le : L • c=perp n e := smul_inv_smul₀ g.ne' _
  have alt : ⟪u,e⟫=0 := by
    rw [←evaluate ort,←le,real_inner_smul_right,uc.2.2,mul_zero]
  have len : ⟪c,e⟫=L := by
    rw [←evaluate cn.2.2,←le,real_inner_smul_right,cn.1,mul_one]
  refine ⟨c,u,i,j,L,⟪n,e⟫,a,b,g,cn,uc,ort,?_,?_,t,?_⟩
  · ext <;> simp [shot,←inner_sub_right,←show P j-P i=e from rfl];exact len
  · exact sub_eq_zero.mp ((inner_sub_right _ _ _).symm.trans alt)
  rw [dist_eq_norm,←E.sum_sq_inner_right (P j-P i),Fin.sum_univ_three,p,q]
  change L^2+⟪n,e⟫^2 = ⟪c,e⟫^2+⟪n,e⟫^2+⟪u,e⟫^2
  rw [alt,len];ring
#print axioms chart
end Five.Chord15
