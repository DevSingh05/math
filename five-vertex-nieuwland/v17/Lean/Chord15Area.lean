import Chord15Estimate
/-! The exact area in the pole view gives a second bound that improves
as the poles move farther apart in the equatorial plane. -/
noncomputable section
namespace Five.Chord15
open Tetra FourVertex Tetra.Expansion Real Shadow9
open scoped RealInnerProductSpace
set_option maxHeartbeats 5700000
set_option maxRecDepth 32000
variable {P : Solid} {n c u : Space} {i j : Vertex} {L Z D K A s : ℝ}

lemma normal (f : Frame P n c u i j L Z) (w : Space) :
    |⟪wedge c u,w⟫|=|⟪n,w⟫| := by
  obtain ⟨E,p,q⟩ := Tetra.Expansion.extend f.uc
  have comp (v : Space) (unit : ‖v‖=1) (a : ⟪u,v⟫=0) (b : ⟪c,v⟫=0) :
      |⟪v,w⟫| = |⟪E 2,w⟫| := by
    have sq := E.sum_sq_inner_right v
    rw [Fin.sum_univ_three,p,q,a,b,unit] at sq
    have t : |⟪E 2,v⟫|=1 := by
      apply (sq_eq_sq₀ (abs_nonneg _) zero_le_one).mp
      rw [sq_abs];linarith
    rw [←E.sum_inner_mul_inner v w,Fin.sum_univ_three,p,q,←real_inner_comm v u,
      ←real_inner_comm v c,←real_inner_comm v (E 2),a,b,zero_mul,zero_mul,zero_add,zero_add,
      abs_mul,t,one_mul]
  have cu : Ortho2 c u := ⟨f.uc.2.1,f.uc.1,by rw [real_inner_comm,f.uc.2.2]⟩
  have nn : ‖n‖=1 := by
    apply (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp
    rw [←real_inner_self_eq_norm_sq,f.cn.2.1,one_pow]
  rw [comp n nn f.un f.cn.2.2]
  apply comp _ (Shadow9.unit cu) <;> simp [dot,wedge] <;> ring

lemma permute (p : Vertex → Plane) (a : Vertex) (ha : a∈base) (b : Vertex) (hb : b∈base)
    (d : Vertex) (hd : d∈base) :
    |area (p a) (p b) (p d)| ≤ |area (p 0) (p 1) (p 2)| := by
  have l := le_abs_self (area (p 0) (p 1) (p 2))
  have u := neg_le_abs (area (p 0) (p 1) (p 2))
  unfold area at l u ⊢
  simp only [base,Finset.mem_insert,Finset.mem_singleton] at ha hb hd
  rcases ha with rfl|rfl|rfl <;> rcases hb with rfl|rfl|rfl <;> rcases hd with rfl|rfl|rfl
  all_goals rw [abs_le];constructor <;> linarith only [l,u]

def volume (P : Solid) := |⟪P 4-P 3,vec P 0 1 2⟫|

lemma height (f : Frame P n c u i j L Z) (ax : P 4-P 3=D • n) (d : 0<D)
    (a : Vertex) (ha : a∈base) :
    D*L*|⟪u,P a⟫-⟪u,P i⟫| ≤ volume P := by
  have v := permute (fun r => shot c u (P r)) i f.first j f.last a ha
  have x : ⟪c,P j⟫-⟪c,P i⟫=L := congrArg Prod.fst f.edge
  have e : area (shot c u (P i)) (shot c u (P j)) (shot c u (P a)) =
      L*(⟪u,P a⟫-⟪u,P i⟫) := by
    simp only [area,shot,f.flat,sub_self,zero_mul,sub_zero,x]
  rw [e,abs_mul,abs_of_pos f.len,view,normal f] at v
  rw [volume,ax,real_inner_smul_left,abs_mul,abs_of_pos d,mul_assoc]
  exact mul_le_mul_of_nonneg_left v d.le

theorem projected (f : Frame P n c u i j L Z) (m : Meets P) (ax : P 4-P 3=D • n)
    (pd : 0<D) (ps : 0<s)
    (small : s*(volume P + dist (P j) (P i)*L^2) ≤ D*L^2) : Witness P s := by
  have l := f.len
  let r := volume P/(D*L^2)
  have w (a : Vertex) (h : a∈base) : |⟪u,P a⟫-⟪u,P i⟫| ≤ r*L := by
    have z : r*L=volume P/(D*L) := by unfold r;field_simp
    rw [z,le_div_iff₀ (by positivity),mul_comm]
    exact height f ax pd a h
  apply place f m ax pd ps (K:=r)
  · intro a ha b hb
    have x : ⟪c,P j⟫-⟪c,P i⟫=L := congrArg Prod.fst f.edge
    have ij : i≠j := by rintro rfl;linarith only [x,l]
    have e := abs_le.mp (w a ha)
    have g := abs_le.mp (w b hb)
    rcases cases3 i f.first j f.last ij a ha b hb with h|h|h|h|h <;>
      rw [h] <;> linarith only [e,g,f.flat]
  apply le_of_mul_le_mul_right _ (sq_pos_of_pos l)
  have z : r*D*L^2 = volume P := by unfold r;field_simp
  linarith only [small,congrArg (fun x => s*x) z]
#print axioms projected
end Five.Chord15
