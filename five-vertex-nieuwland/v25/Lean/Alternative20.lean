import Split20
import Sparse20
/-! An exact criterion without fitting either view. The second case
tests expansion of a two-plane by an affine self-map of the hull. -/
noncomputable section
namespace Five.Lift20
open Tetra FourVertex Tetra.Expansion Real Oblique14
open scoped RealInnerProductSpace
set_option maxHeartbeats 5800000
set_option maxRecDepth 38000
variable {P W : Solid} {w : Radon5.Data} {s a h x y u p q v : ℝ}
  {A B c d : Space} {t : Plane}

def expands (P : Solid) (s : ℝ) := ∃ (M : End3) (z c d : Space),
  (∀ i,M (P i)+z∈hull P) ∧ Ortho2 c d ∧
  ∀ i j : ℝ, s^2*(i^2+j^2) ≤ ‖M (i • c+j • d)‖^2

lemma planes (k : Ortho2 c d) (i j : ℝ) :
    Add18.sq c d (i • c+j • d)=i^2+j^2 ∧ ‖i • c+j • d‖^2=i^2+j^2 := by
  have r : ⟪d,c⟫=0 := (real_inner_comm _ _).trans k.2.2
  rw [Add18.sq,←real_inner_self_eq_norm_sq]
  simp only [inner_add_left,inner_add_right,real_inner_smul_left,real_inner_smul_right,k.1,k.2.1,k.2.2,r]
  constructor <;> ring

lemma expand_lower (f : Meter.Full P) (g : expands P s) :
    s ≤ number (hull P) := by
  obtain ⟨M,z,c,d,h,k,m⟩ := g
  by_contra! bad
  obtain ⟨r,hi,lo⟩ := exists_between bad
  have pr := zero_lt_one.trans ((Uniform.above_one P f).trans hi)
  have e : r^2<s^2 := pow_lt_pow_left₀ lo pr.le (by decide)
  have j := Swivel.via_frames f M z c d h _ (sq_pos_of_pos pr) (by
    intro i j ne
    rw [(planes k i j).2]
    have p : 0 < i^2+j^2 := by
      rcases ne with l|l
      · exact add_pos_of_pos_of_nonneg (sq_pos_of_ne_zero l) (sq_nonneg _)
      exact add_pos_of_nonneg_of_pos (sq_nonneg _) (sq_pos_of_ne_zero l)
    exact (mul_lt_mul_of_pos_right e p).trans_le (m i j))
  rw [Real.sqrt_sq pr.le] at j
  exact hi.not_ge j.le

lemma row (a h x y u p q v : ℝ) (ph : 0<h) (pu : 0<u) (M : End3)
    (e : ∀ i, ⟪A,M (family a h x y u p q v i)⟫=s*⟪c,family a h x y u p q v i⟫)
    (Z : Space) : ⟪A,M Z⟫=s*⟪c,Z⟫ := by
  rw [basis (a:=a) (x:=x) (y:=y) ph pu p q v Z]
  simp [realize,map_add,map_smul,inner_add_right,real_inner_smul_right,e]
  ring

lemma untwist (ph : 0<h) (pu : 0<u)
    (g : Radon5.Relation (family a h x y u p q v) w) (k : result w W=0)
    (m : ∀ i, ⟪A,W i⟫=s*⟪c,family a h x y u p q v i⟫+t.1) (Z : Space) :
    ⟪A,interpolate a h x y u W Z⟫=s*⟪c,Z⟫ := by
  apply row a h x y u p q v ph pu
  intro i
  have e := m i
  have z := m 0
  rw [zero_point,inner_zero_right,mul_zero,zero_add] at z
  rw [←affine ph pu g k i,inner_add_right,z] at e
  exact add_right_cancel e

theorem alternative (ph : 0<h) (pu : 0<u)
    (g : Radon5.Relation (family a h x y u p q v) w) (ps : 0<s) :
    let P := family a h x y u p q v
    s≤number (hull P) ↔ sparse P w s ∨ expands P s := by
  intro P
  have f : Meter.Full P := Oblique14.full ph pu
  constructor
  · intro z
    obtain ⟨A,B,c,d,t,H,K,l⟩ := equivalence.mpr ((exact_scale f ps).mp z)
    choose W tiny m using fun i => choose_three (l i)
    have inside := fun i => member (tiny i)
    have j : Mapped P W s A B c d t := m
    by_cases e : result w W=0
    · right
      let M := interpolate a h x y u W
      refine ⟨M,W 0,c,d,fun i => (affine ph pu g e i).symm ▸ inside i,K,?_⟩
      intro i k
      have r (Z) : ⟪A,M Z⟫=s*⟪c,Z⟫ := untwist (c:=c) (A:=A) (s:=s) (t:=t) ph pu g e
        (fun i => congrArg Prod.fst (m i)) Z
      have t' (Z) : ⟪B,M Z⟫=s*⟪d,Z⟫ := untwist (c:=d) (A:=B) (s:=s) (t:=(t.2,t.1)) ph pu g e
        (fun i => congrArg Prod.snd (m i)) Z
      obtain ⟨n,py,_⟩ := Add18.pythag H
      rw [←py,Add18.sq,r,t',←(planes K i k).1,Add18.sq]
      exact le_trans (by ring_nf; exact le_rfl) (le_add_of_nonneg_right (sq_nonneg _))
    obtain ⟨l1,l2⟩ := axis_of_map g j
    exact Or.inl ⟨W,tiny,inside,e,pack j H K l1 l2⟩
  exact fun z => z.elim (fun ⟨W,_,j⟩ => lower f ps ⟨W,j⟩) (expand_lower f)
#print axioms expand_lower
#print axioms alternative
end Five.Lift20
