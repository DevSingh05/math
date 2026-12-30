import Passage17
/-! Keep both support widths in the oblique basis. The two segments used for
the opening may be interchanged. The moving sight line joins the poles. -/
noncomputable section
namespace Five.Tilt18
open Tetra FourVertex Tetra.Expansion Real Chord15
open scoped RealInnerProductSpace
set_option maxHeartbeats 5800000
set_option maxRecDepth 34000

variable {P : Solid} {C N A B : Space} {L H g D R s V Z : ℝ}

lemma allocate (meet : Meets P) (host : Ortho2 C N) (plug : Ortho2 A B)
    (l : 0<L) (h : 0<H) (d : 0<D) (r : 0<R) (ps : 0<s)
    (i j k m : Vertex)
    (side : shot C N (P j)-shot C N (P i)=(H/L,g/L))
    (long : shot C N (P m)-shot C N (P k)=(0,L))
    (a : ⟪A,P 4-P 3⟫ = 0) (b : ⟪B,P 4-P 3⟫ = 0)
    (width : ∀ u ∈ base, ∀ v ∈ base, R*⟪A,P u-P v⟫ ≤ V)
    (height : ∀ u ∈ base, ∀ v ∈ base,
      D*R*⟪B,P u-P v⟫ - g*D/H*(R*⟪A,P u-P v⟫) ≤ Z)
    (cost : s*(Z + L^2*(V*D/H)) ≤ L*D*R) : Witness P s := by
  have axis : P 4-P 3 = (1:ℝ) • (P 4-P 3) := by rw [one_smul]
  have x : ∀ u ∈ base, ∀ v ∈ base, ⟪A,P u⟫-⟪A,P v⟫ ≤ V/R := by
    intro u k v q
    rw [←inner_sub_right,le_div_iff₀ r,mul_comm]
    exact width u k v q
  let F := (H/L) • B-(g/L) • A
  have y : ⟪F,P 4-P 3⟫=0 := by
    simp [F,inner_sub_left,real_inner_smul_left,a,b]
  have q : ∀ u ∈ base, ∀ v ∈ base, ⟪F,P u⟫-⟪F,P v⟫ ≤ Z*H/(L*D*R) := by
    intro u k v w
    rw [←inner_sub_right,le_div_iff₀ (by positivity)]
    unfold F
    rw [inner_sub_left,real_inner_smul_left,real_inner_smul_left]
    have g0 := mul_le_mul_of_nonneg_right (height u k v w) h.le
    field_simp at g0 ⊢
    linarith only [g0]
  apply budget host plug i j k m (r:=s*V*L/(H*R)) (div_pos h l) l ps side long
  · intro u v
    apply le_trans (mul_le_mul_of_nonneg_left (lift_span meet axis a x u v) ps.le)
    exact le_of_eq (by field_simp)
  intro u v
  have z := mul_le_mul_of_nonneg_left (lift_span meet axis y q u v) ps.le
  simp only [F,inner_sub_left,real_inner_smul_left] at z
  apply le_trans z
  have c := mul_le_mul_of_nonneg_right cost h.le
  field_simp at c ⊢
  linarith only [c]
#print axioms allocate
end Five.Tilt18
