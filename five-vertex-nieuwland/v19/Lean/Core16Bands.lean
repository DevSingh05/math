import Core16Slide
/-! Explicit certificates for sliding the third vertex toward a
supporting edge, with either pole providing the necessary clearance. -/
noncomputable section
namespace Five.Core16.Slide
open Tetra FourVertex Real Oblique14
set_option maxHeartbeats 4200000
set_option maxRecDepth 28000
variable {a h x y u p q v s k l d e t : ℝ}

lemma angle (g : Gate a h t) (a1 : Pole x y u) (b1 : Pole p q v)
    (cost : E t ≤ s*L t) (ok : s*u≤y ∨ s*v≤q) :
    Ana12.S ≤ number (hull (family a h x y u p q v)) := by
  have ll : 0≤L t := by linarith only [g.l]
  apply lower g a1 b1
  rcases ok with w|w
  · left;linarith only [mul_le_mul_of_nonneg_right cost a1.2.2.2.2.1.le,
      mul_le_mul_of_nonneg_left w ll]
  right;linarith only [mul_le_mul_of_nonneg_right cost b1.2.2.2.2.1.le,
    mul_le_mul_of_nonneg_left w ll]

def Choice (a y u q v : ℝ) :=
    (0.478≤a ∧ a≤0.4936 ∧ (0.297*u≤y ∨ 0.297*v≤q)) ∨
    (0.471≤a ∧ a≤0.4949 ∧ (0.351*u≤y ∨ 0.351*v≤q)) ∨
    (0.466≤a ∧ a≤0.4965 ∧ (0.395*u≤y ∨ 0.395*v≤q)) ∨
    (0.463≤a ∧ a≤0.4974 ∧ (0.417*u≤y ∨ 0.417*v≤q)) ∨
    (0.461≤a ∧ a≤0.4979 ∧ (0.428*u≤y ∨ 0.428*v≤q)) ∨
    (0.46≤a ∧ a≤0.4984 ∧ (0.44*u≤y ∨ 0.44*v≤q)) ∨
    (0.46≤a ∧ a≤0.4986 ∧ (0.444*u≤y ∨ 0.444*v≤q)) ∨
    (0.46≤a ∧ a≤0.4987 ∧ (0.447*u≤y ∨ 0.447*v≤q))

theorem bands (l : 0.81≤h) (r : h≤0.8661) (a1 : Pole x y u) (b1 : Pole p q v)
    (ok : Choice a y u q v) :
    1.007226 ≤ number (hull (family a h x y u p q v)) := by
  apply le_trans (show 1.007226≤Ana12.S by norm_num [Ana12.S])
  rcases ok with ⟨p1,p2,w⟩|⟨p1,p2,w⟩|⟨p1,p2,w⟩|⟨p1,p2,w⟩|⟨p1,p2,w⟩|⟨p1,p2,w⟩|⟨p1,p2,w⟩|⟨p1,p2,w⟩
  · apply angle (s:=0.297) (t:=0.145) _ a1 b1 _ w
    all_goals
      first
      | solve | norm_num [K,L,D,E,C,S,Ana12.d,Ana12.S]
      | constructor <;> norm_num [K,L,D,E,C,S,Ana12.d,Ana12.S] <;> linarith only [p1,p2,l,r]
  · apply angle (s:=0.351) (t:=0.17) _ a1 b1 _ w
    all_goals
      first
      | solve | norm_num [K,L,D,E,C,S,Ana12.d,Ana12.S]
      | constructor <;> norm_num [K,L,D,E,C,S,Ana12.d,Ana12.S] <;> linarith only [p1,p2,l,r]
  · apply angle (s:=0.395) (t:=0.19) _ a1 b1 _ w
    all_goals
      first
      | solve | norm_num [K,L,D,E,C,S,Ana12.d,Ana12.S]
      | constructor <;> norm_num [K,L,D,E,C,S,Ana12.d,Ana12.S] <;> linarith only [p1,p2,l,r]
  · apply angle (s:=0.417) (t:=0.2) _ a1 b1 _ w
    all_goals
      first
      | solve | norm_num [K,L,D,E,C,S,Ana12.d,Ana12.S]
      | constructor <;> norm_num [K,L,D,E,C,S,Ana12.d,Ana12.S] <;> linarith only [p1,p2,l,r]
  · apply angle (s:=0.428) (t:=0.205) _ a1 b1 _ w
    all_goals
      first
      | solve | norm_num [K,L,D,E,C,S,Ana12.d,Ana12.S]
      | constructor <;> norm_num [K,L,D,E,C,S,Ana12.d,Ana12.S] <;> linarith only [p1,p2,l,r]
  · apply angle (s:=0.44) (t:=0.21) _ a1 b1 _ w
    all_goals
      first
      | solve | norm_num [K,L,D,E,C,S,Ana12.d,Ana12.S]
      | constructor <;> norm_num [K,L,D,E,C,S,Ana12.d,Ana12.S] <;> linarith only [p1,p2,l,r]
  · apply angle (s:=0.444) (t:=0.212) _ a1 b1 _ w
    all_goals
      first
      | solve | norm_num [K,L,D,E,C,S,Ana12.d,Ana12.S]
      | constructor <;> norm_num [K,L,D,E,C,S,Ana12.d,Ana12.S] <;> linarith only [p1,p2,l,r]
  · apply angle (s:=0.447) (t:=0.213) _ a1 b1 _ w
    all_goals
      first
      | solve | norm_num [K,L,D,E,C,S,Ana12.d,Ana12.S]
      | constructor <;> norm_num [K,L,D,E,C,S,Ana12.d,Ana12.S] <;> linarith only [p1,p2,l,r]
#print axioms bands
end Five.Core16.Slide
