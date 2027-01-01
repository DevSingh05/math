import Passage17
/-! Fix an opening in the equatorial plane. The viewing direction of
the moving copy is the pole line. The edge of the moving triangle
chosen for alignment may differ from the edge of the opening. -/
noncomputable section
namespace Five.Face18
open Tetra FourVertex Tetra.Expansion Real Shadow9 Chord15
open Tri16 (size cross along)
open scoped RealInnerProductSpace
set_option maxHeartbeats 5200000
set_option maxRecDepth 34000

def bill (L A M B T D J s : ℝ) :=
  s*M ≤ J ∧ s*(L*T*D) ≤ J ∧ s*(B+(L-A)*T*D) ≤ J ∧ s*(M-B+A*T*D) ≤ J

lemma four {L A M B T D J s : ℝ}
    (g : bill L A M B T D J s) :
    s*(max 0 (-B+A*T*D)+max M (B+(L-A)*T*D)) ≤ J := by
  unfold bill at g
  rcases le_total 0 (-B+A*T*D) with u|u <;> rcases le_total M (B+(L-A)*T*D) with l|l
  all_goals simp only [max_eq_left, max_eq_right, u,l];linarith only [g]

lemma extend {P : Solid} (m : Meets P) {d e : Space} (ax : P 4-P 3=d)
    (b c f g : ℝ)
    (a : ∀ i ∈ base, b*⟪along d e,P i⟫+c*(f*⟪wedge d e,P i⟫)≤g) :
    ∀ i, b*⟪along d e,P i⟫+c*(f*⟪wedge d e,P i⟫)≤g := by
  let n := b • along d e + c • f • wedge d e
  have o : ⟪n,d⟫=0 := by
    have j : ⟪wedge d e,d⟫=0 := by simp [wedge,dot];ring
    simp only [n,inner_add_left,real_inner_smul_left,Tri16.along_dot,j,mul_zero,add_zero]
  have h : ∀ i ∈ base, ⟪n,P i⟫≤g := by
    simpa only [n,inner_add_left,real_inner_smul_left] using a
  have k : P 4-P 3=(1:ℝ) • d := by rw [ax,one_smul]
  simpa only [n,inner_add_left,real_inner_smul_left] using transfer m k o h

structure View (P : Solid) (d e : Space) (i j k : Vertex) (M B T H f : ℝ) : Prop where
  all : ∀ a ∈ base, a=i ∨ a=j ∨ a=k
  first : ⟪along d e,P j-P i⟫=M
  third : ⟪along d e,P k-P i⟫=B
  flat : f*⟪wedge d e,P j-P i⟫=0
  apex : f*⟪wedge d e,P k-P i⟫=T*H

lemma control {P : Solid} {d e : Space} {i j k : Vertex} {M B T H f : ℝ}
    (m : Meets P) (ax : P 4-P 3=d) (v : View P d e i j k M B T H f)
    {b c g : ℝ} (p : 0≤g) (x : b*M ≤ g) (y : b*B+c*(T*H)≤g) (l : Vertex) :
    b*(⟪along d e,P l⟫-⟪along d e,P i⟫)+
      c*(f*⟪wedge d e,P l⟫-f*⟪wedge d e,P i⟫) ≤ g := by
  have h : ∀ a ∈ base, b*⟪along d e,P a⟫+c*(f*⟪wedge d e,P a⟫) ≤
      g+(b*⟪along d e,P i⟫+c*(f*⟪wedge d e,P i⟫)) := by
    intro a ha
    have z : b*⟪along d e,P a-P i⟫+c*(f*⟪wedge d e,P a-P i⟫)≤g := by
      rcases v.all a ha with rfl|rfl|rfl
      · simp [p]
      · rw [v.first,v.flat,mul_zero,add_zero];exact x
      rw [v.third,v.apex];exact y
    rw [inner_sub_right,inner_sub_right] at z
    linarith only [z]
  linarith only [extend m ax b c f _ h l]
#print axioms control
end Five.Face18
