import Correction21
/-! An exact equivalence for the smaller opening given by the
equatorial triangle. The translations in the six tests need not agree. -/
noncomputable section
namespace Five.Tilt21
open Tetra FourVertex Real Tetra.Expansion Support21 Oblique14
open scoped RealInnerProductSpace
set_option maxHeartbeats 4100000
set_option maxRecDepth 26000
variable {a h s : ℝ} {c f D A B : Space} {P : Solid}

def triangleFit (P : Solid) (c f : Space) (a h s : ℝ) :=
  ∃ X Y : ℝ, ∀ i, reach a h (s*⟪c,P i⟫+X) (s*⟪f,P i⟫+Y)

theorem equivalence (ph : 0<h) (ps : 0<s) :
    triangleFit P c f a h s ↔ supports P (-f) (first a h c f) (second a h c f) (h/s) := by
  constructor
  · rintro ⟨X,Y,u⟩
    refine ⟨Y/s,(h*X-a*Y)/s,(h-(1-a)*Y-h*X)/s,?_,?_⟩
    · rw [←add_div,←add_div]
      exact le_of_eq (by ring)
    intro i
    obtain ⟨n,_,l,r⟩ := u i
    simp only [first,second,inner_neg_left,inner_sub_left,inner_add_left,real_inner_smul_left,
      le_div_iff₀ ps]
    split_ands <;> linarith only [n,l,r]
  rintro ⟨L,U,V,m,q⟩
  rw [le_div_iff₀ ps] at m
  refine ⟨s*(U+a*L)/h,s*L,?_⟩
  have z := mul_div_cancel₀ (s*(U+a*L)) ph.ne'
  intro i
  specialize q i
  simp only [first,second,inner_neg_left,inner_sub_left,inner_add_left,real_inner_smul_left] at q
  have y := mul_le_mul_of_nonneg_left q.1 ps.le
  have l := mul_le_mul_of_nonneg_left q.2.1 ps.le
  have r := mul_le_mul_of_nonneg_left q.2.2 ps.le
  unfold reach
  split_ands <;> linarith only [z,y,l,r,m]

theorem six_views (ph : 0<h) (ps : 0<s) (D c f : Space) (a : ℝ) :
    let A : Space := !₂[1,0,0]
    let B : Space := !₂[a,h,0]
    (∀ R ∈ convexHull ℝ ({0,A,B}:Set Space), ∀ r : ℝ, 0≤r → r≤1 →
      triangleFit (cloud A B D R r) c f a h s) ↔
    (∀ R ∈ ({0,A,B}:Set Space), ∀ r : ℝ, r=0 ∨ r=1 →
      triangleFit (cloud A B D R r) c f a h s) := by
  intro A B
  simp only [equivalence ph ps]
  exact Support21.six (balance c f a h)

theorem uniform_iff (ph : 0<h) (ps : 0<s) (a d e t : ℝ) (c f : Space) :
    let A : Space := !₂[1,0,0]
    let B : Space := !₂[a,h,0]
    (∀ R ∈ convexHull ℝ ({0,A,B}:Set Space), ∀ r : ℝ, 0≤r → r≤1 →
      triangleFit (cloud A B !₂[d,e,t] R r) c f a h s) ↔ s*value c f a h d e t≤h := by
  intro A B
  simp only [equivalence ph ps]
  rw [mul_comm,←le_div_iff₀ ps]
  exact Support21.exact_cost (balance c f a h)
#print axioms equivalence
#print axioms six_views
#print axioms uniform_iff
end Five.Tilt21
