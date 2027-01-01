import Gate21
/-! The uniform triangle test cannot cover the central ordered
chamber, even with an arbitrary choice of the moving projection.
An unrestricted five-point lift still exists throughout. -/
noncomputable section
namespace Five.Gate21
open Tetra FourVertex Real Tetra.Expansion Oblique14 Chord15 Support21 Tilt21
open Passage17 (dev)
open scoped RealInnerProductSpace
set_option maxHeartbeats 5200000
set_option maxRecDepth 38000
variable {a h x y u p q v s : ℝ} {c f : Space}

lemma charge (m : Cross a h x y u p q v) (c f D : Space) :
    h*√(Add18.sq c f D) ≤ drift D (-f) (first a h c f) (second a h c f) := by
  let L := drift D (-f) (first a h c f) (second a h c f)
  have e : |⟪f,D⟫|≤L := by
    rw [←abs_neg,←inner_neg_left];exact le_max_left _ _
  have l : |⟪first a h c f,D⟫|≤L := (le_max_left _ _).trans (le_max_right _ _)
  have w : |⟪second a h c f,D⟫|≤L := (le_max_right _ _).trans (le_max_right _ _)
  simp only [first,second,inner_sub_left,inner_add_left,real_inner_smul_left] at l w
  apply le_of_sq_le_sq _ ((abs_nonneg _).trans e)
  rw [mul_pow,Real.sq_sqrt (show 0≤Add18.sq c f D by unfold Add18.sq;positivity)]
  exact disk m e l w

theorem necessary (m : Cross a h x y u p q v) (o : Ortho2 c f) (ps : 0<s)
    (k : s*value c f a h (p-x) (q-y) (u+v)≤h) :
    let P := family a h x y u p q v
    s*(h+√(Add18.sq c f (P 4-P 3))) ≤ 1 := by
  intro P
  let D := P 4-P 3
  have e : (!₂[p-x,q-y,u+v]:Space)=D := by ext i;fin_cases i <;> simp [D,P,family,add_comm]
  unfold value Support21.cost at k
  rw [e] at k
  have z := base_size m o
  unfold width at z
  have l := add_le_add z (charge m c f D)
  apply le_of_mul_le_mul_left _ m.ph
  change h*(s*(h+√(Add18.sq c f D))) ≤ h*1
  linarith only [k,mul_le_mul_of_nonneg_left l ps.le]

theorem impossible (m : Cross a h x y u p q v) (al : 0.498≤a) (ah : a≤0.5)
    (hl : 0.864≤h) (b : dev x y u p q v≤0.00005)
    (ps : 1.007≤s) (o : Ortho2 c f) :
    h < s*value c f a h (p-x) (q-y) (u+v) := by
  by_contra! k
  have pos : 0<s := by linarith
  have z := Axis20.separated al ah hl m.b b ps (Tilt21.trial m o pos k)
  let P := family a h x y u p q v
  have l : 0.23 < √(Add18.sq c f (P 4-P 3)) := Real.lt_sqrt_of_sq_lt z
  have g := necessary m o pos k
  have j : 1 < h + √(Add18.sq c f (P 4-P 3)) := by linarith only [hl,l]
  exact (lt_of_le_of_lt (show 1≤s by linarith) ((mul_one s).symm.trans_lt
    (mul_lt_mul_of_pos_left j pos))).not_ge g

theorem contrast (m : Cross a h x y u p q v) (al : 0.498≤a) (ah : a≤0.5)
    (hl : 0.864≤h) (b : dev x y u p q v≤0.00005) :
    Lift20.triangles (family a h x y u p q v) Origin.scale ∧
    ∀ c f, Ortho2 c f → h < Origin.scale*value c f a h (p-x) (q-y) (u+v) := by
  exact ⟨(Passage20.central al ah hl m.b b).1,fun _ _ o =>
    impossible m al ah hl b (by linarith only [Origin.scale_interval.1]) o⟩
#print axioms necessary
#print axioms impossible
#print axioms contrast
end Five.Gate21
