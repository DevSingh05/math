import Search14Dual
/-! Exact lower witnesses for either handedness on fixed, rational views. -/
namespace Five.Search14
open Tetra Tetra.Expansion Open Vertex13 Box7
set_option maxHeartbeats 4900000
set_option maxRecDepth 31000
open scoped RealInnerProductSpace

abbrev VecQ := D → ℚ
def sqQ (z : VecQ) := z 0^2+z 1^2
def move (z : VecQ) (p : ℚ × ℚ) :=
  (z 0*p.1+z 1*p.2+z 2,z 0*p.2-z 1*p.1+z 3)
def val (x y z : ℚ × ℚ) := (x.2-y.2)*z.1-(x.1-y.1)*z.2
def inside (H Q : Shadow) (z : VecQ) : Prop :=
  ∀ i j k, ∃ l, val (H j) (H k) (move z (Q i)) ≤ val (H j) (H k) (H l)
instance (H Q z) : Decidable (inside H Q z) := by unfold inside; infer_instance
noncomputable section
def castV (x : VecQ) : Vec := fun i => x i
lemma sq_ok (z : VecQ) : sqr (castV z)=(sqQ z:ℝ) := by simp [sqr,castV,sqQ]

lemma equiv (i : Vertex) (H Q : Shadow) (z : VecQ) (j k : Vertex) :
    Panel13.pay (Panel13.normal (castP H) j k) (Panel13.send (castV z) (castP Q i)) =
    (val (H j) (H k) (move z (Q i)):ℝ) := by
  simp [Panel13.pay,Panel13.normal,Panel13.left,Panel13.send,castP,castV,val,move]
  ring

theorem lower {H Q : Shadow} {z : VecQ}
    (w : Panel13.wide (castP H)) (h : inside H Q z) :
    Panel13.fits (castP H) (castP Q) (castV z) := by
  intro i
  apply (Panel13.test_iff w _).mp
  intro j k
  obtain ⟨l,g⟩ := h i j k
  have a := (Rat.cast_le (K:=ℝ)).mpr g
  rw [equiv]
  apply le_trans a
  have b : castP H l ∈ convexHull ℝ (Set.range (castP H)) :=
    subset_convexHull ℝ _ (Set.mem_range_self _)
  have m := Panel13.support b (Panel13.normal (castP H) j k)
  refine le_trans (le_of_eq ?_) m
  simp [Panel13.pay,Panel13.normal,Panel13.left,castP,val]
  ring

lemma recover {P : Solid} {a b r s : Space} {z : Vec}
    (u : Ortho2 a b) (v : Ortho2 r s)
    (g : Panel13.fits (Panel13.image P a b) (Panel13.image P r s) z) (pos : 0 < sqr z) :
    Witness P (Real.sqrt (sqr z)) := by
  let d := Real.sqrt (sqr z)
  have pd : 0 < d := Real.sqrt_pos.mpr pos
  have n : (z 0/d)^2 + (z 1/d)^2 = 1 := by
    rw [div_pow,div_pow,←add_div]
    change sqr z / (Real.sqrt (sqr z))^2 = 1
    rw [Real.sq_sqrt pos.le,div_self pos.ne']
  let m := Disk13.turn v n (show (1:ℝ)^2=1 by norm_num)
  refine ⟨_,_,_,_,(z 2,z 3),u,m,?_⟩
  intro i
  have e : d • shot ((z 0/d) • r+(z 1/d) • s)
      ((1:ℝ) • ((z 0/d) • s-(z 1/d) • r)) (P i) + (z 2,z 3) =
      Panel13.send z (Panel13.image P r s i) := by
    ext <;> simp [Panel13.image,Panel13.send,shot,inner_add_left,inner_sub_left,
      real_inner_smul_left] <;> field_simp
  change d • _ + (z 2,z 3) ∈ _
  rw [e]
  exact g i

#print axioms lower
#print axioms recover
end
end Five.Search14
