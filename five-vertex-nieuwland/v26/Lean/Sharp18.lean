import Sharp18Limit
/-! The adaptive exchange covers a full range of height splits
independently of the two pole feet within the middle region.
The numerical cell counts do not enter these comparisons. -/
noncomputable section
namespace Five.Sharp18
open Tetra FourVertex Real Oblique14
open Focus18 (Base middle ample)
set_option maxHeartbeats 4800000
set_option maxRecDepth 32000
variable {a h x y u p q v d e : ℝ}

structure Case (a h x y u p q v : ℝ) : Prop where
  base : Base a h
  half : a≤1/2
  pu : 0<u
  pv : 0<v
  hu : u≤0.69
  hv : v≤0.69
  left : middle a h x y
  right : middle a h p q

theorem residue (c : Case a h x y u p q v) (bad : ¬Covered a h x y u p q v) :
    simplex a h x y u p q v ∧ 0<size a h (p-x) (q-y) u v ∧
    2*h < (1.42902-19.6*min (deficit a h) 0.006)*(u+v) := by
  have pu := ample c.base c.left (c.hu.trans (by norm_num))
  have pv := ample c.base c.right (c.hv.trans (by norm_num))
  obtain ⟨a1,b1⟩ := missed c.base c.pu c.pv c.hu c.hv pu pv bad
  have w := corner.mpr ⟨missedAt_of_residual a1,missedAt_of_residual b1⟩
  have z := positive w
  exact ⟨w,z,by linarith only [price (d:=p-x) (e:=q-y) c.base c.half (add_pos c.pu c.pv),z]⟩

theorem cover (c : Case a h x y u p q v)
    (small : (1.42902-19.6*min (deficit a h) 0.006)*(u+v) ≤ 2*h) : Covered a h x y u p q v := by
  by_contra bad
  exact (residue c bad).2.2.not_ge small

theorem reduce (c : Case a h x y u p q v)
    (bound : u+v ≤ 1.3125) (bad : ¬Covered a h x y u p q v) :
    deficit a h < 0.0058 ∧ 0.4971<a := by
  have f : deficit a h<0.0058 := by
    by_contra! k
    have g : 0.0058≤min (deficit a h) 0.006 := le_min k (by norm_num)
    have m := mul_le_mul_of_nonneg_right g (add_pos c.pu c.pv).le
    linarith only [c.base.floor,(residue c bad).2.2,bound,m]
  refine ⟨f,?_⟩
  unfold deficit at f
  linarith only [f,c.base.oth]

theorem fraction (c : Case a h x y u p q v)
    (bound : u+v ≤ 1.3125) (shortest : 0.005≤deficit a h)
    (bad : ¬Covered a h x y u p q v) :
    (size a h (p-x) (q-y) u v / h)^2 < 0.000142 := by
  have g : 0.005≤min (deficit a h) 0.006 := le_min shortest (by norm_num)
  have m := mul_le_mul_of_nonneg_right g (add_pos c.pu c.pv).le
  have ph : 0<h := by linarith only [c.base.floor]
  have b : size a h (p-x) (q-y) u v/h≤0.011916 := by
    rw [div_le_iff₀ ph]
    linarith only [c.base.floor,bound,m,price (d:=p-x) (e:=q-y) c.base c.half (add_pos c.pu c.pv)]
  exact lt_of_le_of_lt (pow_le_pow_left₀ (div_pos (residue c bad).2.1 ph).le b 2) (by norm_num)

theorem whole (c : Case a h x y u p q v) (ht : u+v≤1.3125)
    (cut : 0.0058≤deficit a h ∨ a≤0.4971) :
    Passage13.sufficient (family a h x y u p q v) := by
  apply disk
  by_contra bad
  have no := reduce c ht bad
  rcases cut with t|t
  · exact no.1.not_ge t
  exact no.2.not_ge t

theorem constrained (c : Case a h x y u p q v) (ht : u+v≤1.3125)
    (no : ¬Passage13.sufficient (family a h x y u p q v)) :
    simplex a h x y u p q v ∧ deficit a h < 0.0058 ∧ 0.4971<a ∧
      (0.005≤deficit a h → (size a h (p-x) (q-y) u v / h)^2 < 0.000142) := by
  have bad : ¬Covered a h x y u p q v := fun z => no (disk z)
  exact ⟨(residue c bad).1,(reduce c ht bad).1,(reduce c ht bad).2,fun k => fraction c ht k bad⟩

theorem contrast :
    (∀ s : ℝ, 1.00722≤s → ¬ Core16.Pinned 0.5 0.865 0.511 0.28 0.645 0.511 0.28 0.645 s) ∧
    ¬ Focus18.Covered 0.5 0.865 0.511 0.28 0.645 0.511 0.28 0.645 ∧
    2509/2491 ≤ number (hull (family 0.5 0.865 0.511 0.28 0.645 0.511 0.28 0.645)) := by
  have f : Base 0.5 0.865 := by constructor <;> norm_num
  have p : middle 0.5 0.865 0.511 0.28 := by norm_num [middle,Focus18.A,Focus18.B]
  refine ⟨fun s k => Limit.blocked (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) k,?_,?_⟩
  · rw [Focus18.center f (by norm_num) (by norm_num) (by norm_num) (by norm_num) p p,
      Focus18.remainder,not_not]
    norm_num [Focus18.narrow,Focus18.rate,Focus18.A,Focus18.B]
  apply lower
  refine .inr ⟨f,by norm_num,by norm_num,.inl ⟨?_,?_,.inr (.inr ⟨_,bound _ _,?_⟩)⟩⟩
  · norm_num [Focus18.Feet,Focus18.A,Focus18.B]
  · norm_num [Center,Focus18.A,Focus18.B]
  norm_num [threshold,clip,Focus18.c,Focus18.B]
#print axioms contrast
#print axioms lower
#print axioms disk
#print axioms constrained
#print axioms cover
#print axioms whole
end Five.Sharp18
