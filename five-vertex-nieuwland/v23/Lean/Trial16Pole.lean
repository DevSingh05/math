import Trial16Band
/-! Coordinate form of the height-band comparison. The abscissa of
the triangle apex is free subject to the longest-side condition. -/
noncomputable section
namespace Five.Trial16
open Tetra FourVertex Box7 Cells
open Oblique14 (family)
set_option maxHeartbeats 4600000
set_option maxRecDepth 30000
variable {a h x y u p q v : ℝ}

def radius (h : ℝ) :=
  if 0.8660154 ≤ h then 0.00001 else min 0.0128 ((0.8660254-h)/10)

def inRange (x y u h : ℝ) := |x-0.5|≤radius h ∧ |y-0.288675135|≤radius h ∧
    |u-0.64525335|≤radius h

structure Corridor (a h x y u p q v : ℝ) : Prop where
  first : a^2+h^2≤1
  second : (1-a)^2+h^2≤1
  positive : 0.0086≤h
  below : inRange x y u h
  above : inRange p q v h

def view (a h x y u p q v : ℝ) : Cells.E := ![a,h,p,q,v,x,y,-u]

lemma view_eq (a h x y u p q v : ℝ) :
    geom (view a h x y u p q v) = family a h x y u p q v ∘ Equiv.swap 3 4 := by
  ext i j
  fin_cases i <;> fin_cases j <;> norm_num [geom,data,view,family,Equiv.swap_apply_def]

lemma into (m : Corridor a h x y u p q v) : poleTube (view a h x y u p q v) := by
  refine ⟨⟨m.first,m.second,m.positive⟩,?_⟩
  intro i i0 i1
  fin_cases i
  · exact False.elim (i0 rfl)
  · exact False.elim (i1 rfl)
  · exact m.above.1
  · exact m.above.2.1
  · exact m.above.2.2
  · exact m.below.1
  · exact m.below.2.1
  change |-u- -0.64525335| ≤ radius h
  rw [show -u- -0.64525335= -(u-0.64525335) by ring,abs_neg]
  exact m.below.2.2

theorem comparison (m : Corridor a h x y u p q v) : rigid (family a h x y u p q v) := by
  have g := height (into m)
  rw [view_eq] at g
  let σ := Equiv.swap (3:Vertex) 4
  let P := family a h x y u p q v
  have e : hull (P ∘ σ)=hull P := Meter.reindex _ _
  refine ⟨g.1.trans_eq (congrArg number e),fun bad => ?_⟩
  have h := g.2 ((congrArg number e).trans_le bad)
  apply Box7.pull P 1 zero_lt_one (AffineIsometryEquiv.refl ℝ Space) σ
  simpa [P,σ,Function.comp_def] using h

theorem gap (m : Corridor a h x y u p q v) (top : h<0.8660154) :
    1.00722384 ≤ number (hull (family a h x y u p q v)) := by
  have t := into m
  have n : near (view a h x y u p q v) := by
    intro i l k
    have th :=  t.2 i l k
    have e : view a h x y u p q v 1=h := rfl
    rw [e,ite_eq_right top.not_ge] at th
    rw [e];exact th
  simpa only [view_eq,Meter.reindex] using lower t.1 n top.le

theorem test (m : Corridor a h x y u p q v) : Passage13.sufficient (family a h x y u p q v) := by
  have z : radius h ≤ 0.0128 := by
    unfold radius
    split
    · norm_num
    exact min_le_left _ _
  have d : 0<u := by linarith only [(abs_le.mp m.below.2.2).1,z]
  have f : Meter.Full (family a h x y u p q v) := Oblique14.full (by linarith only [m.positive]) d
  exact (Disk13.at_least f (by linarith only [Origin.scale_interval.1] : 0<Origin.scale)).mp (comparison m).1
#print axioms comparison
#print axioms gap
#print axioms test
end Five.Trial16
