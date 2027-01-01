import Center22Tilt
import Center22Transition
/-! Uniform radius and rigidity across the admissible equatorial chart. -/
noncomputable section
namespace Five.Center22
open Tetra FourVertex Real Box7 Oblique14
open Trial16 (deviation view)
open Passage17 (dev)
set_option maxHeartbeats 5100000
set_option maxRecDepth 33000
variable {a h x y u p q v : ℝ}

def radius (h : ℝ) := max (allowance h) (Trial16.radius h)

lemma floor (h : ℝ) : 0.000113 ≤ radius h :=
  (le_max_left _ _).trans (le_max_left _ _)

lemma dominates (h : ℝ) : Axis20.radius h ≤ radius h := by
  have z := floor h
  exact max_le (by linarith only [z]) (max_le (by linarith only [z]) (le_max_right _ _))

lemma roof (high : 0.8656854≤h) : radius h ≤ 0.000113 := by
  unfold radius allowance Trial16.radius
  refine max_le (max_le le_rfl ((min_le_right _ _).trans (by linarith only [high]))) ?_
  split
  · norm_num
  exact (min_le_right _ _).trans (by linarith only [high])

lemma fixed_view (a h : ℝ) (m : dev x y u p q v ≤ allowance h) :
    fixed (view a h x y u p q v) := by
  simp only [dev,deviation,max_le_iff] at m
  intro i i0 i1
  rw [show view a h x y u p q v 1=h from rfl]
  fin_cases i
  · exact False.elim (i0 rfl)
  · exact False.elim (i1 rfl)
  · exact m.2.1
  · exact m.2.2.1
  · exact m.2.2.2
  · exact m.1.1
  · exact m.1.2.1
  change |-u- -0.64525335| ≤ allowance h
  rw [show -u- -0.64525335= -(u-0.64525335) by ring,abs_neg]
  exact m.1.2.2

lemma strip_result (l : a^2+h^2≤1) (b : (1-a)^2+h^2≤1)
    (ph : 0.0086≤h) (m : dev x y u p q v ≤ radius h)
    (hi : h≤0.8657354) (sep : h≤0.8656854 ∨ 0.00047≤|a-0.5|) :
    1.00722384 ≤ number (hull (family a h x y u p q v)) := by
  rcases le_max_iff.mp m with m|m
  · have k := transition (fixed_view a h m) ⟨l,b,ph⟩ hi sep
    rwa [Trial16.view_eq,Meter.reindex] at k
  simp only [dev,max_le_iff,deviation] at m
  exact Trial16.gap ⟨l,b,ph,m.1,m.2⟩ (by linarith only [hi])

theorem graphic (l : a^2+h^2≤1) (b : (1-a)^2+h^2≤1) (ph : 0.0086≤h)
    (m : dev x y u p q v ≤ radius h) :
    Origin.scale + min (spread a h / 400) 0.000000014 ≤
      number (hull (family a h x y u p q v)) ∧ rigid (family a h x y u p q v) := by
  by_cases c : 0.8656854≤h ∧ (0.8657354≤h ∨ |a-0.5|≤0.00047)
  · have d := center_gain ⟨l,b,by linarith only [c.1]⟩ (m.trans (roof c.1)) c.1 c.2
    exact ⟨le_trans (by linarith only [min_le_left (spread a h/400) 0.000000014]) d.1,d.2⟩
  have t : h≤0.8657354 := by
    by_contra! j
    exact c ⟨by linarith,.inl j.le⟩
  have s : h≤0.8656854 ∨ 0.00047≤|a-0.5| := by
    by_contra! j
    exact c ⟨j.1.le,.inr j.2.le⟩
  have k := strip_result l b ph m t s
  refine ⟨?_,Shape13.trivial_rigid (by linarith only [k,Origin.scale_interval.2])⟩
  linarith only [k,Origin.scale_interval.2,min_le_right (spread a h/400) 0.000000014]

theorem comparison (l : a^2+h^2≤1) (b : (1-a)^2+h^2≤1) (ph : 0.0086≤h)
    (m : dev x y u p q v ≤ radius h) : rigid (family a h x y u p q v) := by
  exact (graphic l b ph m).2

theorem window_test (m : Passage15.Window a h x y u p q v)
    (k : dev x y u p q v ≤ radius h) : Passage13.sufficient (family a h x y u p q v) := by
  have z := (lt_min_iff.mp m.lower).1
  have g : 0.0086≤h := by linarith only [z,le_max_left (1:ℝ) (Chord15.chord x y u p q v)]
  have dim := Oblique14.full (a:=a) (x:=x) (y:=y) (p:=p) (q:=q) (v:=v) m.cross.ph m.cross.pu
  exact (Disk13.at_least dim (by linarith only [Origin.scale_interval.1] : 0<Origin.scale)).mp
    (comparison m.cross.l m.cross.b g k).1
theorem departure (m : Passage15.Window a h x y u p q v)
    (f : ¬Passage13.sufficient (family a h x y u p q v)) :
    radius h < dev x y u p q v ∧ 0.000113 < dev x y u p q v := by
  have k : radius h < dev x y u p q v := lt_of_not_ge (fun h => f (window_test m h))
  exact ⟨k,(floor h).trans_lt k⟩

theorem target_iff : Passage5.Target ↔ ∀ i a h x y u p q v,
    Passage16.Remaining i a h x y u p q v → radius h < dev x y u p q v →
      Passage13.sufficient (family a h x y u p q v) := by
  rw [Passage16.target_iff]
  constructor
  · exact fun t i a h x y u p q v g _ => t i a h x y u p q v g
  intro t i a h x y u p q v g
  rcases le_or_gt (dev x y u p q v) (radius h) with l|l
  · exact window_test g.domain l
  exact t i a h x y u p q v g l
#print axioms comparison
#print axioms window_test
#print axioms departure
#print axioms target_iff
#print axioms graphic
#print axioms dominates
end Five.Center22
