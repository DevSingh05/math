import Band17
/-! The tolerance for the six free pole coordinates now has a uniform
floor of one hundred-thousandth of the unit edge. -/
noncomputable section
namespace Five.Passage17
open Tetra FourVertex Real Box7 Cells
open Trial16 (deviation view)
open Oblique14 (family)
set_option maxRecDepth 31000
set_option maxHeartbeats 4500000
variable {a h x y u p q v : ℝ}

def radius (h : ℝ) := max 0.00001 (Trial16.radius h)
def dev (x y u p q v : ℝ) := max (deviation x y u) (deviation p q v)

lemma free (m : dev x y u p q v ≤ 0.00001) (a h : ℝ) :
    Tip17.small (view a h x y u p q v) := by
  simp only [dev,deviation,max_le_iff] at m
  intro i i0 i1
  fin_cases i
  · exact False.elim (i0 rfl)
  · exact False.elim (i1 rfl)
  · exact m.2.1
  · exact m.2.2.1
  · exact m.2.2.2
  · exact m.1.1
  · exact m.1.2.1
  change |-u- -0.64525335| ≤ 0.00001
  rw [show -u- -0.64525335= -(u-0.64525335) by ring,abs_neg]
  exact m.1.2.2

theorem comparison (l : a^2+h^2≤1) (b : (1-a)^2+h^2≤1) (ph : 0.0086≤h)
    (m : dev x y u p q v ≤ radius h) :
    rigid (family a h x y u p q v) := by
  rcases le_max_iff.mp m with small|prev
  · have g := Tip17.all (x:=view a h x y u p q v) ⟨l,b,ph⟩ (free small a h)
    rw [Trial16.view_eq] at g
    let σ := Equiv.swap (3:Vertex) 4
    let P := family a h x y u p q v
    have e : hull (P ∘ σ)=hull P := Meter.reindex _ _
    refine ⟨g.1.trans_eq (congrArg number e),fun bad => ?_⟩
    have t := g.2 ((congrArg number e).trans_le bad)
    apply Box7.pull P 1 zero_lt_one (AffineIsometryEquiv.refl ℝ Space) σ
    simpa [P,σ,Function.comp_def] using t
  simp only [dev,deviation,max_le_iff] at prev
  exact Trial16.comparison ⟨l,b,ph,prev.1,prev.2⟩

theorem window_test (m : Passage15.Window a h x y u p q v)
    (k : dev x y u p q v ≤ radius h) :
    Passage13.sufficient (family a h x y u p q v) := by
  have z := (lt_min_iff.mp m.lower).1
  have g : 0.0086≤h := by linarith only [z,le_max_left (1:ℝ) (Chord15.chord x y u p q v)]
  have dim := Oblique14.full (a:=a) (x:=x) (y:=y) (p:=p) (q:=q) (v:=v) m.cross.ph m.cross.pu
  exact (Disk13.at_least dim (by linarith only [Origin.scale_interval.1] : 0<Origin.scale)).mp
    (comparison m.cross.l m.cross.b g k).1

theorem departure (m : Passage15.Window a h x y u p q v)
    (f : ¬Passage13.sufficient (family a h x y u p q v)) :
    radius h < dev x y u p q v ∧ 0.00001 < dev x y u p q v := by
  have k : radius h < dev x y u p q v := lt_of_not_ge (fun h => f (window_test m h))
  exact ⟨k,(le_max_left _ _).trans_lt k⟩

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
#print axioms Tip17.checked
#print axioms Tip17.upper
#print axioms Tip17.all
#print axioms Strong13.all_five
end Five.Passage17
