import Alternative20
import Stress20
import Axis20
import Bulk20
/-! Reduction to five triangle lifts with a determined direction,
once affine expansion and the other sufficient conditions fail. -/
noncomputable section
namespace Five.Passage20
open Tetra FourVertex Real Lift20
open Chord15 (Cross)
open Oblique14 (family)
open Passage17 (dev)
set_option maxHeartbeats 5800000
set_option maxRecDepth 38000
variable {i : Orbit16.Index} {a h x y u p q v : ℝ}

def test (P : Solid) :=
  ∀ w, Radon5.Relation P w → sparse P w Origin.scale

structure Remaining (i : Orbit16.Index) (a h x y u p q v : ℝ) : Prop where
  prior : Passage19.Remaining i a h x y u p q v
  outside : Axis20.radius h < dev x y u p q v
  missed : ∀ b, Bulk20.contains b a h (p-x) (q-y) (u+v) → ¬Bulk20.wins b
  obstruction : ¬expands (family a h x y u p q v) Origin.scale

lemma pos : 0<Origin.scale := by linarith only [Origin.scale_interval.1]

lemma comparison (g : Remaining i a h x y u p q v) :
    let P := family a h x y u p q v
    test P ↔ Origin.scale ≤ number (hull P) := by
  intro P
  have m := g.prior.prior.prior.domain.cross
  constructor
  · intro r
    obtain ⟨w,z⟩ := Radon5.find P
    exact (alternative m.ph m.pu z pos).mpr (Or.inl (r w z))
  exact fun e w z => ((alternative m.ph m.pu z pos).mp e).resolve_right g.obstruction

theorem failure : ¬Passage5.Target ↔
    ∃ i a h x y u p q v, Remaining i a h x y u p q v ∧ ¬test (family a h x y u p q v) := by
  rw [Passage19.failure]
  constructor
  · rintro ⟨i,a,h,x,y,u,p,q,v,g,l⟩
    have m := g.prior.prior.domain.cross
    have f := Oblique14.full (a:=a) (x:=x) (y:=y) (p:=p) (q:=q) (v:=v) m.ph m.pu
    have low : ¬ Origin.scale ≤ number (hull (family a h x y u p q v)) :=
      fun h => l (Passage18.test_iff.mpr ((Disk13.at_least f pos).mp h))
    have e : Remaining i a h x y u p q v := by
      refine ⟨g,lt_of_not_ge ?_,?_,?_⟩
      · exact fun k => l (Passage18.test_iff.mpr (Axis20.window_test g.prior.prior.domain k))
      · exact fun _ loc hit => l (Passage18.test_iff.mpr (Bulk20.disk m loc hit))
      exact fun k => low (expand_lower f k)
    exact ⟨_,_,_,_,_,_,_,_,_,e,fun k => low ((comparison e).mp k)⟩
  rintro ⟨i,a,h,x,y,u,p,q,v,g,l⟩
  have m := g.prior.prior.prior.domain.cross
  have f := Oblique14.full (a:=a) (x:=x) (y:=y) (p:=p) (q:=q) (v:=v) m.ph m.pu
  exact ⟨_,_,_,_,_,_,_,_,_,g.prior,fun z =>
    l ((comparison g).mpr ((Disk13.at_least f pos).mpr (Passage18.test_iff.mp z)))⟩

theorem target_iff : Passage5.Target ↔ ∀ i a h x y u p q v,
    Remaining i a h x y u p q v → test (family a h x y u p q v) := by
  rw [←not_iff_not,failure];push Not;rfl

lemma distinct (m : Cross a h x y u p q v) :
    family a h x y u p q v 4 ≠ family a h x y u p q v 3 := by
  intro e
  have k : v= -u := congrArg (fun t : Space => t 2) e
  linarith only [k,m.pv,m.pu]

theorem central (al : 0.498≤a) (ah : a≤0.5) (hl : 0.864≤h) (b : (1-a)^2+h^2≤1)
    (k : dev x y u p q v ≤ 0.00005) :
    let P := family a h x y u p q v
    triangles P Origin.scale ∧
      ∀ W n, Valid P W Origin.scale n →
        ‖n‖^2*Origin.scale^2*0.23^2 < separation W n 4 3 := by
  intro P
  have l : a^2+h^2≤1 := by linarith
  have pu : 0<u := by
    simp only [dev,Trial16.deviation,max_le_iff,abs_le] at k
    linarith only [k]
  have f : Meter.Full P := Oblique14.full (by linarith) pu
  have z := (Axis20.comparison l b (by linarith) (k.trans (le_max_left _ _))).1
  refine ⟨triangular.mp (equivalence.mpr ((exact_scale f pos).mp z)),?_⟩
  intro W n g
  obtain ⟨c,d,fit,e⟩ := recover g
  rw [e]
  exact mul_lt_mul_of_pos_left (Axis20.separated al ah hl b k
    (by linarith only [Origin.scale_interval.1]) fit)
      (mul_pos (sq_pos_of_pos (norm_pos_iff.mpr g.2.1)) (sq_pos_of_pos pos))
#print axioms central
#print axioms target_iff
#print axioms failure
end Five.Passage20
