import Stress19Inside
import Sector19
/-! The full test is still required outside the certified regions.
The pole-direction test has an exact characterization for strict
improvement and a finite menu of constructive sufficient conditions. -/
noncomputable section
namespace Five.Passage19
open Tetra FourVertex Real Box7
open Chord15 (Cross)
open Oblique14 (family)
open Grid16 (Cell trial beats)
set_option maxHeartbeats 5700000
set_option maxRecDepth 35000

def menu (a h d e t : ℝ) : Prop :=
  Lift19.wins a h d e t ∨ Sector19.wins a h d e t

inductive Covered : Cell → Prop
  | prior {b : Cell} (p : Cover18.Covered b) : Covered b
  | lift {b : Cell} (p : ∀ a h d e t, b.contains a h d e t → 0<t → menu a h d e t) :
      Covered b
  | split {b : Cell} (g : ∀ i j k, Covered (Cover18.child b i j k)) : Covered b

variable {a h x y u p q v : ℝ} {i : Orbit16.Index} {b : Cell}

theorem lower (m : Cross a h x y u p q v) (g : menu a h (p-x) (q-y) (u+v)) :
    trial < number (hull (family a h x y u p q v)) := by
  rcases g with a|a
  · exact Lift19.uniform m a
  exact Sector19.uniform m a

theorem uniform (m : Cross a h x y u p q v) (k : b.contains a h (p-x) (q-y) (u+v))
    (g : Covered b) : trial ≤ number (hull (family a h x y u p q v)) := by
  induction g with
  | prior h => exact Cover18.lower m k h
  | lift h => exact (lower m (h _ _ _ _ _ k (add_pos m.pu m.pv))).le
  | split _ ih =>
    obtain ⟨i,j,l,f⟩ := Cover18.cover k
    exact ih i j l f

theorem disk (m : Cross a h x y u p q v) (k : b.contains a h (p-x) (q-y) (u+v))
    (g : Covered b) : Passage13.sufficient (family a h x y u p q v) :=
  (Disk13.at_least (Oblique14.full m.ph m.pu)
    (by linarith only [Origin.scale_interval.1] : 0<Origin.scale)).mp
    (beats.le.trans (uniform m k g))

structure Remaining (i : Orbit16.Index) (a h x y u p q v : ℝ) : Prop where
  prior : Passage18.Remaining i a h x y u p q v
  cell : ¬Covered (Grid16.cell i)
  missed : ¬menu a h (p-x) (q-y) (u+v)
  no_lifts : ¬Lift19.three a h x y u p q v Origin.scale

theorem failure : ¬Passage5.Target ↔
    ∃ i a h x y u p q v, Remaining i a h x y u p q v ∧ ¬Passage18.test a h x y u p q v := by
  rw [Passage18.failure]
  constructor
  · rintro ⟨i,a,h,x,y,u,p,q,v,g,l⟩
    have m := g.prior.domain.cross
    have f := Oblique14.full (a:=a) (x:=x) (y:=y) (p:=p) (q:=q) (v:=v) m.ph m.pu
    have pos : 0<Origin.scale := by linarith only [Origin.scale_interval.1]
    have low : number (hull (family a h x y u p q v)) < Origin.scale :=
      lt_of_not_ge (fun h => l (Passage18.test_iff.mpr ((Disk13.at_least f pos).mp h)))
    refine ⟨_,_,_,_,_,_,_,_,_,⟨g,?_,?_,?_⟩,l⟩
    · exact fun w => low.not_ge (beats.le.trans (uniform m g.prior.near w))
    · exact fun w => low.not_ge (beats.le.trans (lower m w).le)
    exact fun w => low.not_ge (Lift19.lower f pos ((Lift19.chords m pos).mpr w)).le
  rintro ⟨i,a,h,x,y,u,p,q,v,g,l⟩
  exact ⟨_,_,_,_,_,_,_,_,_,g.prior,l⟩

theorem target_iff : Passage5.Target ↔
    ∀ i a h x y u p q v, Remaining i a h x y u p q v → Passage18.test a h x y u p q v := by
  rw [←not_iff_not,failure]
  push Not
  rfl
#print axioms target_iff
#print axioms failure
#print axioms lower
#print axioms uniform
#print axioms disk
#print axioms Lift19.criterion
#print axioms Lift19.chords
#print axioms Lift19.no_chords
#print axioms Lift19.interval
#print axioms Lift19.sorted_test
#print axioms Stress19.stress
#print axioms Sector19.triple
#print axioms Sector19.contrast
#print axioms Strong13.all_five
end Five.Passage19
