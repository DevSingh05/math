import Barrier21
import Range21
import Mixed21
import Uniform21
import Stress21
import Tight21
/-! The grid counts are separate computations. This reduction uses
the real inequalities alone, and still has a universal obligation. -/
noncomputable section
namespace Five.Passage21
open Tetra FourVertex Real Tetra.Expansion
open Oblique14 (family)
open Chord15 (Cross)
open Passage20 (test)
set_option maxHeartbeats 4900000
set_option maxRecDepth 33000

def horizontal (a h d e t : ℝ) :=
  ∃ r u B G C, Select21.rule a h d e t Tilt21.scale r u B G C

def angled (a h d e t : ℝ) :=
  ∃ c f, Ortho2 c f ∧ Tilt21.scale*Tilt21.value c f a h d e t≤h

def covered (a h x y u p q v : ℝ) :=
  horizontal a h (p-x) (q-y) (u+v) ∨ angled a h (p-x) (q-y) (u+v) ∨
  ∃ b : Bulk20.Box, Bulk20.contains b a h (p-x) (q-y) (u+v) ∧ Bulk20.wins b

variable {a h x y u p q v : ℝ} {i : Orbit16.Index}

theorem quantitative (m : Cross a h x y u p q v)
    (s : horizontal a h (p-x) (q-y) (u+v)) :
    let P := family a h x y u p q v
    ∃ W n, Lift20.Valid P W Tilt21.scale n ∧
      ‖n‖^2*Tilt21.scale^2*(u+v)^2 ≤ Lift20.separation W n 4 3 := by
  obtain ⟨_,_,_,_,_,k⟩ := s
  exact Panel21.lift (Select21.separated m Tilt21.pos k)

theorem lower (m : Cross a h x y u p q v) (g : covered a h x y u p q v) :
    Tilt21.scale ≤ number (hull (family a h x y u p q v)) := by
  rcases g with g|⟨c,d,o,k⟩|⟨b,t,j⟩
  · obtain ⟨W,n,l,_⟩ := quantitative m g
    exact Five.lower (Oblique14.full m.ph m.pu) Tilt21.pos (Lift20.equivalence.mpr ⟨W,n,l⟩)
  · exact Tilt21.lower m o Tilt21.pos k
  exact (show Tilt21.scale≤Grid16.trial by norm_num [Tilt21.scale,Grid16.trial]).trans
    (Bulk20.uniform m t j).le

theorem all_lifts (m : Cross a h x y u p q v) (g : covered a h x y u p q v) :
    let P := family a h x y u p q v
    ∀ w,Radon5.Relation P w → Passage20.separated P w Origin.scale := by
  intro P w j
  exact Passage20.compress (Lift20.turn_all (Oblique14.full m.ph m.pu) j Passage20.pos
    (Tilt21.high.trans_le (lower m g)))

structure Remaining (i : Orbit16.Index) (a h x y u p q v : ℝ) : Prop where
  old : Passage20.Remaining i a h x y u p q v
  missed : ¬covered a h x y u p q v
  cost : ∀ c f, Ortho2 c f → h < Origin.scale*Tilt21.value c f a h (p-x) (q-y) (u+v)

theorem failure : ¬Passage5.Target ↔
    ∃ i a h x y u p q v, Remaining i a h x y u p q v ∧ ¬test (family a h x y u p q v) := by
  rw [Passage20.failure]
  constructor
  · rintro ⟨i,a,h,x,y,u,p,q,v,g,j⟩
    have m := g.prior.prior.prior.domain.cross
    have low := fun k => j ((Passage20.comparison g).mpr k)
    refine ⟨i,a,h,x,y,u,p,q,v,⟨g,?_,?_⟩,j⟩
    · exact fun k => low (Tilt21.high.le.trans (lower m k))
    exact fun c f o => lt_of_not_ge (fun k => low (Tilt21.lower m o Passage20.pos k))
  rintro ⟨i,a,h,x,y,u,p,q,v,g,j⟩
  exact ⟨_,_,_,_,_,_,_,_,_,g.old,j⟩

theorem target_iff : Passage5.Target ↔ ∀ i a h x y u p q v,
    Remaining i a h x y u p q v → test (family a h x y u p q v) := by
  rw [←not_iff_not,failure];push Not;rfl

theorem separated_iff : Passage5.Target ↔ ∀ i a h x y u p q v,
    Remaining i a h x y u p q v →
      let P := family a h x y u p q v
      ∀ w,Radon5.Relation P w → ∀ r, 1<r → r<Origin.scale → Passage20.separated P w r := by
  constructor
  · intro g i a h x y u p q v j
    exact Passage20.separated_iff.mp g i a h x y u p q v j.old
  intro g
  apply target_iff.mpr
  intro i a h x y u p q v j
  have m := j.old.prior.prior.prior.domain.cross
  obtain ⟨w,k⟩ := Radon5.find (family a h x y u p q v)
  exact (Passage20.comparison j.old).mpr
    ((Passage20.all_views (Oblique14.full m.ph m.pu) k).mpr (g i a h x y u p q v j w k))
#print axioms quantitative
#print axioms all_lifts
#print axioms lower
#print axioms failure
#print axioms Gate21.contrast
#print axioms target_iff
#print axioms separated_iff
#print axioms Tilt21.six_views
#print axioms Tilt21.uniform_iff
#print axioms Stress21.no_translation
#print axioms Tilt21.entire
#print axioms Halo.Tight.whole
#print axioms Strong13.all_five
end Five.Passage21
