import Band22
import Center22
import Expose22
import Stress22
import Sharp22
import Example22
/-! An equivalent remaining obligation using the full projected
host polygon. The numerical counts do not enter this theorem. -/
noncomputable section
namespace Five.Passage22
open Tetra FourVertex Tetra.Expansion Real Oblique14 Chord15
open Passage17 (dev)
open scoped RealInnerProductSpace
set_option maxHeartbeats 5400000
set_option maxRecDepth 37000

def accepts (b : Bulk20.Box) :=
  Bulk20.wins b ∨ Band22.fixed b ∨ Band22.adaptive b

def covered (a h x y u p q v : ℝ) :=
  ∃ b, Bulk20.contains b a h (p-x) (q-y) (u+v) ∧ accepts b

structure Remaining (i : Orbit16.Index) (a h x y u p q v : ℝ) : Prop where
  prior : Passage21.Remaining i a h x y u p q v
  outside : Center22.radius h < dev x y u p q v
  missed : ¬covered a h x y u p q v

variable {a h x y u p q v : ℝ} {i : Orbit16.Index}

theorem lower (c : Cross a h x y u p q v) (g : covered a h x y u p q v) :
    Grid16.trial < number (hull (family a h x y u p q v)) := by
  obtain ⟨b,loc,h⟩ := g
  rcases h with h|h
  · exact Bulk20.uniform c loc h
  exact Band22.lower c loc h.symm

theorem separated (c : Cross a h x y u p q v) (g : covered a h x y u p q v) :
    let P := family a h x y u p q v
    ∀ w,Radon5.Relation P w → Passage20.separated P w Grid16.trial := by
  intro P w e
  exact Passage20.compress (Lift20.turn_all (Oblique14.full c.ph c.pu) e
    Grid16.tpos (lower c g))

theorem center (m : Cross a h x y u p q v) (al : 0.4994≤a) (ah : a≤0.5)
    (hl : 0.8656854≤h) (g : dev x y u p q v ≤ 0.000113) :
    let P := family a h x y u p q v
    Triple22.full_test P Origin.scale ∧
    (∀ c f, Add18.fits P Origin.scale c f → 0.288^2<Add18.sq c f (P 4-P 3)) ∧
    (∀ c f, Ortho2 c f → h<Origin.scale*Tilt21.value c f a h (p-x) (q-y) (u+v)) := by
  intro P
  have dim : Meter.Full P := Oblique14.full m.ph m.pu
  have z := (Center22.comparison m.l m.b (by linarith) (g.trans (Center22.floor h))).1
  have ps : 1.007≤Origin.scale := by linarith only [Origin.scale_interval.1]
  have sep (c f) := Center22.separated (c:=c) (d:=f) al ah hl m.b g ps
  refine ⟨(Triple22.bound dim Passage20.pos).mp z,sep,?_⟩
  intro c f o
  by_contra! k
  have p := sep c f (Tilt21.trial m o Passage20.pos k)
  have e : 0.288 < √(Add18.sq c f (P 4-P 3)) := Real.lt_sqrt_of_sq_lt p
  have hi := Gate21.necessary m o Passage20.pos k
  have v1 : 1<h+√(Add18.sq c f (P 4-P 3)) := by linarith only [hl,e]
  exact (lt_of_le_of_lt (show 1≤Origin.scale by linarith only [ps])
    ((mul_one Origin.scale).symm.trans_lt (mul_lt_mul_of_pos_left v1 Passage20.pos))).not_ge hi

theorem failure : ¬Passage5.Target ↔
    ∃ i a h x y u p q v, Remaining i a h x y u p q v ∧
      ¬Triple22.full_test (family a h x y u p q v) Origin.scale := by
  rw [Passage21.failure]
  constructor
  · rintro ⟨i,a,h,x,y,u,p,q,v,g,j⟩
    have win := g.old.prior.prior.prior.domain
    have m := win.cross
    have dim := Oblique14.full (a:=a) (x:=x) (y:=y) (p:=p) (q:=q) (v:=v) m.ph m.pu
    have low := fun k => j ((Passage20.comparison g.old).mpr k)
    refine ⟨i,a,h,x,y,u,p,q,v,⟨g,?_,?_⟩,fun y =>
      low ((Triple22.bound dim Passage20.pos).mpr y)⟩
    · exact (Center22.departure win (fun b => low ((Disk13.at_least dim Passage20.pos).mpr b))).1
    exact fun k => low (Grid16.beats.trans (lower m k)).le
  rintro ⟨i,a,h,x,y,u,p,q,v,g,j⟩
  have m := g.prior.old.prior.prior.prior.domain.cross
  have dim := Oblique14.full (a:=a) (x:=x) (y:=y) (p:=p) (q:=q) (v:=v) m.ph m.pu
  exact ⟨_,_,_,_,_,_,_,_,_,g.prior,fun k =>
    j ((Triple22.bound dim Passage20.pos).mp ((Passage20.comparison g.prior.old).mp k))⟩

theorem target_iff : Passage5.Target ↔ ∀ i a h x y u p q v, Remaining i a h x y u p q v →
    Triple22.full_test (family a h x y u p q v) Origin.scale := by
  rw [←not_iff_not,failure];push Not;rfl

theorem separated_iff : Passage5.Target ↔ ∀ i a h x y u p q v,
    Remaining i a h x y u p q v →
      let P := family a h x y u p q v
      ∀ w,Radon5.Relation P w → ∀ r, 1<r → r<Origin.scale → Passage20.separated P w r := by
  constructor
  · intro g i a h x y u p q v j
    exact Passage21.separated_iff.mp g i a h x y u p q v j.prior
  intro g
  apply target_iff.mpr
  intro i a h x y u p q v j
  have m := j.prior.old.prior.prior.prior.domain.cross
  have f := Oblique14.full (a:=a) (x:=x) (y:=y) (p:=p) (q:=q) (v:=v) m.ph m.pu
  obtain ⟨w,k⟩ := Radon5.find (family a h x y u p q v)
  exact (Triple22.bound f Passage20.pos).mp ((Passage20.all_views f k).mpr
    (g i a h x y u p q v j w k))
#print axioms center
#print axioms separated
#print axioms failure
#print axioms target_iff
#print axioms separated_iff
end Five.Passage22
