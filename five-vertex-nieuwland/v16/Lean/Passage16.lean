import Orbit16
import Core16
import Trial16
/-! A second uniform test, a reduction by two reflections, and
pointwise exclusions on the remaining closed prisms. No assumption
about the numerical count is used in the equivalence. -/
noncomputable section
namespace Five.Passage16
open Tetra FourVertex Box7 Box7.Pack Cells
open Oblique14 (family)
open Chord15 (Cross)
set_option maxHeartbeats 5600000
set_option maxRecDepth 35000

inductive Region : Solid → Prop
  | prior {P : Solid} (m : Passage15.Region P) : Region P
  | corridor {a h x y u p q v : ℝ}
      (m : Trial16.Corridor a h x y u p q v) : Region (family a h x y u p q v)
  | exchange {a h x y u p q v : ℝ}
      (m : Core16.Covers a h x y u p q v) : Region (family a h x y u p q v)
  | finalist {z : Cells.E} (m : Trial16.Covered z) : Region (geom z)
  | pole {a h x y u p q v : ℝ} (m : Cross a h x y u p q v)
      (g : Grid16.wins a h (p-x) (q-y) (u+v)) : Region (family a h x y u p q v)
  | slope {a h x y u p q v : ℝ} {c : Grid16.Cell} (m : Cross a h x y u p q v)
      (g : c.contains a h (p-x) (q-y) (u+v)) (k : Tri16.opened c) :
      Region (family a h x y u p q v)
  | cone {a h x y u p q v r t : ℝ} (m : Cross a h x y u p q v)
      (g : Tri16.slopes x y u p q v r t) (k : Tri16.cone h r t) :
      Region (family a h x y u p q v)
  | align {a h x y u p q v r t s : ℝ} (m : Cross a h x y u p q v)
      (g : Tri16.slopes x y u p q v r t) (l : Origin.scale<s)
      (k : Tri16.feeOK a (Tri16.W r t) (Tri16.K t) (Tri16.B a h r t) s) :
      Region (family a h x y u p q v)
  | triangle {P : Solid} {i j k : Vertex} {d e : Space} {s f g : ℝ}
      (dim : Meter.Full P) (l : Origin.scale<s) (m : Tri16.Valid P i j k d e s f g) : Region P

theorem local_result {P : Solid} (g : Region P) : rigid P := by
  have pos : 0 < Origin.scale := by linarith only [Origin.scale_interval.1]
  cases g with
  | prior m => exact Passage15.local_result m
  | corridor m => exact Trial16.comparison m
  | exchange m =>
    exact Shape13.trivial_rigid (lt_of_lt_of_le (by linarith only [Origin.scale_interval.2]) (Core16.lower m))
  | finalist m =>
    exact Shape13.trivial_rigid (lt_of_lt_of_le (by linarith only [Origin.scale_interval.2]) (Trial16.samples m).2.1)
  | pole m g => exact Shape13.trivial_rigid (Grid16.beats.trans_le (Grid16.uniform m g))
  | slope m g k =>
    exact Shape13.trivial_rigid (lt_of_lt_of_le (by linarith only [Origin.scale_interval.2]) (Tri16.cleared m g k))
  | cone m g k =>
    exact Shape13.trivial_rigid (lt_of_lt_of_le (by linarith only [Origin.scale_interval.2]) (Tri16.band m g k))
  | align m g l k => exact Shape13.trivial_rigid (l.trans_le (Tri16.align m g (pos.trans l) k))
  | triangle f l m => exact Shape13.trivial_rigid (l.trans_le (Five.lower f (pos.trans l) (Tri16.project m)))

theorem disk_solution {P : Solid} (f : Meter.Full P) (g : Region P) : Passage13.sufficient P :=
  (Disk13.at_least f (by linarith only [Origin.scale_interval.1] : 0 < Origin.scale)).mp
    (local_result g).1

def pending (i : Orbit16.Index) :=
    Orbit16.limit i ∧ (Grid16.cell i).pending ∧ ¬ Tri16.opened (Grid16.cell i)

structure Remaining (i : Orbit16.Index) (a h x y u p q v : ℝ) : Prop where
  cell : pending i
  near : (Grid16.cell i).contains a h (p-x) (q-y) (u+v)
  domain : Passage15.Window a h x y u p q v
  first : a≤1/2
  sign : x≤p
  transverse : |q-y|<3.417
  aspect : 1.2≤Chord15.chord x y u p q v → |q-y|<3.945*h
  pole : Trial16.radius h < max (Trial16.deviation x y u) (Trial16.deviation p q v)
  outside : ∀ Q, Region Q → ¬Passage5.Copy (family a h x y u p q v) Q

theorem failure : ¬Passage5.Target ↔
    ∃ i a h x y u p q v, Remaining i a h x y u p q v ∧
      ¬Passage13.sufficient (family a h x y u p q v) := by
  constructor
  · intro bad
    obtain ⟨a,h,x,y,u,p,q,v,w,al,dx,l⟩ := Orbit16.representative bad
    unfold Orbit16.low at l
    have c := w.cross
    have f : Meter.Full (family a h x y u p q v) := Oblique14.full c.ph c.pu
    have no : ¬Passage13.sufficient (family a h x y u p q v) := fun h =>
      l.not_ge ((Disk13.at_least f (by linarith only [Origin.scale_interval.1] : 0<Origin.scale)).mpr h)
    obtain ⟨i,lim,s⟩ := Orbit16.choose (Grid16.window_domain w) al (sub_nonneg.mpr dx)
    obtain ⟨z,t⟩ := Grid16.transverse w l
    refine ⟨i,a,h,x,y,u,p,q,v,⟨⟨lim,?_,?_⟩,s,w,al,dx,z,t,(Trial16.departure w no).1,?_⟩,no⟩
    · by_contra re
      exact l.not_ge (Grid16.beats.le.trans (Grid16.sound w s re))
    · exact fun ok => no (disk_solution f (.slope c s ok))
    intro Q b cp
    exact l.not_ge ((local_result b).1.trans_eq (Passage5.equal_of_copy cp))
  rintro ⟨_,_,_,_,_,_,_,_,_,w,no⟩ t
  exact no (Passage15.window_iff.mp t _ _ _ _ _ _ _ _ w.domain)

theorem target_iff : Passage5.Target ↔
    ∀ i a h x y u p q v, Remaining i a h x y u p q v →
      Passage13.sufficient (family a h x y u p q v) := by
  rw [←not_iff_not,failure]
  push Not
  rfl
#print axioms local_result
#print axioms disk_solution
#print axioms failure
#print axioms target_iff
#print axioms Tri16.Example.gain
#print axioms Grid16.target_iff
#print axioms Core16.central_test
#print axioms Trial16.departure
#print axioms Strong13.all_five
end Five.Passage16
