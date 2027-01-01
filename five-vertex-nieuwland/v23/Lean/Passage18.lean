import Cover18
import Gram18Challenge
import Add18
import Sharp18

/-! Remaining cells for the exact comparison. Each geometric exclusion
is proved over the reals. No numerical count is a premise of the
reduction. The last universally quantified test is still open. -/
noncomputable section
namespace Five.Passage18
open Tetra FourVertex Real Box7
open Chord15 (Cross)
open Oblique14 (family)
open Disk13 (Disk Q H)
open Panel13 Vertex13
set_option maxRecDepth 38000
set_option maxHeartbeats 6000000

inductive Region : Solid → Prop
  | earlier {P : Solid} (r : Passage16.Region P) : Region P
  | cell {a h x y u p q v : ℝ} {b : Grid16.Cell}
      (m : Cross a h x y u p q v)
      (k : b.contains a h (p-x) (q-y) (u+v)) (g : Cover18.Covered b) :
      Region (family a h x y u p q v)
  | gram {a h x y u p q v : ℝ} (m : Cross a h x y u p q v)
      (g : Gram18.wins a h (p-x) (q-y) (u+v)) : Region (family a h x y u p q v)
  | central {a h x y u p q v : ℝ} (m : Focus18.Covered a h x y u p q v) :
      Region (family a h x y u p q v)
  | sharp {a h x y u p q v : ℝ} (m : Sharp18.Covered a h x y u p q v) :
      Region (family a h x y u p q v)
  | offAxis {a h x y u p q v : ℝ} (m : Add18.Region a h x y u p q v) :
      Region (family a h x y u p q v)

theorem local_result {P : Solid} (h : Region P) : rigid P := by
  cases h with
  | earlier r => exact Passage16.local_result r
  | cell m k g => exact Shape13.trivial_rigid (Grid16.beats.trans_le (Cover18.lower m k g))
  | gram m g => exact Shape13.trivial_rigid (Grid16.beats.trans (Gram18.uniform m g))
  | central m =>
    exact Shape13.trivial_rigid (lt_of_lt_of_le (by linarith only [Origin.scale_interval.2])
      (Focus18.lower m))
  | sharp m =>
    exact Shape13.trivial_rigid (lt_of_lt_of_le (by linarith only [Origin.scale_interval.2])
      (Sharp18.lower m))
  | offAxis m =>
    exact Shape13.trivial_rigid (lt_of_lt_of_le (by linarith only [Origin.scale_interval.2])
      (Add18.contrast m).1)

theorem disk_solution {P : Solid} (f : Meter.Full P) (g : Region P) : Passage13.sufficient P :=
  (Disk13.at_least f (by linarith only [Origin.scale_interval.1] : 0 < Origin.scale)).mp
    (local_result g).1

variable {a h x y u p q v : ℝ} {i : Orbit16.Index}

def test (a h x y u p q v : ℝ) :=
    let P := family a h x y u p q v
    ∃ (w b : Disk) (g : Bool) (j : Ticket),
      (Add18.Chamber a h x y u p q v → 0.008<b.val.1^2+b.val.2^2) ∧
      valid (H P w) (Q P b g) j ∧ Origin.scale^2 ≤ sqr (answer (H P w) (Q P b g) j)

theorem test_iff :
    test a h x y u p q v ↔ Passage13.sufficient (family a h x y u p q v) := by
  constructor
  · rintro ⟨w,b,g,j,_,k⟩
    exact ⟨w,b,g,j,k⟩
  intro z
  by_cases h : Add18.Chamber a h x y u p q v
  · obtain ⟨w,b,g,j,d,k⟩ := (Add18.annulus h).mp z
    exact ⟨w,b,g,j,fun _ => d,k⟩
  obtain ⟨w,b,g,j,k⟩ := z
  exact ⟨w,b,g,j,fun e => False.elim (h e),k⟩

structure Remaining (i : Orbit16.Index) (a h x y u p q v : ℝ) : Prop where
  prior : Passage16.Remaining i a h x y u p q v
  far : Passage17.radius h < Passage17.dev x y u p q v
  cell : ¬Cover18.Covered (Grid16.cell i)
  gram : ¬Gram18.wins a h (p-x) (q-y) (u+v)
  outside : ∀ V, Region V → ¬Passage5.Copy (family a h x y u p q v) V
  center : Sharp18.Case a h x y u p q v → u+v ≤ 1.3125 →
    Sharp18.deficit a h < 0.0058 ∧ 0.4971<a

theorem failure : ¬Passage5.Target ↔
    ∃ i a h x y u p q v, Remaining i a h x y u p q v ∧ ¬test a h x y u p q v := by
  rw [Passage17.target_iff]
  push Not
  constructor
  · rintro ⟨i,a,h,x,y,u,p,q,v,r,l,z⟩
    have m := r.domain.cross
    have f := Oblique14.full (a:=a) (x:=x) (y:=y) (p:=p) (q:=q) (v:=v) m.ph m.pu
    refine ⟨_,_,_,_,_,_,_,_,_,⟨r,l,?_,?_,?_,?_⟩,fun g => z (test_iff.mp g)⟩
    · exact fun t => z (Cover18.disk m r.near t)
    · exact fun t => z (disk_solution f (.gram m t))
    · intro V h cp
      exact z ((Disk13.at_least f (by linarith only [Origin.scale_interval.1] : 0<Origin.scale)).mp
        ((local_result h).1.trans_eq (Passage5.equal_of_copy cp)))
    intro c t
    have b := Sharp18.constrained c t z
    exact ⟨b.2.1,b.2.2.1⟩
  rintro ⟨i,a,h,x,y,u,p,q,v,r,l⟩
  exact ⟨_,_,_,_,_,_,_,_,_,r.prior,r.far,fun h => l (test_iff.mpr h)⟩

theorem target_iff : Passage5.Target ↔
    ∀ i a h x y u p q v, Remaining i a h x y u p q v → test a h x y u p q v := by
  rw [←not_iff_not,failure]
  push Not
  rfl
#print axioms target_iff
#print axioms failure
#print axioms test_iff
#print axioms disk_solution
#print axioms local_result
#print axioms Gram18.sector
#print axioms Gram18.Example.corner
#print axioms Gram18.reversal
#print axioms Gram18.sorting
#print axioms Cover18.lower
#print axioms Face18.uniform
#print axioms Tilt18.uniform
#print axioms Add18.annulus
#print axioms Focus18.exceptional
#print axioms Sharp18.constrained
#print axioms Strong13.all_five
end Five.Passage18
