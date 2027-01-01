import Preserve20
import Thin20
/-! An exact comparison at contact and an equivalent comparison
using only triangle-supported lifts with all distinct points separated
at every strictly smaller scale above one. The global test is open. -/
noncomputable section
namespace Five.Passage20
open Tetra FourVertex Real Lift20
open Oblique14 (family)
open Chord15 (Cross)
open scoped RealInnerProductSpace
set_option maxHeartbeats 5500000
set_option maxRecDepth 35000
variable {P : Solid} {w : Radon5.Data} {s a h x y u p q v : ℝ}

def separated (P : Solid) (w : Radon5.Data) (s : ℝ) :=
  ∃ W, (∀ i,small P (W i)) ∧ Valid P W s (result w W) ∧
    ∀ i j, P i≠P j → 0<separation W (result w W) i j

theorem compress (hit : distinct_fit P w s) : separated P w s := by
  obtain ⟨W,h,k⟩ := hit
  let n := result w W
  obtain ⟨A,B,o,l,r⟩ := Line20.normal n h.2.1
  choose Y t e g using fun i => thin (h.1 i) (Lift20.shadow A B) (w i • innerₗ Space n)
  have nz : result w Y≠0 := stays (W:=W) g h.2.1
  obtain ⟨u,v⟩ := preserve h o l r (fun i => member (t i)) e nz
  exact ⟨Y,t,u,fun i j ne => v i j (k i j ne)⟩

theorem all_views (f : Meter.Full P) (g : Radon5.Relation P w) :
    s≤number (hull P) ↔ ∀ r : ℝ, 1<r → r<s → separated P w r := by
  rw [limits f w g]
  exact ⟨fun h r pr l => compress (h r pr l),
    fun h r pr l => by obtain ⟨W,_,k⟩ := h r pr l;exact ⟨W,k⟩⟩

theorem separated_bulk {b : Bulk20.Box} (m : Cross a h x y u p q v)
    (loc : Bulk20.contains b a h (p-x) (q-y) (u+v)) (hit : Bulk20.wins b) :
    let P := family a h x y u p q v
    ∀ w, Radon5.Relation P w → separated P w Grid16.trial :=
  fun w k => compress (bulk m loc hit w k)

theorem separated_iff : Passage5.Target ↔ ∀ i a h x y u p q v,
    Remaining i a h x y u p q v →
      let P := family a h x y u p q v
      ∀ w, Radon5.Relation P w → ∀ r, 1<r → r<Origin.scale → separated P w r := by
  rw [limit_iff]
  constructor
  · intro z i a h x y u p q v g P w k r pr l
    exact compress (z i a h x y u p q v g w k r pr l)
  intro z i a h x y u p q v g P w k r pr l
  obtain ⟨W,_,j⟩ := z i a h x y u p q v g w k r pr l
  exact ⟨W,j⟩
#print axioms compress
#print axioms all_views
#print axioms separated_bulk
#print axioms separated_iff
#print axioms target_iff
#print axioms failure
#print axioms central
#print axioms Lift20.alternative
#print axioms Lift20.apart_iff
#print axioms Lift20.stress
#print axioms Bulk20.uniform
#print axioms Axis20.gain
#print axioms Strong13.all_five
end Five.Passage20
