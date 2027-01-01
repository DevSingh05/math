import Box24
/-! Rectangular meshes for the crossing and split variables. A new
frame, pole fraction and four or five segment offsets can be selected
separately for each part. Shared boundaries are included. -/
noncomputable section
namespace Five.Mesh24
open Tetra FourVertex Real Segment23 Opening23 Box24
open Grid16 (unit point)
open Mesh23 (cover bounded portion)
open Bulk20 (Box contains)
open Chord15 (Cross)
open Oblique14 (family)
set_option maxHeartbeats 3800000
set_option maxRecDepth 27000

def wins (b : Box) :=
  ∃ m n : ℕ, 0<m ∧ 0<n ∧ ∀ (i : Fin m) (j k : Fin n),
    ∃ c, certify c b (portion i) (portion j) (portion k)

variable {a h d e t x y u p q v α β r : ℝ} {b : Box}
theorem all_points (w : wins b) (loc : contains b a h d e t)
    (ph : 0<h) (j : unit α) (k : unit β) (l : unit r) :
    Witness (point a h d e t α β r) Grid16.trial := by
  obtain ⟨m,n,pm,pn,g⟩ := w
  obtain ⟨i,x⟩ := cover pm j
  obtain ⟨j,y⟩ := cover pn k
  obtain ⟨k,z⟩ := cover pn l
  obtain ⟨c,e⟩ := g i j k
  exact placement loc ph x y z (bounded j) e

theorem witness (w : wins b) (m : Cross a h x y u p q v)
    (loc : contains b a h (p-x) (q-y) (u+v)) :
    Witness (family a h x y u p q v) Grid16.trial := by
  obtain ⟨α,β,r,j,k,l,f,e⟩ := Grid16.product m
  rw [←e];exact all_points w loc m.ph j k ⟨l.le,f.le⟩

theorem lower (w : wins b) (m : Cross a h x y u p q v)
    (loc : contains b a h (p-x) (q-y) (u+v)) :
    Grid16.trial ≤ number (hull (family a h x y u p q v)) :=
  Five.lower (Oblique14.full m.ph m.pu) Grid16.tpos (witness w m loc)
#print axioms all_points
#print axioms lower
end Five.Mesh24
