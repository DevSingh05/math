import Dir26Grid
import Passage25
/-! The host frame can change between closed height bands.
Arbitrary triangles are chosen after the fold, separately at each
relative orientation and horizontal interval. -/
noncomputable section
namespace Five.Bands26
open Tetra FourVertex Real Chord15 Oblique14
open Height22 (pinned)
open Bulk20 (Box)
open Offset24 (Tile test)
open Band22 (available)
set_option maxHeartbeats 4100000
set_option maxRecDepth 26000

def side {n : ℕ} (b : Box) (j : Fin n) :=
  ∃ w R S, R^2+S^2=1 ∧ 0<w ∧ w≤Band22.floor b R S ∧
    ∀ i : Fin n, ∀ s : ℝ, s^2=1 → ∃ m,
      Dir26Grid.slab m (Band22.start i) (Band22.stop i) (Band22.start j) (Band22.stop j) ∧
      test b w R S s m

def adaptive (b : Box) := ∃ n : ℕ, 0<n ∧ ∀ j : Fin n, side b j

variable {a h x y u p q v : ℝ} {b : Box}

theorem placement (c : Cross a h x y u p q v)
    (loc : Bulk20.contains b a h (p-x) (q-y) (u+v)) (ok : adaptive b) :
    Lift19.opens (family a h x y u p q v) Grid16.trial := by
  obtain ⟨n,pn,k⟩ := ok
  obtain ⟨rl,rh⟩ := Height22.limits c.pu c.pv
  obtain ⟨J,g⟩ := Band22.choose pn rl rh
  obtain ⟨w,R,S,o,pw,l,f⟩ := k J
  obtain ⟨L,i,j,X,hi,hj,xl,xh,t,z,ins⟩ := pinned c pw (l.trans (available loc))
  obtain ⟨I,r⟩ := Band22.choose pn xl xh
  obtain ⟨m,e,cert⟩ := f I (i*j) (by rw [mul_pow,hi,hj,mul_one])
  have good := Dir26Grid.holds e r.1 r.2 g.1 g.2
  have cv : Convex ℝ (Opening22.host (family a h x y u p q v) R S) := convex_convexHull ℝ _
  obtain ⟨Z,mem⟩ := Dir24Kite.fit (Fold22.convex cv) ins xl xh t z good
  exact Offset24.placement (L:=L) (m:=m) (Z:=Z) (w:=w) c o loc mem hi hj cert

theorem lower (c : Cross a h x y u p q v)
    (loc : Bulk20.contains b a h (p-x) (q-y) (u+v)) (ok : adaptive b) :
    Grid16.trial < number (hull (family a h x y u p q v)) :=
  Lift19.lower (Oblique14.full c.ph c.pu) Grid16.tpos (placement c loc ok)
#print axioms placement
#print axioms lower
end Five.Bands26
