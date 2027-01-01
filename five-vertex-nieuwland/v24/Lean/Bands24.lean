import Offset24
import Dir24Kite
/-! Two triangular regions of the folded parameter square and
both relative signs. Each of the four triangles may have its own
orientation and three independent vertex positions. -/
noncomputable section
namespace Five.Bands24
open Tetra FourVertex Real Chord15 Oblique14
open Height22 (pinned)
open Bulk20 (Box)
open Offset24 (Tile test)
open Band22 (available)
set_option maxHeartbeats 4100000
set_option maxRecDepth 26000

def adaptive (b : Box) :=
  ∃ w R S, R^2+S^2=1 ∧ 0<w ∧ w≤Band22.floor b R S ∧
    ∀ s : ℝ, s^2=1 →
      (∃ m, Dir24Kite.lower m ∧ test b w R S s m) ∧
      (∃ m, Dir24Kite.upper m ∧ test b w R S s m)

variable {a h x y u p q v : ℝ} {b : Box}

theorem placement (c : Cross a h x y u p q v)
    (loc : Bulk20.contains b a h (p-x) (q-y) (u+v)) (ok : adaptive b) :
    Lift19.opens (family a h x y u p q v) Grid16.trial := by
  obtain ⟨w,R,S,o,pw,l,f⟩ := ok
  obtain ⟨L,i,j,X,hi,hj,xl,xh,t,z,ins⟩ := pinned c pw (l.trans (available loc))
  obtain ⟨low,up⟩ := f (i*j) (by rw [mul_pow,hi,hj,mul_one])
  have u0 : ∃ m, Dir24Kite.holds m X (Height22.height u v) ∧ test b w R S (i*j) m := by
    rcases le_total X (Height22.height u v) with g|g
    · obtain ⟨m,h,a⟩ := low
      exact ⟨m,Dir24Kite.lower_hold h xl g z,a⟩
    obtain ⟨m,h,a⟩ := up
    exact ⟨m,Dir24Kite.upper_hold h t g xh,a⟩
  obtain ⟨m,good,cert⟩ := u0
  have cv : Convex ℝ (Opening22.host (family a h x y u p q v) R S) := convex_convexHull ℝ _
  obtain ⟨Z,mem⟩ := Dir24Kite.fit (Fold22.convex cv) ins xl xh t z good
  exact Offset24.placement (L:=L) (m:=m) (Z:=Z) (w:=w) c o loc mem hi hj cert

theorem lower (c : Cross a h x y u p q v)
    (loc : Bulk20.contains b a h (p-x) (q-y) (u+v)) (ok : adaptive b) :
    Grid16.trial < number (hull (family a h x y u p q v)) :=
  Lift19.lower (Oblique14.full c.ph c.pu) Grid16.tpos (placement c loc ok)
#print axioms placement
#print axioms lower
end Five.Bands24
