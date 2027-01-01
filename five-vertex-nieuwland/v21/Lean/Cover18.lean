import Face18
import Tilt18
import Gram18Sector
/-! An eight-child subdivision splits just the displacement and total
height variables. A split leaves every crossing and every height ratio
available. The proof includes all shared boundaries at every level. -/
noncomputable section
namespace Five.Cover18
open Tetra FourVertex Real Chord15 Oblique14
open Grid16 (Cell trial)
set_option maxRecDepth 34000
set_option maxHeartbeats 5100000
variable {a h x y u p q v d e t : ℝ} {b : Cell}

def half (i : Grid16.I) (side : Bool) : Grid16.I :=
  if side then ⟨(i.lo+i.hi)/2,i.hi⟩ else ⟨i.lo,(i.lo+i.hi)/2⟩

def child (b : Cell) (s t r : Bool) : Cell :=
  ⟨b.A,b.H,half b.X s,half b.Y t,half b.T r⟩

lemma choose {i : Grid16.I} (k : i.has x) : ∃ s, (half i s).has x := by
  rcases le_total x ((i.lo+i.hi)/2) with q|q
  · exact ⟨false,k.1,q⟩
  exact ⟨true,q,k.2⟩

theorem cover (k : b.contains a h d e t) :
    ∃ i j l, (child b i j l).contains a h d e t := by
  obtain ⟨f,g,x,y,z⟩ := k
  obtain ⟨i,q⟩ := choose x
  obtain ⟨j,r⟩ := choose y
  obtain ⟨l,s⟩ := choose z
  exact ⟨i,j,l,f,g,q,r,s⟩

def permutes (b : Cell) := ∀ a h d e t, b.contains a h d e t →
    0<t → Gram18.wins a h d e t

inductive Covered : Cell → Prop
  | face {b : Cell} (w : Face18.wins b) : Covered b
  | tilt {b : Cell} (w : Tilt18.wins b) : Covered b
  | gram {b : Cell} (w : permutes b) : Covered b
  | split {b : Cell} (all : ∀ i j l, Covered (child b i j l)) : Covered b

theorem lower (m : Cross a h x y u p q v) (k : b.contains a h (p-x) (q-y) (u+v))
    (g : Covered b) : trial ≤ number (hull (family a h x y u p q v)) := by
  induction g with
  | face w => exact Face18.uniform m k w
  | tilt w => exact Tilt18.uniform m k w
  | gram w => exact (Gram18.uniform m (w _ _ _ _ _ k (add_pos m.pu m.pv))).le
  | split _ ih =>
    obtain ⟨i,j,l,f⟩ := cover k
    exact ih i j l f

theorem disk (m : Cross a h x y u p q v) (k : b.contains a h (p-x) (q-y) (u+v))
    (g : Covered b) : Passage13.sufficient (family a h x y u p q v) :=
  (Disk13.at_least (Oblique14.full m.ph m.pu)
    (by linarith only [Origin.scale_interval.1] : 0<Origin.scale)).mp
    (Grid16.beats.le.trans (lower m k g))

theorem branch (g : ¬ Covered b) :
    ∃ i j l, ¬Covered (child b i j l) := by
  by_contra! z
  exact g (.split z)
#print axioms lower
#print axioms disk
end Five.Cover18
