import Trial16Pole
import Trial16Finals
/-! Two tests against the global comparison. The first allows every
normalized equatorial triangle in the bounded chart. The second covers
eighty neighborhoods chosen by a separate search. -/
noncomputable section
namespace Five.Trial16
open Tetra FourVertex Box7 Box7.Pack Cells
open Oblique14 (family)
set_option maxHeartbeats 4400000
set_option maxRecDepth 32000

def deviation (x y u : ℝ) :=
  max |x-0.5| (max |y-0.288675135| |u-0.64525335|)

lemma smallest (h : ℝ) : 0.000001≤radius h := by
  unfold radius
  split
  · norm_num
  refine le_min (by norm_num) ?_
  linarith

def Covered (z : Cells.E) := ∃ B ∈ Finals.boxes, Cam.region B z

theorem samples {z : Cells.E} (m : Covered z) : Twin11.success (geom z) := by
  obtain ⟨B,b,g⟩ := m
  exact Finals.all B b z g

theorem sample_test {z : Cells.E} (m : Covered z) : Passage13.sufficient (geom z) := by
  have s := samples m
  apply (Disk13.at_least s.1 (by linarith only [Origin.scale_interval.1] : 0<Origin.scale)).mp
  exact le_trans (by linarith only [Origin.scale_interval.2]) s.2.1

variable {a h x y u p q v : ℝ}

theorem window_test (m : Passage15.Window a h x y u p q v)
    (k : max (deviation x y u) (deviation p q v) ≤ radius h) :
    Passage13.sufficient (family a h x y u p q v) := by
  simp only [deviation,max_le_iff] at k
  have z := (lt_min_iff.mp m.lower).1
  have g : 0.0086≤h := by linarith only [z,le_max_left (1:ℝ) (Chord15.chord x y u p q v)]
  exact test ⟨m.cross.l,m.cross.b,g,k.1,k.2⟩

theorem departure (m : Passage15.Window a h x y u p q v)
    (bad : ¬Passage13.sufficient (family a h x y u p q v)) :
    radius h < max (deviation x y u) (deviation p q v) ∧
    0.000001 < max (deviation x y u) (deviation p q v) := by
  have v := lt_of_not_ge (fun k => bad (window_test m k))
  exact ⟨v,(smallest h).trans_lt v⟩
#print axioms comparison
#print axioms gap
#print axioms window_test
#print axioms departure
#print axioms samples
#print axioms sample_test
end Five.Trial16
