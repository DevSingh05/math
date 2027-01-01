import Family26
import Prism26Table
/-! For the entire three-parameter prism one pair of frames has
threshold one. Allowing the frames to vary gives at least 1.008.
The strict comparison with the candidate also holds throughout
an eight-parameter neighborhood and on the exact equilateral slice. -/
noncomputable section
namespace Five.Prism26
open Tetra FourVertex Tetra.Expansion Real
open Need26 (point inside)
open Oblique14 (family)
set_option maxHeartbeats 4700000
set_option maxRecDepth 34000

theorem fit {x y r : ℝ} (l : 0≤y) (u : y≤h)
    (b : y/2≤h*x) (c : h*x+y/2≤h) (a : 0≤r) (w : r≤1) :
    Witness (point h (x,y) r) 1.008 :=
  Tree26.prism Tree26.total l u b c a w

theorem lower {J : Plane} {r : ℝ} (m : inside h J) (a : 0<r) (w : r<1) :
    1.008 ≤ number (hull (point h J r)) := by
  have f := (Need26.same m a w).1
  exact Five.lower f (by norm_num) (fit m.1.le m.2.1.le m.2.2.1.le m.2.2.2.le a.le w.le)

theorem gap :
    IsGreatest {s | Family26.uniform h s} 1 ∧
    ∀ J r, inside h J → 0<r → r<1 →
    Meter.Full (point h J r) ∧ Passage5.Extreme (point h J r) ∧
      1.008 ≤ number (hull (point h J r)) := by
  refine ⟨Family26.shared (by norm_num [h]) (by norm_num [h]),?_⟩
  intro J r m a w
  have q := Need26.same m a w
  exact ⟨q.1,q.2.1,lower m a w⟩

theorem regular :
    IsGreatest {s | Family26.uniform (√3/2) s} 1 ∧
    ∀ J r, inside (√3/2) J → 0<r → r<1 →
      Origin.scale < number (hull (point (√3/2) J r)) := by
  have m : (√3/2)^2≤3/4 := by rw [div_pow,Real.sq_sqrt (by norm_num : (0:ℝ)≤3)];norm_num
  exact ⟨Family26.shared (by positivity) m,fun _ _ => Family26.equilateral Tree26.total⟩

theorem full_box {a H x y u p q v : ℝ}
    (c : Chord15.Cross a H x y u p q v)
    (m : Tube26.Window a H (p-x) (q-y) (u+v)) :
    Origin.scale < number (hull (family a H x y u p q v)) :=
  Family26.gain Tree26.total c m

theorem nearby {J : Plane} {r : ℝ} {Q : Solid}
    (m : inside h J) (a : 0<r) (w : r<1)
    (n : dist Q (point h J r) ≤ 0.00006668) :
    Origin.scale < number (hull Q) :=
  Prism26Ball.transfer_strong J r (lower m a w) n
#print axioms fit
#print axioms lower
#print axioms gap
#print axioms regular
#print axioms full_box
#print axioms nearby
end Five.Prism26
