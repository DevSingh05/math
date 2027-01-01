import Shape13Join
import Shape13Zone0
import Shape13Zone1
import Shape13Zone2
import Shape13Zone3
import Shape13Zone4
import Shape13Zone5
import Shape13Zone6
import Shape13Zone7
import Shape13Zone8
import Shape13Zone9
import Shape13Zone10
import Shape13Zone11
import Shape13Zone12
/-! Independent heights over the complete positive quadrant. -/
noncomputable section
namespace Five.Shape13
open Tetra Tetra.Expansion FourVertex Box7 Board
set_option maxHeartbeats 6500000
set_option maxRecDepth 43000

theorem sorted {h b : ℝ} (ph : 0<h) (ord : h ≤ b) : rigid (body h b) := by
  rcases le_or_gt 1.26 b with p|p
  · exact trivial_rigid (upper_band zone6 zone7 zone8 zone9 zone10 zone11 zone12 ph ord p)
  rcases le_or_gt h 1.11773 with k|k
  · exact range ph ord k p.le
  exact trivial_rigid (small_band zone0 zone1 zone2 zone3 zone4 zone5 k.le ord p.le)

theorem all (h b : ℝ) (ph : 0<h) (pb : 0<b) :
    Origin.scale ≤ number (hull (body h b)) ∧
    (number (hull (body h b)) ≤ Origin.scale → Passage5.SameShape (body h b)) := by
  rcases le_total h b with o|o
  · exact sorted ph o
  exact swapped (sorted pb o)
#print axioms all
end Five.Shape13
