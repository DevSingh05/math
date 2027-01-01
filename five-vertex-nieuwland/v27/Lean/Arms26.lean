import Section2600
import Section2601
import Section2610
import Section2611
import Section2620
import Section2621
import Need26Points
/-! The three arms use moving pairs of frames over both half
intervals. Each second certificate extends past the final endpoint. -/
noncomputable section
namespace Five.Ribbon26
open Tetra FourVertex Oblique14
set_option maxHeartbeats 4100000
set_option maxRecDepth 35000

theorem moving (i : Fin 3) {z : ℝ} (l : 0≤z) (h : z≤1) :
    Witness (shape i z) 1.014 := by
  rcases lt_or_ge z (1/2) with t|t
  · have k : ∃ p,Path26.accepts p denom num (body i 0) := by
      fin_cases i
      · exact ⟨_,good00⟩
      · exact ⟨_,good10⟩
      exact ⟨_,good20⟩
    exact along k.choose_spec (by push_cast;linarith) (by push_cast;linarith)
  have k : ∃ p,Path26.accepts p denom num (body i 256) := by
    fin_cases i
    · exact ⟨_,good01⟩
    · exact ⟨_,good11⟩
    exact ⟨_,good21⟩
  exact along k.choose_spec (by push_cast;linarith) (by push_cast;linarith)

theorem full (i : Fin 3) {z : ℝ} (h : z≤1) :
    Meter.Full (shape i z) :=
  Oblique14.full (by norm_num) (by linarith)

theorem lower (i : Fin 3) {z : ℝ} (l : 0≤z) (h : z≤1) :
    1.014 ≤ number (hull (shape i z)) :=
  Five.lower (full i h) (by norm_num) (moving i l h)

theorem start (i : Fin 3) : shape i 0 = Need26.center (433/500) := by
  norm_num [shape,x,y,Need26.center,Need26.middle,Need26.point]
theorem stop (i : Fin 3) : shape i 1 = Need26.outer (433/500) (1/256) i := by
  fin_cases i <;> norm_num [shape,x,y,Need26.outer,Need26.point,Need26.J,
    Need26.middle,Need26.equator]
#print axioms moving
#print axioms lower
#print axioms start
#print axioms stop
end Five.Ribbon26
