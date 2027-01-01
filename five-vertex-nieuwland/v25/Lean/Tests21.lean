import Rat21
/-! A tilted example with a nonzero pole gap and a warning about
testing only uncorrected corners. All data are rational. -/
namespace Five.Tests21
open Tetra FourVertex Box7 Rat21 Bulk20
open Oblique14 (family)
open Chord15 (Cross)
open scoped RealInnerProductSpace
set_option maxHeartbeats 9500000
set_option maxRecDepth 28000

def good : Block := ⟨19,141,16,-272,104,![-91/325,-288/325,120/325],![0,125/325,300/325]⟩
def fragile : Block := ⟨57,87,144,-48,24,
  ![-34433/719091,-708034/719091,120806/719091],![-74366/719091,123809/719091,704438/719091]⟩

theorem positive : orthoQ good.c good.f ∧ passes good 4 := by decide +kernel
theorem corner_stress : orthoQ fragile.c fragile.f ∧ passes fragile 0 ∧ ¬passes fragile 4 := by
  decide +kernel

noncomputable section
variable {a h x y u p q v : ℝ}
theorem tilted (m : Cross a h x y u p q v)
    (l : contains (box good) a h (p-x) (q-y) (u+v)) :
    let P := family a h x y u p q v
    1.00722384 ≤ number (hull P) ∧ Panel21.separate P 1.00722384 (2573/5200) := by
  intro P
  have g := sound good positive.1 positive.2
  refine ⟨Tilt21.entire m l g,embed good.c,embed good.f,Tilt21.placed m l g,?_⟩
  have w : (2573:ℝ)/5200 ≤ ⟪embed good.c, P 4-P 3⟫ := by
    obtain ⟨_,_,dx,dy,dt⟩ := l
    norm_num [good,box,abs_le] at dx dy dt
    norm_num [P,family,embed,good,Shadow9.dot]
    linarith only [dx,dy,dt]
  exact le_add_of_le_of_nonneg (pow_le_pow_left₀ (by norm_num) w 2) (sq_nonneg _)

theorem raw : corners (box fragile) (fun a h d e t =>
    Tilt21.scale*Tilt21.value (embed fragile.c) (embed fragile.f) a h d e t ≤ h) := by
  intro a h d e t i j k l n
  have z := all_corners fragile 0 corner_stress.2.1 a h d e t i j k l n
  rw [mul_comm,←le_div_iff₀ Tilt21.pos]
  simpa only [Rat.cast_zero,zero_div,add_zero] using z
#print axioms positive
#print axioms corner_stress
#print axioms tilted
#print axioms raw
end
end Five.Tests21
