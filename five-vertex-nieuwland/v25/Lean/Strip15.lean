import Strip15Sharp
/-! The relative sign matters even with both translations and the
allocation left free. This example has one foot outside its equator. -/
noncomputable section
namespace Five.Strip15
open Tetra Tetra.Expansion FourVertex Real Oblique14
set_option maxHeartbeats 4200000
set_option maxRecDepth 24000

namespace Example
def P := family 0.30 0.16 (-0.04) 0.16 0.20 0.46 0 0.20

theorem exact_sign (s : ℝ) (ps : 0≤s) :
    (fits P 1.25 0.40 s 1 ↔ s ≤ 1) ∧ (fits P 1.25 0.40 s (-1) ↔ s ≤ 5/3) := by
  constructor
  · constructor
    · intro ok
      have k := expense ok 4 3 2 0 (by norm_num)
      norm_num [P,chart,family] at k
      linarith
    intro b
    refine ⟨0.40*s,0,0.40*s,by positivity,by linarith,fun i => ?_⟩
    fin_cases i <;> norm_num [P,family,chart] <;> split_ands <;> linarith
  constructor
  · intro ok
    have k := expense ok 4 3 0 2 (by norm_num)
    norm_num [P,chart,family] at k
    linarith
  intro b
  refine ⟨0,0.16*s,0.40*s,by positivity,by linarith,fun i => ?_⟩
  fin_cases i <;> norm_num [P,family,chart] <;> split_ands <;> linarith

theorem actual : 5/3 ≤ number (hull P) := by
  have h : Meter.Full P := Oblique14.full (by norm_num) (by norm_num)
  let L : Space := !₂[0,-1,0]
  have first : Ortho2 F (G 1) := by simp only [Ortho2,F,G,triple];norm_num
  have second : Ortho2 (G 1) L := by simp only [Ortho2,L,G,triple];norm_num
  have z (i : Vertex) : shot F (G 1) (P i) ∈ panel P F (G 1) := Five.corner i
  have o : ((0,0):Plane) ∈ panel P F (G 1) := by simpa [P,F,G,family,shot,triple] using z 0
  have r : ((1,0):Plane) ∈ panel P F (G 1) := by
    have g := z 1
    change shot F (G 1) F ∈ _ at g
    simp only [shot,F,G,triple] at g
    norm_num at g
    exact g
  have lo : (-0.04,-0.20) ∈ panel P F (G 1) := by simpa [P,F,G,family,shot,triple] using z 3
  have hi : (-0.04+1.25*0.40,-0.20+0.40) ∈ panel P F (G 1) := by
    convert z 4 using 1
    ext <;> norm_num [P,F,G,family,shot,triple]
  refine Five.lower h (by norm_num)
    (into P F (G 1) (G 1) L (-0.04) (-0.20) 0.40 1.25 0.20 0.40 _ first second o r lo hi
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) ?_ ?_)
  · intro i j
    fin_cases i <;> fin_cases j <;> norm_num [P,family,G,L,Shadow9.dot]
  intro i j
  fin_cases i <;> fin_cases j <;> norm_num [P,family,G,L,Shadow9.dot]

end Example
#print axioms Example.exact_sign
#print axioms Example.actual
#print axioms sharp
#print axioms sufficient
#print axioms fit
#print axioms unrestricted
end Five.Strip15
