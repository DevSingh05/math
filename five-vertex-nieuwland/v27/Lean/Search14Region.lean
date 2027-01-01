import Search14Placement
/-! A different pair of frames succeeds on a full-dimensional neighborhood. -/
namespace Five.Search14
open Tetra FourVertex Box7.Pack Cam Cells
set_option maxHeartbeats 12000000
set_option maxRecDepth 32000

def box : Box := ⟨![508000000000,848000000000,488000000000,278000000000,648000000000,488000000000,288000000000,-682000000000],![512000000000,852000000000,492000000000,282000000000,652000000000,512000000000,292000000000,-678000000000]⟩
def camera : Camera :=
  ⟨![⟨-8262252133267,![0,0,0,0,0,0,0,0],0⟩,⟨-32014071357790,![0,0,0,0,0,0,0,0],0⟩,⟨-64692935633375,![0,0,0,0,0,0,0,0],0⟩,⟨-68714325318092,![0,0,0,0,0,0,0,0],0⟩],
   ![⟨-81216877324658,![0,0,0,0,0,0,0,0],0⟩,⟨31175742721085,![0,0,0,0,0,0,0,0],0⟩,⟨16424984166030,![0,0,0,0,0,0,0,0],0⟩,⟨-46498513939328,![0,0,0,0,0,0,0,0],0⟩],
   (⟨-95396793294947958784,![0,0,-214532021678334560,0,0,-540799873860373120,9837719763792906,-13350830180399338],0⟩,⟨-47686167071552978944,![0,0,-110547748681596528,0,0,210364997662555904,-79572083046573392,152115671204006880],0⟩),
   ![3,1,4,0,3],![1,2,3,0,1]⟩
theorem clear : Twin11.wins box := Twin11.leaf camera (by decide +kernel) (by decide +kernel)

noncomputable section
def profile (t : ℝ) : Cells.E := ![0.51,0.85,0.49,0.28,0.65,t,0.29,-0.68]
def solid (t : ℝ) := geom (profile t)
theorem entire {t : ℝ} (m : 0.49 ≤ t ∧ t ≤ 0.51) : Twin11.success (solid t) := by
  apply clear
  intro i
  fin_cases i <;> norm_num [profile,box]
  constructor <;> linarith only [m]
#print axioms clear
#print axioms entire
end
end Five.Search14
