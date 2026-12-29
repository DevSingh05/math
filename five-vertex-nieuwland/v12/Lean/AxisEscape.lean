import AxisTrap
namespace Five.Shadow9
open Tetra Box7 Box7.Pack CornerHull Cells FourVertex
set_option maxRecDepth 50000
set_option maxHeartbeats 65000000

def patch := Stress.block z 500000000
def escape : RCard :=
  ⟨![0,-4144/4306,-1170/4306],![0,-1170/4306,4144/4306],
   ![-33/4417,1152/4417,4264/4417],![1856/4417,3873/4417,-1032/4417],
   (7255/1000000,-223766/1000000)⟩
theorem accepts : CornerHull.ok 1000000000000 patch (1.015:ℚ) escape := by
  decide +kernel

noncomputable section
def BoxNear (x : Cells.E) : Prop :=
  ∀ i, |x i-grid 1000000000000 z i| ≤ 0.00028

lemma nearby {x : Cells.E} (h : BoxNear x) : dist (geom x) center ≤ 0.0005 := by
  apply (dist_pi_le_iff (by norm_num : (0:ℝ) ≤ 0.0005)).mpr
  intro i
  have e (j : Fin 3) : |geom x i j - center i j| ≤ 0.00028 := by
    unfold BoxNear at h
    norm_num at h
    fin_cases i <;> fin_cases j <;> norm_num [center,geom,data] <;> exact h _
  have b (j : Fin 3) : dist (geom x i j) (center i j)^2 ≤ (0.00028:ℝ)^2 := by
    rw [Real.dist_eq]
    exact pow_le_pow_left₀ (abs_nonneg _) (e j) _
  apply le_of_sq_le_sq _ (by norm_num)
  rw [EuclideanSpace.dist_sq_eq,Fin.sum_univ_three]
  linarith only [b 0,b 1,b 2]

lemma enclosed {x : Cells.E} (h : BoxNear x) :
    Enclosed 1000000000000 patch (geom x) := by
  intro i k
  have a (l : Fin 8) :
      (((patch.lo l:ℚ)/1000000000000:ℚ):ℝ) ≤ x l ∧
      x l ≤ (((patch.hi l:ℚ)/1000000000000:ℚ):ℝ) := by
    have b := h l
    norm_num [abs_le,grid,patch,Stress.block] at b ⊢
    constructor <;> linarith
  fin_cases i <;> fin_cases k <;> norm_num [gridQ,geom,data] <;> simpa using a _

theorem works {x : Cells.E} (h : BoxNear x) :
    1.015 ≤ number (hull (geom x)) ∧ passes (hull (geom x)) 1.0149 := by
  have m := enclosed h
  have f := VerifiedBoxes.independent_base m (by decide +kernel) (by decide +kernel)
  have w := CornerHull.real_sound m accepts
  have v : 1.015 ≤ number (hull (geom x)) := by
    norm_num at w
    apply Five.lower f (by norm_num)
    norm_num;exact w
  exact ⟨v,Uniform.passes_below f (by norm_num) ((by norm_num : (1.0149:ℝ)<1.015).trans_le v)⟩
#print axioms accepts
#print axioms works
end
end Five.Shadow9
