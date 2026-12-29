import Shape12Axes

/-! Integer signs of the improved absolute and relative slab exclusions.
The price of the rounding is included in the two comparisons. -/
noncomputable section
namespace Five.Shape12
open Tetra FourVertex Cells Box7 Box7.Pack Atlas
set_option maxHeartbeats 4800000
set_option maxRecDepth 27000

def skip (q : Node) : Prop :=
  q 4 ≤ 4291845492 ∨ 100000*(q 4-min 0 (q 7)+2) ≤ 4169*(q 1-1)
instance (q) : Decidable (skip q) := by unfold skip;infer_instance

theorem standard {x : Cells.E} (m : Zone.Reduced x) :
    Meter.Standard (ix x 0) (ix x 1) (ix x 2) := by
  have s : Zone.Stage (Cells.geom x) (Cells.geom x) :=
    ⟨Box7.genuine m.1,m.1.2.2.2,rfl,id⟩
  obtain ⟨_,_,t,_,_,_,_,u,v⟩ := m
  have a : Zone.Axis (Cells.geom x) := by
    refine ⟨?_,?_,?_,rfl,?_⟩
    · ext i;fin_cases i <;> rfl
    · ext i;fin_cases i <;> rfl
    · change 0 < x 1;linarith
    intro i
    fin_cases i <;> norm_num [Meter.rad,Cells.geom,data] <;> first | positivity | exact u | exact v
  exact Zone.standard s a

theorem collars {x : Cells.E} (m : Zone.Reduced x)
    (bad : number (hull (Cells.geom x)) < 1.0073) :
    1/233 ≤ x 4 ∧ 0.04169*x 1 < x 4 - min 0 (x 7) := by
  have g := standard m
  have h : 0 < ix x 1 2 := by change 0 < x 1;linarith only [m.2.2.1.1]
  have f := Box7.genuine m.1
  rw [geom_eq] at bad f
  obtain ⟨_,_,_,_,_,p,e,_,_⟩ := m
  have s (i) : min 0 (x 7) ≤ ix x 2 i ∧ ix x 2 i ≤ x 4 := by
    have z : min 0 (x 7) ≤ 0 ∧ 0 ≤ x 4 := ⟨min_le_left _ _,by linarith only [p]⟩
    fin_cases i
    · exact z
    · exact z
    · exact z
    · exact ⟨z.1.trans z.2,le_rfl⟩
    · exact ⟨min_le_right _ _,(abs_le.mp e).2⟩
  constructor
  · obtain ⟨_,i,p⟩ := thickness g h f bad
    have b : -x 4 ≤ min 0 (x 7) := le_min (by linarith only [e,abs_nonneg (x 7)]) (abs_le.mp e).1
    exact p.trans (abs_le.mpr ⟨b.trans (s i).1,(s i).2⟩)
  by_contra! k
  apply bad.not_ge
  apply slab g h f
  intro i j
  change _ ≤ 0.04169*x 1
  linarith only [k,(s i).2,(s j).1]

theorem screen {x : Cells.E} {q : Node} (m : Atlas.Core x) (d : Atlas.close x q)
    (p : skip q) : 1.0073 ≤ number (hull (Cells.geom x)) := by
  by_contra! bad
  obtain ⟨a,b⟩ := collars m.1 bad
  have e := abs_lt.mp (Atlas.error d 4)
  rcases p with p|p
  · have w : (q 4:ℝ) ≤ 4291845492 := by exact_mod_cast p
    linarith only [a,w,e]
  have u := abs_lt.mp (Atlas.error d 1)
  have v := abs_lt.mp (Atlas.error d 7)
  have t : 100000*((q 4:ℝ)-min 0 (q 7:ℝ)+2) ≤ 4169*((q 1:ℝ)-1) := by exact_mod_cast p
  have s : min 0 (q 7:ℝ) ≤ 1000000000000*min 0 (x 7)+1 := by
    rcases le_total 0 (x 7) with k|k
    · rw [min_eq_left k];linarith only [min_le_left (0:ℝ) (q 7)]
    rw [min_eq_right k];linarith only [v,min_le_right (0:ℝ) (q 7)]
  linarith only [s,t,b,e,u]
#print axioms screen
#print axioms collars
end Five.Shape12
