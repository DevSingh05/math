import Hunt15Atlas
/-! Both feet are strictly outside, but every segment in the main box
meets the open triangle. Each of the five vertices is exposed. -/
noncomputable section
namespace Five.Hunt15
open Tetra FourVertex Cells Box7 Box7.Pack
set_option maxHeartbeats 6000000
set_option maxRecDepth 28000

def Bounded (x : Cells.E) :=
    (0.48 ≤ x 0 ∧ x 0 ≤ 0.49) ∧ (0.79 ≤ x 1 ∧ x 1 ≤ 0.81) ∧
    (0.475 ≤ x 2 ∧ x 2 ≤ 0.495) ∧ (-0.09 ≤ x 3 ∧ x 3 ≤ -0.07) ∧
    (0.3 ≤ x 4 ∧ x 4 ≤ 1.5) ∧ (0.475 ≤ x 5 ∧ x 5 ≤ 0.495) ∧
    (0.87 ≤ x 6 ∧ x 6 ≤ 0.89) ∧ (-1.5 ≤ x 7 ∧ x 7 ≤ -0.3)

lemma intervals {x : Cells.E} : Cam.region box x ↔ Bounded x := by
  constructor
  · intro f
    have a := f 0
    have b := f 1
    have c := f 2
    have d := f 3
    have e := f 4
    have f' := f 5
    have g := f 6
    have h := f 7
    norm_num [box] at a b c d e f' g h
    unfold Bounded
    split_ands <;> linarith
  · rintro ⟨a,b,c,d,e,f,g,h⟩ i
    fin_cases i <;> norm_num [box] <;> constructor <;> linarith

def crossing (x : Cells.E) (i j : Fin 8) := ((-x 7)*x i+x 4*x j)/(x 4-x 7)

lemma horizontal {x : Cells.E} (k : Bounded x) :
    0.475 ≤ crossing x 2 5 ∧ crossing x 2 5 ≤ 0.495 := by
  obtain ⟨_,_,a,_,b,c,_,d⟩ := k
  have p : 0<x 4-x 7 := by linarith
  have l : 0≤x 4 := by linarith
  have r : 0≤-x 7 := by linarith
  unfold crossing
  rw [le_div_iff₀ p,div_le_iff₀ p]
  constructor
  · linarith only [mul_le_mul_of_nonneg_left a.1 r,mul_le_mul_of_nonneg_left c.1 l]
  linarith only [mul_le_mul_of_nonneg_left a.2 r,mul_le_mul_of_nonneg_left c.2 l]

lemma vertical {x : Cells.E} (k : Bounded x) :
    0.07 ≤ crossing x 3 6 ∧ crossing x 3 6 ≤ 0.73 := by
  obtain ⟨_,_,_,a,b,_,c,d⟩ := k
  have p : 0<x 4-x 7 := by linarith
  have l : 0≤x 4 := by linarith
  have r : 0≤-x 7 := by linarith
  unfold crossing
  rw [le_div_iff₀ p,div_le_iff₀ p]
  constructor
  · linarith only [b,d,mul_le_mul_of_nonneg_left a.1 r,mul_le_mul_of_nonneg_left c.1 l]
  linarith only [b,d,mul_le_mul_of_nonneg_left a.2 r,mul_le_mul_of_nonneg_left c.2 l]

theorem pierced {x : Cells.E} (k : Bounded x) :
    x 3 < 0 ∧ x 1 < x 6 ∧ Search14.overInside (x 0) (x 1) (crossing x 2 5) (crossing x 3 6) := by
  have y := vertical k
  have z := horizontal k
  obtain ⟨a,b,_,d,_,_,g,_⟩ := k
  have c : 0 ≤ crossing x 3 6 := by linarith
  have s := mul_le_mul a.2 y.2 c (by norm_num)
  have t := mul_le_mul b.1 z.1 (by norm_num) (by linarith)
  have p := mul_le_mul (show 1-x 0 ≤ 0.52 by linarith) y.2 c (by norm_num)
  have q := mul_le_mul b.1 (show 0.505 ≤ 1-crossing x 2 5 by linarith)
    (by norm_num) (by linarith)
  unfold Search14.overInside
  refine ⟨by linarith,by linarith,by linarith,?_,?_⟩
  · linarith only [s,t]
  linarith only [p,q]

theorem exposed {x : Cells.E} (k : Bounded x) : Passage5.Extreme (geom x) := by
  let p (i : Fin 3) := (EuclideanSpace.proj (𝕜:=ℝ) (ι:=Fin 3) i).toLinearMap
  let dirs : Vertex → Space →ₗ[ℝ] ℝ :=
      ![-p 0,p 0,(5:ℝ) • p 1 + (2:ℝ) • p 2,p 2,-p 2]
  intro i n
  have cmp (j : Fin 4) : dirs i (geom x (i.succAbove j)) < dirs i (geom x i) := by
    obtain ⟨a,b,c,d,e,f,g,h⟩ := k
    fin_cases i <;> fin_cases j <;> norm_num [dirs,p,geom,data,Fin.succAbove] <;> linarith
  have g : body (geom x ∘ i.succAbove) ⊆ {y | dirs i y < dirs i (geom x i)} :=
    convexHull_min (Set.range_subset_iff.mpr cmp) (convex_halfSpace_lt (dirs i).isLinear _)
  exact (lt_irrefl (dirs i (geom x i))) (g n)
#print axioms exposed
#print axioms pierced
end Five.Hunt15
