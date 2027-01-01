import Plateau
noncomputable section
namespace Five.Bump
open Tetra FourVertex Passage5
open scoped RealInnerProductSpace
set_option maxHeartbeats 3000000

def peak (b : ℝ) : Space := !₂[-b,-b,-b]
def family (b : ℝ) : Solid := ![Sanity.regular 0,Sanity.regular 1,Sanity.regular 2,Sanity.regular 3,peak b]

lemma inner_sub (x : ℝ) : body Sanity.regular ⊆ hull (family x) := by
  apply convexHull_mono
  rintro _ ⟨i,rfl⟩
  fin_cases i
  · exact ⟨0,rfl⟩
  · exact ⟨1,rfl⟩
  · exact ⟨2,rfl⟩
  · exact ⟨3,rfl⟩

lemma subset_end : body Sanity.regular ⊆ hull body5 := sub

theorem sandwich {x : ℝ} (l : 1/3 ≤ x) (u : x ≤ 251/750) :
    hull (family x) ⊆ hull body5 := by
  let a := 750*x-250
  have e0 : peak (1/3) ∈ body Sanity.regular := by
    let v : Row := ![0,1/3,1/3,1/3]
    have b : Bary v := by
      constructor
      · intro i;fin_cases i <;>norm_num [v]
      · norm_num [v,Fin.sum_univ_four]
    have k : (∑ i, v i • Sanity.regular i) = peak (1/3) := by
      ext i;fin_cases i <;>norm_num [Sanity.regular,Fin.sum_univ_four,v,peak]
    rw [←k];exact PassageFive.contains b
  have e1 : peak (251/750) ∈ hull body5 := by
    have e : peak (251/750) = body5 4 := by norm_num [peak,body5]
    rw [e];exact subset_convexHull _ _ (Set.mem_range_self (f:=body5) 4)
  have z : peak x ∈ hull body5 := by
    have t := (convex_convexHull ℝ _) (subset_end e0) e1
      (show 0 ≤ 1-a by unfold a;linarith) (show 0 ≤ a by unfold a;linarith) (by ring)
    have e : (1-a) • peak (1/3) + a • peak (251/750) = peak x := by
      ext j;fin_cases j <;> norm_num [peak,a] <;>ring
    rwa [e] at t
  apply convexHull_min _ (convex_convexHull ℝ _)
  rintro _ ⟨j,rfl⟩
  have v (i : I) : Sanity.regular i ∈ hull body5 :=
    subset_end (subset_convexHull _ _ (Set.mem_range_self i))
  fin_cases j
  · exact v 0
  · exact v 1
  · exact v 2
  · exact v 3
  · exact z

theorem all_extreme {x : ℝ} (l : 1/3 < x) (u : x ≤ 251/750) : Extreme (family x) := by
  have sep (i j : Vertex) (h : i ≠ j) :
      ⟪family x i,family x j⟫ < ⟪family x i,family x i⟫ := by
    have m := mul_pos (show 0 < 3*x-1 by linarith) (show 0 < x by linarith)
    simp only [EuclideanSpace.inner_eq_star_dotProduct,dotProduct,Fin.sum_univ_three]
    fin_cases i <;> fin_cases j <;> first
      | exact (h rfl).elim
      | norm_num [family,peak,Sanity.regular]
    all_goals linarith only [l,u,m]
  intro i g
  let f := innerSL ℝ (family x i)
  have side : Convex ℝ {v | f v < f (family x i)} := convex_halfSpace_lt f.toLinearMap.isLinear _
  have h : body (family x ∘ i.succAbove) ⊆ {v | f v < f (family x i)} := by
    refine convexHull_min ?_ side
    rintro _ ⟨j,rfl⟩;exact sep _ _ (Fin.succAbove_ne i j).symm
  exact (lt_irrefl (f (family x i))) (h g)
theorem exact_family {x : ℝ} (l : 1/3 < x) (u : x ≤ 251/750) :
    Meter.Full (family x) ∧ Extreme (family x) ∧
      number (hull (family x)) = 2*Real.sqrt 3 - Real.sqrt 6 := by
  exact ⟨Set.Nonempty.mono (interior_mono (inner_sub x))
    (interior_convexHull_nonempty_iff_affineSpan_eq_top.mpr (Tetra.full Sanity.regular_independent)),
    all_extreme l u,plateau (inner_sub x) (sandwich l.le u)⟩
#print axioms exact_family
#print axioms all_extreme
end Five.Bump
