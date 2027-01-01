import Mixed26
/-! From vertex-wise projected offsets to a shared translation
for any convex combination of the four parameter values. -/
noncomputable section
namespace Five.Tree26
open Tetra FourVertex Tetra.Expansion
open Cam (view)
open scoped RealInnerProductSpace
set_option maxHeartbeats 5000000
set_option maxRecDepth 32000
variable {p : Node} {v : Label} {z : Prism26.V} {w : Mass}

lemma goal_mean (s : ∑ i,w i=1) (h : ∀ j,(∑ i,w i*corners p i j)=z j)
    (a : Vertex) :
    ∑ i, w i • goal (corners p i) a=goal z a := by
  ext j
  have e := h 0
  have f := h 1
  have g := h 2
  simp only [Fin.sum_univ_four] at e f g s ⊢
  fin_cases a <;> fin_cases j <;> simp [goal,Oblique14.family,Prism26.h] <;>
    linarith only [e,f,g,s]

lemma view_mean (s : ∑ i,w i=1) (h : ∀ j,(∑ i,w i*corners p i j)=z j)
    (a : Vertex) (q : Cam.Q ℝ) :
    mean w (fun i => view q (goal (corners p i) a)) = view q (goal z a) := by
  let F := Lift20.shadow (Cam.row (Cam.xx q) (Cam.den q)) (Cam.row (Cam.yy q) (Cam.den q))
  have d := congrArg F (goal_mean s h a)
  rw [map_sum] at d
  simp only [map_smul] at d
  exact d

lemma diff_mean (s : ∑ i,w i=1) (h : ∀ j,(∑ i,w i*corners p i j)=z j)
    (a k : Vertex) :
    mean w (delta p v a k)=diff v a k z (mean w (shift v)) := by
  unfold delta diff
  rw [←view_mean s h a,←view_mean s h k]
  simp only [mean,smul_sub,smul_add,smul_comm _ (1.008:ℝ),Finset.sum_sub_distrib,
    Finset.sum_add_distrib,Finset.smul_sum]

theorem placed (g : good p v)
    (m : z∈convexHull ℝ (Set.range (corners p))) : Witness (goal z) 1.008 := by
  obtain ⟨w,b,s,f⟩ := Prism26.weights m
  have a : 0<Cam.den (real4 v.host) := by rw [←den]; exact Int.cast_pos.mpr g.1
  have u : 0<Cam.den (real4 v.plug) := by rw [←den]; exact Int.cast_pos.mpr g.2.1
  let H := fun i => view (real4 v.host) (goal z (v.path i))
  refine ⟨_,_,_,_,mean w (shift v),Cam.orthogonal _ a,Cam.orthogonal _ u,fun k => ?_⟩
  have sub : convexHull ℝ (Set.range H) ⊆ panel (goal z)
      (Cam.row (Cam.xx (real4 v.host)) (Cam.den (real4 v.host)))
      (Cam.row (Cam.yy (real4 v.host)) (Cam.den (real4 v.host))) :=
    convexHull_mono (Set.range_subset_iff.mpr fun j => ⟨v.path j,rfl⟩)
  apply sub
  apply Box7.inside_of_signs
  intro i
  refine Or.inr ⟨v.next i,?_⟩
  have j := inequality g i k w b s
  rw [diff_mean s f,diff_mean s f] at j
  exact j
#print axioms placed
end Five.Tree26
