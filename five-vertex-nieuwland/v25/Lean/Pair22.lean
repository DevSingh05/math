import Expose22
/-! The three-point translation criterion cannot in general be
replaced by pairs. Use the same five-extreme-point solid as for
the pentagonal opening, now viewed in two opposite planar frames. -/
noncomputable section
namespace Five.Pair22
open Tetra FourVertex Real Tetra.Expansion Oblique14 Triple22
open Pentagon22 (P)
open Panel13 (pay)
open scoped RealInnerProductSpace
set_option maxHeartbeats 3900000
set_option maxRecDepth 27000
def V (i : Vertex) := shot F Y (P i)
def K := panel P F Y
def U (i : Vertex) := shot (-F) (-Y) (P i)
theorem frames : Ortho2 F Y ∧ Ortho2 (-F) (-Y) := by
  have g : Ortho2 F Y := by simp only [Ortho2,F,Y,Five.triple];norm_num
  exact ⟨g,by simpa only [Ortho2,inner_neg_left,inner_neg_right,neg_neg] using g⟩
lemma minus (i : Vertex) : U i= -V i := by ext <;> simp [U,V,shot,inner_neg_left]
theorem two (i j : Vertex) :
    ∃ t : Plane, U i+t ∈ K ∧ U j+t ∈ K := by
  have vi : V i ∈ K := Five.corner i
  have vj : V j ∈ K := Five.corner j
  refine ⟨V i+V j,?_,?_⟩
  · rw [minus,neg_add_cancel_left];exact vj
  rw [minus,add_comm (V i),neg_add_cancel_left];exact vi
lemma line {n : Plane} {b : ℝ} (u : ∀ i,pay n (V i)≤b)
    {p : Plane} (h : p∈K) : pay n p≤b :=
  Pentagon22.bound (G:=Set.range V) (by rintro _ ⟨i,rfl⟩;exact u i) h

lemma coords (i : Vertex) : V i=(P i 0,P i 1) := by
  simp [V,F,Y,shot,Shadow9.dot]

theorem bound {s} (g : fit K U s) : s≤1/2 := by
  obtain ⟨t,h⟩ := g
  have l := line (n:=(-8,5)) (b:=0)
    (by intro i;fin_cases i <;> norm_num [coords,pay,P,family]) (h 1)
  have r := line (n:=(8,5)) (b:=8)
    (by intro i;fin_cases i <;> norm_num [coords,pay,P,family]) (h 0)
  have z := line (n:=(0,-1)) (b:=0)
    (by intro i;fin_cases i <;> norm_num [coords,pay,P,family]) (h 2)
  rw [minus] at l r z
  norm_num [coords,pay,P,family] at l r z
  linarith only [l,r,z]

theorem half : fit K U (1/2) := by
  have pt (i) : V i ∈ K := Five.corner i
  refine ⟨(3/4,2/5),fun i => ?_⟩
  rw [minus]
  apply Five.triangle (convex_convexHull ℝ _) _ _ _ (pt 0) (pt 1) (pt 2)
  all_goals fin_cases i <;> norm_num [coords,P,Five.area,family]

theorem contrast :
    (∀ i j, ∃ t : Plane,U i+t∈K ∧ U j+t∈K) ∧ IsGreatest {s | fit K U s} (1/2) :=
  ⟨two,half,fun _ => bound⟩
#print axioms frames
#print axioms contrast
end Five.Pair22
