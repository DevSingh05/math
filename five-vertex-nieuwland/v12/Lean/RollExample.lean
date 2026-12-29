import RollLimit
import Twin11

/-! The best end-on triangle fit of this example is strictly smaller
than one. Its full Nieuwland number exceeds the contact scale. -/
namespace Five.Roll11.Model
open Tetra FourVertex Cells Box7 Box7.Pack Atlas
set_option maxHeartbeats 18000000
set_option maxRecDepth 42000

def q : Node :=
  ![500000000000,753000000000,282000000000,188000000000,339000000000,
     329000000000,507000000000,-297000000000]
def C : ℚ := 535508500000/645552792369
def fan (b : Bool) : RFan :=
  let e : ℚ := if b then -1 else 1
  let U : Vertex → ℚ := ![0,0,753/1000,188/1000,507/1000]
  let V : Vertex → ℚ := ![0,0,0,e*(339/1000),e*(-297/1000)]
  let a : ℚ := 1/2
  let h : ℚ := 753/1000
  ![fun i => (a*V i-h*U i,-a*U i-h*V i),
    fun i => ((1-a)*V i+h*U i,-(1-a)*U i+h*V i),
    fun i => (-V i,U i)]
theorem up0 : upper (fan false) (753/1000) C := by decide +kernel
theorem up1 : upper (fan true) (753/1000) C := by decide +kernel
theorem optimal0 : touch (fan false) (753/1000) C 2 3 2 := by decide +kernel
theorem optimal1 : touch (fan true) (753/1000) C 2 2 3 := by decide +kernel
theorem where_q : InBox q Twin11.parent98722501 := by unfold InBox;decide +kernel
noncomputable section
def x := grid N q
def U (i : Vertex) := geom x i 1
def V (b : Bool) (i : Vertex) := (if b then (-1:ℝ) else 1)*geom x i 2

lemma same (b : Bool) : normals (x 0) (x 1) U (V b)=lift (fan b) := by
  funext j i
  cases b <;> fin_cases j <;> fin_cases i <;>
    norm_num [normals,U,V,x,geom,grid,q,data,N,lift,fan]

theorem optimum (b : Bool) {s : ℝ} (ps : 0 < s) :
    placement (x 0) (x 1) s U (V b) ↔ s^2 ≤ (C:ℝ) := by
  have h : x 1 = ((753/1000:ℚ):ℝ) := by norm_num [x,q,grid,N]
  have nz : ∃ i j, U i ≠ U j ∨ V b i ≠ V b j :=
    ⟨0,2,Or.inl (by norm_num [U,x,geom,grid,q,N,data])⟩
  rw [exact_test (by rw [h];norm_num) ps nz,same,h]
  constructor
  · intro k
    exact at_most ps k (by cases b;exact up0;exact up1)
  intro l
  cases b
  · exact at_least ps optimal0 l
  exact at_least ps optimal1 l

theorem covered : Twin11.success (geom x) := by
  apply Twin11.covers98722501
  intro i
  have m : (Twin11.parent98722501.lo i:ℝ) ≤ q i := by exact_mod_cast (where_q i).1
  have n : (q i:ℝ) ≤ Twin11.parent98722501.hi i := by exact_mod_cast (where_q i).2
  norm_num [x,grid,N]
  constructor <;> linarith only [m,n]

theorem extreme : Passage5.Extreme (geom (grid N q)) := by
  have chk : ∀ i : Vertex, ∃ l : Fin 3, ∃ s : Bool,
      ∀ j : Fin 4, (if s then (1:ℚ) else -1) * gridQ N q (i.succAbove j) l <
        (if s then (1:ℚ) else -1) * gridQ N q i l := by decide +kernel
  let P := geom (grid N q)
  have coords (i : Vertex) (l : Fin 3) : (gridQ N q i l : ℝ) = P i l := by
    unfold P;rw [←gridQ_cast];fin_cases l <;> rfl
  intro i m
  obtain ⟨l,s,t⟩ := chk i
  let f := (if s then (1:ℝ) else -1) • EuclideanSpace.proj (𝕜:=ℝ) l
  have v (j : Fin 4) : f (P (i.succAbove j)) < f (P i) := by
    have a := (Rat.cast_lt (K:=ℝ)).mpr (t j)
    push_cast at a
    rw [coords,coords] at a
    change (if s then (1:ℝ) else -1)*(P (i.succAbove j) l) <
      (if s then (1:ℝ) else -1)*(P i l)
    cases s <;> simpa using a
  have h : body (P ∘ i.succAbove) ⊆ {x | f x < f (P i)} :=
    convexHull_min (Set.range_subset_iff.mpr v) (convex_halfSpace_lt f.toLinearMap.isLinear _)
  exact (lt_irrefl (f (P i))) (h m)


theorem separation :
    Passage5.Extreme (geom x) ∧ 1.00722384 ≤ number (hull (geom x)) ∧
    ∀ b : Bool, ∀ s : ℝ, 0.911 ≤ s → ¬ placement (x 0) (x 1) s U (V b) := by
  refine ⟨extreme,covered.2.1,?_⟩
  intro b s h m
  have l := (optimum b (by linarith : 0 < s)).mp m
  norm_num [C] at l
  nlinarith only [l,h]
#print axioms separation
#print axioms optimum
end
end Five.Roll11.Model
