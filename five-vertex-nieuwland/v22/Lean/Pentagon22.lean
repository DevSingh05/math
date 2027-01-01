import Triple22
/-! An explicit pentagonal opening. The two frames below are fixed.
The optimum is attained with boundary contact and is a lower bound
for the unrestricted number of this solid. -/
noncomputable section
namespace Five.Pentagon22
open Tetra FourVertex Tetra.Expansion Real Oblique14 Triple22
open Panel13 (pay)
open scoped RealInnerProductSpace
set_option maxHeartbeats 5500000
set_option maxRecDepth 28000
def P : Solid := family 0.5 0.8 0.5 0.1 0.7 0.5 0.5 0.7
def A : Space := !₂[8/17,12/17,9/17]
def B : Space := !₂[12/17,1/17,-12/17]
def C : Space := !₂[8/9,-1/9,-4/9]
def D : Space := !₂[-1/9,8/9,-4/9]
def H : Vertex → Plane := ![(0,0),(8/17,12/17),(4/5,2/5),(-11/170,29/34),(163/170,-19/170)]
def V : Vertex → Plane := ![(0,0),(8/9,-1/9),(16/45,59/90),(67/90,31/90),(7/90,7/90)]
def K := convexHull ℝ (Set.range H)
def shift : Plane := (-121/195330,319/39066)
def best : ℝ := 2067/1915

theorem frames : Ortho2 A B ∧ Ortho2 C D ∧
    (∀ i,shot A B (P i)=H i) ∧ (∀ i,shot C D (P i)=V i) := by
  refine ⟨?_,?_,?_,?_⟩
  · norm_num only [Ortho2,A,B,Five.triple];norm_num
  · norm_num only [Ortho2,C,D,Five.triple];norm_num
  · intro i;fin_cases i <;> ext <;> norm_num [P,family,A,B,shot,H,Shadow9.dot]
  intro i;fin_cases i <;> ext <;> norm_num [P,family,C,D,shot,V,Shadow9.dot]

lemma bound {G : Set Plane} {n : Plane} {M : ℝ} (h : ∀ y∈G, pay n y≤M)
    {z : Plane} (hz : z∈convexHull ℝ G) : pay n z≤M := by
  let f := n.1 • LinearMap.fst ℝ ℝ ℝ+n.2 • LinearMap.snd ℝ ℝ ℝ
  have s : convexHull ℝ G ⊆ {x | f x ≤ M} :=
    convexHull_min (by intro x h0;exact h x h0) (convex_halfSpace_le f.isLinear _)
  exact s hz

lemma host {s : ℝ} {t n : Plane} (h : ∀ i, s • V i+t ∈ K) (i : Vertex) (M : ℝ)
    (u : ∀ j, pay n (H j)≤M) : pay n (s • V i+t)≤M :=
  bound (G:=Set.range H) (by rintro _ ⟨j,rfl⟩;exact u j) (h i)

lemma upper {s : ℝ} (z : fit K V s) : s ≤ best := by
  obtain ⟨t,h⟩ := z
  have l := host (n:=(-145,-11)) h 0 0 (by intro j;fin_cases j <;> norm_num [H,pay])
  have r := host (n:=(-19,-163)) h 1 0 (by intro j;fin_cases j <;> norm_num [H,pay])
  have b := host (n:=(29,9)) h 1 (134/5) (by intro j;fin_cases j <;> norm_num [H,pay])
  norm_num [V,pay,best] at l r b ⊢
  linarith only [l,r,b]

lemma choose3 (i j k : Vertex) (p : Plane)
    (h : 0<area (H i) (H j) (H k) ∧ 0≤area (H i) (H j) p ∧
         0≤area (H j) (H k) p ∧ 0≤area (H k) (H i) p) : p∈K :=
  Five.triangle (convex_convexHull ℝ _) _ _ _
    (subset_convexHull ℝ _ (Set.mem_range_self i)) (subset_convexHull ℝ _ (Set.mem_range_self j))
    (subset_convexHull ℝ _ (Set.mem_range_self k)) p h.1 h.2.1 h.2.2.1 h.2.2.2

theorem optimal : (∀ i, best • V i+shift∈K) ∧ ∀ s, fit K V s → s≤best := by
  refine ⟨?_,fun _ => upper⟩
  intro i
  fin_cases i
  · apply choose3 0 1 3;norm_num [area,H,best,V,shift]
  · apply choose3 0 4 1;norm_num [area,H,best,V,shift]
  · apply choose3 0 1 3;norm_num [area,H,best,V,shift]
  · apply choose3 0 4 2;norm_num [area,H,best,V,shift]
  apply choose3 0 2 1;norm_num [area,H,best,V,shift]

theorem achieved : 2067/1915 ≤ number (hull P) := by
  have f : Meter.Full P := Oblique14.full (by norm_num) (by norm_num)
  apply Five.lower f (by norm_num)
  refine ⟨A,B,C,D,shift,frames.1,frames.2.1,?_⟩
  intro i
  rw [frames.2.2.2,panel]
  simp only [frames.2.2.1]
  exact optimal.1 i
#print axioms frames
#print axioms optimal
#print axioms achieved
end Five.Pentagon22
