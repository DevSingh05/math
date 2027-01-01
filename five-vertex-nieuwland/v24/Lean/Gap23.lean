import Passage22
/-! A common pole mass can be strictly suboptimal. The five-point
example from version 22 has a sharp optimum even when the weight of
the segment and the translation are both free. The two frames stay
fixed throughout the comparison. -/
noncomputable section
namespace Five.Gap23
open Tetra FourVertex Tetra.Expansion Real Triple22
open Pentagon22 (H V K)
open Panel13 (pay)
set_option maxHeartbeats 6900000
set_option maxRecDepth 33000

def blend (t : ℝ) (j k : Vertex) : Plane := (1-t) • H j+t • H k
def cloud (t : ℝ) : Fin 6 → Plane :=
  ![blend t 0 3,blend t 0 4,blend t 1 3,blend t 1 4,blend t 2 3,blend t 2 4]
def opening (t : ℝ) := convexHull ℝ (Set.range (cloud t))
def allowed (s : ℝ) := ∃ t : ℝ, 0≤t ∧ t≤1 ∧ fit (opening t) V s
def weight : ℝ := 96044/300819
def best : ℝ := 75300/100273
def shift : Plane := (432586/25569615,2019194/8523205)

lemma row {t s : ℝ} {n z : Plane} (i : Vertex) (b : ℝ)
    (g : ∀ i, s • V i+z∈opening t) (p : ∀ j,pay n (cloud t j)≤b) :
    pay n (s • V i+z)≤b :=
  Pentagon22.bound (G:=Set.range (cloud t)) (by rintro _ ⟨j,rfl⟩;exact p j) (g i)

theorem upper {s} (k : allowed s) : s≤best := by
  obtain ⟨t,lo,hi,z,g⟩ := k
  have e := row (n:=(1,-2)) 1 (402*t/340) g (by
    intro j;fin_cases j <;> norm_num [cloud,blend,H,pay] <;> linarith only [lo,hi])
  have f := row (n:=(-3,2)) 2 (646*t/340) g (by
    intro j;fin_cases j <;> norm_num [cloud,blend,H,pay] <;> linarith only [lo,hi])
  have u := row (n:=(-82,-87)) 0 (-23426*t/340) g (by
    intro j;fin_cases j <;> norm_num [cloud,blend,H,pay] <;> linarith only [lo,hi])
  have v := row (n:=(82,87)) 3 ((34136-10710*t)/340) g (by
    intro j;fin_cases j <;> norm_num [cloud,blend,H,pay] <;> linarith only [lo,hi])
  norm_num [pay,V,best] at e f u v ⊢
  linarith only [e,f,u,v]

lemma three (i j k : Fin 6) (p : Plane)
    (h : let W := cloud weight
         0<area (W i) (W j) (W k) ∧ 0≤area (W i) (W j) p ∧
         0≤area (W j) (W k) p ∧ 0≤area (W k) (W i) p) : p∈opening weight :=
  Five.triangle (convex_convexHull ℝ _) _ _ _
    (subset_convexHull ℝ _ (Set.mem_range_self i)) (subset_convexHull ℝ _ (Set.mem_range_self j))
    (subset_convexHull ℝ _ (Set.mem_range_self k)) p h.1 h.2.1 h.2.2.1 h.2.2.2

theorem paid : allowed best := by
  refine ⟨weight,by norm_num [weight],by norm_num [weight],shift,fun i => ?_⟩
  fin_cases i
  · apply three 0 1 2;norm_num [area,cloud,blend,weight,H,V,best,shift]
  · apply three 0 1 5;norm_num [area,cloud,blend,weight,H,V,best,shift]
  · apply three 0 1 2;norm_num [area,cloud,blend,weight,H,V,best,shift]
  · apply three 0 5 4;norm_num [area,cloud,blend,weight,H,V,best,shift]
  apply three 0 1 2;norm_num [area,cloud,blend,weight,H,V,best,shift]

theorem contrast :
    IsGreatest {s | allowed s} (75300/100273) ∧
    IsGreatest {s | fit K V s} (2067/1915) :=
  ⟨⟨paid,fun _ => upper⟩,Pentagon22.all_five.1⟩
#print axioms upper
#print axioms contrast
end Five.Gap23
