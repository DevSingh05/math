import In24Family
/-! A placement at scale 2/(1+6t), and upper bounds for
every interval of allowed masses. -/
noncomputable section
namespace Five.In24
open Tetra FourVertex Tetra.Expansion Real Oblique14 Stack23 Triple22
open Panel13 (pay)
set_option maxHeartbeats 4500000
set_option maxRecDepth 29000
variable {t s l b : ℝ} {Z : Plane}

lemma triangle (t : ℝ) (i j k : Vertex) (z : Plane)
    (u : let G := H t
         0<area (G i) (G j) (G k) ∧ 0≤area (G i) (G j) z ∧
         0≤area (G j) (G k) z ∧ 0≤area (G k) (G i) z) : z∈K t :=
  Five.triangle (convex_convexHull ℝ (Set.range (H t))) _ _ _
    (subset_convexHull ℝ _ (Set.mem_range_self i)) (subset_convexHull ℝ _ (Set.mem_range_self j))
    (subset_convexHull ℝ _ (Set.mem_range_self k)) z u.1 u.2.1 u.2.2.1 u.2.2.2

theorem attain (p : 0<t) (q : t≤1/8) : fit (K t) (V t) (scale t) := by
  let z := scale t
  have u : 0<z := by unfold z scale; positivity
  have e : z*(1+6*t)=2 := div_mul_cancel₀ _ (by linarith : 1+6*t≠0)
  have l := mul_nonneg u.le p.le
  have j := mul_le_mul_of_nonneg_left q u.le
  have a1 := congrArg (fun y => t*y) e
  have a2 := mul_le_mul_of_nonneg_left q p.le
  have a3 := mul_le_mul_of_nonneg_left q l
  have a4 := mul_nonneg p.le l
  refine ⟨(1/2,-z/8),fun i => ?_⟩
  change z • V t i+_ ∈ _
  fin_cases i
  · apply triangle t 0 3 1
    norm_num [H,vertices,W,D,V,area];split_ands <;> linarith
  · apply triangle t 0 1 4
    norm_num [H,vertices,W,D,V,area];split_ands <;> linarith
  · apply triangle t 0 1 4
    norm_num [H,vertices,W,D,V,area];split_ands <;> linarith
  · apply triangle t 0 3 1
    norm_num [H,vertices,W,D,V,area];split_ands <;> linarith
  · apply triangle t 0 1 4
    norm_num [H,vertices,W,D,V,area];split_ands <;> linarith

lemma ranges (p : 0<t) (g : Z-l • W t ∈ Segment23.aperture (1/2) t l D) :
    l/2 ≤ Z.1 ∧ Z.1 ≤ 1-l/2 ∧ -l/4 ≤ Z.2 ∧ Z.2 ≤ t+l/4 := by
  obtain ⟨w,r,k,m,n,u⟩ := g
  have g := mul_nonneg p.le (le_trans r k)
  norm_num [W,D] at m n u
  refine ⟨(mul_le_mul_iff_right₀ p).mp ?_, (mul_le_mul_iff_right₀ p).mp ?_,?_,?_⟩ <;> linarith

theorem upper (p : 0<t) (g : Retain24.band (1/2) t (W t) D (V t) s b) :
    s ≤ 1+b+2*t := by
  obtain ⟨L,r,_,z,h⟩ := g
  have bounds (i) : L/2 ≤ (s • V t i+z).1 ∧ (s • V t i+z).1 ≤ 1-L/2 ∧
      -(L+b)/4 ≤ (s • V t i+z).2 ∧ (s • V t i+z).2 ≤ t+(L+b)/4 := by
    obtain ⟨l,e,f,c⟩ := h i
    have m := ranges p c
    have n := mul_nonneg p.le (r.trans e)
    split_ands <;> linarith
  have c := (bounds 3).1
  have d := (bounds 4).2.1
  have e := (bounds 0).2.2.1
  have f := (bounds 1).2.2.2
  norm_num [V] at c d e f
  linarith only [c,d,e,f]
#print axioms attain
#print axioms upper
end Five.In24
