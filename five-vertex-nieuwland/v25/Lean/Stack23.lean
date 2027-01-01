import Opening23
/-! Varying the pole fraction recovers the complete planar hull.
All points, including contacts and endpoints, are included. -/
noncomputable section
namespace Five.Stack23
open Tetra FourVertex Real Segment23
set_option maxHeartbeats 3800000
set_option maxRecDepth 29000

def vertices (a h : ℝ) (W D : Plane) : Vertex → Plane :=
  ![(0,0),(1,0),(a,h),W,W+D]
def polygon (a h : ℝ) (W D : Plane) :=
  convexHull ℝ (Set.range (vertices a h W D))

variable {a h : ℝ} {W D Z : Plane}

lemma weights (g : Z∈polygon a h W D) :
    ∃ w : Vertex → ℝ, (∀ i,0≤w i) ∧ ∑ i,w i=1 ∧
      ∑ i,w i • vertices a h W D i=Z := by
  rw [polygon,convexHull_range_eq_exists_affineCombination] at g
  obtain ⟨s,x,p,b,v⟩ := g
  rw [Finset.affineCombination_eq_linear_combination _ _ _ b] at v
  refine ⟨fun i => if i∈s then x i else 0,?_,?_,?_⟩
  · intro i;dsimp;split
    · exact p i (by assumption)
    exact le_rfl
  · simpa [←Finset.sum_filter] using b
  simp only [ite_smul,zero_smul,←Finset.sum_filter,Finset.filter_mem_eq_inter,Finset.univ_inter]
  exact v

lemma lift (ph : 0<h) {l : ℝ} (g : Z-l • W ∈ aperture a h l D) :
    Z∈polygon a h W D := by
  obtain ⟨t,t0,tl,u⟩ := g
  let Q := Z-l • W-t • D
  have y : 0≤Q.2 ∧ a*Q.2≤h*Q.1 ∧ h*Q.1+(1-a)*Q.2≤h*(1-l) := u
  let w : Vertex → ℝ := ![(h*(1-l)-h*Q.1-(1-a)*Q.2)/h,(h*Q.1-a*Q.2)/h,Q.2/h,l-t,t]
  have nn : ∀ i∈Finset.univ,0≤w i := by
    intro i _
    fin_cases i
    · exact div_nonneg (by linarith only [y]) ph.le
    · exact div_nonneg (sub_nonneg.mpr y.2.1) ph.le
    · exact div_nonneg y.1 ph.le
    · exact sub_nonneg.mpr tl
    exact t0
  have s : ∑ i,w i=1 := by simp [w,Fin.sum_univ_five];field_simp;ring
  have e : ∑ i,w i • vertices a h W D i=Z := by
    ext <;> simp [w,vertices,Q,Fin.sum_univ_five] <;> field_simp <;> ring
  rw [←e]
  exact (convex_convexHull ℝ _).sum_mem nn s
    (fun i _ => subset_convexHull ℝ _ (Set.mem_range_self i))

theorem union (ph : 0<h) :
    Z∈polygon a h W D ↔ ∃ l : ℝ, 0≤l ∧ l≤1 ∧ Z-l • W∈aperture a h l D := by
  constructor
  · intro g
    obtain ⟨w,p,s,rfl⟩ := weights g
    rw [Fin.sum_univ_five] at s
    refine ⟨w 3+w 4,add_nonneg (p 3) (p 4),by linarith only [s,p 0,p 1,p 2],w 4,
      p 4,le_add_of_nonneg_left (p 3),?_⟩
    simp [Fin.sum_univ_five,vertices]
    split_ands <;> linarith only [congrArg (fun x => h*x) s,mul_nonneg ph.le (p 0),
      mul_nonneg ph.le (p 1),mul_nonneg ph.le (p 2)]
  rintro ⟨l,_,_,g⟩
  exact lift ph g
#print axioms union
end Five.Stack23
