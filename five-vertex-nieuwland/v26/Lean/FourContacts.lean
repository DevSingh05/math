import Vertex13
/-! Eliminate all four planar similarity parameters by solving
four-by-four linear systems on active rows. -/
noncomputable section
namespace Five.Vertex13
open Module Matrix
set_option maxHeartbeats 4200000
set_option maxRecDepth 22000

def act (a : Vec) : Line where
  toFun v := dotProduct a v
  map_add' x y := dotProduct_add a x y
  map_smul' c x := by simp [dotProduct_smul]

variable {ι : Type} (A : ι → Vec) (b : ι → ℝ)
def mat (j : D → ι) : Matrix D D ℝ := Matrix.of (A ∘ j)
def solve (j : D → ι) := (mat A j)⁻¹.mulVec (b ∘ j)
def accept (j : D → ι) : Prop :=
  (mat A j).det ≠ 0 ∧ room (act ∘ A) b (solve A b j)

theorem found [Fintype ι] (bound : bounded (act ∘ A)) {z : Vec}
    (h : room (act ∘ A) b z) :
    ∃ j : D → ι, accept A b j ∧ sqr z ≤ sqr (solve A b j) := by
  obtain ⟨w,f,g,r⟩ := extreme _ _ bound h
  obtain ⟨j,p,a⟩ := pick _ r 4 ⊤ (by simp [Vec,D])
  have e : (mat A j).mulVec w = b ∘ j := funext fun i => p i
  have inj : Function.Injective (mat A j).mulVec := by
    intro x y hxy
    apply sub_eq_zero.mp
    apply a (x-y) (Submodule.mem_top)
    intro i
    rw [map_sub]
    exact sub_eq_zero.mpr (congrFun hxy i)
  have inv := Matrix.mulVec_injective_iff_isUnit.mp inj
  have t : solve A b j = w := by
    unfold solve
    rw [←e,Matrix.mulVec_mulVec,Matrix.nonsing_inv_mul _ ((Matrix.isUnit_iff_isUnit_det _).mp inv),
      Matrix.one_mulVec]
  exact ⟨j,⟨((Matrix.isUnit_iff_isUnit_det _).mp inv).ne_zero,by rw [t];exact f⟩,by rwa [t]⟩

theorem finite_iff [Fintype ι] (bound : bounded (act ∘ A)) (k : ℝ) :
    (∃ z, room (act ∘ A) b z ∧ k ≤ sqr z) ↔
    ∃ j : D → ι, accept A b j ∧ k ≤ sqr (solve A b j) := by
  constructor
  · rintro ⟨z,h,r⟩
    obtain ⟨j,t,u⟩ := found A b bound h
    exact ⟨j,t,r.trans u⟩
  rintro ⟨j,a,u⟩
  exact ⟨_,a.2,u⟩

theorem max_exists [Fintype ι] (bound : bounded (act ∘ A)) {z : Vec}
    (h : room (act ∘ A) b z) :
    ∃ j, accept A b j ∧ ∀ v, room (act ∘ A) b v → sqr v ≤ sqr (solve A b j) := by
  classical
  obtain ⟨j,t,_⟩ := found A b bound h
  let T := Finset.univ.filter (accept A b)
  have n : T.Nonempty := ⟨j,Finset.mem_filter.mpr ⟨Finset.mem_univ _,t⟩⟩
  obtain ⟨u,c,r⟩ := Finset.exists_max_image T (fun k => sqr (solve A b k)) n
  refine ⟨u,(Finset.mem_filter.mp c).2,?_⟩
  intro v k
  obtain ⟨l,e,d⟩ := found A b bound k
  exact d.trans (r _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _,e⟩))

#print axioms found
#print axioms finite_iff
#print axioms max_exists
end Five.Vertex13
