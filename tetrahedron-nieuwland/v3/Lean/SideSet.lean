import Ratio

/-! A second formulation using finite sets, the Euclidean edge lengths
computed from coordinates and the rotation-matrix definition of passage. -/
noncomputable section
namespace FourVertices
open Real Tetra

def sides (S : Finset Point) : Set ℝ :=
  {r | ∃ a ∈ S, ∃ b ∈ S, a ≠ b ∧ √(∑ j, (a j-b j)^2) = r}

theorem sides_eq {P : I → Space} (hp : AffineIndependent ℝ P) :
    sides (points P) = (lengths P : Set ℝ) := by
  have inj : Function.Injective (fun i => (P i).ofLp) :=
    (EuclideanSpace.equiv (Fin 3) ℝ).injective.comp hp.injective
  have edge (i j : I) : √(∑ k, (P i k - P j k)^2) = dist (P i) (P j) := by
    have sq : (∑ k, (P i k-P j k)^2) = dist (P i) (P j)^2 := by
      simp only [EuclideanSpace.dist_sq_eq, Real.dist_eq,sq_abs]
    rw [sq,Real.sqrt_sq dist_nonneg]
  ext r
  constructor
  · rintro ⟨a,h₁,b,h₂,ne,eq⟩
    have ha : a ∈ Set.range (fun i => (P i).ofLp) := by rw [← points_eq];exact h₁
    have hb : b ∈ Set.range (fun i => (P i).ofLp) := by rw [← points_eq];exact h₂
    obtain ⟨i,rfl⟩ := ha
    obtain ⟨j,rfl⟩ := hb
    have neq : i ≠ j := by rintro rfl; exact ne rfl
    exact Finset.mem_image.mpr ⟨(i,j), Finset.mem_filter.mpr ⟨Finset.mem_univ _,neq⟩,
      (edge i j).symm.trans eq⟩
  · intro hr
    obtain ⟨i,j,ne,k⟩ := realized_length (P:=P) hr
    have member (i : I) : (P i).ofLp ∈ (points P : Set Point) := by rw [points_eq];exact ⟨i,rfl⟩
    exact ⟨_,member i,_,member j,inj.ne ne,(edge i j).trans k⟩

theorem sides_bounds {P : I → Space} (ind : AffineIndependent ℝ P) :
    sInf (sides (points P)) = shortest P ∧ sSup (sides (points P)) = longest P := by
  rw [sides_eq ind]
  have one : IsLeast (lengths P : Set ℝ) (shortest P) := by
    obtain ⟨i,j,ne,h⟩ := min_real P
    refine ⟨Finset.mem_image.mpr ⟨(i,j), Finset.mem_filter.mpr ⟨Finset.mem_univ _,ne⟩,h⟩,?_⟩
    intro r hr
    obtain ⟨u,v,d,rfl⟩ := realized_length (P:=P) hr
    exact (lengths_bound (P:=P) d).1
  have two : IsGreatest (lengths P : Set ℝ) (longest P) := by
    obtain ⟨i,j,ne,h⟩ := max_real P
    refine ⟨Finset.mem_image.mpr ⟨(i,j), Finset.mem_filter.mpr ⟨Finset.mem_univ _,ne⟩,h⟩,?_⟩
    intro r hr
    obtain ⟨u,v,d,rfl⟩ := realized_length (P:=P) hr
    exact (lengths_bound (P:=P) d).2
  exact ⟨one.csInf_eq,two.csSup_eq⟩

def coefficients : Set ℝ :=
  {c | ∀ S : Finset Point, S.card = 4 → (interior (convexHull ℝ (S : Set Point))).Nonempty →
    √(18-12*√2) + c*(1-sInf (sides S)/sSup (sides S)) ≤ matrixNumber S}

theorem equivalent : coefficients = admissibleCoefficients := by
  ext c
  constructor
  · intro hc P hp
    have h := hc (points P) (suitable hp).1 (suitable hp).2
    rw [number_eq,exact_radical,(sides_bounds hp).1,(sides_bounds hp).2] at h
    exact h
  · intro hc S card full
    obtain ⟨P,hp,he⟩ := label card full
    have eq : S = points P := Finset.coe_injective (he.symm.trans (points_eq P).symm)
    rw [eq,number_eq,exact_radical,(sides_bounds hp).1,(sides_bounds hp).2]
    exact hc P hp
#print axioms equivalent
end FourVertices
