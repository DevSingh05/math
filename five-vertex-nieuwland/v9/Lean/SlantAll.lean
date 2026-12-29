import SlantSplit
import SlantVerified

/-! A uniform rational passage scale for the square-base pyramid with
arbitrary horizontal apex coordinates and any nonzero positive altitude. -/
noncomputable section
namespace Five.Slant
open Tetra Tetra.Expansion FourVertex Roof
open scoped RealInnerProductSpace
set_option maxHeartbeats 5000000

theorem exterior (x y h : ℝ) (ph : 0 < h) (py : 0 ≤ y)
    (px : 1 ≤ x) (bounded : x^2+y^2+h^2 ≤ 256) : Witness (cube x y h) s := by
  obtain ⟨w,hw,hp⟩ := Mosaic.initial x y h px py ph bounded
  exact Mosaic.sound _ (by decide : (0:Int)<1) hw hp Mosaic.replay

theorem ordered (x y h : ℝ) (ph : 0 < h) (py : 0 ≤ y) (ord : y ≤ x) :
    Witness (cube x y h) s := by
  rcases le_total x 1 with a|a
  · exact inside x y h ph py ord a
  rcases le_total (x^2+y^2+h^2) 256 with b|b
  · exact exterior x y h ph py a b
  exact far x y h ph py ord b

theorem transport {P Q : Solid} (f : Space → Space) (σ : Vertex → Vertex)
    (inv : ∀ i, σ (σ i) = i)
    (unit : ∀ a b, ⟪f a,f b⟫=⟪a,b⟫)
    (map : ∀ i, P i = f (Q (σ i)))
    (h : Witness Q s) : Witness P s := by
  obtain ⟨a,b,c,d,t,ab,cd,fit⟩ := h
  have act (i : Vertex) (a b : Space) :
      shot (f a) (f b) (P i) = shot a b (Q (σ i)) := by
    rw [map];simp only [shot,unit]
  have sub : panel Q a b ⊆ panel P (f a) (f b) := by
    apply convexHull_mono
    rintro _ ⟨i,rfl⟩
    exact ⟨σ i,by dsimp only;rw [act,inv]⟩
  refine ⟨f a,f b,f c,f d,t,?_,?_,?_⟩
  · simpa only [Ortho2,unit] using ab
  · simpa only [Ortho2,unit] using cd
  intro i
  rw [act]
  exact sub (fit _)

theorem swap {x y h : ℝ} (g : Witness (cube y x h) s) : Witness (cube x y h) s := by
  let f : Space → Space := fun p => !₂[p 1,p 0,p 2]
  let σ : Vertex → Vertex := ![0,3,2,1,4]
  refine transport f σ ?_ ?_ ?_ g
  · intro i; fin_cases i <;> simp [σ]
  · intro a b
    simp [f,dotProduct,EuclideanSpace.inner_eq_star_dotProduct,Fin.sum_univ_three]
    ring
  · intro i; fin_cases i <;> simp [σ,f,cube]

theorem flip {x y h : ℝ} (g : Witness (cube (-x) y h) s) : Witness (cube x y h) s := by
  let f : Space → Space := fun p => !₂[-p 0,p 1,p 2]
  let σ : Vertex → Vertex := ![3,2,1,0,4]
  refine transport f σ ?_ ?_ ?_ g
  · intro i; fin_cases i <;> simp [σ]
  · intro a b
    simp [f,dotProduct,EuclideanSpace.inner_eq_star_dotProduct,Fin.sum_univ_three]
  · intro i; fin_cases i <;> simp [σ,f,cube]

theorem any (x y h : ℝ) (ph : 0 < h) : Witness (cube x y h) s := by
  have positive (x y : ℝ) (hx : 0 ≤ x) (hy : 0 ≤ y) : Witness (cube x y h) s := by
    rcases le_total y x with a|a
    · exact ordered x y h ph hy a
    · exact swap (ordered y x h ph hx a)
  have one (x y : ℝ) (hy : 0 ≤ y) : Witness (cube x y h) s := by
    rcases le_total 0 x with a|a
    · exact positive x y a hy
    exact flip (positive (-x) y (neg_nonneg.mpr a) hy)
  rcases le_total 0 y with a|a
  · exact one x y a
  apply swap
  apply flip
  apply swap
  exact one x (-y) (neg_nonneg.mpr a)

/-- Every oblique square-base pyramid in the displayed coordinates. -/
theorem all_square (x y h : ℝ) (ph : 0 < h) :
    1.00723 ≤ number (hull (cube x y h)) ∧
    ∀ t, 0 < t → t < 1.00723 → passes (hull (cube x y h)) t :=
  ⟨lower (cube_full x y ph) ps (any x y h ph),
    strict_of_witness (cube_full x y ph) ps (any x y h ph)⟩

#print axioms exterior
#print axioms all_square
end Five.Slant
