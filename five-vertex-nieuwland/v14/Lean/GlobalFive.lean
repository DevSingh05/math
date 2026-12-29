import CapFamily
import SharpGrid
import HardCases
import SlantNear
import WeightMetric

/-!
Global results for five vertices. The sharp identification remains open.
This file contains no hypothesis asserting a cover of the unseen region.
-/
noncomputable section
namespace Passage5.Global
open Tetra FourVertex Five Five.Meter Five.Cells
open Nieuwland.Other.LowestNuTriangularBipyramid
set_option maxHeartbeats 2500000
set_option maxRecDepth 14000

def universalNumbers := {s : ℝ | ∀ P : Solid, Full P → s ≤ number (hull P)}

/-- The best universal lower bound really occurs at a genuine five-corner
solid. It is also optimal when redundant points are allowed. -/
theorem optimal_attained :
    ∃ (m : ℝ) (P : Solid), 1 < m ∧ m ≤ 2*Real.sqrt 3-Real.sqrt 6 ∧
    Full P ∧ Extreme P ∧ number (hull P) = m ∧ IsGreatest universalNumbers m := by
  obtain ⟨m,l,u,⟨P,h,p,w⟩,k⟩ := Bump.minimum_exists
  refine ⟨m,P,l,u,h,p,w,?_,?_⟩
  · intro Q f
    by_contra! bad
    have g := TightBox.extreme_below f (bad.trans_le u)
    exact not_lt_of_ge (k ⟨Q,f,g,rfl⟩) bad
  · intro v hv
    exact (hv P h).trans_eq w

/-- The exact fixed-solid comparison in the original definitions. -/
theorem compare :
    (∀ Q : Nieuwland.Polyhedron, Label.Eligible Q → polyhedron.nieuwland ≤ Q.nieuwland) ↔
    ∀ n : ℕ, 0 < n → ∀ q, inGrid n q → Extreme (geom (grid n q)) →
      polyhedron.nieuwland ≤ number (hull (geom (grid n q))) := original_sharp_grid

/-- Further conditions on any exception to the proposed contact value. -/
def Outstanding (P : Solid) : Prop :=
  Residual P ∧
  (∀ x y h : ℝ, 0 < h → ¬ Copy P (Slant.cube x y h)) ∧
  (∀ X : Eight.Coord, ‖X‖ ≤ 0.0006 → ¬ Copy P (Eight.shape theta X)) ∧
  (∀ Q : Solid, Copy P Q → ¬ WeightMetric.NearShape Q theta) ∧
  (∀ Q : Solid, Copy P Q → body Sanity.regular ⊆ hull Q → ¬ hull Q ⊆ hull Bump.body5)

theorem extra {P : Solid} (f : Full P) (bad : number (hull P) < Origin.scale) :
    Outstanding P := by
  have lt {Q : Solid} (e : Copy P Q) := (equal_of_copy e).trans_lt bad
  have bound := below_cutoff.trans cutoff_lt
  refine ⟨survives f bad,?_,?_,?_,?_⟩
  · intro x y h p k
    exact not_lt_of_ge (Slant.all_square x y h p).1 ((lt k).trans bound)
  · intro X p k
    have a : Origin.scale ≤ Origin.scale + ‖X‖ / 100000 := le_add_of_nonneg_right (by positivity)
    exact not_lt_of_ge (a.trans (expanded_gain X p)) (lt k)
  · intro Q k j
    exact not_lt_of_ge (distance_expanded Q j).1 (lt k)
  · intro Q k j g
    have h : 1.00723 < goal := by linarith only [PassageFive.gap]
    exact not_lt_of_ge ((Bump.plateau j g).symm.le) (((lt k).trans bound).trans h)

/-- The unverified part of the sharp lower bound is isolated explicitly.
The right side ranges over a subset of the normalized eight-coordinate chart. -/
theorem remainder :
    Target ↔ ∀ x : Five.Cells.E, Strict x → Generic x → Outstanding (geom x) →
      Origin.scale ≤ number (hull (geom x)) := by
  constructor
  · intro h x _ g _
    exact target_iff_all.mp h _ (genuine g)
  · intro h
    apply target_iff_all.mpr
    intro P f
    by_contra! bad
    have a : Origin.scale ≤ 1.0073 := (below_cutoff.trans (cutoff_lt.trans (by norm_num))).le
    obtain ⟨x,g,t,b⟩ := interior_bad a f bad
    exact not_lt_of_ge (h x t g (extra (genuine g) b)) b

#print axioms optimal_attained
#print axioms compare
#print axioms remainder
#print axioms Bump.plateau
#print axioms Bump.exact_family
#print axioms Slant.all_square
#print axioms expanded_gain
#print axioms metric_expanded
#print axioms positive_block
#print axioms original_sharp_blocks
#print axioms Five.Hard.passed
end Passage5.Global
