import HoleMass
import RadialBoxUnion
import RadialTube
import Broad8
import EdgeCases

/-! The residual has few lattice points relative to the initial coordinate
box. The initial box includes many tuples ruled out by normalization. -/
namespace Five.Atlas
open Box7 Box7.Pack Cells FourVertex Passage5
set_option maxHeartbeats 3000000
set_option maxRecDepth 25000

noncomputable def kept (T : Plan) : Finset Node := pool (run T outer)

variable (T : Plan)
theorem fraction (bound : 10000*total (run T outer) < 171*volume outer) : 10000*(kept T).card < 171*(nodes outer).card := by
  calc
    _ ≤ 10000*total (run T outer) := Nat.mul_le_mul_left _ (mass (run T outer))
    _ < 171*volume outer := bound
    _ = _ := congrArg (171*·) (volume_eq outer).symm

theorem still_needed (bad : ¬ Sharp) :
    ∃ q ∈ kept T, screenQ N q ∧ order q ∧
    ∃ x : Cells.E, Core x ∧ close x q ∧ ¬rigid (geom x) ∧
      (∀ σ, ¬ RadialBox.test N (singletonBox q) σ) ∧
      (∀ w, ¬ EndView.ok N q R w) ∧
      (∀ f, ¬ Support8.ok N (singletonBox q) R f) ∧
      (∀ c, ¬ CornerHull.ok N (singletonBox q) R c) := by
  obtain ⟨q,k,s,o,x,m,d,z⟩ := need T bad
  have i : InBox q (singletonBox q) := fun _ => ⟨le_rfl,le_rfl⟩
  have no (v : Witness (geom (grid N q)) (R:ℝ)) : False := by
    have l := discard m d v
    exact z ⟨l.le,fun h => (l.not_ge h).elim⟩
  refine ⟨q,k,s,o,x,m,d,z,?_,fun w h => no (EndView.sound h),
    fun f h => no (Support8.sound i h),fun c h => no (CornerHull.sound i h)⟩
  intro σ h
  exact z (strong (spins:=[]) m d (.inl ⟨σ,h⟩))

/-- These alternatives suffice on the unverified part. No assertion
that all retained tuples meet them is made. -/
def doneAt (q : Node) : Prop :=
  (∃ σ, RadialBox.test N (singletonBox q) σ) ∨
  (∃ w, EndView.ok N q R w) ∨
  (∃ f, Support8.ok N (singletonBox q) R f) ∨
  (∃ c, CornerHull.ok N (singletonBox q) R c)

theorem finish (h : ∀ q ∈ kept T, screenQ N q → order q → doneAt q) : Sharp := by
  by_contra bad
  obtain ⟨q,k,s,o,_,_,_,_,a,b,c,d⟩ := still_needed T bad
  rcases h q k s o with ⟨j,p⟩ | ⟨j,p⟩ | ⟨j,p⟩ | ⟨j,p⟩
  · exact a j p
  · exact b j p
  · exact c j p
  · exact d j p

#print axioms fraction
#print axioms still_needed
#print axioms finish
end Five.Atlas
