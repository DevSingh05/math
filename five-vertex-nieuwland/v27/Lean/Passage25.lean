import BufferedExtreme
/-! The new box is available with any labeling. No disjointness
from previous covers is required or assumed. -/
noncomputable section
namespace Five.Passage25
open Tetra FourVertex Real Oblique14
set_option maxHeartbeats 4200000
set_option maxRecDepth 32000

def covered (P : Solid) :=
  ∃ σ : Equiv.Perm Vertex, Halo.neighborhood (Halo.center BufferedRecord.q) (P ∘ σ) (3/100000)

theorem gain {P : Solid} (g : covered P) :
    Origin.scale < number (hull P) := by
  obtain ⟨σ,h⟩ := g
  have l := (BufferedRecord.whole h).2.2.1
  rw [Meter.reindex] at l
  linarith only [l,Origin.scale_interval.2]

structure Remaining (i : Orbit16.Index) (a h x y u p q v : ℝ) : Prop where
  prior : Passage24.Remaining i a h x y u p q v
  missed : ¬ covered (family a h x y u p q v)

theorem failure : ¬ Passage5.Target ↔ ∃ i a h x y u p q v,
    Remaining i a h x y u p q v ∧ ¬Planes24.solution (family a h x y u p q v) Origin.scale := by
  rw [Passage24.failure]
  constructor
  · rintro ⟨i,a,h,x,y,u,p,q,v,g,k⟩
    have f := Passage23.full g.prior.prior
    exact ⟨_,_,_,_,_,_,_,_,_,⟨g,fun j => k ((Planes24.at_least f Passage20.pos).mp
      (gain j).le)⟩,k⟩
  rintro ⟨i,a,h,x,y,u,p,q,v,g,k⟩
  exact ⟨_,_,_,_,_,_,_,_,_,g.prior,k⟩

theorem target_iff : Passage5.Target ↔ ∀ i a h x y u p q v,
    Remaining i a h x y u p q v → Planes24.solution (family a h x y u p q v) Origin.scale := by
  rw [←not_iff_not,failure];push Not;rfl

theorem sufficient (g : ∀ i a h x y u p q v, Remaining i a h x y u p q v →
    Planes24.solution (family a h x y u p q v) Origin.scale) :
    ∀ Q : Nieuwland.Polyhedron, Five.Label.Eligible Q → Origin.scale ≤ Q.nieuwland :=
  target_iff.mpr g

theorem original_iff
    (upper : Nieuwland.Other.LowestNuTriangularBipyramid.polyhedron.nieuwland ≤ Origin.scale) :
    Passage5.OriginalClaim ↔ ∀ i a h x y u p q v,
    Remaining i a h x y u p q v → Planes24.solution (family a h x y u p q v) Origin.scale :=
  (Passage5.identifies_target upper).trans target_iff
#print axioms BufferedRecord.whole
#print axioms BufferedRecord.blocked
#print axioms StableWeights.certify
#print axioms gain
#print axioms failure
#print axioms original_iff
#print axioms target_iff
#print axioms sufficient
#print axioms Strong13.all_five
end Five.Passage25
