import Prism26
import Center26
import Dir26Archive
/-! A necessary and sufficient remaining comparison. Each certified
region yields the required bound directly. None of the external
enumerations appears as a hypothesis. -/
noncomputable section
namespace Five.Passage26
open Tetra FourVertex Tetra.Expansion Real Oblique14 Chord15
set_option maxHeartbeats 5000000
set_option maxRecDepth 35000
variable {a h x y u p q v : ℝ}

def covered (a h x y u p q v : ℝ) :=
  (∃ b, Bulk20.contains b a h (p-x) (q-y) (u+v) ∧ Bands26.adaptive b) ∨
  Tube26.Window a h (p-x) (q-y) (u+v) ∨
  Center26.Window a h x y p q ∨
  (Center26.width a h x y p q≤0.00001 ∧ 0.645275≤max u v)

theorem local_gain (m : Cross a h x y u p q v) (c : covered a h x y u p q v) :
    Origin.scale ≤ number (hull (family a h x y u p q v)) := by
  rcases c with ⟨b,j,k⟩|j|j|⟨j,k⟩
  · exact (Grid16.beats.trans (Bands26.lower m j k)).le
  · exact (Prism26.full_box m j).le
  · exact (Center26.all_heights j m.pu m.pv).1.1
  exact (Center26.upper_all m.l m.b j m.pu m.pv k).1

structure Remaining (i : Orbit16.Index) (a h x y u p q v : ℝ) : Prop where
  prior : Passage25.Remaining i a h x y u p q v
  missed : ¬covered a h x y u p q v

theorem failure : ¬ Passage5.Target ↔ ∃ i a h x y u p q v,
    Remaining i a h x y u p q v ∧ ¬Planes24.solution (family a h x y u p q v) Origin.scale := by
  rw [Passage25.failure]
  constructor
  · rintro ⟨i,a,h,x,y,u,p,q,v,g,k⟩
    have c := g.prior.prior.prior.prior.old.prior.prior.prior.domain.cross
    have f := Oblique14.full (a:=a) (x:=x) (y:=y) (p:=p) (q:=q) (v:=v) c.ph c.pu
    exact ⟨_,_,_,_,_,_,_,_,_,⟨g,fun j => k ((Planes24.at_least f Passage20.pos).mp
      (local_gain c j))⟩,k⟩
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
#print axioms Prism26.gap
#print axioms Prism26.regular
#print axioms Prism26.full_box
#print axioms Family26.paths
#print axioms Need26.sharp
#print axioms Need26.change
#print axioms Center26.all_heights
#print axioms Center26.upper_all
#print axioms Dir26Archive.certified
#print axioms local_gain
#print axioms failure
#print axioms original_iff
#print axioms target_iff
#print axioms sufficient
#print axioms Strong13.all_five
end Five.Passage26
