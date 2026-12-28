import TightReductionWaist
import TiltGain

/-! An explicit enlargement valid with strict clearance, independent of shape. -/
noncomputable section
namespace Five.Sharper
open Tetra FourVertex Meter Five.Tilt
set_option maxHeartbeats 2300000
set_option maxRecDepth 15000
set_option exponentiation.threshold 9000

theorem bound_small : target < 1.0073 := by norm_num [target]
attribute [local irreducible] target

theorem uniform (P : Solid) (h : Full P) : target < number (hull P) := by
  rcases lt_or_ge (number (hull P)) 1.0073 with lo|hi
  · obtain ⟨Q,A,c,g,f,k,s⟩ := Thick.prepare h lo
    exact (gain_strict Q A c g f s).trans_eq k
  · exact bound_small.trans_le hi

theorem explicit_pass (P : Solid) (h : Full P) : passes (hull P) target :=
  Five.Uniform.passes_below h (zero_lt_one.trans Five.Tilt.numeric) (uniform P h)

theorem strict_minimum {v : ℝ}
    (best : IsGreatest Passage5.Global.universalNumbers v) : target < v := by
  obtain ⟨m,P,_,_,hp,_,e,w⟩ := Passage5.Global.optimal_attained
  exact (uniform P hp).trans_eq (e.trans (w.unique best))

theorem matrix_pass (P : Nieuwland.Polyhedron) (h : Label.Eligible P) :
    (P.smul target).FitsThrough P := by
  have f : Full (fun i => FourVertices.wrap
      (((Finset.equivFinOfCardEq h.1).symm i).val)) := by
    let e := (Finset.equivFinOfCardEq h.1).symm
    let q : Vertex → FourVertices.Point := fun i => (e i).val
    have u : Set.range q = (P.vertices : Set FourVertices.Point) := by
      apply (Set.range_eq_iff q _).mpr
      refine ⟨fun i => (e i).property,?_⟩
      intro x hx
      obtain ⟨i,eq⟩ := e.surjective ⟨x,hx⟩
      exact ⟨i,congrArg Subtype.val eq⟩
    have f : (interior (FourVertices.wrap.toHomeomorph '' P.hull)).Nonempty := by
      rw [←Homeomorph.image_interior]
      exact h.2.image _
    change (interior (FourVertices.wrap.toLinearMap '' convexHull ℝ _)).Nonempty at f
    rw [LinearMap.image_convexHull,←u,←Set.range_comp] at f
    exact f
  have a := explicit_pass _ f
  apply ((Label.toSet P.vertices target).mpr ?_).2
  let e := (Finset.equivFinOfCardEq h.1).symm
  have eq : Set.range (fun i => FourVertices.wrap (e i).val) =
      FourVertices.wrap '' (P.vertices : Set FourVertices.Point) := by
    ext x
    constructor
    · rintro ⟨i,rfl⟩; exact ⟨_,(e i).property,rfl⟩
    · rintro ⟨y,hy,rfl⟩
      obtain ⟨i,g⟩ := e.surjective ⟨y,hy⟩
      exact ⟨i,by dsimp only;rw [g]⟩
  rw [Label.cloud]
  change passes (FourVertices.wrap.toLinearMap '' convexHull ℝ _) _
  rw [LinearMap.image_convexHull]
  change passes (convexHull ℝ (FourVertices.wrap '' (P.vertices : Set FourVertices.Point))) target
  rw [←eq];exact a


/-- The full matrix statement in Hervay’s definition, with no geometric
hypotheses beyond five points and a full-dimensional hull. -/
theorem all_five (P : Nieuwland.Polyhedron) (n : P.vertices.card = 5)
    (dim : (interior P.hull).Nonempty) :
    1 + 1/10^105 < P.nieuwland ∧ (P.smul (1 + 1/10^105)).FitsThrough P := by
  have h : Label.Eligible P := ⟨n,dim⟩
  obtain ⟨Q,f,_,e⟩ := Label.present P h
  have a : target < P.nieuwland := (uniform Q f).trans_eq e.symm
  have t : target < P.nieuwland ∧ (P.smul target).FitsThrough P := ⟨a,matrix_pass P h⟩
  unfold target at t
  exact t

#print axioms uniform
#print axioms explicit_pass
#print axioms strict_minimum
#print axioms all_five
end Five.Sharper
