import Audit
import Hervay

/-!
The four-vertex minimum in matrix coordinates.

For the definitions and target see Bence Hervay, First Hypernopert, smallest
canonical Nopert, etc., sections Definitions and The lowest Nieuwland numbers
with 4, 5, and 6 vertices.  Also see the public repository
bence-hervay/nopert-nieuwland-lean at 6e5b9fbf5f24845b10e50ae981332e99f04acc06,
Definitions/Polyhedra.lean and Definitions/Rupertness.lean.

The local predicates expand finite hulls, the scaled vertex set, both
rotation matrices, the two-coordinate projection, the translation and
strict containment. No theorem or definition from the external project
is imported. The final declaration has no additional hypotheses.
-/
noncomputable section
namespace FourVertices
open Tetra Module Real
abbrev Point := Fin 3 → ℝ

theorem label {S : Finset Point} (hc : S.card = 4)
    (hd : (interior (convexHull ℝ (S : Set Point))).Nonempty) :
    ∃ P : Fin 4 → Space, AffineIndependent ℝ P ∧
      Set.range (fun i => (P i).ofLp) = (S : Set Point) := by
  let e := (Finset.equivFinOfCardEq hc).symm
  let q : Fin 4 → Point := fun i => (e i).val
  have he : Set.range q = (S : Set Point) := by
    apply (Set.range_eq_iff q _).mpr
    refine ⟨fun i => (e i).property, ?_⟩
    intro x hx
    obtain ⟨i,hi⟩ := e.surjective ⟨x,hx⟩
    exact ⟨i, congrArg Subtype.val hi⟩
  have ht := interior_convexHull_nonempty_iff_affineSpan_eq_top.mp hd
  have hv := AffineSubspace.vectorSpan_eq_top_of_affineSpan_eq_top ℝ Point Point ht
  have ind : AffineIndependent ℝ q := by
    rw [affineIndependent_iff_finrank_vectorSpan_eq ℝ q (n:=3) (by decide)]
    rw [he, hv, finrank_top, finrank_pi]
    decide
  let f := (EuclideanSpace.equiv (Fin 3) ℝ).symm
  refine ⟨f ∘ q,ind.map' f.toLinearEquiv.toAffineMap f.injective,?_⟩
  exact he

theorem exact_radical : √(18-12*√2) = 2*√3 - √6 := by
  rw [← Tetra.goal_square, Real.sqrt_sq (le_trans zero_le_one target_positive.le)]
  rfl

#print axioms label
#print axioms exact_radical
open Classical in
def points (P : Fin 4 → Space) : Finset Point :=
  Finset.univ.image (fun i => (P i).ofLp)

theorem points_eq (P : Fin 4 → Space) :
    (points P : Set Point) = Set.range (fun i => (P i).ofLp) := by
  classical
  simp [points]

theorem suitable {P : Fin 4 → Space} (hp : AffineIndependent ℝ P) :
    (points P).card = 4 ∧
      (interior (convexHull ℝ (points P : Set Point))).Nonempty := by
  classical
  have hi : Function.Injective (fun i => (P i).ofLp) :=
    (EuclideanSpace.equiv (Fin 3) ℝ).injective.comp hp.injective
  constructor
  · rw [points, Finset.card_image_of_injective _ hi, Finset.card_univ]
    decide
  · rw [interior_convexHull_nonempty_iff_affineSpan_eq_top, points_eq]
    let f := EuclideanSpace.equiv (Fin 3) ℝ
    have hind : AffineIndependent ℝ (fun i => (P i).ofLp) :=
      hp.map' f.toLinearEquiv.toAffineMap f.injective
    apply hind.affineSpan_eq_top_iff_card_eq_finrank_add_one.mpr
    rw [finrank_pi]
    decide

def equilateral (S : Finset Point) : Prop :=
  ∀ a ∈ S, ∀ b ∈ S, ∀ c ∈ S, ∀ d ∈ S, a ≠ b → c ≠ d →
    (∑ k, (a k - b k)^2) = ∑ k, (c k - d k)^2

theorem regular_iff {P : Fin 4 → Space} (hp : AffineIndependent ℝ P) :
    equilateral (points P) ↔
      ∀ i j k l, i ≠ j → k ≠ l → dist (P i) (P j) = dist (P k) (P l) := by
  have hi : Function.Injective (fun i => (P i).ofLp) :=
    (EuclideanSpace.equiv (Fin 3) ℝ).injective.comp hp.injective
  have dist_sq (i j : Fin 4) : (∑ k, (P i k - P j k)^2) = dist (P i) (P j)^2 := by
    simp only [EuclideanSpace.dist_sq_eq,Real.dist_eq,sq_abs]
  unfold equilateral
  simp only [← Finset.mem_coe, points_eq, Set.forall_mem_range]
  constructor
  · intro h i j k l a b
    have t := h i j k l (hi.ne a) (hi.ne b)
    rw [dist_sq,dist_sq] at t
    exact (sq_eq_sq₀ dist_nonneg dist_nonneg).mp t
  · intro h i j k l a b
    rw [dist_sq,dist_sq,h i j k l (fun e => a (by rw [e])) (fun e => b (by rw [e]))]

/-- Transport a labelled result to exactly four full-dimensional vertices.
The only input is the chosen coordinate implementation of the scale set. -/
theorem transfer (f : Finset Point → ℝ)
    (link : ∀ P : Fin 4 → Space, AffineIndependent ℝ P → f (points P) = Tetra.nieuwland P) :
    IsLeast {r : ℝ | ∃ S : Finset Point, S.card = 4 ∧
      (interior (convexHull ℝ (S : Set Point))).Nonempty ∧ f S = r} (√(18-12*√2)) ∧
    (∀ S : Finset Point, S.card = 4 →
      (interior (convexHull ℝ (S : Set Point))).Nonempty →
      (f S = √(18-12*√2) ↔ equilateral S)) := by
  rw [exact_radical]
  have base := suitable Sanity.regular_independent
  constructor
  · refine ⟨⟨points Sanity.regular,base.1,base.2,
      (link _ Sanity.regular_independent).trans minimum_attained⟩,?_⟩
    rintro r ⟨S,hc,hd,rfl⟩
    obtain ⟨P,hp,hq⟩ := label hc hd
    have hS : points P = S := Finset.coe_injective ((points_eq P).trans hq)
    rw [← hS, link P hp]
    exact tetrahedron_conjecture P hp
  · intro S hc hd
    obtain ⟨P,hp,hq⟩ := label hc hd
    have hS : points P = S := Finset.coe_injective ((points_eq P).trans hq)
    rw [← hS, link P hp, regular_iff hp]
    exact (IndependentCheck.audit P hp).2

#print axioms transfer
open Matrix FourVertex

abbrev Mat := Matrix (Fin 3) (Fin 3) ℝ
abbrev Flat := Fin 2 → ℝ

def projection (p : Point) : Flat := ![p 0,p 1]

/-- Matrix formulation using rotations of the scaled plug and the host.
Compare B. Hervay, nopert-nieuwland-lean, Definitions/Polyhedra.lean
and Definitions/Rupertness.lean, revision 6e5b9fbf. -/
def fitsThrough (plug hole : Finset Point) : Prop :=
  ∃ U ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ,
  ∃ V ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ, ∃ t : Flat,
    {projection (U *ᵥ p) + t | p ∈ convexHull ℝ (plug : Set Point)}
      ⊆ interior {projection (V *ᵥ p) | p ∈ convexHull ℝ (hole : Set Point)}

open Classical in
def scale (S : Finset Point) (s : ℝ) := S.image (s • ·)

def matrixNumber (S : Finset Point) : ℝ := sSup {s : ℝ | 0 < s ∧ fitsThrough (scale S s) S}

theorem transpose_adjoint (U : Mat) :
    Uᵀ.toEuclideanLin = LinearMap.adjoint U.toEuclideanLin := by
  rw [← Matrix.toEuclideanLin_conjTranspose_eq_adjoint,
      Matrix.conjTranspose_eq_transpose_of_trivial]

theorem rotation_of_matrix (U : Mat) (h : U ∈ specialOrthogonalGroup (Fin 3) ℝ) :
    ∃ R : Rotation, LinearMap.det R.toLinearMap = 1 ∧ R.toLinearMap = U.toEuclideanLin := by
  obtain ⟨unit,det⟩ := mem_specialOrthogonalGroup_iff.mp h
  have orth := (mem_orthogonalGroup_iff' _ _).mp unit
  have adj : (LinearMap.adjoint U.toEuclideanLin).comp U.toEuclideanLin = LinearMap.id := by
    rw [← transpose_adjoint]
    unfold Matrix.toEuclideanLin
    rw [← Matrix.toLpLin_mul_same, orth, Matrix.toLpLin_one]
  have isometric (x : Space) : ‖U.toEuclideanLin x‖ = ‖x‖ := by
    apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    rw [← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq,
        ← LinearMap.adjoint_inner_left, ← LinearMap.comp_apply, adj, LinearMap.id_apply]
  let L : Space →ₗᵢ[ℝ] Space := ⟨U.toEuclideanLin,isometric⟩
  refine ⟨L.toLinearIsometryEquiv rfl,?_,rfl⟩
  exact (LinearMap.det_toLpLin 2 U).trans det

theorem matrix_of_rotation (R : Rotation) (det : LinearMap.det R.toLinearMap = 1) :
    ∃ U ∈ specialOrthogonalGroup (Fin 3) ℝ, R.toLinearMap = U.toEuclideanLin := by
  obtain ⟨U,hU⟩ := (Matrix.toEuclideanLin (n:=Fin 3) (m:=Fin 3) (𝕜:=ℝ)).surjective R.toLinearMap
  refine ⟨U,mem_specialOrthogonalGroup_iff.mpr ⟨?_,?_⟩,hU.symm⟩
  · apply (mem_orthogonalGroup_iff' _ _).mpr
    apply (Matrix.toLpLin 2 2).injective
    rw [Matrix.toLpLin_mul_same,Matrix.toLpLin_one]
    change Uᵀ.toEuclideanLin.comp U.toEuclideanLin = _
    rw [transpose_adjoint,hU]
    apply LinearMap.ext
    intro x
    apply ext_inner_right ℝ
    intro y
    rw [LinearMap.comp_apply,LinearMap.adjoint_inner_left]
    exact R.inner_map_map x y
  · rw [← LinearMap.det_toLpLin 2 U]
    change LinearMap.det U.toEuclideanLin = _
    rw [hU,det]

def hp : Flat ≃ₜ Plane := Homeomorph.finTwoArrow
def wrap : Point ≃L[ℝ] Space := (EuclideanSpace.equiv (Fin 3) ℝ).symm

theorem pair_shadow {U : Mat} {R : Rotation} (h : R.toLinearMap = U.toEuclideanLin) (p : Point) :
    hp (projection (U *ᵥ p)) = xy (R (wrap p)) := by
  change _ = xy (R.toLinearMap (wrap p))
  rw [h]
  rfl

theorem pair_hull (P : Fin 4 → Space) :
    wrap '' convexHull ℝ (points P : Set Point) = body P := by
  rw [points_eq]
  change wrap.toLinearMap '' _ = _
  rw [LinearMap.image_convexHull, ← Set.range_comp]
  rfl

theorem scale_eq (S : Finset Point) (s : ℝ) :
    convexHull ℝ (scale S s : Set Point) =
      (fun p => s • p) '' convexHull ℝ (S : Set Point) := by
  classical
  rw [scale, Finset.coe_image,Set.image_smul,convexHull_smul,Set.image_smul]

theorem host_image (P : Fin 4 → Space) (U : Mat) (R : Rotation)
    (h : R.toLinearMap = U.toEuclideanLin) :
    hp '' {projection (U *ᵥ p) | p ∈ convexHull ℝ (points P : Set Point)}
      = (fun x => xy (R x)) '' body P := by
  change hp '' ((fun p => projection (U *ᵥ p)) '' _) = _
  rw [← pair_hull,Set.image_image,Set.image_image]
  simp only [pair_shadow h]

theorem plug_image (P : Fin 4 → Space) (s : ℝ) (U : Mat) (R : Rotation)
    (h : R.toLinearMap = U.toEuclideanLin) (t : Flat) :
    hp '' {projection (U *ᵥ p) + t | p ∈ convexHull ℝ (scale (points P) s : Set Point)}
      = (fun x => s • xy (R x) + hp t) '' body P := by
  change hp '' ((fun p => projection (U *ᵥ p) + t) '' _) = _
  rw [scale_eq,← pair_hull,Set.image_image,Set.image_image,Set.image_image]
  congr 1
  funext p
  have add (a b : Flat) : hp (a + b) = hp a + hp b := rfl
  rw [add,pair_shadow h,map_smul,map_smul]
  rfl

theorem scale_set (P : Fin 4 → Space) (s : ℝ) :
    (0 < s ∧ fitsThrough (scale (points P) s) (points P)) ↔ PassageAt P s := by
  rw [← FourVertex.passes_iff]
  constructor
  · rintro ⟨hs,U,hU,V,hV,t,h⟩
    obtain ⟨R,hr,ur⟩ := rotation_of_matrix U hU
    obtain ⟨G,hg,vg⟩ := rotation_of_matrix V hV
    refine ⟨hs,G,R,hp t,hg,hr,?_⟩
    have hh := Set.image_mono (f:=hp) h
    rw [Homeomorph.image_interior,host_image P V G vg,plug_image P s U R ur] at hh
    exact hh
  · rintro ⟨hs,G,R,t,hg,hr,h⟩
    obtain ⟨U,hU,ur⟩ := matrix_of_rotation R hr
    obtain ⟨V,hV,vg⟩ := matrix_of_rotation G hg
    refine ⟨hs,U,hU,V,hV,hp.symm t,?_⟩
    apply (Set.image_subset_image_iff hp.injective).mp
    rw [Homeomorph.image_interior,host_image P V G vg,plug_image P s U R ur,
      hp.apply_symm_apply]
    exact h

theorem number_eq (P : Fin 4 → Space) :
    matrixNumber (points P) = Tetra.nieuwland P := by
  unfold matrixNumber Tetra.nieuwland
  simp_rw [scale_set]

/-- Full-dimensional four-element sets, coordinate matrices, strict inclusion
and the positive square-root constant of the numerical conjecture. -/
theorem matrix_minimum :
    IsLeast {r : ℝ | ∃ S : Finset Point, S.card = 4 ∧
      (interior (convexHull ℝ (S : Set Point))).Nonempty ∧ matrixNumber S = r}
      (√(18-12*√2)) ∧
    (∀ S : Finset Point, S.card = 4 →
      (interior (convexHull ℝ (S : Set Point))).Nonempty →
      (matrixNumber S = √(18-12*√2) ↔ equilateral S)) :=
  transfer matrixNumber (fun P _ => number_eq P)

#print axioms scale_set
#print axioms number_eq
#print axioms matrix_minimum

end FourVertices
