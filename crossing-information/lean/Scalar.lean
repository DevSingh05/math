import Reindex
import Interpolation

open MeasureTheory Set Tidal
open Split

theorem scalar_separation :
    ∃ X : Set Record, IsCompact X ∧ ∀ A : ℝ, 0 < A →
      (∃ D : Record → Record, Measurable D ∧
        ∀ x ∈ X, ∀ᵐ z ∂standard, D (A • x + z) = A • x) ∧
      ((∃ D : Record → Record, Measurable D ∧
        ∀ᵐ z ∂standard, ∀ x ∈ X, D (A • x + z) = A • x) ↔ 1 < A) := by
  obtain ⟨X,hX,ha⟩ := compact_separation
  refine ⟨reindex '' X,hX.image reindex.continuous,?_⟩
  intro A hA
  obtain ⟨⟨D,hD,hd⟩,ht⟩ := ha A hA
  constructor
  · refine ⟨reindex ∘ D ∘ reindex.symm,
      reindex.measurable.comp (hD.comp reindex.symm.measurable),?_⟩
    rintro _ ⟨x,hx,rfl⟩
    apply reindex_ae_iff.mpr
    filter_upwards [hd (A • x) ⟨x,hx,rfl⟩] with z hz
    simp only [Function.comp_apply, ← reindex_smul, ← reindex_add, reindex.symm_apply_apply,hz]
  constructor
  · rintro ⟨E,hE,he⟩
    apply ht.mp
    refine ⟨reindex.symm ∘ E ∘ reindex,
      reindex.symm.measurable.comp (hE.comp reindex.measurable),?_⟩
    filter_upwards [reindex_ae_iff.mp he] with z hz
    rintro _ ⟨x,hx,rfl⟩
    have h := hz _ (mem_image_of_mem reindex hx)
    simp only [Function.comp_apply, reindex_add, reindex_smul, h]
    rw [← reindex_smul, reindex.symm_apply_apply]
  · intro h
    obtain ⟨E,hE,he⟩ := ht.mpr h
    refine ⟨reindex ∘ E ∘ reindex.symm,
      reindex.measurable.comp (hE.comp reindex.symm.measurable),reindex_ae_iff.mpr ?_⟩
    filter_upwards [he] with z hz
    rintro _ ⟨x,hx,rfl⟩
    have hf := hz (A • x) ⟨x,hx,rfl⟩
    simp only [Function.comp_apply, ← reindex_smul, ← reindex_add, reindex.symm_apply_apply,hf]

#print axioms scalar_separation

/-!
# A single fixed subfamily exhibits the gain transition

The answer is the vector A times the scalar signal. The gain and
coordinate scales are known. The same embedding and the same positive
row scales are used at all gains.
-/
namespace Crossing
open Transfer

theorem Box.gain_threshold {F : Cube → Record} {H s : Record}
    (hb : Box F H s) (hs : ∀ i, 0 < s i) :
    ∃ X : Set Record, IsCompact X ∧
      ∃ (L : X → Cube) (k : Record), Continuous L ∧ Function.Injective L ∧
        (∀ i, 0 < k i) ∧ (∀ x i, F (L x) i = H i + k i * x.val i) ∧
        ∀ A : ℝ, 0 < A →
          (Recoverable.exactFor (fun x => law (variances k A) (F (L x)))
            (fun x : X => A • x.val)) ∧
          (Simultaneous (GaussianNoise.centered (variances k A))
            (fun x z i => F (L x) i + z i) (fun x : X => A • x.val) ↔ 1 < A) := by
  obtain ⟨X,hX,h⟩ := scalar_separation
  have : CompactSpace X := isCompact_iff_compactSpace.mp hX
  obtain ⟨L,hL,hI,k,hk,he⟩ := hb.compact_signal hs (g := fun x : X => x.val)
    continuous_subtype_val Subtype.val_injective
  refine ⟨X,hX,L,k,hL,hI,hk,he,fun A hA => ?_⟩
  rw [gaussian_ordinary_iff (f := fun x => F (L x)) he hk hA,
      gaussian_simultaneous_iff (f := fun x => F (L x)) he hk hA]
  obtain ⟨⟨D,hm,hd⟩,hh⟩ := h A hA
  refine ⟨⟨D,hm,fun x => hd x.val x.property⟩,?_,?_⟩
  · rintro ⟨E,hE,hu⟩
    apply hh.mp
    exact ⟨E,hE,hu.mono fun z hz x hx => hz ⟨x,hx⟩⟩
  · intro hgt
    obtain ⟨E,hE,hu⟩ := hh.mpr hgt
    exact ⟨E,hE,hu.mono fun z hz x => hz x.val x.property⟩

#print axioms Box.gain_threshold
end Crossing
