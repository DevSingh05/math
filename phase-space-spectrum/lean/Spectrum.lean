import Lift
import Exact
import Mathlib.Tactic.FieldSimp

/-!
# Phase-space spectrum from a single positive chart witness

The good set of product pairs is supplied by the projection and randomness
argument. In particular no dimension equality for a phase point occurs
among the hypotheses. An auxiliary property P can restrict the level set
to a prescribed scalar fiber class, randomness and forward completeness.
-/
open MeasureTheory Metric PhaseGeometry PhaseDimension PhaseLower PhasePacking Filter Topology Set
open scoped ENNReal NNReal
noncomputable section
namespace Spectrum

variable {h : ℕ}

theorem product_rate (ξ : Measure ℝ) (Y : Set (Fin h → ℝ))
    {f : ℕ → ℝ}
    (hξ : ∀ᶠ n : ℕ in atTop, ∀ i, ξ.real (interval n i) ≤ (2:ℝ)^(-f n)) :
    ∀ᶠ n : ℕ in atTop, ∀ k : Fin (h+1) → ℤ,
      ((ξ.prod (volume.restrict Y)).map PhaseGeometry.join).real (cell n k) ≤
        side n ^ ((h:ℝ) + f n/n) := by
  filter_upwards [hξ,eventually_gt_atTop (0:ℕ)] with n hn hn0 k
  have hn' : 0 < (n:ℝ) := Nat.cast_pos.mpr hn0
  apply (product_cell_bound ξ Y n k).trans
  apply (mul_le_mul_of_nonneg_right (hn _) (pow_nonneg (side_pos n).le h)).trans
  have hd : side n = (2:ℝ)^(-(n:ℝ)) := by
    rw [Real.rpow_neg (by norm_num), Real.rpow_natCast, side]
  have h2 : 0 < (2:ℝ) := by norm_num
  rw [hd, ← Real.rpow_mul_natCast h2.le, ← Real.rpow_add h2, ← Real.rpow_mul h2.le]
  apply le_of_eq
  congr 1
  field_simp
  ring

def joint (ν νs : Measure (Space (h+1))) (P : Space (h+1) → Prop) (a b : ℝ) :=
  {z | P z ∧ localPair ν z a b ∧ localPair νs z a b}

/-- Sharp joint dimensions in the countable-cover convention for packing.
The conditions on G are the exact outside inputs to this implication. -/
theorem phase_spectrum
    {ψ : Space (h+1) → Space (h+1)} {Q U : Set (Space (h+1))}
    {K : ℝ≥0} {r L R a b : ℝ}
    (ξ : Measure ℝ) [IsFiniteMeasure ξ] (Y : Set (Fin h → ℝ)) (hY : volume Y ≠ ∞)
    (ν : Measure (Space (h+1))) [IsFiniteMeasure ν]
    {η νs : Measure (Space (h+1))} [IsFiniteMeasure νs]
    (hη : η ≤ νs) (hdom : νs ≤ ν)
    (hψ : Measurable ψ) (hQ : Q ⊆ interior U)
    (hr : 0 < r) (hL : 0 ≤ L) (hR : L < R)
    (hfwd : ∀ v ∈ U, ∀ z ∈ U, r * dist (ψ v) (ψ z) ≤ dist v z)
    (hinv : ∀ v ∈ Q, ∀ z ∈ Q, dist v z ≤ L * dist (ψ v) (ψ z))
    (hlip : LipschitzOnWith K ψ Q)
    (P : Space (h+1) → Prop) {G : Set (ℝ × (Fin h → ℝ))}
    (hG : (ξ.prod (volume.restrict Y)) G ≠ 0)
    (hrealize : ∀ p ∈ G, ∃ z ∈ Q, ψ z = PhaseGeometry.join p ∧ P z)
    {f g : ℕ → ℝ}
    (hξ : ∀ᶠ n : ℕ in atTop, ∀ i, ξ.real (interval n i) ≤ (2:ℝ)^(-f n))
    (hmark : ∀ p ∈ G, ∀ᶠ n : ℕ in atTop, (2:ℝ)^(-(f n + g n)) * side n ^ h ≤
      ((η.restrict Q).map ψ).real (closedCell n (index n (PhaseGeometry.join p))))
    (ha : 0 ≤ h + a) (hb : 0 < h + b)
    (hf : Pair (fun n : ℕ => f n/n) a b)
    (hg : Tendsto (fun n : ℕ => g n/n) atTop (𝓝 0))
    (hgn : ∀ᶠ n in atTop, 0 ≤ g n) :
    dimH (joint ν νs P (h+a) (h+b)) = ENNReal.ofReal (h+a) ∧
      packingDim (joint ν νs P (h+a) (h+b)) = h+b := by
  let : IsFiniteMeasure (volume.restrict Y) := isFiniteMeasure_restrict.mpr hY
  let κ := ξ.prod (volume.restrict Y)
  let E := joint ν νs P (h+a) (h+b)
  have pos : κ.map PhaseGeometry.join (ψ '' (E ∩ Q)) ≠ 0 := by
    have hsand := phase_sandwich ξ Y hY ν hη hψ hQ hr hL hR hfwd hinv
    have hsub : G ≤ᵐ[κ] PhaseGeometry.join ⁻¹' (ψ '' (E ∩ Q)) := by
      filter_upwards [hsand] with p hp
      intro hpg
      obtain ⟨z,hz,he,hpz⟩ := hrealize p hpg
      refine ⟨z,⟨⟨hpz,?_⟩,hz⟩,he⟩
      apply PhaseDimension.lift (h := h) hdom hr (hL.trans_lt hR) hf hg hgn
      filter_upwards [hp z hz he,hmark p hpg,hξ] with n hn hmn hxn
      exact ⟨hmn.trans hn.1,hn.2.trans (mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_right (hxn _) (pow_nonneg (side_pos n).le h)) (sq_nonneg _))⟩
    exact ne_of_gt ((pos_iff_ne_zero.mpr hG).trans_le
      ((measure_mono_ae hsub).trans (Measure.le_map_apply measurable_join.aemeasurable _)))
  exact exact_dimensions (hlip.mono inter_subset_right) inter_subset_left pos ha hb
    (fun _ hz => hz.2.1) (hf.add (h:ℝ)) (product_rate ξ Y hξ)

#print axioms product_rate
#print axioms phase_spectrum
end Spectrum
