import Packing

/-!
# A dimension pair forced by a positive image witness

The target measure determines the level set. The finite sampling measure
is arbitrary and only enters through upper bounds on dyadic cell masses
and positive outer mass of a Lipschitz image of part of that set.
-/
open MeasureTheory Metric PhaseGeometry PhaseDimension PhaseLower PhasePacking Filter Topology Set
open scoped ENNReal NNReal
noncomputable section
namespace Spectrum

private theorem side_one (n : ℕ) : side n ≤ 1 := by
  unfold side
  rw [← inv_pow]
  exact pow_le_one₀ (by norm_num) (by norm_num)

private theorem rate_decay {s t : ℝ} (h : s < t) :
    Tendsto (fun n => side n ^ (t-s)) atTop (𝓝 0) := by
  have lim := ((Real.continuous_rpow_const (sub_nonneg.mpr h.le)).tendsto 0).comp side_tendsto
  simpa only [Function.comp_def, Real.zero_rpow (sub_pos.mpr h).ne'] using lim

theorem lower_cost {f : ℕ → ℝ} {a b : ℝ} (hf : Pair f a b)
    (C : ℝ) (hc : 0 ≤ C) {s : ℝ} (hs : s < a) :
    ∀ᶠ n : ℕ in atTop, C * side n ^ (f n) ≤ side (n+1) ^ s := by
  obtain ⟨t,ht,ht'⟩ := exists_between hs
  have hlim := (rate_decay ht).const_mul C
  rw [mul_zero] at hlim
  have big := eventually_lt_of_lt_liminf (ht'.trans_eq hf.low.symm) hf.boundedBelow
  filter_upwards [big, hlim.eventually (gt_mem_nhds (Real.rpow_pos_of_pos (side_pos 1) s))]
    with n hn he
  have hpow := Real.rpow_le_rpow_of_exponent_ge (side_pos n) (side_one n) hn.le
  have hside : side (n+1) = side n * side 1 := by simp [side, pow_succ, mul_comm]
  apply (mul_le_mul_of_nonneg_left hpow hc).trans
  rw [hside, Real.mul_rpow (side_pos n).le (side_pos 1).le, mul_comm (side n ^ s)]
  have step := mul_le_mul_of_nonneg_right he.le (Real.rpow_pos_of_pos (side_pos n) s).le
  rw [mul_assoc, ← Real.rpow_add (side_pos n), sub_add_cancel] at step
  exact step

theorem upper_cost {f : ℕ → ℝ} {a b : ℝ} (hf : Pair f a b) {s : ℝ} (hs : s < b)
    (ε : ℝ) (he : 0 < ε) :
    ∃ᶠ n : ℕ in atTop, side n ^ (f n) / side n ^ s < ε := by
  obtain ⟨t,ht,ht'⟩ := exists_between hs
  have often := frequently_lt_of_lt_limsup hf.boundedBelow.isCoboundedUnder_le
    (ht'.trans_eq hf.high.symm)
  apply (often.and_eventually ((rate_decay ht).eventually (gt_mem_nhds he))).mono
  rintro n ⟨hn,hsmall⟩
  rw [← Real.rpow_sub (side_pos n)]
  exact lt_of_le_of_lt (Real.rpow_le_rpow_of_exponent_ge (side_pos n) (side_one n)
    (sub_le_sub hn.le le_rfl)) hsmall

variable {D : ℕ}

theorem exact_dimensions {μ ρ : Measure (Space D)}
    [IsFiniteMeasure μ] [IsFiniteMeasure ρ]
    {Q E : Set (Space D)} {ψ : Space D → Space D} {K : ℝ≥0}
    (hψ : LipschitzOnWith K ψ Q) (hQ : Q ⊆ E) (hq : μ (ψ '' Q) ≠ 0)
    {a b : ℝ} (ha : 0 ≤ a) (hb : 0 < b)
    (hp : ∀ z ∈ E, localPair ρ z a b)
    {f : ℕ → ℝ} (hf : Pair f a b)
    (hcell : ∀ᶠ n : ℕ in atTop, ∀ i, μ.real (cell n i) ≤ side n ^ f n) :
    dimH E = ENNReal.ofReal a ∧ packingDim E = b := by
  constructor
  · apply le_antisymm (dimH_le_localPair ha hb hp)
    by_contra! h
    obtain ⟨s,hs,hsa⟩ := ENNReal.lt_iff_exists_nnreal_btwn.mp h
    have hs0 : 0 < s := by
      by_contra! hle
      rw [le_antisymm hle bot_le] at hs
      simp at hs
    have hsa' : (s:ℝ) < a := by
      by_contra! hge
      exact hsa.not_ge ((ENNReal.ofReal_le_ofReal hge).trans_eq (ENNReal.ofReal_coe_nnreal))
    have hlow := hausdorff μ hq hs0 hcell (lower_cost hf (3^D) (by positivity) hsa')
    exact hs.not_ge (hlow.trans (hψ.dimH_image_le.trans (dimH_mono hQ)))
  · have hbound : BddBelow {s | Allows E s} := ⟨0, fun _ h => h.1⟩
    have hne : {s | Allows E s}.Nonempty := ⟨b+1,upper hp hb (by linarith)⟩
    apply le_antisymm
    · apply le_of_forall_pos_le_add
      intro ε hε
      exact csInf_le hbound (upper hp hb (by linarith : b < b+ε))
    · apply le_csInf hne
      intro s hs
      exact le_of_not_gt fun h => excludes hψ hQ hq hcell (upper_cost hf h) hs

#print axioms side_one
#print axioms rate_decay
#print axioms lower_cost
#print axioms upper_cost
#print axioms exact_dimensions
end Spectrum
