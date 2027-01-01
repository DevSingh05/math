import Upper
import BallRates

/-!
# Heavy cells from local dimensions at all radii

The upper endpoint is assumed positive. This ensures that every
neighborhood has positive mass even with the total real logarithm.
For the phase application the upper endpoint is at least D - 1.
-/

open MeasureTheory Set Filter Topology Metric PhaseDimension
open scoped ENNReal NNReal

namespace PhaseGeometry

noncomputable section

variable {X : Type*} [PseudoMetricSpace X] [MeasurableSpace X] {μ : Measure X}
    [IsFiniteMeasure μ] {x : X} {a b : ℝ}

/-- Positivity rules out the zero value assigned to the logarithm of zero. -/
theorem positive_scales (p : localPair μ x a b) (hb : 0 < b) (t : ℝ) :
    0 < atScale μ x t := by
  by_contra! h
  have hzero : (fun u : ℝ => -Real.logb 2 (atScale μ x u) / u) =ᶠ[atTop]
      (fun _ => (0 : ℝ)) := by
    filter_upwards [eventually_ge_atTop t] with u hu
    have hz : atScale μ x u = 0 :=
      le_antisymm ((scale_antitone μ x hu).trans h) measureReal_nonneg
    simp [hz]
  have he : b = 0 := p.high.symm.trans ((limsup_congr hzero).trans (limsup_const _))
  exact hb.ne' he

omit [IsFiniteMeasure μ] in
theorem lower_mass_of_rate {t s : ℝ} (ht : 0 < t) (hp : 0 < atScale μ x t)
    (h : -Real.logb 2 (atScale μ x t) / t < s) :
    (2 : ℝ) ^ (-(s * t)) ≤ atScale μ x t := by
  rw [← Real.le_logb_iff_rpow_le (by norm_num) hp]
  linarith [(div_lt_iff₀ ht).mp h]

theorem dyadic_power (s : ℝ) (n : ℕ) : side n ^ s = (2 : ℝ) ^ (-(s * (n : ℝ))) := by
  rw [show -(s * (n : ℝ)) = -(n : ℝ) * s by ring, Real.rpow_mul (by norm_num : (0:ℝ) ≤ 2),
    Real.rpow_neg (by norm_num : (0:ℝ) ≤ 2), Real.rpow_natCast]
  rfl

theorem atScale_nat (μ : Measure X) (x : X) (n : ℕ) :
    atScale μ x n = μ.real (ball x (side n)) := by
  rw [atScale, Real.rpow_neg (by norm_num : (0:ℝ) ≤ 2), Real.rpow_natCast]
  rfl

/-- A real scale t witnessing an exponent below r yields the dyadic
scale floor(t) witnessing an exponent below s, for large enough t and
a < r < s. -/
theorem often_heavy_of_localPair (p : localPair μ x a b) (ha : 0 ≤ a) (hb : 0 < b)
    {s : ℝ} (hs : a < s) :
    ∃ᶠ n : ℕ in atTop, side n ^ s ≤ μ.real (ball x (side n)) := by
  obtain ⟨r, har, hrs⟩ := exists_between hs
  have hfreq := frequently_lt_of_liminf_lt p.boundedAbove.isCoboundedUnder_ge
    (p.low.trans_lt har)
  rw [frequently_atTop]
  intro N
  obtain ⟨t, hrate, htN, hts⟩ := (hfreq.and_eventually
    ((eventually_gt_atTop (N : ℝ)).and (eventually_ge_atTop (s / (s-r))))).exists
  have ht : 0 < t := (Nat.cast_nonneg N).trans_lt htN
  have ht' : s ≤ t * (s - r) := (div_le_iff₀ (sub_pos.mpr hrs)).mp hts
  have hfloor := Nat.lt_floor_add_one t
  have hs' : 0 ≤ s := ha.trans hs.le
  have hbig : -(s * (⌊t⌋₊ : ℝ)) ≤ -(r * t) := by
    nlinarith only [ht', mul_le_mul_of_nonneg_left hfloor.le hs']
  refine ⟨⌊t⌋₊, Nat.le_floor htN.le, ?_⟩
  rw [dyadic_power, ← atScale_nat]
  exact (Real.rpow_le_rpow_of_exponent_le (by norm_num) hbig).trans
    ((lower_mass_of_rate ht (positive_scales p hb t) hrate).trans
      (scale_antitone μ x (Nat.floor_le ht.le)))

theorem late_heavy_of_localPair (p : localPair μ x a b) (hb : 0 < b)
    {s : ℝ} (hs : b < s) :
    ∀ᶠ n : ℕ in atTop, side n ^ s ≤ μ.real (ball x (side n)) := by
  have hrate := eventually_lt_of_limsup_lt (p.high.trans_lt hs) p.boundedAbove
  filter_upwards [(tendsto_natCast_atTop_atTop (R := ℝ)).eventually hrate,
    eventually_gt_atTop (0 : ℕ)] with n hn hpos
  rw [dyadic_power, ← atScale_nat]
  exact lower_mass_of_rate (by positivity) (positive_scales p hb _) hn

variable {D : ℕ} {ρ : Measure (Fin D → ℝ)} [IsFiniteMeasure ρ] {E : Set (Fin D → ℝ)}

theorem dimH_le_localPair (ha : 0 ≤ a) (hb : 0 < b)
    (hh : ∀ z ∈ E, localPair ρ z a b) :
    dimH E ≤ ENNReal.ofReal a := by
  have hu := dimH_le_heavy ρ (E := E) (a := ⟨a, ha⟩)
    (fun z hz _ hs => often_heavy_of_localPair (hh z hz) ha hb hs)
  apply hu.trans
  exact (ENNReal.ofReal_toReal (@ENNReal.coe_ne_top (⟨a, ha⟩ : ℝ≥0))).symm.le

theorem grid_cover_of_localPair (hb : 0 < b) (hh : ∀ z ∈ E, localPair ρ z a b)
    {s : ℝ} (hs : b < s) :
    ∃ F : ℕ → Set (Fin D → ℝ), E ⊆ ⋃ i, F i ∧
      ∀ i, ∀ n ≥ i, ∃ S : Finset (Fin D → ℤ),
        (S.card : ℝ) ≤ 3^D * ρ.real univ / side n ^ s ∧ F i ⊆ ⋃ k ∈ S, cell n k :=
  eventual_heavy_cover ρ fun z hz => late_heavy_of_localPair (hh z hz) hb hs

/-- The grid cover also gives finite covers by open balls at the same
scale. This is the covering estimate for modified upper box dimension. -/
theorem ball_cover_of_localPair (hb : 0 < b) (hh : ∀ z ∈ E, localPair ρ z a b)
    {s : ℝ} (hs : b < s) :
    ∃ F : ℕ → Set (Fin D → ℝ), E ⊆ ⋃ i, F i ∧
      ∀ i, ∀ n ≥ i, ∃ S : Finset (Fin D → ℝ),
        (S.card : ℝ) ≤ 3^D * ρ.real univ / side n ^ s ∧ F i ⊆ ⋃ z ∈ S, ball z (side n) := by
  classical
  obtain ⟨F, hF, hbound⟩ := grid_cover_of_localPair hb hh hs
  refine ⟨F, hF, ?_⟩
  intro i n hn
  obtain ⟨T, hc, ht⟩ := hbound i n hn
  let c (k : Fin D → ℤ) (j : Fin D) : ℝ := (k j : ℝ) / 2^n
  have hp : (0 : ℝ) < 2^n := by positivity
  refine ⟨T.image c, (Nat.cast_le.mpr Finset.card_image_le).trans hc, ?_⟩
  intro x hx
  obtain ⟨k, hk, hxk⟩ := mem_iUnion₂.mp (ht hx)
  refine mem_iUnion₂.mpr ⟨c k, Finset.mem_image_of_mem c hk, ?_⟩
  rw [mem_ball, dist_pi_lt_iff (side_pos n)]
  intro j
  rw [Real.dist_eq, side, inv_eq_one_div, lt_div_iff₀ hp, ← abs_of_pos hp, ← abs_mul, sub_mul]
  unfold c
  rw [div_mul_cancel₀ _ hp.ne', abs_lt]
  constructor <;> linarith [(hxk j).1, (hxk j).2]

end

end PhaseGeometry

#print axioms PhaseGeometry.positive_scales
#print axioms PhaseGeometry.lower_mass_of_rate
#print axioms PhaseGeometry.dyadic_power
#print axioms PhaseGeometry.atScale_nat
#print axioms PhaseGeometry.often_heavy_of_localPair
#print axioms PhaseGeometry.late_heavy_of_localPair
#print axioms PhaseGeometry.dimH_le_localPair
#print axioms PhaseGeometry.grid_cover_of_localPair
#print axioms PhaseGeometry.ball_cover_of_localPair
