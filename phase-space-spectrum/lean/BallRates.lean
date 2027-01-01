import Dimension
import Mathlib.Topology.Algebra.Order.LiminfLimsup
import Mathlib.MeasureTheory.Measure.Real

/-!
# The simultaneous local exponents of two measures

We parametrize radius by 2^(-t) for real t, so the local exponent is
the information in the ball divided by t. The dimension shift need not
be integral. No comparison of exceptional sets for the two measures
is assumed.
-/
open Filter Topology MeasureTheory
noncomputable section
namespace PhaseDimension

theorem Pair.add {u : ℕ → ℝ} {a b : ℝ} (hu : Pair u a b) (h : ℝ) :
    Pair (fun n => h + u n) (h+a) (h+b) := by
  refine ⟨?_,?_,?_,?_⟩
  · exact isBoundedUnder_of_eventually_ge
      ((eventually_lt_of_lt_liminf (show a-1 < liminf u atTop by rw [hu.low]; linarith)
        hu.boundedBelow).mono fun _ h' => add_le_add_right h'.le h)
  · exact isBoundedUnder_of_eventually_le
      ((eventually_lt_of_limsup_lt (show limsup u atTop < b+1 by rw [hu.high]; linarith)
        hu.boundedAbove).mono fun _ h' => add_le_add_right h'.le h)
  · rw [liminf_const_add _ _ _ hu.boundedAbove.isCoboundedUnder_ge hu.boundedBelow, hu.low]
  · rw [limsup_const_add _ _ _ hu.boundedAbove hu.boundedBelow.isCoboundedUnder_le, hu.high]

variable {X : Type*} [PseudoMetricSpace X] [MeasurableSpace X]

def atScale (μ : Measure X) (z : X) (t : ℝ) :=
  μ.real (Metric.ball z ((2 : ℝ) ^ (-t)))

def localPair (μ : Measure X) (z : X) (a b : ℝ) :=
  Pair (fun t : ℝ => -Real.logb 2 (atScale μ z t) / t) a b

theorem scale_antitone (μ : Measure X) [IsFiniteMeasure μ] (z : X) :
    Antitone (atScale μ z) := by
  intro t u h
  exact measureReal_mono (Metric.ball_subset_ball
    (Real.rpow_le_rpow_of_exponent_le (by norm_num) (neg_le_neg h)))

/-- An upper bound for mass on small radii and a lower bound on larger
radii yield the exponents at all radii. -/
theorem single {μ : Measure X} [IsFiniteMeasure μ] {z : X}
    {s a b h : ℝ} {u e : ℕ → ℝ} (hs : 0 ≤ s) (hu : Pair u a b)
    (he : Tendsto e atTop (𝓝 0))
    (hb : ∀ᶠ n : ℕ in atTop,
      (2 : ℝ) ^ (-((h + u n + e n) * (n : ℝ))) ≤ atScale μ z (n - s) ∧
      atScale μ z (n + s) ≤ (2 : ℝ) ^ (-((h + u n - e n) * (n : ℝ)))) :
    localPair μ z (h+a) (h+b) := by
  have hpos (t : ℝ) : 0 < atScale μ z t := by
    obtain ⟨n, hn, ht⟩ := (hb.and
      ((tendsto_natCast_atTop_atTop (R := ℝ)).eventually (eventually_ge_atTop (t+s)))).exists
    have hn' : t ≤ (n : ℝ) - s := le_sub_iff_add_le.mpr ht
    exact (Real.rpow_pos_of_pos (by norm_num : (0:ℝ)<2) _).trans_le
      (hn.1.trans (scale_antitone μ z hn'))
  apply shifted (H := fun t => -Real.logb 2 (atScale μ z t)) hs (hu.add h) he
  · intro t t' htt
    exact neg_le_neg (Real.logb_le_logb_of_le (by norm_num) (hpos t')
      (scale_antitone μ z htt))
  · filter_upwards [hb] with n hn
    have h₁ := Real.logb_le_logb_of_le (by norm_num : (1:ℝ)<2)
      (Real.rpow_pos_of_pos (by norm_num) _) hn.1
    have h₂ := Real.logb_le_logb_of_le (by norm_num : (1:ℝ)<2) (hpos _) hn.2
    rw [Real.logb_rpow (by norm_num) (by norm_num)] at h₁ h₂
    exact ⟨by linarith only [h₂], by linarith only [h₁]⟩

theorem simultaneous {small large : Measure X} [IsFiniteMeasure small] [IsFiniteMeasure large]
    {z : X} {s a b h : ℝ} {u e : ℕ → ℝ}
    (hdom : small ≤ large) (hs : 0 ≤ s) (hu : Pair u a b)
    (he : Tendsto e atTop (𝓝 0))
    (hb : ∀ᶠ n : ℕ in atTop,
      (2 : ℝ) ^ (-((h + u n + e n) * (n : ℝ))) ≤ atScale small z (n - s) ∧
      atScale large z (n + s) ≤ (2 : ℝ) ^ (-((h + u n - e n) * (n : ℝ)))) :
    localPair large z (h+a) (h+b) ∧ localPair small z (h+a) (h+b) := by
  have hd (x : ℝ) : atScale small z x ≤ atScale large z x :=
    ENNReal.toReal_mono (measure_ne_top _ _) (Measure.le_iff'.mp hdom _)
  exact ⟨single hs hu he (hb.mono fun _ h' => ⟨h'.1.trans (hd _), h'.2⟩),
    single hs hu he (hb.mono fun _ h' => ⟨h'.1,(hd _).trans h'.2⟩)⟩

#print axioms Pair.add
#print axioms scale_antitone
#print axioms single
#print axioms simultaneous

end PhaseDimension
