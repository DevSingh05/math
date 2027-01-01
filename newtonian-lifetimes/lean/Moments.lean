import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.IntegrableOn
import Mathlib.Tactic.Linarith

/-!
Bilateral exponential integrals of nonnegative normalized errors.
The measure can be any locally finite Borel measure on the real line.
-/

open MeasureTheory Set Filter Topology

namespace EscapeMoments

noncomputable def tilt (s : ℝ) (f : ℝ → ℝ) (x : ℝ) : ℝ :=
  Real.exp (-s * x) * f x

variable {μ : Measure ℝ} {g : ℕ → ℝ → ℝ} {C : ℝ → ℝ}

private theorem tilt_nonneg (s : ℝ) {f : ℝ → ℝ} (hf : ∀ x, 0 ≤ f x) (x : ℝ) :
    0 ≤ tilt s f x :=
  mul_nonneg (Real.exp_pos _).le (hf x)

private theorem tilt_continuous (s : ℝ) {f : ℝ → ℝ} (hf : Continuous f) :
    Continuous (tilt s f) :=
  (Real.continuous_exp.comp (continuous_const.mul continuous_id')).mul hf

/-- A single uniform bound already makes the limiting moment finite. -/
theorem integrable_tilt_limit {s M : ℝ} (hg : ∀ n x, 0 ≤ g n x)
    (hlim : ∀ x, Tendsto (fun n => g n x) atTop (𝓝 (C x)))
    (hi : ∀ n, Integrable (tilt s (g n)) μ)
    (hb : ∀ n, (∫ x, tilt s (g n) x ∂μ) ≤ M) :
    Integrable (tilt s C) μ := by
  have h : ∀ᵐ x ∂μ, Tendsto (fun n => tilt s (g n) x) atTop (𝓝 (tilt s C x)) :=
    Eventually.of_forall fun x => (hlim x).const_mul _
  apply integrable_of_tendsto h (fun n => (hi n).aestronglyMeasurable)
  apply ne_top_of_le_ne_top ENNReal.ofReal_lt_top.ne
  apply liminf_le_of_frequently_le'
  apply Frequently.of_forall
  intro n
  rw [← ofReal_integral_norm_eq_lintegral_enorm (hi n)]
  apply ENNReal.ofReal_le_ofReal
  simpa only [Real.norm_eq_abs, abs_of_nonneg (tilt_nonneg s (hg n) _)] using hb n

private theorem tilt_middle {t s r : ℝ} (ht : t < s) (hr : s < r)
    {f : ℝ → ℝ} (hf : ∀ x, 0 ≤ f x) (hc : Continuous f)
    (hi : Integrable (tilt t f) μ) (hj : Integrable (tilt r f) μ) :
    Integrable (tilt s f) μ := by
  apply (hi.add hj).mono' (tilt_continuous s hc).aestronglyMeasurable
  filter_upwards with x
  rw [Real.norm_eq_abs, abs_of_nonneg (tilt_nonneg s hf x), Pi.add_apply]
  rcases le_total 0 x with hx | hx
  · apply le_add_of_le_of_nonneg _ (tilt_nonneg r hf x)
    exact mul_le_mul_of_nonneg_right
      (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (neg_le_neg ht.le) hx)) (hf x)
  · apply le_add_of_nonneg_of_le (tilt_nonneg t hf x)
    exact mul_le_mul_of_nonneg_right
      (Real.exp_le_exp.mpr (mul_le_mul_of_nonpos_right (neg_le_neg hr.le) hx)) (hf x)

private theorem tilt_tail {t s r δ : ℝ} (ht : t < s) (hr : s < r) (hd : 0 < δ)
    {f : ℝ → ℝ} (hf : ∀ x, 0 ≤ f x) {x : ℝ}
    (hx : x ∉ Icc (Real.log δ / (r - s)) (-Real.log δ / (s - t))) :
    tilt s f x ≤ δ * (tilt t f x + tilt r f x) := by
  have aux (p : ℝ) (hp : -s * x ≤ Real.log δ + -p * x) :
      tilt s f x ≤ δ * tilt p f x := by
    have h := Real.exp_le_exp.mpr hp
    rw [Real.exp_add, Real.exp_log hd] at h
    unfold tilt
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right h (hf x)
  by_cases hl : Real.log δ / (r - s) ≤ x
  · have hh := (div_lt_iff₀ (sub_pos.mpr ht)).mp (lt_of_not_ge fun h => hx ⟨hl,h⟩)
    exact (aux t (by linarith)).trans
      (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (tilt_nonneg r hf x)) hd.le)
  · have hh := (lt_div_iff₀ (sub_pos.mpr hr)).mp (lt_of_not_ge hl)
    exact (aux r (by linarith)).trans
      (mul_le_mul_of_nonneg_left (le_add_of_nonneg_left (tilt_nonneg t hf x)) hd.le)

#print axioms tilt_nonneg
#print axioms tilt_continuous
#print axioms integrable_tilt_limit
#print axioms tilt_middle
#print axioms tilt_tail

/-- Local uniform convergence plus bounded moments at two exponents gives convergence
of the integral at every positive intermediate exponent. If the continuous limit
is normalized at zero, its integral is strictly positive. -/
theorem tendsto_tilt_integral [IsLocallyFiniteMeasure μ] [μ.IsOpenPosMeasure]
    {t s r A B : ℝ} (ht : t < s) (hs : 0 < s) (hr : s < r)
    (hg : ∀ n x, 0 ≤ g n x) (hgc : ∀ n, Continuous (g n))
    (hc : Continuous C) (h0 : C 0 = 1) (hlim : TendstoLocallyUniformly g C atTop)
    (hi : ∀ n, Integrable (tilt t (g n)) μ)
    (hj : ∀ n, Integrable (tilt r (g n)) μ)
    (ha : ∀ n, (∫ x, tilt t (g n) x ∂μ) ≤ A)
    (hb : ∀ n, (∫ x, tilt r (g n) x ∂μ) ≤ B) :
    Integrable (tilt s C) μ ∧ 0 < (∫ x, tilt s C x ∂μ) ∧
      Tendsto (fun n => ∫ x, tilt s (g n) x ∂μ) atTop (𝓝 (∫ x, tilt s C x ∂μ)) := by
  have hp (x : ℝ) : Tendsto (fun n => g n x) atTop (𝓝 (C x)) :=
    hlim.tendstoLocallyUniformlyOn.tendsto_at (mem_univ x)
  have hC (x : ℝ) : 0 ≤ C x :=
    ge_of_tendsto (hp x) (Eventually.of_forall fun n => hg n x)
  have hti := integrable_tilt_limit hg hp hi ha
  have hri := integrable_tilt_limit hg hp hj hb
  have hsi := tilt_middle ht hr hC hc hti hri
  refine ⟨hsi, integral_pos_of_integrable_nonneg_nonzero (x := 0)
    (tilt_continuous s hc) hsi (tilt_nonneg s hC) (by simp [tilt, h0]), ?_⟩
  apply Metric.tendsto_nhds.mpr
  intro ε he
  let H (f : ℝ → ℝ) := tilt t f + tilt r f
  have hH : Integrable (H C) μ := hti.add hri
  obtain ⟨δ, hd, hδ⟩ := exists_pos_mul_lt (half_pos he) (A + B + ∫ x, H C x ∂μ)
  let l := Real.log δ / (r - s)
  let u := -Real.log δ / (s - t)
  let K := Icc l u
  let J := K.indicator (fun _ => (1 : ℝ))
  have hJ : Integrable J μ :=
    (integrable_indicator_iff measurableSet_Icc).mpr (integrableOn_const measure_Icc_lt_top.ne)
  obtain ⟨η, hy, hη⟩ := exists_pos_mul_lt (half_pos he) (∫ x, J x ∂μ)
  obtain ⟨ζ, hz, hζ⟩ := exists_pos_mul_lt hy (Real.exp (-s * l))
  have hu := tendstoLocallyUniformly_iff_forall_isCompact.mp hlim K isCompact_Icc
  filter_upwards [Metric.tendstoUniformlyOn_iff.mp hu ζ hz] with n hn
  have hsn := tilt_middle ht hr (hg n) (hgc n) (hi n) (hj n)
  have hN : Integrable (H (g n)) μ := (hi n).add (hj n)
  let P := H (g n) + H C
  have hP : Integrable P μ := hN.add hH
  have hPint : (∫ x, P x ∂μ) ≤ A + B + ∫ x, H C x ∂μ := by
    rw [show P = H (g n) + H C from rfl, integral_add' hN hH]
    apply add_le_add_left
    exact (integral_add' (hi n) (hj n)).le.trans (add_le_add (ha n) (hb n))
  have hpoint (x : ℝ) :
      |tilt s (g n) x - tilt s C x| ≤ δ * P x + η * J x := by
    by_cases hx : x ∈ K
    · have hnn : 0 ≤ P x :=
        add_nonneg (add_nonneg (tilt_nonneg t (hg n) x) (tilt_nonneg r (hg n) x))
          (add_nonneg (tilt_nonneg t hC x) (tilt_nonneg r hC x))
      apply le_add_of_nonneg_of_le (mul_nonneg hd.le hnn)
      rw [show J x = 1 from indicator_of_mem hx _, mul_one]
      unfold tilt
      rw [← mul_sub, abs_mul, abs_of_pos (Real.exp_pos _), abs_sub_comm]
      have hn' := hn x hx
      rw [Real.dist_eq] at hn'
      exact (mul_le_mul (Real.exp_le_exp.mpr (mul_le_mul_of_nonpos_left hx.1 (neg_nonpos.mpr hs.le)))
        hn'.le (abs_nonneg _) (Real.exp_pos _).le).trans hζ.le
    · rw [show J x = 0 from indicator_of_notMem hx _, mul_zero, add_zero]
      have han : tilt s (g n) x ≤ δ * H (g n) x := tilt_tail ht hr hd (hg n) hx
      have hac : tilt s C x ≤ δ * H C x := tilt_tail ht hr hd hC hx
      apply (abs_sub _ _).trans
      rw [abs_of_nonneg (tilt_nonneg s (hg n) x), abs_of_nonneg (tilt_nonneg s hC x)]
      change _ ≤ δ * (H (g n) x + H C x)
      rw [mul_add]
      exact add_le_add han hac
  rw [Real.dist_eq, ← integral_sub hsn hsi]
  apply lt_of_le_of_lt abs_integral_le_integral_abs
  have hbnd : Integrable (fun x => δ * P x + η * J x) μ :=
    (hP.const_mul δ).add (hJ.const_mul η)
  apply lt_of_le_of_lt (integral_mono (hsn.sub' hsi).abs hbnd hpoint)
  rw [integral_add (hP.const_mul δ) (hJ.const_mul η), integral_const_mul,
    integral_const_mul, mul_comm δ, mul_comm η]
  exact (add_lt_add ((mul_le_mul_of_nonneg_right hPint hd.le).trans_lt hδ) hη).trans_eq
    (add_halves ε)

#print axioms tendsto_tilt_integral

/-- Clipping the error preserves its local uniform limit. The ceiling may be
any continuous strict majorant of the true deficit, for example twice a
strictly positive exponential upper bound. -/
theorem tendsto_clipped_errors {F cap : ℝ → ℝ} {Fn : ℕ → ℝ → ℝ} {Δ : ℕ → ℝ}
    (hF : Continuous F) (hcap : Continuous cap) (hc : Continuous C)
    (hslack : ∀ x, 1 - F x < cap x)
    (hd : ∀ n, 0 < Δ n) (hd0 : Tendsto Δ atTop (𝓝 0))
    (hlim : TendstoLocallyUniformly (fun n x => (F x - Fn n x) / Δ n) C atTop) :
    TendstoLocallyUniformly
      (fun n x => (min (1 - Fn n x) (cap x) - (1 - F x)) / Δ n) C atTop := by
  apply tendstoLocallyUniformly_iff_forall_isCompact.mpr
  intro K hK
  have hgap : Continuous (fun x => cap x - (1 - F x)) :=
    hcap.sub (continuous_const.sub hF)
  obtain ⟨η, hη, hmin⟩ := hK.exists_forall_le' hgap.continuousOn
    (fun x _ => sub_pos.mpr (hslack x))
  obtain ⟨M, hM⟩ := hK.exists_bound_of_continuousOn hc.continuousOn
  have hsmall : ∀ᶠ n in atTop, (M + 1) * Δ n < η :=
    (hd0.const_mul (M + 1)).eventually (gt_mem_nhds (by simpa using hη))
  have hu := Metric.tendstoUniformlyOn_iff.mp
    (tendstoLocallyUniformly_iff_forall_isCompact.mp hlim K hK)
  apply Metric.tendstoUniformlyOn_iff.mpr
  intro ε he
  filter_upwards [hu ε he, hu 1 zero_lt_one, hsmall] with n hn hb hs
  intro x hx
  have hb' := hb x hx
  rw [Real.dist_eq, abs_sub_comm] at hb'
  have hcx := hM x hx
  rw [Real.norm_eq_abs] at hcx
  have hraw : (F x - Fn n x) / Δ n ≤ M + 1 := by
    linarith only [(le_abs_self _).trans_lt hb', (le_abs_self _).trans hcx]
  have hdiff := (div_le_iff₀ (hd n)).mp hraw
  have hfree : 1 - Fn n x ≤ cap x := by linarith only [hdiff, hs, hmin x hx]
  rw [min_eq_left hfree, show 1 - Fn n x - (1 - F x) = F x - Fn n x by ring]
  exact hn x hx

#print axioms tendsto_clipped_errors

end EscapeMoments
