import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-! Weighted vertical estimates for the scale trace.
Use a positive shift at zero throughout the integration by parts.
Remove the shift by monotone convergence before estimating finite sums.
The bounds are uniform over all finite sets of sample indices. -/

open Set MeasureTheory Filter
open scoped ContDiff Topology
noncomputable section
namespace HorizonTrace.Hardy

variable {L d : ℝ} {f : ℝ → ℝ}

def weighted (p : ℕ) (d : ℝ) (f : ℝ → ℝ) (x : ℝ) : ℝ :=
  f x ^ 2 / (x+d)^(2*p)

def slope (p : ℕ) (d : ℝ) (f : ℝ → ℝ) (x : ℝ) : ℝ :=
  (2*f x*deriv f x*(x+d) - (2*(p:ℝ)+1)*f x^2) / (x+d)^(2*p+2)

theorem boundary_deriv (p : ℕ) (hf : ContDiff ℝ ∞ f) {x : ℝ} (hx : 0 < x+d) :
    HasDerivAt (fun y => f y ^ 2 / (y+d)^(2*p+1)) (slope p d f x) x := by
  have h := (((contDiff_infty_iff_deriv.mp hf).1 x).hasDerivAt.fun_pow 2).fun_div
    (((hasDerivAt_id' x).add_const d).fun_pow (2*p+1)) (pow_pos hx _).ne'
  convert h using 1
  simp only [slope,Nat.cast_add,Nat.cast_mul,Nat.cast_one,Nat.cast_ofNat,
    Nat.add_sub_cancel,show 2-1=1 by decide,pow_one,mul_one]
  rw [show 2*p+2 = 2*p+1+1 by omega, pow_succ _ (2*p+1),pow_succ _ (2*p)]
  field_simp

theorem complete_square (p : ℕ) (f : ℝ → ℝ) {x : ℝ} (hx : 0 < x+d) :
    (2*(p:ℝ)+1)^2 * weighted (p+1) d f x + 2*(2*(p:ℝ)+1) * slope p d f x
      ≤ 4 * weighted p d (deriv f) x := by
  have h := div_nonneg (sq_nonneg (2*deriv f x*(x+d)-(2*(p:ℝ)+1)*f x))
    (pow_pos hx (2*p+2)).le
  unfold weighted slope
  rw [show 2*(p+1) = 2*p+2 by omega,pow_add] at *
  field_simp at h ⊢
  linarith only [h]

theorem weighted_cont (p : ℕ) (hd : 0 < d) (hf : Continuous f) :
    ContinuousOn (weighted p d f) (Icc 0 L) := by
  exact (hf.pow 2).continuousOn.div ((continuous_id'.add continuous_const).pow (2*p)).continuousOn
    (fun _ hx => (pow_pos (add_pos_of_nonneg_of_pos hx.1 hd) _).ne')

theorem slope_cont (p : ℕ) (hd : 0 < d) (hf : ContDiff ℝ ∞ f) :
    ContinuousOn (slope p d f) (Icc 0 L) := by
  have hc := hf.continuous
  have hf' := (contDiff_infty_iff_deriv.mp hf).2.continuous
  unfold slope
  refine ContinuousOn.div ?_ ?_ (fun _ hx => (pow_pos (add_pos_of_nonneg_of_pos hx.1 hd) _).ne')
  · fun_prop
  · fun_prop

theorem weighted_IBP (p : ℕ) (hL : 0 ≤ L) (hd : 0 < d) (hf : ContDiff ℝ ∞ f)
    (hz : f 0 = 0) :
    (∫ x in Ioc 0 L, weighted (p+1) d f x) ≤
      (2/(2*(p:ℝ)+1))^2 * ∫ x in Ioc 0 L, weighted p d (deriv f) x := by
  have ha : IntervalIntegrable (weighted (p+1) d f) volume 0 L := by
    apply ContinuousOn.intervalIntegrable
    rw [uIcc_of_le hL]
    exact weighted_cont _ hd hf.continuous
  have hb : IntervalIntegrable (slope p d f) volume 0 L := by
    apply ContinuousOn.intervalIntegrable
    rw [uIcc_of_le hL]
    exact slope_cont _ hd hf
  have hc : IntervalIntegrable (weighted p d (deriv f)) volume 0 L := by
    apply ContinuousOn.intervalIntegrable
    rw [uIcc_of_le hL]
    exact weighted_cont _ hd (contDiff_infty_iff_deriv.mp hf).2.continuous
  have he := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (f := fun y => f y ^ 2 / (y+d)^(2*p+1)) (fun x hx =>
      boundary_deriv p hf (add_pos_of_nonneg_of_pos
        (show 0 ≤ x from (show x ∈ Icc 0 L by rwa [uIcc_of_le hL] at hx).1) hd)) hb
  rw [hz,zero_pow (by decide : (2:ℕ)≠0),zero_div,sub_zero] at he
  have hi := intervalIntegral.integral_mono_on hL
    ((ha.const_mul ((2*(p:ℝ)+1)^2)).add (hb.const_mul (2*(2*(p:ℝ)+1))))
    (hc.const_mul 4)
    (fun _ hx => complete_square p f (add_pos_of_nonneg_of_pos hx.1 hd))
  rw [intervalIntegral.integral_add (ha.const_mul _) (hb.const_mul _),
      intervalIntegral.integral_const_mul,intervalIntegral.integral_const_mul,
      intervalIntegral.integral_const_mul,he,intervalIntegral.integral_of_le hL,
      intervalIntegral.integral_of_le hL] at hi
  apply le_of_mul_le_mul_left _ (show 0 < (2*(p:ℝ)+1)^2 by positivity)
  rw [← mul_assoc, show (2*(p:ℝ)+1)^2 * (2 / (2*(p:ℝ)+1))^2 = 4 by
    rw [← mul_pow, mul_div_cancel₀ _ (by positivity)]
    norm_num]
  exact (le_add_of_nonneg_right (by positivity)).trans hi

def cost : ℕ → ℝ
  | 0 => 1
  | n+1 => (2/(2*(n:ℝ)+1))^2 * cost n

theorem cost_nonneg (p : ℕ) : 0 ≤ cost p := by
  induction p with
  | zero => simp [cost]
  | succ n ih => rw [cost]; exact mul_nonneg (sq_nonneg _) ih

theorem iterated (p : ℕ) (hL : 0 ≤ L) (hd : 0 < d) (hf : ContDiff ℝ ∞ f)
    (hz : ∀ k < p, iteratedDeriv k f 0 = 0) :
    (∫ x in Ioc 0 L, weighted p d f x) ≤
      cost p * ∫ x in Ioc 0 L, iteratedDeriv p f x ^ 2 := by
  induction p generalizing f with
  | zero => simp [weighted, cost]
  | succ n ih =>
    have h0 : f 0 = 0 := by simpa using hz 0 (by omega)
    have hz' (i : ℕ) (hi : i < n) : iteratedDeriv i (deriv f) 0 = 0 := by
      rw [← iteratedDeriv_succ']
      exact hz _ (by omega)
    apply (weighted_IBP n hL hd hf h0).trans
    rw [cost,mul_assoc,iteratedDeriv_succ']
    exact mul_le_mul_of_nonneg_left (ih (contDiff_infty_iff_deriv.mp hf).2 hz')
      (sq_nonneg _)

open Finset in
theorem sum_prefix {u : ℕ → ℝ} (hu : ∀ n, 0 ≤ u n) (hmono : Monotone u)
    {q : ℕ} {θ : ℝ} (hθ : 0 ≤ θ)
    (hgap : ∀ n, u n ≤ θ * u (n+q)) (n : ℕ) :
    (1-θ) * ∑ i ∈ range (n+1), u i ≤ q * u n := by
  have last (m l : ℕ) (hml : m + l = n+1) :
      (∑ i ∈ range l, u (m+i)) ≤ (l:ℝ)*u n := by
    calc
      _ ≤ ∑ _i ∈ range l, u n :=
        sum_le_sum fun i hi => hmono (by have := mem_range.mp hi; omega)
      _ = _ := by simp
  have prior (k : ℕ) :
      (∑ i ∈ range (k+1), u i) ≤ ((k+1:ℕ):ℝ) * u k := by
    apply (sum_le_sum (s := range (k+1)) (g := fun _ => u k)
      (fun i hi => hmono (by have := mem_range.mp hi; omega))).trans_eq
    simp
  by_cases hq' : n < q
  · exact (mul_le_of_le_one_left (sum_nonneg fun i _ => hu i)
      (sub_le_self 1 hθ)).trans ((prior n).trans
        (mul_le_mul_of_nonneg_right (by exact_mod_cast (Nat.succ_le_of_lt hq')) (hu n)))
  have pre : (∑ i ∈ range (n+1-q), u i) ≤ θ * ∑ i ∈ range (n+1), u i := by
    calc
      _ ≤ ∑ i ∈ range (n+1-q), θ * u (i+q) := sum_le_sum fun i _ => hgap i
      _ = θ * ∑ i ∈ range (n+1-q), u (q+i) := by
        rw [Finset.mul_sum]
        exact sum_congr rfl fun i _ => by rw [Nat.add_comm q i]
      _ ≤ _ := by
        apply mul_le_mul_of_nonneg_left _ hθ
        conv_rhs => rw [show n+1=q+(n+1-q) by omega, sum_range_add]
        exact le_add_of_nonneg_left (sum_nonneg fun i _ => hu i)
  have post := last (n+1-q) q (by omega)
  have hsum := sum_range_add u (n+1-q) q
  rw [show n+1-q+q=n+1 by omega] at hsum
  linarith only [pre,post,hsum]

theorem growth (p : ℕ) (hf : ContDiff ℝ ∞ f)
    (hz : ∀ k < p, iteratedDeriv k f 0 = 0) {M : ℝ} (hM : 0 ≤ M)
    (hb : ∀ x ∈ Icc 0 L, ‖iteratedDeriv p f x‖ ≤ M)
    {x : ℝ} (hx : x ∈ Icc 0 L) : ‖f x‖ ≤ M*x^p := by
  induction p generalizing f x with
  | zero => simpa using hb x hx
  | succ n ih =>
    have h0 : f 0 = 0 := by simpa using hz 0 (by omega)
    have hd := (contDiff_infty_iff_deriv.mp hf).2
    have hz' (i : ℕ) (hi : i < n) : iteratedDeriv i (deriv f) 0 = 0 := by
      rw [← iteratedDeriv_succ']
      exact hz _ (by omega)
    have hb' : ∀ x ∈ Icc 0 L, ‖iteratedDeriv n (deriv f) x‖ ≤ M := by
      rwa [← iteratedDeriv_succ']
    have hp : ‖∫ y in (0:ℝ)..x, deriv f y‖ ≤ (M*x^n)*|x-0| := by
      apply intervalIntegral.norm_integral_le_of_norm_le_const
      intro y hy
      rw [uIoc_of_le hx.1] at hy
      exact (ih hd hz' hb' (show y ∈ Icc 0 L from ⟨hy.1.le,hy.2.trans hx.2⟩)).trans
        (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hy.1.le hy.2 _) hM)
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun y _ => ((contDiff_infty_iff_deriv.mp hf).1 y).hasDerivAt)
      (hd.continuous.intervalIntegrable 0 x), h0, sub_zero, sub_zero, abs_of_nonneg hx.1,
      mul_assoc, ← pow_succ] at hp
    exact hp

theorem weighted_integrable (p : ℕ) (hf : ContDiff ℝ ∞ f)
    (hz : ∀ k < p, iteratedDeriv k f 0 = 0) :
    IntegrableOn (weighted p 0 f) (Ioc 0 L) := by
  have hcon : Continuous (iteratedDeriv p f) := by
    rw [iteratedDeriv_eq_iterate]
    exact (hf.iterate_deriv p).continuous
  obtain ⟨M,hM⟩ := (isCompact_Icc (a := (0:ℝ)) (b := L)).exists_bound_of_continuousOn
    hcon.continuousOn
  have ha : Measurable (weighted p 0 f) :=
    (hf.continuous.measurable.pow_const 2).div ((measurable_id.add_const 0).pow_const _)
  apply (integrable_const (|M|^2)).mono' ha.aestronglyMeasurable
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with x hx
  have h := growth p hf hz (abs_nonneg M) (fun y hy => (hM y hy).trans (le_abs_self M))
    (show x ∈ Icc 0 L from ⟨hx.1.le,hx.2⟩)
  have hp := pow_le_pow_left₀ (norm_nonneg _) h 2
  rw [Real.norm_eq_abs,sq_abs,mul_pow] at hp
  unfold weighted
  rw [add_zero,Real.norm_eq_abs,abs_of_nonneg (div_nonneg (sq_nonneg _) (pow_pos hx.1 _).le),
    div_le_iff₀ (pow_pos hx.1 _), Nat.mul_comm 2 p,pow_mul]
  exact hp

theorem shifted_limit (p : ℕ) (hf : ContDiff ℝ ∞ f)
    (hz : ∀ k < p, iteratedDeriv k f 0 = 0) (L : ℝ) :
    Tendsto (fun n : ℕ => ∫ x in Ioc 0 L, weighted p (1/((n:ℝ)+1)) f x)
      atTop (𝓝 (∫ x in Ioc 0 L, f x ^ 2 / x^(2*p))) := by
  let δ (n : ℕ) : ℝ := 1/((n:ℝ)+1)
  have hp (n : ℕ) : 0 < δ n := by unfold δ; positivity
  have ht : Tendsto δ atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  have hint (n : ℕ) : IntegrableOn (weighted p (δ n) f) (Ioc 0 L) :=
    (weighted_cont p (L := L) (hp n) hf.continuous).integrableOn_Icc.mono_set Ioc_subset_Icc_self
  have hmono : ∀ᵐ x ∂volume.restrict (Ioc 0 L),
      Monotone fun n => weighted p (δ n) f x := by
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with x hx
    intro i j hij
    apply div_le_div_of_nonneg_left (sq_nonneg _) (pow_pos (add_pos hx.1 (hp j)) _)
    apply pow_le_pow_left₀ (add_pos hx.1 (hp j)).le
    apply add_le_add_right
    exact one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.add_le_add_right hij 1)
  have hlim : ∀ᵐ x ∂volume.restrict (Ioc 0 L),
      Tendsto (fun n => weighted p (δ n) f x) atTop (𝓝 (weighted p 0 f x)) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with x hx
    exact tendsto_const_nhds.div ((tendsto_const_nhds.add ht).pow _)
      (pow_pos (by simpa using hx.1 : 0 < x+0) _).ne'
  have h := integral_tendsto_of_tendsto_of_monotone hint
    (weighted_integrable p hf hz) hmono hlim
  simpa only [weighted,add_zero] using h

/-- One weighted step with the original singular integrand. -/
theorem one (p : ℕ) (hL : 0 ≤ L) (hf : ContDiff ℝ ∞ f)
    (hz : ∀ k < p+1, iteratedDeriv k f 0 = 0) :
    (∫ x in Ioc 0 L, f x ^ 2 / x^(2*(p+1))) ≤
      (2/(2*(p:ℝ)+1))^2 * ∫ x in Ioc 0 L, deriv f x ^ 2 / x^(2*p) := by
  have h0 : f 0 = 0 := by simpa using hz 0 (by omega)
  have hz' (i : ℕ) (hi : i < p) : iteratedDeriv i (deriv f) 0 = 0 := by
    rw [← iteratedDeriv_succ']
    exact hz _ (by omega)
  exact le_of_tendsto_of_tendsto (shifted_limit (p+1) hf hz L)
    (tendsto_const_nhds.mul (shifted_limit p (contDiff_infty_iff_deriv.mp hf).2 hz' L))
    (Eventually.of_forall fun n => weighted_IBP p hL (by positivity) hf h0)

/-- The exact singular-weight inequality, obtained from the shifted integrals. -/
theorem line (p : ℕ) (hL : 0 ≤ L) (hf : ContDiff ℝ ∞ f)
    (hz : ∀ k < p, iteratedDeriv k f 0 = 0) :
    (∫ x in Ioc 0 L, f x ^ 2 / x^(2*p)) ≤
      cost p * ∫ x in Ioc 0 L, iteratedDeriv p f x ^ 2 := by
  exact le_of_tendsto (shifted_limit p hf hz L)
    (Eventually.of_forall fun n => iterated p hL (by positivity) hf hz)

variable {t : ℕ → ℝ} {ρ K : ℝ} {q p : ℕ}

def overlap (q p : ℕ) (ρ K : ℝ) : ℝ :=
  q * K^(2*p) / (1-ρ^(2*p))

theorem overlap_nonneg (hp : 0 < p) (hρ : 0 ≤ ρ) (hr : ρ < 1) (hK : 0 ≤ K) :
    0 ≤ overlap q p ρ K :=
  div_nonneg (by positivity) (sub_nonneg.mpr (pow_lt_one₀ hρ hr (by omega : 2*p ≠ 0)).le)

/-- The q-step hypothesis includes q = 1 for strict geometric separation.
For bounded multiplicity use q equal to the number allowed in one octave
and ρ equal to one half. -/
theorem pointwise (hp : 0 < p) (ht : ∀ n, 0 < t n) (ha : Antitone t)
    (hρ : 0 ≤ ρ) (hr : ρ < 1) (hgap : ∀ n, t (n+q) ≤ ρ * t n)
    (hK : 0 ≤ K) (s : Finset ℕ) {x : ℝ} (hx : 0 < x) :
    (∑ i ∈ s, if x ≤ K*t i then (t i ^ (2*p))⁻¹ else 0)
      ≤ overlap q p ρ K / x^(2*p) := by
  let u (i : ℕ) := (t i ^ (2*p))⁻¹
  have hu (i : ℕ) : 0 ≤ u i := (inv_pos.mpr (pow_pos (ht i) _)).le
  have hm : Monotone u :=
    fun i j hij => inv_anti₀ (pow_pos (ht j) _) (pow_le_pow_left₀ (ht j).le (ha hij) _)
  have hg (i : ℕ) : u i ≤ ρ^(2*p)*u (i+q) := by
    have h := pow_le_pow_left₀ (ht (i+q)).le (hgap i) (2*p)
    rw [mul_pow] at h
    unfold u
    rw [← one_div,← div_eq_mul_inv,div_le_div_iff₀ (pow_pos (ht i) _) (pow_pos (ht (i+q)) _),
        one_mul]
    exact h
  let J := s.filter fun i => x ≤ K*t i
  rw [← Finset.sum_filter]
  change ∑ i ∈ J, u i ≤ _
  by_cases h : J.Nonempty
  · let k := J.max' h
    have hk : x ≤ K*t k := (Finset.mem_filter.mp (J.max'_mem h)).2
    have hs : J ⊆ Finset.range (k+1) := fun i hi =>
      Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.le_max' _ _ hi))
    apply (Finset.sum_le_sum_of_subset_of_nonneg hs (fun i _ _ => hu i)).trans
    have hd := sub_pos.mpr (pow_lt_one₀ hρ hr (by omega : 2*p ≠ 0))
    apply le_of_mul_le_mul_left _ hd
    apply (sum_prefix hu hm (pow_nonneg hρ _) hg k).trans
    unfold overlap
    rw [← mul_div_assoc, mul_div_cancel₀ _ hd.ne', le_div_iff₀ (pow_pos hx _), mul_assoc]
    apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg q)
    unfold u
    rw [inv_mul_le_iff₀ (pow_pos (ht k) _),← mul_pow,mul_comm (t k)]
    exact pow_le_pow_left₀ hx.le hk _
  · rw [Finset.not_nonempty_iff_eq_empty.mp h, Finset.sum_empty]
    exact div_nonneg (overlap_nonneg hp hρ hr hK) (pow_pos hx _).le


def sample (p : ℕ) (K : ℝ) (t : ℕ → ℝ) (f : ℝ → ℝ) (n : ℕ) : ℝ :=
  (t n ^ (2*p))⁻¹ * ∫ x in Ioc 0 (K*t n), f x ^ 2

/-- Level p is one plus the number of derivatives falling on the cutoff. -/
theorem sample_bound (hp : 0 < p) (ht : ∀ n, 0 < t n) (ha : Antitone t)
    (hρ : 0 ≤ ρ) (hr : ρ < 1) (hgap : ∀ n, t (n+q) ≤ ρ * t n)
    (hK : 0 ≤ K) (hL : K * t 0 ≤ L)
    (hf : ContDiff ℝ ∞ f) (hz : ∀ k < p, iteratedDeriv k f 0 = 0) (s : Finset ℕ) :
    (∑ i ∈ s, sample p K t f i) ≤
      overlap q p ρ K * cost p * ∫ x in Ioc 0 L, iteratedDeriv p f x ^ 2 := by
  let F (i : ℕ) (x : ℝ) :=
    (Ioc 0 (K*t i)).indicator (fun z => (t i ^ (2*p))⁻¹ * (f z)^2) x
  have hF (i : ℕ) : IntegrableOn (F i) (Ioc 0 L) :=
    (((hf.continuous.pow 2).integrableOn_Ioc).const_mul _).indicator measurableSet_Ioc
  have he (i : ℕ) : sample p K t f i = ∫ x in Ioc 0 L, F i x := by
    unfold F sample
    have hsub : Ioc (0:ℝ) (K*t i) ⊆ Ioc 0 L :=
      Ioc_subset_Ioc_right ((mul_le_mul_of_nonneg_left (ha (Nat.zero_le i)) hK).trans hL)
    rw [setIntegral_indicator measurableSet_Ioc, inter_eq_self_of_subset_right hsub,
      integral_const_mul]
  simp_rw [he]
  rw [← integral_finsetSum s (fun i _ => hF i), mul_assoc]
  have hnon := overlap_nonneg (q := q) hp hρ hr hK
  have hl := (mul_nonneg hK (ht 0).le).trans hL
  apply le_trans _ (mul_le_mul_of_nonneg_left (line p hl hf hz) hnon)
  rw [← integral_const_mul]
  refine setIntegral_mono_on (integrable_finsetSum _ (fun i _ => hF i))
    (Integrable.const_mul (by
      have h := weighted_integrable (L := L) p hf hz
      unfold IntegrableOn weighted at h
      simpa only [add_zero] using h) _)
    measurableSet_Ioc ?_
  intro x hx
  have hb := mul_le_mul_of_nonneg_right (pointwise hp ht ha hρ hr hgap hK s hx.1)
    (sq_nonneg (f x))
  rw [Finset.sum_mul] at hb
  calc
    _ = ∑ i ∈ s, (if x ≤ K*t i then (t i ^ (2*p))⁻¹ else 0) * f x^2 := by
      refine Finset.sum_congr rfl fun i _ => ?_
      simp [F,indicator, hx.1, ite_mul]
    _ ≤ _ := hb.trans_eq (by ring)

/-- Uniform bound on the complete squared trace, including summability. -/
theorem series (hp : 0 < p) (ht : ∀ n, 0 < t n) (ha : Antitone t)
    (hρ : 0 ≤ ρ) (hr : ρ < 1) (hgap : ∀ n, t (n+q) ≤ ρ * t n)
    (hK : 0 ≤ K) (hL : K * t 0 ≤ L)
    (hf : ContDiff ℝ ∞ f) (hz : ∀ k < p, iteratedDeriv k f 0 = 0) :
    Summable (sample p K t f) ∧
    (∑' i, sample p K t f i) ≤
      overlap q p ρ K * cost p * ∫ x in Ioc 0 L, iteratedDeriv p f x ^ 2 := by
  have h : 0 ≤ sample p K t f := fun i =>
    mul_nonneg (inv_nonneg.mpr (pow_pos (ht i) _).le)
      (integral_nonneg fun x => sq_nonneg (f x))
  have b := sample_bound hp ht ha hρ hr hgap hK hL hf hz
  exact ⟨summable_of_sum_le h b,Real.tsum_le_of_sum_le h b⟩


variable {Z : Type*} [MeasurableSpace Z] {μ : Measure Z}

def energy (p : ℕ) (L : ℝ) (g : ℝ → ℝ) : ℝ :=
  ∫ x in Ioc 0 L, iteratedDeriv p g x ^ 2

/-- Integrate over the other slice coordinates. The mixed derivatives
of the raw input are absorbed in the vertical family F. -/
theorem lateral (hp : 0 < p) (ht : ∀ n, 0 < t n) (ha : Antitone t)
    (hρ : 0 ≤ ρ) (hr : ρ < 1) (hgap : ∀ n, t (n+q) ≤ ρ * t n)
    (hK : 0 ≤ K) (hL : K * t 0 ≤ L)
    {F : Z → ℝ → ℝ} (hf : ∀ᵐ z ∂μ, ContDiff ℝ ∞ (F z))
    (hz : ∀ᵐ z ∂μ, ∀ k < p, iteratedDeriv k (F z) 0 = 0)
    (hi : ∀ n, Integrable (fun z => sample p K t (F z) n) μ)
    (hen : Integrable (fun z => energy p L (F z)) μ) (s : Finset ℕ) :
    (∑ n ∈ s, ∫ z, sample p K t (F z) n ∂μ) ≤
       overlap q p ρ K * cost p * ∫ z, energy p L (F z) ∂μ := by
  rw [← integral_finsetSum s (fun i _ => hi i),← integral_const_mul]
  apply integral_mono_ae (integrable_finsetSum s fun i _ => hi i) (hen.const_mul _)
  filter_upwards [hf,hz] with z h1 h2
  exact sample_bound hp ht ha hρ hr hgap hK hL h1 h2 s

/-- A finite expansion over input blocks, components and cutoff orders.
No convergence of the output sequence is assumed. -/
theorem trace {ι : Type*} [Fintype ι] {V : Type*} [NormedAddCommGroup V]
    {p : ι → ℕ} (hp : ∀ i, 0 < p i)
    (ht : ∀ n, 0 < t n) (ha : Antitone t)
    (hρ : 0 ≤ ρ) (hr : ρ < 1) (hgap : ∀ n, t (n+q) ≤ ρ * t n)
    (hK : 0 ≤ K) (hL : K * t 0 ≤ L)
    {F : ι → Z → ℝ → ℝ} (hf : ∀ i, ∀ᵐ z ∂μ, ContDiff ℝ ∞ (F i z))
    (hz : ∀ i, ∀ᵐ z ∂μ, ∀ k < p i, iteratedDeriv k (F i z) 0 = 0)
    (hi : ∀ i n, Integrable (fun z => sample (p i) K t (F i z) n) μ)
    (hen : ∀ i, Integrable (fun z => energy (p i) L (F i z)) μ)
    {B : ℝ} (hB : 0 ≤ B) {Y : ℕ → V}
    (hy : ∀ n, ‖Y n‖ ^ 2 ≤ B * ∑ i, ∫ z, sample (p i) K t (F i z) n ∂μ) :
    Summable (fun n => ‖Y n‖ ^ 2) ∧
      (∑' n, ‖Y n‖ ^ 2) ≤ B * ∑ i, overlap q (p i) ρ K * cost (p i) *
        ∫ z, energy (p i) L (F i z) ∂μ := by
  have hb (s : Finset ℕ) : (∑ n ∈ s, ‖Y n‖^2) ≤ B * ∑ i,
      overlap q (p i) ρ K * cost (p i) * ∫ z, energy (p i) L (F i z) ∂μ := by
    apply (Finset.sum_le_sum (s := s) fun i _ => hy i).trans
    rw [← Finset.mul_sum,Finset.sum_comm]
    apply mul_le_mul_of_nonneg_left _ hB
    exact Finset.sum_le_sum (fun i _ =>
      lateral (hp i) ht ha hρ hr hgap hK hL (hf i) (hz i) (hi i) (hen i) s)
  exact ⟨summable_of_sum_le (fun _ => sq_nonneg _) hb,
    Real.tsum_le_of_sum_le (fun _ => sq_nonneg _) hb⟩

#print axioms boundary_deriv
#print axioms complete_square
#print axioms weighted_cont
#print axioms slope_cont
#print axioms weighted_IBP
#print axioms cost_nonneg
#print axioms iterated
#print axioms sum_prefix
#print axioms growth
#print axioms weighted_integrable
#print axioms shifted_limit
#print axioms one
#print axioms line
#print axioms overlap_nonneg
#print axioms pointwise
#print axioms sample_bound
#print axioms series
#print axioms lateral
#print axioms trace
end HorizonTrace.Hardy
