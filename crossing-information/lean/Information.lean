import Inference
import Interpolation
import Schedules

section CrossingDecodePart

/-!
# Extracting coefficients from a normalized record

The errors in the rescaled record have precision equal to the raw precision
times the square of the scale. The offset sequence tends to zero. Thus a
divergent full moment supplies arbitrarily energetic blocks near zero.
All probability statements below refer to the original error or record law.
-/

open MeasureTheory Set Filter Topology
open Tidal (Record Variances)
noncomputable section
namespace CrossingDecode

def effective (v : Variances) (s : Record) (i : ℕ) : ℝ :=
  Tidal.precision v i * s i ^ 2

def orders (v : Variances) (s x : Record) : Set ℕ :=
  {h | ¬ Summable (fun i => effective v s i * x i ^ (2*h))}

def normalize (H s F : Record) (i : ℕ) : ℝ := (F i - H i) / s i

def readout (v : Variances) (s x c : Record) (h : orders v s x) := c h.val

def decode (v : Variances) (H s x y : Record) (h : orders v s x) : ℝ :=
  Noise.coefficient (effective v s) x (BranchJet.schedule x (effective v s) 0)
    h.val (normalize H s y)

variable {v : Variances} {H s x F c : Record} {h : ℕ}

theorem effective_nonneg (v : Variances) (s : Record) (i : ℕ) :
    0 ≤ effective v s i := by
  unfold effective Tidal.precision
  positivity

theorem order_iff (hx : Tendsto x atTop (𝓝 0)) :
    h ∈ orders v s x ↔ BranchJet.crit x (effective v s) 0 h := by
  have he (i : ℕ) : |x i - 0|^(2*h) * effective v s i =
      effective v s i * x i^(2*h) := by
    rw [sub_zero, (Nat.even_mul.mpr (Or.inl even_two)).pow_abs, mul_comm]
  constructor
  · intro hh U hU hsum
    apply hh
    apply hsum.congr_atTop
    filter_upwards [hx.eventually hU] with i hi
    rw [indicator_of_mem hi, he]
  · intro hc hsum
    apply hc univ univ_mem
    simpa only [indicator_univ, he] using hsum

theorem initial (hx : Tendsto x atTop (𝓝 0)) :
    ∀ h ∈ orders v s x, ∀ j < h, j ∈ orders v s x := by
  intro k hk j hj
  exact (order_iff hx).mpr
    (BranchJet.critical_init (effective_nonneg v s) ((order_iff hx).mp hk) hj)

theorem adequate (hx : Tendsto x atTop (𝓝 0)) :
    ∀ h ∈ orders v s x, Noise.Adequate (effective v s) x
      (BranchJet.schedule x (effective v s) 0) h := by
  intro k hk
  have ho : BranchJet.offset x 0 = x := funext fun i => sub_zero (x i)
  simpa only [ho] using BranchJet.adequate (effective_nonneg v s) ((order_iff hx).mp hk)

theorem moments (hv : ∀ i, v i ≠ 0) (hs : ∀ i, 0 < s i) :
    Noise.Moments (GaussianNoise.centered v)
      (fun i (z : Record) => z i / s i) (effective v s) where
  positive i := mul_pos ((GaussianNoise.moments hv).positive i) (sq_pos_of_pos (hs i))
  integrable i j := by
    simp only [div_mul_div_comm]
    exact ((GaussianNoise.moments hv).integrable i j).div_const _
  value i j := by
    simp only [div_mul_div_comm, integral_div, (GaussianNoise.moments hv).value]
    by_cases h : i = j
    · subst j
      simp only [ite_true, effective, Tidal.precision, GaussianNoise.precision,
        mul_inv_rev, div_eq_mul_inv, sq, inv_inv]
      ring
    · simp only [h, ite_false, zero_div]

theorem normalize_measurable (H s : Record) : Measurable (normalize H s) :=
  Measurable.of_eval fun i => ((measurable_pi_apply i).sub measurable_const).div_const _

theorem decode_measurable (v : Variances) (H s x : Record) : Measurable (decode v H s x) :=
  Measurable.of_eval fun h =>
    (Noise.coefficient_measurable _ _ _ h.val).comp (normalize_measurable H s)

/-- The noise event is independent even of the choice of baseline. -/
theorem common (hv : ∀ i, v i ≠ 0) (hs : ∀ i, 0 < s i) (hx : Tendsto x atTop (𝓝 0)) :
    ∀ᵐ z ∂GaussianNoise.centered v, ∀ H F c : Record,
      (∀ h ∈ orders v s x, Noise.Taylor x (normalize H s F) c h) →
      decode v H s x (fun i => F i + z i) = readout v s x c := by
  have hr := Noise.recover (moments hv hs) (initial hx) (adequate hx)
  filter_upwards [hr] with z hz
  intro B f b hf
  have he : normalize B s (fun i => f i + z i) =
      (fun i => normalize B s f i + z i / s i) := by
    funext i
    unfold normalize
    ring
  funext k
  rw [decode, he]
  exact hz _ _ hf k.val k.property

/-- Almost sure decoding under the unmodified Gaussian product law. -/
theorem decoded (hv : ∀ i, v i ≠ 0) (hs : ∀ i, 0 < s i) (hx : Tendsto x atTop (𝓝 0))
    (hf : ∀ h ∈ orders v s x, Noise.Taylor x (normalize H s F) c h) :
    ∀ᵐ y ∂Tidal.law v F, decode v H s x y = readout v s x c := by
  have hshift : Measurable (fun z : Record => fun i => F i + z i) :=
    measurable_pi_iff.mpr fun i => measurable_const.add (measurable_pi_apply i)
  have he : MeasurableSet {y | decode v H s x y = readout v s x c} :=
    measurableSet_eq_fun (decode_measurable v H s x) measurable_const
  rw [Tidal.law, ← GaussianNoise.shift v F, ae_map_iff hshift.aemeasurable he]
  exact (common hv hs hx).mono fun _ hz => hz H F c hf

theorem exact_readout {C : Type*} {f b : C → Record}
    (hv : ∀ i, v i ≠ 0) (hs : ∀ i, 0 < s i) (hx : Tendsto x atTop (𝓝 0))
    (hf : ∀ a, ∀ h ∈ orders v s x, Noise.Taylor x (normalize H s (f a)) (b a) h) :
    Recoverable.exactFor (fun a => Tidal.law v (f a)) (fun a => readout v s x (b a)) :=
  ⟨decode v H s x, decode_measurable v H s x, fun a => decoded hv hs hx (hf a)⟩

#print axioms effective_nonneg
#print axioms order_iff
#print axioms initial
#print axioms adequate
#print axioms moments
#print axioms normalize_measurable
#print axioms decode_measurable
#print axioms common
#print axioms decoded
#print axioms exact_readout
end CrossingDecode
end

end CrossingDecodePart

section GapsPart

/-!
# Actual differences and the reciprocal variance test

A leading label difference gives a two-sided scale, including an
explicit remainder estimate for every sufficiently late index.
-/
open Filter Topology Tidal
noncomputable section
namespace Crossing

def First (c d : Cube) (h : ℕ) : Prop :=
  (∀ j < h, coord c j = coord d j) ∧ coord c h ≠ coord d h

theorem first_exists {c d : Cube} (hd : c ≠ d) : ∃ h, First c d h := by
  classical
  have h : ∃ j, coord c j ≠ coord d j := by
    by_contra! he
    exact hd (funext fun i => Subtype.ext (he i))
  exact ⟨Nat.find h,(fun j hj => not_not.mp (Nat.find_min h hj)),Nat.find_spec h⟩

variable {F : Cube → Record} {H s u : Record} {c d : Cube} {h : ℕ}

theorem prefix_eq (he : ∀ j < h, coord c j = coord d j) (x : ℝ) :
    initial c x h = initial d x h :=
  Finset.sum_congr rfl fun j hj => congrArg (fun y => y*x^j) (he j (Finset.mem_range.mp hj))

theorem Encodes.gap (hf : Encodes F H s u) (hs : ∀ i, 0 < s i) (hu : Radii u)
    (he : ∀ j < h, coord c j = coord d j) {i : ℕ} (hi : h ≤ i) :
    |(F c i - F d i) / (s i * u i^h) - (coord c h - coord d h)| ≤ 4 * u i := by
  have hc := hf.estimate hu c (Nat.succ_le_succ hi)
  have hd := hf.estimate hu d (Nat.succ_le_succ hi)
  rw [initial_succ, prefix_eq he] at hc
  rw [initial_succ] at hd
  let x := normed H s (F c) i - (initial d (u i) h + coord c h * u i^h)
  let y := normed H s (F d) i - (initial d (u i) h + coord d h * u i^h)
  have eq : (F c i - F d i) / (s i * u i^h) - (coord c h - coord d h) =
      (x-y) / (u i^h) := by
    have hsi := (hs i).ne'
    have hui := (hu.pos i).ne'
    unfold x y normed
    field_simp
    ring
  rw [eq,abs_div,abs_of_pos (pow_pos (hu.pos i) h),div_le_iff₀ (pow_pos (hu.pos i) h)]
  exact (abs_sub x y).trans ((add_le_add hc hd).trans_eq (by rw [pow_succ]; ring))

theorem Encodes.rate (hf : Encodes F H s u) (hs : ∀ i, 0 < s i) (hu : Radii u)
    (he : ∀ j < h, coord c j = coord d j) :
    Tendsto (fun i => (F c i - F d i) / (s i * u i^h)) atTop (𝓝 (coord c h - coord d h)) := by
  refine Metric.tendsto_atTop.mpr ?_
  intro ε hε
  have ht := hu.tend.const_mul 4
  rw [mul_zero] at ht
  obtain ⟨n,hn⟩ := eventually_atTop.mp (ht.eventually (gt_mem_nhds hε))
  exact ⟨max n h,fun i hi => by
    rw [Real.dist_eq]
    exact (hf.gap hs hu he ((le_max_right _ _).trans hi)).trans_lt
      (hn _ ((le_max_left _ _).trans hi))⟩

theorem Encodes.distinct (hf : Encodes F H s u) (hs : ∀ i, 0 < s i) (hu : Radii u)
    (hne : c ≠ d) : ∀ᶠ i in atTop, F c i ≠ F d i := by
  obtain ⟨h,ha,hb⟩ := first_exists hne
  have ht := (hf.rate hs hu ha).eventually (isOpen_ne.mem_nhds (sub_ne_zero.mpr hb))
  filter_upwards [ht] with i hi
  exact fun he => hi (by simp [he])

#print axioms first_exists
#print axioms prefix_eq
#print axioms Encodes.gap
#print axioms Encodes.rate
#print axioms Encodes.distinct
end Crossing

end
end GapsPart

section ThresholdPart

/-! # Information for every positive variance sequence -/
open Filter Set MeasureTheory Topology Tidal Recoverable
open scoped NNReal ENNReal
noncomputable section
namespace Crossing

def observed (v : Variances) (s u : Record) (c : Cube) :=
  CrossingDecode.readout v s u (coord c)

def output (F : Cube → Record) (v : Variances) (c : Cube) :=
  law v (F c)

instance (F : Cube → Record) (v : Variances) (c : Cube) :
    IsProbabilityMeasure (output F v c) := by unfold output; infer_instance

theorem cont_observed (v : Variances) (s u : Record) : Continuous (observed v s u) :=
  continuous_pi fun j => continuous_subtype_val.comp (continuous_apply j.val)

variable {F : Cube → Record} {H s u : Record} {c d : Cube} {v : Variances}

theorem Encodes.prefix_energy (hf : Encodes F H s u) (hs : ∀ i, 0 < s i)
    (hu : Radii u) (he : observed v s u c = observed v s u d) :
    Summable (Tidal.energy v (F c) (F d)) := by
  by_cases ha : c = d
  · subst d
    have hh : Tidal.energy v (F c) (F c) = 0 := by funext i; simp [Tidal.energy]
    rw [hh]
    exact summable_zero
  obtain ⟨h,hp,hh⟩ := first_exists ha
  have hsum : Summable (fun i => CrossingDecode.effective v s i * u i ^ (2*h)) := by
    by_contra hn
    exact hh (congrFun he ⟨h,hn⟩)
  rw [← summable_nat_add_iff h]
  apply Summable.of_nonneg_of_le _ _ (((summable_nat_add_iff h).mpr hsum).mul_left (16:ℝ))
  · intro n
    unfold Tidal.energy Tidal.precision
    positivity
  intro n
  let i := n+h
  have hhi : h ≤ i+1 := by unfold i; omega
  have hc := hf.estimate hu c hhi
  rw [prefix_eq hp] at hc
  have hd := hf.estimate hu d hhi
  have hb : |normed H s (F c) i - normed H s (F d) i| ≤ 4 * u i ^ h := by
    apply (abs_sub_le _ (initial d (u i) h) _).trans
    rw [abs_sub_comm (initial d (u i) h)]
    linarith
  have hsq := (sq_le_sq₀ (abs_nonneg _) (show 0 ≤ 4 * u i ^ h from
    mul_nonneg (by norm_num) (pow_nonneg (hu.pos i).le _))).mpr hb
  rw [sq_abs] at hsq
  have hpv : 0 ≤ precision v i := by unfold precision; positivity
  have eq : F c i - F d i = s i * (normed H s (F c) i - normed H s (F d) i) := by
    have hsi := (hs i).ne'
    unfold normed
    field_simp
    ring
  change (F c i - F d i)^2 * precision v i ≤
    16 * ((precision v i * s i ^ 2) * u i ^ (2*h))
  rw [eq,mul_pow]
  refine (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left hsq (sq_nonneg (s i))) hpv).trans_eq ?_
  rw [Nat.mul_comm 2 h,pow_mul]
  ring

theorem Encodes.read (hf : Encodes F H s u) (hs : ∀ i, 0 < s i)
    (hu : Radii u) (hv : ∀ i, v i ≠ 0) :
    exactFor (output F v) (observed v s u) :=
  CrossingDecode.exact_readout (H := H) (f := F) (b := coord) hv hs hu.tend
    (fun c j _ => hf.taylor hu c j)

theorem Encodes.energy_iff (hf : Encodes F H s u) (hs : ∀ i, 0 < s i)
    (hu : Radii u) (hv : ∀ i, v i ≠ 0) :
    Summable (Tidal.energy v (F c) (F d)) ↔ observed v s u c = observed v s u d := by
  refine ⟨fun h => ?_, hf.prefix_energy hs hu⟩
  obtain ⟨D,_,hD⟩ := hf.read hs hu hv
  have ha : output F v c ≪ output F v d := law_ac hv h
  obtain ⟨y,hy,hy'⟩ := ((hD c).and (ha.ae_le (hD d))).exists
  exact hy.symm.trans hy'

theorem Encodes.pair (hf : Encodes F H s u) (hs : ∀ i, 0 < s i)
    (hu : Radii u) (hv : ∀ i, v i ≠ 0) (c d : Cube) :
    (observed v s u c = observed v s u d →
      output F v c ≪ output F v d ∧ output F v d ≪ output F v c) ∧
    (observed v s u c ≠ observed v s u d → output F v c ⟂ₘ output F v d) :=
  ⟨fun h => equivalent hv (hf.prefix_energy hs hu h), singular (hf.read hs hu hv)⟩

theorem Encodes.exact (hf : Encodes F H s u) (hs : ∀ i, 0 < s i)
    (hu : Radii u) (hv : ∀ i, v i ≠ 0)
    {T : Type*} [MeasurableSpace T] [Nonempty T] {g : Cube → T} (hg : Measurable g) :
    exactFor (output F v) g ↔ ∀ c d, observed v s u c = observed v s u d → g c = g d :=
  classification (cont_observed v s u).measurable
    (isCompact_range (cont_observed v s u)).measurableSet
    (hf.read hs hu hv) (fun _ _ he => law_ac hv (hf.prefix_energy hs hu he)) hg

#print axioms cont_observed
#print axioms Encodes.prefix_energy
#print axioms Encodes.read
#print axioms Encodes.energy_iff
#print axioms Encodes.pair
#print axioms Encodes.exact
end Crossing

end
end ThresholdPart

section OrdersPart

/-!
# Power thresholds for the normalized observations

The radius is independent of the physical sampling time. The precision
of a normalized sample is the squared signal scale divided by the
variance of the original sample.
-/

open Set Filter Topology MeasureTheory
open Tidal (Record Variances)
open CrossingDecode (effective orders)
noncomputable section
namespace Crossing

def reciprocalRadius (i : ℕ) : ℝ := (1/2 : ℝ) * ((i : ℝ)+1)^(-1 : ℝ)

theorem reciprocal_power :
    reciprocalRadius = BranchJet.powerTime 0 (1/2) 1 := by
  funext i
  rw [BranchJet.powerTime, zero_add, reciprocalRadius]

theorem reciprocal_radii : Radii reciprocalRadius where
  pos i := by
    rw [reciprocalRadius, Real.rpow_neg_one]
    positivity
  half i := by
    rw [reciprocal_power]
    simpa only [zero_add] using
      (BranchJet.power_window 0 (show (0:ℝ) < 1/2 by norm_num) zero_lt_one i).2
  tend := reciprocal_power.symm ▸ BranchJet.power_limit 0 (1/2) zero_lt_one

variable {s H : Record} {v : Variances} {q : ℝ} {F : Cube → Record}

theorem effective_ratio (v : Variances) (s : Record) (i : ℕ) :
    effective v s i = s i ^ 2 / (v i : ℝ) := by
  rw [CrossingDecode.effective, Tidal.precision, div_eq_mul_inv, mul_comm]

/-- The harmonic boundary is included. -/
theorem power_orders (hw : ∀ i, s i ^ 2 / (v i : ℝ) = ((i:ℝ)+1)^q) (h : ℕ) :
    h ∈ orders v s reciprocalRadius ↔ 2*(h:ℝ) ≤ q+1 := by
  have he : effective v s = BranchJet.powerWeight q :=
    funext fun i => (effective_ratio v s i).trans (hw i)
  rw [CrossingDecode.order_iff reciprocal_radii.tend, he, reciprocal_power,
    BranchJet.power_at 0 q (by norm_num) zero_lt_one, mul_one]

/-- A geometric radius is smaller than the reciprocal radius. -/
theorem geo_le_reciprocal (i : ℕ) :
    |BranchJet.geoTime 0 (1/2) i - 0| ≤ reciprocalRadius i := by
  have h : (i : ℝ)+1 ≤ (2:ℝ)^i := by
    exact_mod_cast (Nat.succ_le_of_lt (Nat.lt_two_pow_self (n := i)))
  rw [BranchJet.geoTime, sub_zero, zero_add, abs_of_pos (by positivity),
    reciprocalRadius, Real.rpow_neg_one, inv_pow]
  exact mul_le_mul_of_nonneg_left (inv_anti₀ (by positivity) h) (by norm_num)

/-- Effective precision 2^(i²) suffices for every order on the same radii. -/
theorem geo_orders (hw : ∀ i, s i ^ 2 / (v i : ℝ) = (2:ℝ)^(i^2)) (h : ℕ) :
    h ∈ orders v s reciprocalRadius := by
  intro hsum
  have hle : (1/2:ℝ)^(2*h) ≤ 0 := by
    apply ge_of_tendsto hsum.tendsto_atTop_zero
    filter_upwards [eventually_ge_atTop (2*h)] with i hi
    have he : effective v s i = BranchJet.geoWeight i :=
      (effective_ratio v s i).trans (hw i)
    rw [he, mul_comm (BranchJet.geoWeight i)]
    exact (BranchJet.geo_moment 0 (show (0:ℝ) < 1/2 by norm_num) hi).trans
      (mul_le_mul_of_nonneg_right
        (pow_le_pow_left₀ (abs_nonneg _) (geo_le_reciprocal i) _)
        (BranchJet.geo_pos i).le)
  exact (not_le_of_gt (by positivity)) hle

/-- Construct raw variances for any prescribed positive effective precision. -/
def rawVariance (s W : Record) (i : ℕ) := (s i ^ 2 / W i).toNNReal

theorem raw_pos {W : Record} (hs : ∀ i, 0 < s i) (hW : ∀ i, 0 < W i) (i : ℕ) :
    rawVariance s W i ≠ 0 :=
  (Real.toNNReal_pos.mpr (div_pos (sq_pos_of_pos (hs i)) (hW i))).ne'

theorem raw_ratio {W : Record} (hs : ∀ i, 0 < s i) (hW : ∀ i, 0 < W i) (i : ℕ) :
    s i ^ 2 / (rawVariance s W i : ℝ) = W i := by
  have hpos := div_pos (sq_pos_of_pos (hs i)) (hW i)
  have he : (rawVariance s W i : ℝ) = s i ^ 2 / W i := by
    rw [rawVariance, Real.toNNReal_of_nonneg hpos.le]
    rfl
  rw [he, div_div_eq_mul_div, mul_comm, mul_div_cancel_right₀ _ (sq_pos_of_pos (hs i)).ne']

theorem raw_power_orders (hs : ∀ i, 0 < s i) (q : ℝ) (h : ℕ) :
    h ∈ orders (rawVariance s (BranchJet.powerWeight q)) s reciprocalRadius ↔
      2*(h:ℝ) ≤ q+1 :=
  power_orders (raw_ratio hs (BranchJet.power_pos q)) h

/-- Exactly the first m entries are selected, including the empty prefix. -/
theorem raw_prefix (hs : ∀ i, 0 < s i) (m h : ℕ) :
    h ∈ orders (rawVariance s (BranchJet.powerWeight (2*(m:ℝ)-2))) s reciprocalRadius ↔
      h < m := by
  rw [raw_power_orders hs]
  constructor
  · intro hh
    by_contra! hle
    have hle' : (m:ℝ) ≤ h := by exact_mod_cast hle
    linarith
  · intro hh
    have hh' : (h:ℝ)+1 ≤ m := by exact_mod_cast (Nat.succ_le_of_lt hh)
    linarith

theorem raw_geo_orders (hs : ∀ i, 0 < s i) (h : ℕ) :
    h ∈ orders (rawVariance s BranchJet.geoWeight) s reciprocalRadius :=
  geo_orders (raw_ratio hs BranchJet.geo_pos) h

/-- The decoder takes values in the original Hilbert cube. It also works
on a single event of additive errors simultaneously for every label. -/
theorem geo_recovery (hs : ∀ i, 0 < s i) (hf : Encodes F H s reciprocalRadius)
    (hw : ∀ i, s i ^ 2 / (v i : ℝ) = (2:ℝ)^(i^2)) :
    ∃ D : Record → Cube, Measurable D ∧
      (∀ c, ∀ᵐ y ∂Tidal.law v (F c), D y = c) ∧
      ∀ᵐ z ∂GaussianNoise.centered v, ∀ c, D (fun i => F c i + z i) = c := by
  have hv (i : ℕ) : v i ≠ 0 := by
    intro he
    have h := hw i
    rw [he, NNReal.coe_zero, div_zero] at h
    exact (BranchJet.geo_pos i).ne h
  let p (j : ℕ) : orders v s reciprocalRadius := ⟨j, geo_orders hw j⟩
  let D (y : Record) (j : ℕ) := projIcc (0:ℝ) 1 zero_le_one
    (CrossingDecode.decode v H s reciprocalRadius y (p j))
  have hm : Measurable D := Measurable.of_eval fun j =>
    continuous_projIcc.measurable.comp ((measurable_pi_apply (p j)).comp
      (CrossingDecode.decode_measurable v H s reciprocalRadius))
  have ht (c : Cube) : ∀ h ∈ orders v s reciprocalRadius, Noise.Taylor reciprocalRadius
      (CrossingDecode.normalize H s (F c)) (coord c) h :=
    fun h _ => hf.taylor reciprocal_radii c h
  have hdecode (c : Cube) (y : Record)
      (he : CrossingDecode.decode v H s reciprocalRadius y =
        CrossingDecode.readout v s reciprocalRadius (coord c)) : D y = c := by
    funext j
    unfold D
    rw [he]
    exact projIcc_val zero_le_one (c j)
  refine ⟨D, hm, ?_, ?_⟩
  · intro c
    exact (CrossingDecode.decoded hv hs reciprocal_radii.tend (ht c)).mono (hdecode c)
  · filter_upwards [CrossingDecode.common hv hs reciprocal_radii.tend] with z hz
    exact fun c => hdecode c _ (hz H (F c) (coord c) (ht c))

theorem raw_geo_recovery (hs : ∀ i, 0 < s i) (hf : Encodes F H s reciprocalRadius) :
    Recoverable.exactFor (fun c => Tidal.law (rawVariance s BranchJet.geoWeight) (F c)) id := by
  obtain ⟨D,hm,hd,_⟩ := geo_recovery hs hf (raw_ratio hs BranchJet.geo_pos)
  exact ⟨D,hm,hd⟩

#print axioms reciprocal_power
#print axioms reciprocal_radii
#print axioms effective_ratio
#print axioms power_orders
#print axioms geo_le_reciprocal
#print axioms geo_orders
#print axioms raw_pos
#print axioms raw_ratio
#print axioms raw_power_orders
#print axioms raw_prefix
#print axioms raw_geo_orders
#print axioms geo_recovery
#print axioms raw_geo_recovery

end Crossing
end

end OrdersPart

section QuestionsPart

/-!
# All Borel questions, including a common event of additive errors

Necessity requires only almost sure correctness separately at each
label. A single measurable rule with a shared event suffices whenever
the answer is determined by the selected coordinates.
-/
open Set Filter Topology MeasureTheory Tidal Recoverable
open scoped NNReal
noncomputable section
namespace Crossing
variable {F : Cube → Record} {H s u : Record} {v : Variances}
variable {T : Type*} [MeasurableSpace T] [Nonempty T]

def commonRule (F : Cube → Record) (v : Variances) (g : Cube → T) : Prop :=
  ∃ D : Record → T, Measurable D ∧
    (∀ c, ∀ᵐ y ∂output F v c, D y = g c) ∧
    ∀ᵐ z ∂GaussianNoise.centered v, ∀ c, D (fun i => F c i + z i) = g c

theorem Encodes.common_iff (hf : Encodes F H s u) (hs : ∀ i, 0 < s i)
    (hu : Radii u) (hv : ∀ i, v i ≠ 0) {g : Cube → T} (hg : Measurable g) :
    commonRule F v g ↔ exactFor (output F v) g := by
  constructor
  · rintro ⟨D,hD,hr,_⟩
    exact ⟨D,hD,hr⟩
  · intro hex
    have hc := (hf.exact hs hu hv hg).mp hex
    obtain ⟨f,hf',he⟩ := factor (cont_observed v s u).measurable
      (isCompact_range (cont_observed v s u)).measurableSet hg hc
    refine ⟨f ∘ CrossingDecode.decode v H s u,
      hf'.comp (CrossingDecode.decode_measurable _ _ _ _),?_,?_⟩
    · intro c
      have h : ∀ᵐ y ∂output F v c,
          CrossingDecode.decode v H s u y = observed v s u c :=
        CrossingDecode.decoded hv hs hu.tend (fun j _ => hf.taylor hu c j)
      exact h.mono fun _ hy => (congrArg f hy).trans (he c)
    · filter_upwards [CrossingDecode.common hv hs hu.tend] with z hz
      intro c
      exact (congrArg f (hz H (F c) (coord c) (fun j _ => hf.taylor hu c j))).trans (he c)

theorem Encodes.all_coordinates (hf : Encodes F H s u) (hs : ∀ i, 0 < s i)
    (hu : Radii u) (hv : ∀ i, v i ≠ 0) :
    exactFor (output F v) id ↔ ∀ j, j ∈ CrossingDecode.orders v s u := by
  rw [hf.exact hs hu hv measurable_id]
  constructor
  · intro hinj j
    by_contra hj
    let a : Cube := fun _ => ⟨0,by simp⟩
    let b : Cube := fun i => if i = j then ⟨1,by simp⟩ else a i
    have he : observed v s u a = observed v s u b := by
      funext i
      have hne : i.val ≠ j := fun h => hj (h ▸ i.property)
      change coord a i.val = coord b i.val
      simp only [coord,b,ite_eq_right hne]
    have hh : coord a j = coord b j := congrArg (fun c => coord c j) (hinj _ _ he)
    simp [a,b,coord] at hh
  · intro h c d he
    exact funext fun j => Subtype.ext (congrFun he ⟨j,h j⟩)

theorem prefix_classification (hf : Encodes F H s reciprocalRadius) (hs : ∀ i, 0 < s i)
    (m : ℕ) {g : Cube → T} (hg : Measurable g) :
    exactFor (output F (rawVariance s (BranchJet.powerWeight (2*(m:ℝ)-2)))) g ↔
      ∀ c d : Cube, (∀ j < m, c j = d j) → g c = g d := by
  rw [hf.exact hs reciprocal_radii (raw_pos hs (BranchJet.power_pos _)) hg]
  constructor
  · intro H c d h
    apply H
    funext j
    change coord c j.val = coord d j.val
    unfold coord
    rw [h j.val ((raw_prefix hs m _).mp j.property)]
  · intro H c d h
    exact H c d (fun j hj => Subtype.ext (congrFun h ⟨j,(raw_prefix hs m j).mpr hj⟩))

#print axioms Encodes.common_iff
#print axioms Encodes.all_coordinates
#print axioms prefix_classification
end Crossing

end
end QuestionsPart

section PhysicalGapPart

/-!
# Observable gaps and the selected orders

A pair of labels that first differ at coordinate h tests that order.
The absolute gap at the first coordinate also recovers the asymptotic
scale, so the selected orders can be computed from two fixed records.
-/
open Asymptotics Filter Topology Tidal
open CrossingDecode (orders)
noncomputable section
namespace Crossing

def zero : Cube := fun _ => ⟨0, le_rfl, zero_le_one⟩

def spike (h : ℕ) : Cube := fun j =>
  if j = h then ⟨1, zero_le_one, le_rfl⟩ else zero j

def anchor (F : Cube → Record) : Record :=
  fun i => |F (spike 0) i - F zero i|

theorem first_spike (h : ℕ) : First (spike h) zero h := by
  constructor
  · intro j hj
    simp [coord, spike, hj.ne]
  · simp [coord, spike, zero]

variable {F : Cube → Record} {H s u : Record} {c d : Cube} {h : ℕ} {v : Variances}

theorem First.observed_ne_iff (hcd : First c d h) (hu : Radii u) :
    observed v s u c ≠ observed v s u d ↔ h ∈ orders v s u := by
  constructor
  · intro hne
    by_contra hn
    apply hne
    funext j
    refine hcd.1 j.val (lt_of_not_ge fun hj => hn ?_)
    rcases hj.eq_or_lt with he | hl
    · rw [he]
      exact j.property
    · exact CrossingDecode.initial hu.tend _ j.property h hl
  · exact fun hh he => hcd.2 (congrFun he ⟨h, hh⟩)

theorem Encodes.first_energy (hf : Encodes F H s u) (hs : ∀ i, 0 < s i)
    (hu : Radii u) (hv : ∀ i, v i ≠ 0) (hcd : First c d h) :
    ¬ Summable (Tidal.energy v (F c) (F d)) ↔ h ∈ orders v s u :=
  (not_congr (hf.energy_iff hs hu hv)).trans (hcd.observed_ne_iff hu)

theorem Encodes.spike_energy (hf : Encodes F H s u) (hs : ∀ i, 0 < s i)
    (hu : Radii u) (hv : ∀ i, v i ≠ 0) (h : ℕ) :
    h ∈ orders v s u ↔ ¬ Summable (Tidal.energy v (F (spike h)) (F zero)) :=
  (hf.first_energy hs hu hv (first_spike h)).symm

theorem Encodes.anchor_rate (hf : Encodes F H s u) (hs : ∀ i, 0 < s i) (hu : Radii u) :
    Tendsto (fun i => anchor F i / s i) atTop (𝓝 1) := by
  have hsa (i : ℕ) : |s i| = s i := abs_of_pos (hs i)
  simpa [anchor, abs_div, hsa, coord, spike, zero] using (hf.rate hs hu (first_spike 0).1).abs

/-- A finite number of vanishing anchor gaps does not affect the selected orders. -/
theorem Encodes.anchor_orders (hf : Encodes F H s u) (hs : ∀ i, 0 < s i)
    (hu : Radii u) (v : Variances) :
    orders v (anchor F) u = orders v s u := by
  have he : anchor F ~[atTop] s := isEquivalent_of_tendsto_one (hf.anchor_rate hs hu)
  have hp : Tidal.precision v ~[atTop] Tidal.precision v := IsEquivalent.refl
  ext h
  have hr : u ^ (2*h) ~[atTop] u ^ (2*h) := IsEquivalent.refl
  exact not_congr (((hp.mul (he.pow 2)).mul hr).summable_iff_nat)

#print axioms first_spike
#print axioms First.observed_ne_iff
#print axioms Encodes.first_energy
#print axioms Encodes.spike_energy
#print axioms Encodes.anchor_rate
#print axioms Encodes.anchor_orders

end Crossing
end

end PhysicalGapPart

section SingleNoisePart

/-!
# One fixed variance sequence for every prefix length

Scaling down the signal in each row can realize any eventually smaller
positive effective weight sequence, up to finitely many terms. The raw
noise law remains unchanged. The choice of radii is also fixed.
-/

open Filter
open Tidal (Record Variances)
open CrossingDecode (effective orders)
noncomputable section
namespace Crossing

variable {s V W : Record}

/-- The square root converts the precision ratio to an amplitude ratio. -/
def reducedScale (s V W : Record) (i : ℕ) : ℝ :=
  s i * min 1 (Real.sqrt (W i / V i))

theorem reducedScale_bounds (hs : ∀ i, 0 < s i)
    (hV : ∀ i, 0 < V i) (hW : ∀ i, 0 < W i) (i : ℕ) :
    0 < reducedScale s V W i ∧ reducedScale s V W i ≤ s i := by
  have hp := Real.sqrt_pos.mpr (div_pos (hW i) (hV i))
  exact ⟨mul_pos (hs i) (lt_min zero_lt_one hp),
    mul_le_of_le_one_right (hs i).le (min_le_left _ _)⟩

theorem reducedScale_effective (hs : ∀ i, 0 < s i)
    (hV : ∀ i, 0 < V i) (hW : ∀ i, 0 < W i) {i : ℕ} (hi : W i ≤ V i) :
    effective (rawVariance s V) (reducedScale s V W) i = W i := by
  have hle : Real.sqrt (W i / V i) ≤ 1 := by
    rw [Real.sqrt_le_iff]
    exact ⟨zero_le_one, by simpa only [one_pow] using (div_le_one (hV i)).mpr hi⟩
  rw [effective_ratio, reducedScale, min_eq_right hle, mul_pow,
    Real.sq_sqrt (div_pos (hW i) (hV i)).le, mul_div_right_comm,
    raw_ratio hs hV]
  exact mul_div_cancel₀ _ (hV i).ne'

/-- A positive target weight dominated on a tail gives the same orders as
the corresponding change of raw variance, at any sequence of radii. -/
theorem reducedScale_orders (hs : ∀ i, 0 < s i)
    (hV : ∀ i, 0 < V i) (hW : ∀ i, 0 < W i)
    (hle : ∀ᶠ i in atTop, W i ≤ V i) (u : Record) (h : ℕ) :
    h ∈ orders (rawVariance s V) (reducedScale s V W) u ↔
      h ∈ orders (rawVariance s W) s u := by
  apply not_congr
  apply summable_congr_atTop
  filter_upwards [hle] with i hi
  rw [reducedScale_effective hs hV hW hi, effective_ratio, raw_ratio hs hW]

/-- The exponent is real, so m = 0 gives the summable power −2. -/
theorem prefix_power_le_geo (m : ℕ) :
    ∀ᶠ i in atTop, BranchJet.powerWeight (2*(m:ℝ)-2) i ≤ BranchJet.geoWeight i := by
  filter_upwards [eventually_ge_atTop (2*m)] with i hi
  have hbase : 1 ≤ (i:ℝ) + 1 := by simp
  have hexp : 2*(m:ℝ)-2 ≤ ((2*m : ℕ):ℝ) := by push_cast; linarith
  have hpow : (i:ℝ)+1 ≤ (2:ℝ)^i := by
    exact_mod_cast (Nat.succ_le_of_lt (Nat.lt_two_pow_self (n := i)))
  have hmul : i * (2*m) ≤ i^2 := by simpa only [sq] using Nat.mul_le_mul_left i hi
  calc
    BranchJet.powerWeight (2*(m:ℝ)-2) i ≤ ((i:ℝ)+1)^((2*m : ℕ):ℝ) :=
      Real.rpow_le_rpow_of_exponent_le hbase hexp
    _ = ((i:ℝ)+1)^(2*m) := Real.rpow_natCast _ _
    _ ≤ ((2:ℝ)^i)^(2*m) := pow_le_pow_left₀ (by positivity) hpow _
    _ = (2:ℝ)^(i*(2*m)) := (pow_mul _ _ _).symm
    _ ≤ BranchJet.geoWeight i := pow_le_pow_right₀ (by norm_num) hmul

/-- The same raw noise law supports all finite prefix lengths, including zero. -/
theorem single_noise_prefix (hs : ∀ i, 0 < s i) (m : ℕ) :
    ∃ r : Record, (∀ i, 0 < r i ∧ r i ≤ s i) ∧
      ∀ h, h ∈ orders (rawVariance s BranchJet.geoWeight) r reciprocalRadius ↔ h < m := by
  have hW := BranchJet.power_pos (2*(m:ℝ)-2)
  refine ⟨_, reducedScale_bounds hs BranchJet.geo_pos hW, fun h => ?_⟩
  exact (reducedScale_orders hs BranchJet.geo_pos hW (prefix_power_le_geo m)
    reciprocalRadius h).trans (raw_prefix hs m h)

/-- With one instrument the original amplitudes expose every order and
smaller amplitudes realize any prescribed finite prefix. -/
theorem single_noise (hs : ∀ i, 0 < s i) :
    ∃ v : Variances, (∀ i, v i ≠ 0) ∧ (∀ h, h ∈ orders v s reciprocalRadius) ∧
      ∀ m : ℕ, ∃ r : Record, (∀ i, 0 < r i ∧ r i ≤ s i) ∧
        ∀ h, h ∈ orders v r reciprocalRadius ↔ h < m :=
  ⟨rawVariance s BranchJet.geoWeight, raw_pos hs BranchJet.geo_pos,
    raw_geo_orders hs, single_noise_prefix hs⟩

#print axioms reducedScale_bounds
#print axioms reducedScale_effective
#print axioms reducedScale_orders
#print axioms prefix_power_le_geo
#print axioms single_noise_prefix
#print axioms single_noise

end Crossing
end

end SingleNoisePart

section ProfilesPart

/-!
# One variance sequence with subfamilies of every information depth

Each exact branch record in the retained box is available before the
positive variances are fixed. The menu and its interpretation as a
family of signals must be known to the decoder.
-/

open Set Function Filter Topology Tidal Recoverable
open scoped NNReal
noncomputable section
namespace Crossing
variable {F : Cube → Record} {H s u : Record} {v : Variances}

def SectionOf (F : Cube → Record) (L : Cube → Cube) (H r u : Record) :=
  Continuous L ∧ Injective L ∧ (∀ i, 0 < r i) ∧
    ∀ c n, F (L c) n = H n - r n + r n * initial c (u n) (n+1)

theorem SectionOf.encodes {L : Cube → Cube} (h : SectionOf F L H s u) (hu : Radii u) :
    Encodes (F ∘ L) (fun n => H n - s n) s u := by
  intro c i
  rw [normed,Function.comp_apply,h.2.2.2,add_sub_cancel_left,
    mul_div_cancel_left₀ _ (h.2.2.1 i).ne',sub_self,abs_zero]
  exact pow_nonneg (hu.pos i).le _

theorem SectionOf.anchor_exact {L : Cube → Cube} (h : SectionOf F L H s u) :
    anchor (F ∘ L) = s := by
  funext n
  have ha : initial zero (u n) (n+1) = 0 := by simp [initial,coord,zero]
  have hb : initial (spike 0) (u n) (n+1) = 1 := by
    unfold initial
    rw [Finset.sum_eq_single 0]
    · simp [coord,spike]
    · intro j _ hj
      simp [coord,spike,hj,zero]
    · simp
  rw [anchor,Function.comp_apply,Function.comp_apply,h.2.2.2,h.2.2.2,ha,hb,mul_one,mul_zero,
    add_zero,add_sub_cancel_left,abs_of_pos (h.2.2.1 n)]

theorem SectionOf.first_gap {L : Cube → Cube} (h : SectionOf F L H s u) (hu : Radii u)
    {c d : Cube} {j : ℕ} (hj : First c d j) :
    Tendsto (fun i => (F (L c) i - F (L d) i) / (anchor (F ∘ L) i * u i^j))
      atTop (𝓝 (coord c j - coord d j)) := by
  rw [h.anchor_exact]
  exact (h.encodes hu).rate h.2.2.1 hu hj.1

theorem SectionOf.prefix_iff {L : Cube → Cube} (h : SectionOf F L H s u) (hu : Radii u)
    (hv : ∀ i, v i ≠ 0) {m : ℕ} (hord : ∀ j, j ∈ CrossingDecode.orders v s u ↔ j < m)
    {T : Type*} [MeasurableSpace T] [Nonempty T] {g : Cube → T} (hg : Measurable g) :
    exactFor (output (F ∘ L) v) g ↔ ∀ c d : Cube, (∀ j < m, c j = d j) → g c = g d := by
  rw [(h.encodes hu).exact h.2.2.1 hu hv hg]
  constructor
  · intro he c d hh
    apply he
    funext j
    change coord c j.val = coord d j.val
    unfold coord
    rw [hh j.val ((hord _).mp j.property)]
  · intro he c d hh
    exact he c d (fun j hj => Subtype.ext (congrFun hh ⟨j,(hord j).mpr hj⟩))

theorem Box.all_depths (h : Box F H s) (hs : ∀ i, 0 < s i) :
    ∃ v : Variances, (∀ i, v i ≠ 0) ∧
      (∃ L, SectionOf F L H s reciprocalRadius ∧ commonRule (F ∘ L) v id) ∧
      ∀ m : ℕ, ∃ r L, (∀ i, 0 < r i ∧ r i ≤ s i) ∧
        SectionOf F L H r reciprocalRadius ∧
        ∀ j, j ∈ CrossingDecode.orders v r reciprocalRadius ↔ j < m := by
  obtain ⟨v,hv,ha,hb⟩ := single_noise hs
  obtain ⟨L,hL,hi,hf,he⟩ := h.encode reciprocal_radii hs
  have hall := (hf.all_coordinates hs reciprocal_radii hv).mpr ha
  refine ⟨v,hv,⟨L,⟨hL,hi,hs,he⟩,
    (hf.common_iff hs reciprocal_radii hv measurable_id).mpr hall⟩,?_⟩
  intro m
  obtain ⟨r,hr,ht⟩ := hb m
  obtain ⟨J,hJ,hji,hj⟩ := (h.narrow hr).polynomial reciprocal_radii
  exact ⟨r,J,hr,⟨hJ,hji,fun i => (hr i).1,hj⟩,ht⟩

#print axioms SectionOf.encodes
#print axioms SectionOf.anchor_exact
#print axioms SectionOf.first_gap
#print axioms SectionOf.prefix_iff
#print axioms Box.all_depths
end Crossing

end
end ProfilesPart
