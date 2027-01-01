import Inference
import Mathlib.MeasureTheory.Measure.RegularityCompacts

section TypicalBasePart

/-!
# Gaussian records and arrays

A row is a real sequence indexed by the natural numbers. The auxiliary
array is a sequence of independent standard Gaussian rows.
-/

open MeasureTheory Filter Topology Tidal
noncomputable section
namespace Typical

def γ : Measure Record := GaussianNoise.centered (fun _ => 1)

instance : IsProbabilityMeasure γ := by
  unfold γ GaussianNoise.centered
  infer_instance

abbrev Rows := ℕ → Record

def Γ : Measure Rows := Measure.infinitePi (fun _ : ℕ => γ)

instance : IsProbabilityMeasure Γ := by
  unfold Γ
  infer_instance

def UnitEnergy (u : Record) : Prop :=
  Tendsto (fun k : ℕ => (∑ i ∈ Finset.range (2^k), (u i)^2) / ((2^k : ℕ) : ℝ)) atTop (𝓝 1)

end Typical

end
end TypicalBasePart

section TypicalPart

/-!
# Typical Gaussian paths and recovery by repeated rows

Independence makes the variance of the mean of a square-integrable
coordinate function decay along the dyadic subsequence at a summable
rate. Applying this to x and x² gives the almost sure statements used
for decoding and for restricting to a compact set of signals.
-/

open MeasureTheory ProbabilityTheory Filter Set Topology Tidal
open scoped NNReal ENNReal
noncomputable section
namespace Typical

/-- Dyadic means of a square-integrable coordinate function tend to its mean. -/
theorem dyadic_mean_ae {φ : ℝ → ℝ} (hφ : Measurable φ)
    (hlp : MemLp φ 2 (gaussianReal 0 1)) {m : ℝ}
    (hm : ∀ i : ℕ, (∫ u : Record, φ (u i) ∂γ) = m) :
    ∀ᵐ u ∂γ, Tendsto (fun k : ℕ =>
      (∑ i ∈ Finset.range (2^k), φ (u i)) / ((2^k : ℕ) : ℝ)) atTop (𝓝 m) := by
  let X : ℕ → Record → ℝ := fun i u => φ (u i)
  have hX (i : ℕ) : MemLp (X i) 2 γ := hlp.comp_measurePreserving
    (measurePreserving_eval_infinitePi (fun _ : ℕ => gaussianReal 0 1) i)
  have hind : iIndepFun X γ :=
    (GaussianNoise.independent (fun _ => 1)).comp (fun _ => φ) (fun _ => hφ)
  let V := variance φ (gaussianReal 0 1)
  have hv (i : ℕ) : variance (X i) γ = V := by
    have h := variance_map (X := φ) (μ := γ) hφ.aemeasurable
      (measurable_pi_apply i).aemeasurable
    unfold γ at h
    rw [GaussianNoise.marginal] at h
    exact h.symm
  let N : ℕ → ℝ := fun k => ((2 ^ k : ℕ) : ℝ)
  let Y : ℕ → Record → ℝ := fun k => ∑ i ∈ Finset.range (2^k), X i
  have hY (k : ℕ) : MemLp (Y k) 2 γ :=
    memLp_finsetSum' _ fun i _ => hX i
  have hmean (k : ℕ) : (∫ u, Y k u ∂γ) = N k * m := by
    simp only [Y, Finset.sum_apply]
    rw [integral_finsetSum _ (fun i _ => (hX i).integrable (by norm_num))]
    have h (i : ℕ) : (∫ u, X i u ∂γ) = m := hm i
    simp only [h, Finset.sum_const, Finset.card_range, nsmul_eq_mul, N]
  have hvar (k : ℕ) : (∫ u, (Y k u - N k * m)^2 ∂γ) = N k * V := by
    have h : variance (Y k) γ = ∑ i ∈ Finset.range (2^k), variance (X i) γ :=
      IndepFun.variance_sum (fun i _ => hX i) fun _ _ _ _ hij => hind.indepFun hij
    rw [variance_eq_integral (hY k).aemeasurable, hmean] at h
    simpa only [hv, Finset.sum_const, Finset.card_range, nsmul_eq_mul, N] using h
  let Z : ℕ → Record → ℝ := fun k u => (Y k u - N k * m) / N k
  have hi (k : ℕ) : Integrable (fun u => Z k u ^ 2) γ := by
    simp only [Z, div_pow]
    exact ((hY k).sub (memLp_const (N k * m))).integrable_sq.div_const _
  have hs : Summable (fun k => ∫ u, Z k u ^ 2 ∂γ) := by
    refine (summable_geometric_two.mul_left V).congr fun k => ?_
    simp only [Z, div_pow]
    rw [integral_div, hvar]
    simp only [N, Nat.cast_pow, Nat.cast_ofNat, one_pow]
    field_simp
  filter_upwards [Noise.summable_squares (Z := Z) hi hs] with u hu
  have hN (k : ℕ) : N k ≠ 0 := by unfold N; positivity
  have he (k : ℕ) : Z k u + m =
      (∑ i ∈ Finset.range (2^k), φ (u i)) / ((2^k : ℕ) : ℝ) := by
    change (Y k u - N k * m) / N k + m = _
    rw [← div_sub' (hN k), sub_add_cancel]
    simp only [Y, Finset.sum_apply, X, N]
  simpa only [he, zero_add] using hu.add_const m

/-- The square of a standard Gaussian has finite variance. -/
theorem memLp_square : MemLp (fun x : ℝ => x^2) 2 (gaussianReal 0 1) := by
  apply (memLp_two_iff_integrable_sq (by fun_prop)).mpr
  have h := (memLp_id_gaussianReal' (μ := 0) (v := 1) ((4 : ℕ) : ℝ≥0∞)
    (by simp)).integrable_norm_pow (by decide)
  simpa only [id_eq, Real.norm_eq_abs, show (4 : ℕ) = 2 * 2 from rfl, pow_mul, sq_abs] using h

theorem unitEnergy_ae : ∀ᵐ u ∂γ, UnitEnergy u := by
  apply dyadic_mean_ae (φ := fun x => x^2) (by fun_prop) memLp_square (m := 1)
  intro i
  simpa only [sq, NNReal.coe_one, γ] using GaussianNoise.diagonal (fun _ => 1) i

theorem measurableSet_unitEnergy : MeasurableSet {u | UnitEnergy u} := by
  unfold UnitEnergy
  apply measurableSet_tendsto
  intro k
  exact (Finset.measurable_sum _ fun i _ => (measurable_pi_apply i).pow_const 2).div_const _

theorem compact_unitEnergy :
    ∃ K : Set Record, IsCompact K ∧ 0 < γ K ∧ ∀ u ∈ K, UnitEnergy u := by
  have he : {u | UnitEnergy u} =ᵐ[γ] (univ : Set Record) := by
    filter_upwards [unitEnergy_ae] with u hu
    exact propext ⟨fun _ => mem_univ _, fun _ => hu⟩
  have hp : 0 < γ {u | UnitEnergy u} := by rw [measure_congr he, measure_univ]; exact one_pos
  obtain ⟨K, hsub, hK, hpos⟩ := measurableSet_unitEnergy.exists_lt_isCompact hp
  exact ⟨K, hK, hpos, fun _ hu => hsub hu⟩

/-- The mean of the first 2^k entries of a row. -/
def rowMean (k : ℕ) (z : Record) : ℝ :=
  (∑ j ∈ Finset.range (2^k), z j) / ((2^k : ℕ) : ℝ)

theorem rowMean_ae : ∀ᵐ u ∂γ, Tendsto (fun k => rowMean k u) atTop (𝓝 0) :=
  dyadic_mean_ae (φ := id) measurable_id (memLp_id_gaussianReal' 2 (by norm_num))
    (GaussianNoise.mean (fun _ => 1))

/-- The same error event works for all rows. -/
theorem all_rows_ae :
    ∀ᵐ z ∂Γ, ∀ i : ℕ, Tendsto (fun k => rowMean k (z i)) atTop (𝓝 0) := by
  apply ae_all_iff.mpr
  intro i
  exact (measurePreserving_eval_infinitePi (fun _ : ℕ => γ) i).quasiMeasurePreserving.ae
    rowMean_ae

def decode (A : ℝ) (y : Rows) : Record := fun i =>
  limsup (fun k => rowMean k (y i)) atTop / A

theorem measurable_decode (A : ℝ) : Measurable (decode A) := by
  apply Measurable.of_eval
  intro i
  apply Measurable.div_const
  apply Measurable.limsup
  intro k
  exact (Finset.measurable_sum _ fun j _ =>
    (measurable_pi_apply j).comp (measurable_pi_apply i)).div_const _

theorem rowMean_add (k : ℕ) (b : ℝ) (z : Record) :
    rowMean k (fun j => b + z j) = b + rowMean k z := by
  unfold rowMean
  rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul, add_div]
  congr 1
  field_simp

theorem decode_ae {A : ℝ} (hA : 0 < A) :
    ∀ᵐ z ∂Γ, ∀ u : Record, decode A (fun i j => A * u i + z i j) = u := by
  filter_upwards [all_rows_ae] with z hz
  intro u
  funext i
  have h : Tendsto (fun k => rowMean k (fun j => A * u i + z i j)) atTop (𝓝 (A * u i)) := by
    simp only [rowMean_add]
    simpa only [add_zero] using (hz i).const_add (A * u i)
  unfold decode
  rw [h.limsup_eq]
  field_simp

#print axioms dyadic_mean_ae
#print axioms memLp_square
#print axioms unitEnergy_ae
#print axioms measurableSet_unitEnergy
#print axioms compact_unitEnergy
#print axioms rowMean_ae
#print axioms all_rows_ae
#print axioms measurable_decode
#print axioms rowMean_add
#print axioms decode_ae

end Typical

end
end TypicalPart

section ScorePart

/-!
# A sign test on the primary readings

For a given direction u the dyadic averages of the noise scores converge
to zero almost surely. The exceptional set may depend on u. A separate
deterministic estimate works for all pairs of unit-energy sequences when
the amplitude exceeds one.
-/

open MeasureTheory Filter Topology Set
open Tidal (Record)
noncomputable section
namespace Score

def γ : Measure Record := GaussianNoise.centered (fun _ => 1)

def moment (u : Record) (k : ℕ) : ℝ :=
  (∑ i ∈ Finset.range (2^k), (u i)^2) / ((2^k : ℕ) : ℝ)

def UnitEnergy (u : Record) : Prop := Tendsto (moment u) atTop (𝓝 1)

def score (u y : Record) (k : ℕ) : ℝ :=
  (∑ i ∈ Finset.range (2^k), u i * y i) / ((2^k : ℕ) : ℝ)

def primary (A : ℝ) (b : Bool) (u z : Record) (i : ℕ) : ℝ :=
  (if b then A else -A) * u i + z i

def bit (u y : Record) : Bool := if 0 < limsup (score u y) atTop then true else false

theorem measurable_score (k : ℕ) :
    Measurable (fun p : Record × Record => score p.1 p.2 k) := by
  unfold score
  apply Measurable.div_const
  apply Finset.measurable_sum
  intro i _
  exact ((measurable_pi_apply i).comp measurable_fst).mul
    ((measurable_pi_apply i).comp measurable_snd)

theorem measurable_bit : Measurable (fun p : Record × Record => bit p.1 p.2) := by
  have hm := Measurable.limsup
    (f := fun k (p : Record × Record) => score p.1 p.2 k) measurable_score
  unfold bit
  apply Measurable.ite _ measurable_const measurable_const
  exact measurableSet_lt measurable_const hm

theorem primary_score (A : ℝ) (b : Bool) (u z : Record) (k : ℕ) :
    score u (primary A b u z) k =
      (if b then A else -A) * moment u k + score u z k := by
  unfold score primary moment
  rw [← mul_div_assoc, ← add_div, Finset.mul_sum, ← Finset.sum_add_distrib]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  ring

theorem score_second (u : Record) (k : ℕ) :
    Integrable (fun z => score u z k ^ 2) γ ∧
      (∫ z, score u z k ^ 2 ∂γ) = moment u k * ((2:ℝ)⁻¹)^k := by
  have hm : Noise.Moments γ (fun i (z : Record) => z i) (fun _ => 1) := by
    have h := GaussianNoise.moments (v := fun _ => 1) (fun _ => one_ne_zero)
    have hw : GaussianNoise.precision (fun _ => 1) = fun _ => 1 := by
      funext i
      simp only [GaussianNoise.precision, NNReal.coe_one, inv_one]
    rw [hw] at h
    exact h
  obtain ⟨hi,he⟩ := Noise.sum_second hm (Finset.range (2^k)) u
  simp only [score, div_pow]
  refine ⟨hi.div_const _, ?_⟩
  rw [integral_div, he]
  simp only [moment, inv_one, mul_one, Nat.cast_pow, Nat.cast_ofNat, inv_pow]
  ring

/-- Only the fixed direction and its limiting energy enter this noise event. -/
theorem noise_ae {u : Record} (hu : UnitEnergy u) :
    ∀ᵐ z ∂γ, Tendsto (score u z) atTop (𝓝 0) := by
  apply Noise.summable_squares (Z := fun k z => score u z k) (fun k => (score_second u k).1)
  obtain ⟨M,hM⟩ := (show Tendsto (moment u) atTop (𝓝 1) from hu).bddAbove_range
  have hg := summable_geometric_of_lt_one (r := (2:ℝ)⁻¹) (by norm_num) (by norm_num)
  refine Summable.of_nonneg_of_le (fun k => integral_nonneg (fun _ => sq_nonneg _))
    ?_ (hg.mul_left M)
  intro k
  rw [(score_second u k).2]
  exact mul_le_mul_of_nonneg_right (hM (mem_range_self k)) (by positivity)

theorem score_limit {u z : Record} (hu : UnitEnergy u)
    (hz : Tendsto (score u z) atTop (𝓝 0)) (A : ℝ) (b : Bool) :
    Tendsto (score u (primary A b u z)) atTop (𝓝 (if b then A else -A)) := by
  unfold UnitEnergy at hu
  rw [show score u (primary A b u z) =
    (fun k => (if b then A else -A) * moment u k + score u z k)
    from funext (primary_score A b u z)]
  simpa only [mul_one, add_zero] using (hu.const_mul (if b then A else -A)).add hz

/-- For every fixed u the same event works for both signs and all positive
amplitudes. The test does not require the amplitude. -/
theorem ordinary {u : Record} (hu : UnitEnergy u) :
    ∀ᵐ z ∂γ, ∀ A : ℝ, 0 < A → ∀ b : Bool, bit u (primary A b u z) = b := by
  filter_upwards [noise_ae hu] with z hz
  intro A hA b
  rw [bit, (score_limit hu hz A b).limsup_eq]
  cases b
  · simp [not_lt.mpr (neg_nonpos.mpr hA.le)]
  · simp [hA]

theorem score_bound (u z : Record) (k : ℕ) :
    |score u z k| ≤ Real.sqrt (moment u k * moment z k) := by
  rw [← Real.sqrt_sq_eq_abs]
  apply Real.sqrt_le_sqrt
  unfold score moment
  rw [div_pow, div_mul_div_comm, ← sq]
  exact div_le_div_of_nonneg_right
    (Finset.sum_mul_sq_le_sq_mul_sq (Finset.range (2^k)) u z) (by positivity)

theorem limsup_interval {l x r : Record} {a b : ℝ}
    (hl : Tendsto l atTop (𝓝 a)) (hr : Tendsto r atTop (𝓝 b))
    (h : ∀ k, l k ≤ x k ∧ x k ≤ r k) :
    a ≤ limsup x atTop ∧ limsup x atTop ≤ b := by
  have hlo : l ≤ᶠ[atTop] x := Eventually.of_forall fun k => (h k).1
  have hhi : x ≤ᶠ[atTop] r := Eventually.of_forall fun k => (h k).2
  have h1 := limsup_le_limsup hlo hl.isCoboundedUnder_le (hr.isBoundedUnder_le.mono_le hhi)
  have h2 := limsup_le_limsup hhi (hl.isBoundedUnder_ge.mono_ge hlo).isCoboundedUnder_le
    hr.isBoundedUnder_le
  rw [hl.limsup_eq] at h1
  rw [hr.limsup_eq] at h2
  exact ⟨h1,h2⟩

/-- No independence or probabilistic typicality of the pair is assumed. -/
theorem primary_interval {u z : Record} (hu : UnitEnergy u) (hz : UnitEnergy z)
    (A : ℝ) (b : Bool) :
    (if b then A else -A) - 1 ≤ limsup (score u (primary A b u z)) atTop ∧
    limsup (score u (primary A b u z)) atTop ≤ (if b then A else -A) + 1 := by
  unfold UnitEnergy at hu hz
  have he : Tendsto (fun k => Real.sqrt (moment u k * moment z k)) atTop (𝓝 1) := by
    simpa only [one_mul, Real.sqrt_one] using (hu.mul hz).sqrt
  have ht : Tendsto (fun k => (if b then A else -A) * moment u k) atTop
      (𝓝 (if b then A else -A)) := by
    simpa only [mul_one] using hu.const_mul (if b then A else -A)
  apply limsup_interval (ht.sub he) (ht.add he)
  intro k
  rw [primary_score]
  have hb := abs_le.mp (score_bound u z k)
  constructor <;> linarith

/-- One rule works for every pair of unit-energy sequences above one. -/
theorem deterministic {u z : Record} (hu : UnitEnergy u) (hz : UnitEnergy z)
    {A : ℝ} (hA : 1 < A) (b : Bool) : bit u (primary A b u z) = b := by
  have h := primary_interval hu hz A b
  unfold bit
  cases b
  · apply ite_eq_right
    simp only [Bool.false_eq_true, ite_false] at h
    linarith
  · apply ite_eq_left
    simp only [ite_true] at h
    linarith

#print axioms measurable_score
#print axioms measurable_bit
#print axioms primary_score
#print axioms score_second
#print axioms noise_ae
#print axioms score_limit
#print axioms ordinary
#print axioms score_bound
#print axioms limsup_interval
#print axioms primary_interval
#print axioms deterministic

end Score
end

end ScorePart

section SplitCouplePart

/-!
# Gaussian couplings obstructing simultaneous recovery

For every positive-mass class of possible directions and amplitudes
between zero and one, opposite signs can yield the same observations
with two errors that both have the prescribed law. The auxiliary
noise can have any probability law independent of the first stream.
-/

open MeasureTheory ProbabilityTheory Set
open Tidal (Record)
open scoped NNReal ENNReal
noncomputable section
namespace Split

abbrev Aux := ℕ → Record
abbrev sample := Record × Aux
abbrev standard := GaussianNoise.centered (fun _ => 1)

instance standard_probability : IsProbabilityMeasure standard := by
  unfold standard GaussianNoise.centered
  infer_instance

def mix (a b : ℝ) (uv : Record × Record) : Record :=
  fun i => a * uv.1 i + b * uv.2 i

theorem mix_measurable (a b : ℝ) : Measurable (mix a b) := by
  unfold mix
  fun_prop

theorem pair_law {a b : ℝ} (hab : a^2 + b^2 = 1) :
    ((gaussianReal 0 1).prod (gaussianReal 0 1)).map
      (fun p : ℝ × ℝ => a * p.1 + b * p.2) = gaussianReal 0 1 := by
  have h : (⟨a^2,sq_nonneg _⟩ : ℝ≥0) + ⟨b^2,sq_nonneg _⟩ = 1 := by
    exact NNReal.eq hab
  have hl : (gaussianReal 0 1).map (a * ·) ∗ (gaussianReal 0 1).map (b * ·) =
      gaussianReal 0 1 := by
    rw [gaussianReal_map_const_mul, gaussianReal_map_const_mul,
      gaussianReal_conv_gaussianReal, mul_one, mul_one, mul_zero, mul_zero, zero_add]
    exact congrArg (gaussianReal 0) h
  unfold Measure.conv at hl
  rw [Measure.map_prod_map _ _ (by fun_prop) (by fun_prop),
    Measure.map_map (by fun_prop) (by fun_prop)] at hl
  exact hl

/-- Interchange the two indices of an independent array. -/
theorem swap_rows (μ : Measure ℝ) [IsProbabilityMeasure μ] :
    (Measure.infinitePi (fun _ : Fin 2 => Measure.infinitePi (fun _ : ℕ => μ))).map
       (fun x i k => x k i) =
      Measure.infinitePi (fun _ : ℕ => Measure.infinitePi (fun _ : Fin 2 => μ)) := by
  let f := (MeasurableEquiv.curry (Fin 2) ℕ ℝ).symm
  let g := MeasurableEquiv.piCongrLeft (fun _ : ℕ × Fin 2 => ℝ) (Equiv.prodComm (Fin 2) ℕ)
  let h := MeasurableEquiv.curry ℕ (Fin 2) ℝ
  have he : (fun (x : Fin 2 → Record) i k => x k i) = h ∘ g ∘ f := by
    funext x i k
    simp [f,g,h,MeasurableEquiv.piCongrLeft,Equiv.piCongrLeft]
  rw [he, ← Measure.map_map h.measurable (g.measurable.comp f.measurable),
      ← Measure.map_map g.measurable f.measurable]
  unfold f g h
  rw [Measure.infinitePi_map_curry_symm (fun _ : Fin 2 => fun _ : ℕ => μ),
    Measure.infinitePi_map_piCongrLeft (fun _ : ℕ × Fin 2 => μ) (Equiv.prodComm (Fin 2) ℕ),
    Measure.infinitePi_map_curry (fun _ : ℕ => fun _ : Fin 2 => μ)]

theorem mix_law {a b : ℝ} (hab : a^2 + b^2 = 1) :
    (standard.prod standard).map (mix a b) = standard := by
  let μ := gaussianReal 0 1
  let F := fun x : Fin 2 → ℝ => a * x 0 + b * x 1
  have hF : Measurable F := by unfold F; fun_prop
  have hp : (Measure.infinitePi (fun _ : Fin 2 => μ)).map F = μ := by
    rw [Measure.infinitePi_eq_pi]
    have hl := pair_law hab
    change (μ.prod μ).map _ = μ at hl
    rw [← (measurePreserving_finTwoArrow μ).map_eq,
       Measure.map_map (by fun_prop) (MeasurableEquiv.measurable _)] at hl
    exact hl
  let T := fun (x : Fin 2 → Record) (i : ℕ) (k : Fin 2) => x k i
  let U := fun (x : ℕ → Fin 2 → ℝ) (i : ℕ) => F (x i)
  have hT : Measurable T := by unfold T; fun_prop
  have hU : Measurable U := by unfold U; fun_prop
  have ht : mix a b ∘ MeasurableEquiv.finTwoArrow = U ∘ T := rfl
  rw [← (measurePreserving_finTwoArrow standard).map_eq,
      Measure.map_map (mix_measurable a b) (MeasurableEquiv.measurable _), ht,
      ← Measure.map_map hU hT, ← Measure.infinitePi_eq_pi (fun _ : Fin 2 => standard)]
  change ((Measure.infinitePi (fun _ : Fin 2 => Measure.infinitePi
      (fun _ : ℕ => μ))).map (fun x i k => x k i)).map U = _
  rw [swap_rows μ]
  unfold U
  rw [Measure.infinitePi_map_pi _ (f := fun _ : ℕ => F) (fun _ => hF)]
  simp only [hp]
  rfl

def observe (A : ℝ) (u : Record) (s : Bool) (z : sample) : sample :=
  (fun i => (if s then A * u i else -(A * u i)) + z.1 i,
    fun i j => A * u i + z.2 i j)

theorem collide (A b : ℝ) (u v : Record) (w : Aux) :
    observe A u true (mix (-A) b (u,v),w) = observe A u false (mix A b (u,v),w) := by
  apply Prod.ext
  · funext i
    simp only [observe, mix, Bool.false_eq_true, ite_true, ite_false]
    ring
  · rfl

theorem impossible {A : ℝ} (hA : 0 ≤ A) (ha : A ≤ 1)
    {K : Set Record} (hK : 0 < standard K) (ν : Measure Aux) [IsProbabilityMeasure ν]
    (D : sample → Bool) :
    ¬ ∀ᵐ z ∂standard.prod ν, ∀ u ∈ K, ∀ s : Bool, D (observe A u s z) = s := by
  intro h
  let b := Real.sqrt (1-A^2)
  have hs : A^2 + b^2 = 1 := by
    have ha' : 0 ≤ 1-A^2 := by nlinarith
    unfold b
    rw [Real.sq_sqrt ha']
    ring
  let good := fun y : Record => ∀ᵐ w ∂ν, ∀ u ∈ K, ∀ s : Bool, D (observe A u s (y,w)) = s
  have hg : ∀ᵐ z ∂standard, good z := Measure.ae_ae_of_ae_prod h
  have hg' (a : ℝ) (hs' : a^2 + b^2 = 1) :
      ∀ᵐ uv ∂standard.prod standard, good (mix a b uv) := by
    apply ae_of_ae_map (mix_measurable a b).aemeasurable
    rwa [mix_law hs']
  have both := Measure.ae_ae_of_ae_prod
    ((hg' (-A) (by rwa [neg_sq])).and (hg' A hs))
  have hout : ∀ᵐ u ∂standard, u ∉ K := by
    filter_upwards [both] with u hu
    intro huK
    obtain ⟨v,ht,hf⟩ := hu.exists
    obtain ⟨w,ht',hf'⟩ := (ht.and hf).exists
    have htrue := ht' u huK true
    rw [collide, hf' u huK false] at htrue
    exact Bool.false_ne_true htrue
  have hzero : standard K = 0 := by simpa using ae_iff.mp hout
  exact hK.ne' hzero

#print axioms standard_probability
#print axioms mix_measurable
#print axioms pair_law
#print axioms swap_rows
#print axioms mix_law
#print axioms collide
#print axioms impossible
end Split

end
end SplitCouplePart

section SplitRiskPart

/-!
# A lower bound on the outer probability of a simultaneous error
-/
open MeasureTheory Set
open Tidal (Record)
open scoped ENNReal
noncomputable section
namespace Split

theorem failure_bound {A : ℝ} (hA : 0 ≤ A) (ha : A ≤ 1)
    (K : Set Record) (ν : Measure Aux) [IsProbabilityMeasure ν]
    (D : sample → Bool) :
    standard K ≤ 2 * (standard.prod ν)
      {z | ¬ ∀ u ∈ K, ∀ s : Bool, D (observe A u s z) = s} := by
  let b := Real.sqrt (1 - A^2)
  have hs : A^2 + b^2 = 1 := by
    have ha' : 0 ≤ 1-A^2 := by nlinarith
    unfold b
    rw [Real.sq_sqrt ha']
    ring
  let μ := (standard.prod standard).prod ν
  let P := standard.prod ν
  let F := {z | ¬ ∀ u ∈ K, ∀ s : Bool, D (observe A u s z) = s}
  let B := toMeasurable P F
  let T := fun a => Prod.map (mix a b) (id : Aux → Aux)
  have ht (a : ℝ) (hh : a^2 + b^2 = 1) : μ (T a ⁻¹' B) = P F := by
    have hp : MeasurePreserving (mix a b) (standard.prod standard) standard :=
      ⟨mix_measurable a b, mix_law hh⟩
    have ht' : MeasurePreserving (T a) μ P := hp.prod (MeasurePreserving.id ν)
    exact (ht'.measure_preimage (measurableSet_toMeasurable _ _).nullMeasurableSet).trans
      (measure_toMeasurable F)
  let E : Set ((Record × Record) × Aux) := (K ×ˢ univ) ×ˢ univ
  have he : μ E = standard K := by
    unfold μ E
    rw [Measure.prod_prod, Measure.prod_prod, measure_univ, measure_univ, mul_one, mul_one]
  have hsub : E ⊆ (T (-A) ⁻¹' B) ∪ (T A ⁻¹' B) := by
    rintro ⟨⟨u,v⟩,w⟩ ⟨⟨hu,_⟩,_⟩
    by_cases h : D (observe A u true (mix (-A) b (u,v),w)) = true
    · refine Or.inr (subset_toMeasurable P F ?_)
      intro hg
      rw [collide] at h
      exact Bool.false_ne_true ((hg u hu false).symm.trans h)
    exact Or.inl (subset_toMeasurable P F (fun hg => h (hg u hu true)))
  calc
    _ = μ E := he.symm
    _ ≤ μ (T (-A) ⁻¹' B) + μ (T A ⁻¹' B) :=
      (measure_mono hsub).trans (measure_union_le _ _)
    _ = 2 * P F := by rw [ht (-A) (by rwa [neg_sq]), ht A hs, two_mul]

#print axioms failure_bound
end Split

end
end SplitRiskPart

section SplitTheoryPart

/-!
# Two recovery thresholds in a compact signal family

A sign and a direction determine the signal. In the auxiliary coordinates
each direction entry is repeated infinitely often. The primary sequence
contains the signed direction. The same family works at all positive gains.
-/

open Set Filter Topology MeasureTheory
open Tidal (Record)
noncomputable section
namespace Split

def noise : Measure sample := Typical.γ.prod Typical.Γ

instance : IsProbabilityMeasure noise := by unfold noise; infer_instance

def combine (a : Aux → Record) (b : Record → Record → Bool) (y : sample) : Record × Bool :=
  (a y.2, b (a y.2) y.1)

theorem measurable_combine {a : Aux → Record} {b : Record → Record → Bool}
    (ha : Measurable a) (hb : Measurable (fun p : Record × Record => b p.1 p.2)) :
    Measurable (combine a b) := by
  have h : Measurable (fun z : sample => a z.2) := ha.comp measurable_snd
  have hpair : Measurable (fun z : sample => (a z.2,z.1)) := h.prodMk measurable_fst
  exact h.prodMk (hb.comp hpair)

def rule (A : ℝ) := combine (Typical.decode A) Score.bit

theorem measurable_rule (A : ℝ) : Measurable (rule A) :=
  @measurable_combine (Typical.decode A) Score.bit (Typical.measurable_decode A) Score.measurable_bit

#print axioms measurable_combine

def ordinary (A : ℝ) (K : Set Record) : Prop :=
  ∃ D : sample → Record × Bool, Measurable D ∧
    ∀ u ∈ K, ∀ b, ∀ᵐ z ∂noise, D (observe A u b z) = (u,b)

def uniform (A : ℝ) (K : Set Record) : Prop :=
  ∃ D : sample → Record × Bool, Measurable D ∧
    ∀ᵐ z ∂noise, ∀ u ∈ K, ∀ b, D (observe A u b z) = (u,b)

theorem rule_correct {u : Record} {z : sample} {A : ℝ} (b : Bool)
    (h : Typical.decode A (fun i j => A * u i + z.2 i j) = u)
    (hb : Score.bit u (Score.primary A b u z.1) = b) : rule A (observe A u b z) = (u,b) := by
  unfold rule combine observe
  simp only [h]
  have he : (fun i => (if b then A * u i else -(A * u i)) + z.1 i) =
      Score.primary A b u z.1 := by
    funext i
    cases b <;> simp [Score.primary]
  rw [he,hb]

variable {A : ℝ} {K : Set Record}

theorem auxiliary_ae (hA : 0 < A) :
    ∀ᵐ z ∂noise, ∀ u : Record, Typical.decode A (fun i j => A * u i + z.2 i j) = u :=
  Measure.quasiMeasurePreserving_snd.ae (Typical.decode_ae hA)

theorem pointwise (hK : ∀ u ∈ K, Typical.UnitEnergy u) (hA : 0 < A) :
    ordinary A K := by
  refine ⟨rule A,measurable_rule A,?_⟩
  intro u hu b
  have h : ∀ᵐ z ∂noise, ∀ a : ℝ, 0 < a → ∀ b : Bool,
      Score.bit u (Score.primary a b u z.1) = b :=
    Measure.quasiMeasurePreserving_fst.ae (Score.ordinary (hK u hu))
  filter_upwards [auxiliary_ae hA,h] with z hz he
  exact rule_correct b (hz u) (he A hA b)

theorem above_one (hK : ∀ u ∈ K, Typical.UnitEnergy u) (hA : 1 < A) :
    uniform A K := by
  refine ⟨rule A,measurable_rule A,?_⟩
  have h : ∀ᵐ z ∂noise, Typical.UnitEnergy z.1 :=
    Measure.quasiMeasurePreserving_fst.ae Typical.unitEnergy_ae
  filter_upwards [auxiliary_ae (zero_lt_one.trans hA),h] with z hz he
  intro u hu b
  exact rule_correct b (hz u) (Score.deterministic (hK u hu) he hA b)

theorem at_most_one (hK : 0 < Typical.γ K) (hA : 0 < A) (ha : A ≤ 1) :
    ¬ uniform A K := by
  rintro ⟨D,_,he⟩
  apply impossible hA.le ha hK Typical.Γ (fun y => (D y).2)
  exact he.mono fun _ h u hu b => congrArg Prod.snd (h u hu b)

theorem threshold :
    ∃ K : Set Record, IsCompact K ∧ 0 < Typical.γ K ∧ (∀ u ∈ K, Typical.UnitEnergy u) ∧
      ∀ A : ℝ, 0 < A → ordinary A K ∧ (uniform A K ↔ 1 < A) := by
  obtain ⟨K,hc,hk,he⟩ := Typical.compact_unitEnergy
  refine ⟨K,hc,hk,he,fun A hA => ⟨pointwise he hA,?_,above_one he⟩⟩
  exact fun h => lt_of_not_ge fun ha => at_most_one hk hA ha h

#print axioms measurable_rule
#print axioms rule_correct
#print axioms auxiliary_ae
#print axioms pointwise
#print axioms above_one
#print axioms at_most_one
#print axioms threshold
end Split

end
end SplitTheoryPart

section SignalsPart

/-!
# A compact space of signals: the ordinary and uniform quantifiers differ

The decoder in these statements returns the signal itself. The countable
coordinate set has a primary stream and countably many auxiliary rows.
-/
open Set Filter Topology MeasureTheory
open Tidal (Record)
noncomputable section
namespace Split

def signal (A : ℝ) (u : Record) (b : Bool) : sample :=
  ((fun i => if b then A*u i else -(A*u i)),fun i _ => A*u i)

def space (A : ℝ) (K : Set Record) : Set sample :=
  {x | ∃ u ∈ K, ∃ b, x = signal A u b}

def perSignal (X : Set sample) :=
  ∃ D : sample → sample, Measurable D ∧ ∀ x ∈ X, ∀ᵐ z ∂noise, D (x + z) = x

def simultaneous (X : Set sample) :=
  ∃ D : sample → sample, Measurable D ∧ ∀ᵐ z ∂noise, ∀ x ∈ X, D (x + z) = x

theorem compact_space (A : ℝ) {K : Set Record} (h : IsCompact K) : IsCompact (space A K) := by
  have eq : space A K = ⋃ b : Bool, (fun u => signal A u b) '' K := by
    ext x
    simp only [space,mem_ofPred_eq,mem_iUnion,mem_image]
    exact ⟨fun ⟨u,hu,b,hb⟩ => ⟨b,u,hu,hb.symm⟩,fun ⟨b,u,hu,hb⟩ => ⟨u,hu,b,hb.symm⟩⟩
  rw [eq]
  apply isCompact_iUnion
  intro b
  apply h.image
  cases b <;> simp only [signal,Bool.false_eq_true,ite_false,ite_true] <;> fun_prop

theorem scaled (A : ℝ) (K : Set Record) :
    space A K = (fun x => A • x) '' space 1 K := by
  have he (u : Record) (b : Bool) : A • signal 1 u b = signal A u b := by
    apply Prod.ext
    · funext i
      cases b <;> simp [signal,smul_eq_mul]
    · funext i j
      simp [signal,smul_eq_mul]
  ext x
  constructor
  · rintro ⟨u,hu,b,rfl⟩
    exact ⟨signal 1 u b,⟨u,hu,b,rfl⟩,he u b⟩
  · rintro ⟨y,⟨u,hu,b,rfl⟩,rfl⟩
    exact ⟨u,hu,b,he u b⟩

theorem signal_measurable (A : ℝ) :
    Measurable (fun p : Record × Bool => signal A p.1 p.2) := by
  have hb : MeasurableSet {p : Record × Bool | p.2 = true} :=
    measurable_snd (measurableSet_singleton true)
  apply Measurable.prodMk
  · refine Measurable.of_eval (fun i => Measurable.ite hb ?_ ?_)
    · exact measurable_const.mul ((measurable_pi_apply i).comp measurable_fst)
    · exact (measurable_const.mul ((measurable_pi_apply i).comp measurable_fst)).neg
  · exact Measurable.of_eval fun i => Measurable.of_eval fun _ =>
      measurable_const.mul ((measurable_pi_apply i).comp measurable_fst)

theorem add_noise (A : ℝ) (u : Record) (b : Bool) (z : sample) :
    signal A u b + z = observe A u b z := rfl

theorem unambiguous {A : ℝ} (ha : 0 < A) {u : Record} (hu : Typical.UnitEnergy u) :
    (signal A u false).1 ≠ (fun i => (signal A u false).2 i 0) := by
  intro he
  have hz : u = 0 := by
    funext i
    have ht := congrFun he i
    simp only [signal, Bool.false_eq_true,ite_false] at ht
    exact (mul_eq_zero.mp (show A * u i = 0 by linarith)).resolve_left ha.ne'
  rw [hz] at hu
  simp [Typical.UnitEnergy] at hu

theorem ordinary_signal {A : ℝ} {K : Set Record} (h : ordinary A K) : perSignal (space A K) := by
  obtain ⟨D,hD,hd⟩ := h
  refine ⟨(fun p => signal A p.1 p.2) ∘ D,(signal_measurable A).comp hD,?_⟩
  rintro _ ⟨u,hu,b,rfl⟩
  filter_upwards [hd u hu b] with z hz
  rw [add_noise,Function.comp_apply,hz]

theorem common_signal {A : ℝ} {K : Set Record} (h : uniform A K) :
    simultaneous (space A K) := by
  obtain ⟨D,hD,hd⟩ := h
  refine ⟨(fun p => signal A p.1 p.2) ∘ D,(signal_measurable A).comp hD,?_⟩
  filter_upwards [hd] with z hz
  rintro _ ⟨u,hu,b,rfl⟩
  rw [add_noise,Function.comp_apply,hz u hu b]

/-- One compact signal class works for all gains, including equality at the threshold. -/
theorem compact_separation :
    ∃ X : Set sample, IsCompact X ∧ ∀ A : ℝ, 0 < A →
      perSignal ((fun x => A • x) '' X) ∧
      (simultaneous ((fun x => A • x) '' X) ↔ 1 < A) := by
  classical
  obtain ⟨K,hc,hk,he,ht⟩ := threshold
  refine ⟨space 1 K,compact_space 1 hc,fun A hA => ?_⟩
  rw [← scaled]
  refine ⟨ordinary_signal (ht A hA).1,?_,fun h => common_signal ((ht A hA).2.mpr h)⟩
  rintro ⟨D,_,hd⟩
  by_contra! ha
  let bit (x : sample) := if (D x).1 = (fun i => (D x).2 i 0) then true else false
  apply impossible hA.le ha hk Typical.Γ bit
  filter_upwards [hd] with z hz
  intro u hu b
  have hh := hz _ (show signal A u b ∈ space A K from ⟨u,hu,b,rfl⟩)
  rw [add_noise] at hh
  unfold bit
  rw [hh]
  cases b
  · exact ite_eq_right (unambiguous hA (he u hu))
  · simp [signal]

#print axioms compact_space
#print axioms scaled
#print axioms signal_measurable
#print axioms add_noise
#print axioms unambiguous
#print axioms ordinary_signal
#print axioms common_signal
#print axioms compact_separation
end Split

end
end SignalsPart
