import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Calculus.Taylor
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.MeasureTheory.Constructions.Polish.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.Lebesgue.Add
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.MeasureTheory.Measure.MeasuredSets
import Mathlib.MeasureTheory.Measure.MutuallySingular
import Mathlib.MeasureTheory.Measure.Typeclasses.Probability
import Mathlib.Probability.Distributions.Gaussian.Real
import Mathlib.Probability.Independence.Integration
import Mathlib.Probability.ProductMeasure
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

section JetPart

/-!
# Local separation by the first unequal derivative

Only finite differentiability near the observation time is needed.
The conclusions are on a full neighborhood, including the center.
-/
open Set Filter Topology Asymptotics
noncomputable section

namespace BranchJet

def coeff (h : ℕ) (f g : ℝ → ℝ) (a : ℝ) : ℝ :=
  (iteratedDeriv h f a - iteratedDeriv h g a) / (h.factorial : ℝ)

variable {f g : ℝ → ℝ} {a ε : ℝ} {h : ℕ}

theorem approx (hf : ContDiffAt ℝ h f a) (hg : ContDiffAt ℝ h g a)
    (hsame : ∀ i < h, iteratedDeriv i f a = iteratedDeriv i g a) (he : 0 < ε) :
    ∀ᶠ t in 𝓝 a, |f t - g t - coeff h f g a * (t-a)^h| ≤ ε * |t-a|^h := by
  have hd : ContDiffAt ℝ h (f - g) a := hf.sub hg
  obtain ⟨s,hs,hfg⟩ := hd.contDiffOn le_rfl (by simp)
  obtain ⟨r,hr,hb⟩ := Metric.mem_nhds_iff.mp hs
  have ha : a ∈ Metric.ball a r := Metric.mem_ball_self hr
  have ht := taylor_isLittleO (convex_ball a r) ha (hfg.mono hb)
  rw [nhdsWithin_eq_nhds.mpr (Metric.ball_mem_nhds a hr)] at ht
  filter_upwards [ht.def he] with t hbound
  have hp : taylorWithinEval (f - g) h (Metric.ball a r) a t =
      coeff h f g a * (t-a)^h := by
    rw [taylor_within_apply, Finset.sum_range_succ]
    rw [Finset.sum_eq_zero, zero_add]
    · rw [iteratedDerivWithin_of_isOpen Metric.isOpen_ball ha, iteratedDeriv_sub hf hg]
      simp only [coeff, smul_eq_mul, div_eq_mul_inv]
      ring
    · intro i hi
      have hil := Finset.mem_range.mp hi
      have hie : (i : WithTop ℕ∞) ≤ h := by exact_mod_cast hil.le
      rw [iteratedDerivWithin_of_isOpen Metric.isOpen_ball ha,
        iteratedDeriv_sub (hf.of_le hie) (hg.of_le hie), hsame i hil, sub_self, smul_zero]
  rw [← hp]
  simpa only [Pi.sub_apply, Real.norm_eq_abs, abs_pow] using hbound

theorem upper (hf : ContDiffAt ℝ h f a) (hg : ContDiffAt ℝ h g a)
    (hsame : ∀ i < h, iteratedDeriv i f a = iteratedDeriv i g a) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ t in 𝓝 a, |f t - g t| ≤ C * |t-a|^h := by
  refine ⟨|coeff h f g a|+1, by positivity, ?_⟩
  filter_upwards [approx hf hg hsame zero_lt_one] with t ht
  have he := (abs_sub_abs_le_abs_sub _ _).trans ht
  rw [abs_mul, abs_pow] at he
  linarith only [he]

theorem coeff_ne (hd : iteratedDeriv h f a ≠ iteratedDeriv h g a) :
    coeff h f g a ≠ 0 := by
  exact div_ne_zero (sub_ne_zero.mpr hd) (by exact_mod_cast (Nat.factorial_ne_zero h))

theorem bounds (hf : ContDiffAt ℝ h f a) (hg : ContDiffAt ℝ h g a)
    (hsame : ∀ i < h, iteratedDeriv i f a = iteratedDeriv i g a)
    (hd : iteratedDeriv h f a ≠ iteratedDeriv h g a) :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ᶠ t in 𝓝 a,
      c * |t-a|^h ≤ |f t - g t| ∧ |f t - g t| ≤ C * |t-a|^h := by
  obtain ⟨C,hC,hup⟩ := upper hf hg hsame
  have hc : 0 < |coeff h f g a|/2 := half_pos (abs_pos.mpr (coeff_ne hd))
  refine ⟨_,C,hc,hC,?_⟩
  filter_upwards [approx hf hg hsame hc, hup] with t ht hu
  refine ⟨?_,hu⟩
  rw [abs_sub_comm] at ht
  have he := (abs_sub_abs_le_abs_sub _ _).trans ht
  rw [abs_mul, abs_pow] at he
  linarith only [he]

#print axioms approx
#print axioms upper
#print axioms coeff_ne
#print axioms bounds
end BranchJet

end
end JetPart

section CriticalPart

/-!
# From local weighted moments to equality of the critical jets

The times can repeat and the weights can vanish. The analytic input is
finite differentiability at every order near each point in the compact
set of possible times. The implication from equality of the entire jet
to equality of the two traces is a separate hypothesis.
-/

open Set Filter Topology
noncomputable section
namespace BranchJet

def crit (t w : ℕ → ℝ) (a : ℝ) (h : ℕ) : Prop :=
  ∀ U ∈ 𝓝 a, ¬ Summable (fun i => U.indicator (fun z => |z-a|^(2*h)) (t i) * w i)

variable {t w : ℕ → ℝ} {a : ℝ} {K : Set ℝ} {f g : ℝ → ℝ} {h : ℕ}

/-- The least unequal derivative has equal derivatives below it. -/
theorem first_difference
    (hd : ∃ n, iteratedDeriv n f a ≠ iteratedDeriv n g a) :
    ∃ k, (∀ i < k, iteratedDeriv i f a = iteratedDeriv i g a) ∧
      iteratedDeriv k f a ≠ iteratedDeriv k g a ∧
      ∀ n, iteratedDeriv n f a ≠ iteratedDeriv n g a → k ≤ n := by
  classical
  exact ⟨Nat.find hd, fun i hi => not_not.mp (Nat.find_min hd hi),
    Nat.find_spec hd, fun _ hne => Nat.find_min' hd hne⟩

theorem moment_nonneg (hw : ∀ i, 0 ≤ w i) (U : Set ℝ) (t : ℕ → ℝ) (a : ℝ) (h i : ℕ) :
    0 ≤ U.indicator (fun z => |z-a|^(2*h)) (t i) * w i := by
  exact mul_nonneg (indicator_nonneg (fun _ _ => by positivity) _) (hw i)

theorem from_energy (hw : ∀ i, 0 ≤ w i)
    (hf : ∀ j : ℕ, ContDiffAt ℝ j f a) (hg : ∀ j : ℕ, ContDiffAt ℝ j g a)
    (hs : Summable (fun i => (f (t i)-g (t i))^2 * w i)) (hh : crit t w a h) :
    iteratedDeriv h f a = iteratedDeriv h g a := by
  by_contra hn
  obtain ⟨k,hk,hne,hsmall⟩ := first_difference ⟨h,hn⟩
  obtain ⟨c,_,hc,_,hbound⟩ := bounds (hf k) (hg k) hk hne
  let V := {u : ℝ | c * |u-a|^k ≤ |f u-g u|} ∩ Metric.ball a 1
  have hv : V ∈ 𝓝 a :=
    inter_mem (hbound.mono fun _ h' => h'.1) (Metric.ball_mem_nhds _ zero_lt_one)
  apply hh V hv
  refine Summable.of_nonneg_of_le (moment_nonneg hw V t a h) ?_ (hs.div_const (c^2))
  intro i
  by_cases hi : t i ∈ V
  · rw [indicator_of_mem hi]
    have h1 : |t i-a| ≤ 1 := le_of_lt (by simpa only [Metric.mem_ball,Real.dist_eq] using hi.2)
    have hpow : |t i-a|^(2*h) ≤ |t i-a|^(2*k) :=
      pow_le_pow_of_le_one (abs_nonneg _) h1 (Nat.mul_le_mul_left 2 (hsmall h hn))
    have hsq := sq_le_sq₀ (mul_nonneg hc.le (pow_nonneg (abs_nonneg (t i-a)) k))
      (abs_nonneg (f (t i)-g (t i)))
    have hbase := hsq.mpr hi.1
    rw [mul_pow, sq_abs] at hbase
    rw [Nat.mul_comm 2 k, pow_mul _ k 2] at hpow
    have hb := (mul_le_mul_of_nonneg_left hpow (sq_nonneg c)).trans hbase
    apply (le_div_iff₀ (sq_pos_of_pos hc)).mpr
    convert mul_le_mul_of_nonneg_right hb (hw i) using 1
    ring
  · rw [indicator_of_notMem hi,zero_mul]
    exact div_nonneg (mul_nonneg (sq_nonneg _) (hw i)) (sq_nonneg _)

theorem local_energy (hw : ∀ i, 0 ≤ w i)
    (hf : ∀ j : ℕ, ContDiffAt ℝ j f a) (hg : ∀ j : ℕ, ContDiffAt ℝ j g a)
    (hd : ∃ n, iteratedDeriv n f a ≠ iteratedDeriv n g a)
    (hmatch : ∀ j, crit t w a j → iteratedDeriv j f a = iteratedDeriv j g a) :
    ∃ V ∈ 𝓝 a, Summable ((t ⁻¹' V).indicator (fun i => (f (t i)-g (t i))^2 * w i)) := by
  obtain ⟨k,hk,hne,_⟩ := first_difference hd
  have hn : ¬ crit t w a k := fun hh => hne (hmatch k hh)
  unfold crit at hn
  push Not at hn
  obtain ⟨U,hU,hs⟩ := hn
  obtain ⟨C,hC,hbound⟩ := upper (hf k) (hg k) hk
  let V := U ∩ {u : ℝ | |f u-g u| ≤ C * |u-a|^k}
  refine ⟨V,inter_mem hU hbound,?_⟩
  refine Summable.of_nonneg_of_le
    (indicator_nonneg fun i _ => mul_nonneg (sq_nonneg _) (hw i)) ?_ (hs.mul_left (C^2))
  intro i
  by_cases hi : t i ∈ V
  · rw [indicator_of_mem (show i ∈ t ⁻¹' V from hi),indicator_of_mem hi.1]
    have hbase := (sq_le_sq₀ (abs_nonneg (f (t i)-g (t i)))
      (mul_nonneg hC.le (pow_nonneg (abs_nonneg (t i-a)) k))).mpr hi.2
    rw [mul_pow, sq_abs] at hbase
    rw [Nat.mul_comm 2 k, pow_mul, ← mul_assoc]
    exact mul_le_mul_of_nonneg_right hbase (hw i)
  · rw [indicator_of_notMem (show i ∉ t ⁻¹' V from hi)]
    exact mul_nonneg (sq_nonneg _) (moment_nonneg hw U t a k i)

theorem compact_energy {L : ℕ → ℝ} (hK : IsCompact K)
    (ht : ∀ i, t i ∈ K) (hp : ∀ i, 0 ≤ L i)
    (hloc : ∀ a ∈ K, ∃ V ∈ 𝓝 a, Summable ((t ⁻¹' V).indicator L)) :
    Summable L := by
  classical
  choose V hV hsum using hloc
  obtain ⟨S,hS⟩ := hK.elim_nhds_subcover' V hV
  let term (a : K) := (t ⁻¹' V a a.property).indicator L
  have hs : Summable (fun i => ∑ a ∈ S, term a i) :=
    summable_sum (fun a _ => hsum a a.property)
  refine Summable.of_nonneg_of_le hp ?_ hs
  intro i
  obtain ⟨a,ha,hi⟩ := mem_iUnion₂.mp (hS (ht i))
  have heq : term a i = L i := indicator_of_mem
    (show i ∈ t ⁻¹' V a a.property from hi) L
  rw [← heq]
  exact Finset.single_le_sum (f := fun b => term b i)
    (fun _ _ => indicator_nonneg (fun j _ => hp j) i) ha

theorem criterion (hK : IsCompact K) (ht : ∀ i, t i ∈ K) (hw : ∀ i, 0 ≤ w i)
    (hf : ∀ a ∈ K, ∀ h : ℕ, ContDiffAt ℝ h f a)
    (hg : ∀ a ∈ K, ∀ h : ℕ, ContDiffAt ℝ h g a)
    (hid : ∀ a ∈ K, (∀ h, iteratedDeriv h f a = iteratedDeriv h g a) → f = g) :
    Summable (fun i => (f (t i)-g (t i))^2 * w i) ↔
      ∀ a ∈ K, ∀ h, crit t w a h → iteratedDeriv h f a = iteratedDeriv h g a := by
  constructor
  · exact fun hs a ha _ => from_energy hw (hf a ha) (hg a ha) hs
  intro hmatch
  by_cases heq : f = g
  · simp [heq]
  apply compact_energy hK ht (fun i => mul_nonneg (sq_nonneg _) (hw i))
  intro a ha
  have hd : ∃ n, iteratedDeriv n f a ≠ iteratedDeriv n g a := by
    by_contra! h
    exact heq (hid a ha h)
  exact local_energy hw (hf a ha) (hg a ha) hd (hmatch a ha)

#print axioms first_difference
#print axioms moment_nonneg
#print axioms from_energy
#print axioms local_energy
#print axioms compact_energy
#print axioms criterion
end BranchJet

end
end CriticalPart

section CoordinatesPart

/-!
# The precision-sensitive coordinates of a smooth family

Each coordinate is an observation time paired with a derivative order.
A countable subcollection separates exactly the same pairs of labels.
-/

open Set TopologicalSpace Filter Topology
noncomputable section
namespace Tidal

abbrev Index := ℝ × ℕ
abbrev Trace := ℝ → ℝ

def visible (K : Set ℝ) (t w : ℕ → ℝ) : Set Index :=
  {p | p.1 ∈ K ∧ BranchJet.crit t w p.1 p.2}

def value (f : Trace) (p : Index) := iteratedDeriv p.2 f p.1

def agree (S : Set Index) (f g : Trace) : Prop := ∀ p ∈ S, value f p = value g p

variable {C : Type*}

def readout (S : Set Index) (F : C → Trace) (c : C) (p : S) := value (F c) p.val

theorem readout_eq (S : Set Index) (F : C → Trace) (c d : C) :
    readout S F c = readout S F d ↔ agree S (F c) (F d) :=
  ⟨fun h p hp => congrFun h ⟨p,hp⟩,fun h => funext fun p => h _ p.property⟩

theorem select [TopologicalSpace C] [SecondCountableTopology C]
    (S : Set Index) (F : C → Trace)
    (hc : ∀ p ∈ S, Continuous (fun c => value (F c) p)) :
    ∃ D : Set Index, D ⊆ S ∧ D.Countable ∧
      ∀ c d, readout D F c = readout D F d ↔ agree S (F c) (F d) := by
  let U (p : S) : Set (C × C) := {z | value (F z.1) p.val ≠ value (F z.2) p.val}
  have ho (p : S) : IsOpen (U p) :=
    isOpen_ne_fun ((hc p p.property).comp continuous_fst) ((hc p p.property).comp continuous_snd)
  obtain ⟨D,hD,hU⟩ := isOpen_iUnion_countable U ho
  refine ⟨Subtype.val '' D, image_subset_iff.mpr (fun p _ => p.property),
    hD.image _, fun c d => ?_⟩
  rw [readout_eq]
  constructor
  · intro hh p hp
    by_contra hn
    have hr : (c,d) ∈ ⋃ j, U j := mem_iUnion.mpr ⟨⟨p,hp⟩,hn⟩
    rw [← hU] at hr
    obtain ⟨j,hj,he⟩ := mem_iUnion₂.mp hr
    exact he (hh j.val (mem_image_of_mem _ hj))
  · rintro h _ ⟨j,_,rfl⟩
    exact h _ j.property

theorem energy_agree {K : Set ℝ} {t w : ℕ → ℝ} {f g : Trace}
    (hK : IsCompact K) (ht : ∀ i, t i ∈ K) (hw : ∀ i, 0 ≤ w i)
    (hf : ∀ a ∈ K, ∀ h : ℕ, ContDiffAt ℝ h f a)
    (hg : ∀ a ∈ K, ∀ h : ℕ, ContDiffAt ℝ h g a)
    (hid : ∀ a ∈ K, (∀ h, iteratedDeriv h f a = iteratedDeriv h g a) → f = g) :
    Summable (fun i => (f (t i)-g (t i))^2 * w i) ↔ agree (visible K t w) f g := by
  rw [BranchJet.criterion hK ht hw hf hg hid]
  exact ⟨fun h p hp => h _ hp.1 _ hp.2, fun h a ha j hj => h (a,j) ⟨ha,hj⟩⟩

#print axioms readout_eq
#print axioms select
#print axioms energy_agree
end Tidal

end
end CoordinatesPart

section HorizonPart

/-!
# A compact observation window including the crossing

At the exceptional time zero all Taylor jets agree. A single finite
local even moment controls the entire difference there. At every other
point in the compact window the infinite jet still separates the traces.
-/

open Set Filter Topology
noncomputable section
namespace BranchJet

variable {t w : ℕ → ℝ} {a : ℝ} {K : Set ℝ} {f g : ℝ → ℝ}

/-- Only agreement below the selected order is needed. This also
handles order zero and repeated samples exactly at the crossing. -/
theorem flat_energy (hw : ∀ i, 0 ≤ w i) {h : ℕ}
    (hf : ContDiffAt ℝ h f a) (hg : ContDiffAt ℝ h g a)
    (hflat : ∀ j < h, iteratedDeriv j f a = iteratedDeriv j g a)
    {U : Set ℝ} (hU : U ∈ 𝓝 a)
    (hs : Summable (fun i => U.indicator (fun z => |z-a|^(2*h)) (t i) * w i)) :
    ∃ V ∈ 𝓝 a, Summable ((t ⁻¹' V).indicator (fun i => (f (t i)-g (t i))^2 * w i)) := by
  obtain ⟨C,hC,hbound⟩ := upper hf hg hflat
  let V := U ∩ {u : ℝ | |f u-g u| ≤ C * |u-a|^h}
  refine ⟨V,inter_mem hU hbound,?_⟩
  refine Summable.of_nonneg_of_le
    (indicator_nonneg fun i _ => mul_nonneg (sq_nonneg _) (hw i)) ?_ (hs.mul_left (C^2))
  intro i
  by_cases hi : t i ∈ V
  · rw [indicator_of_mem (show i ∈ t ⁻¹' V from hi),indicator_of_mem hi.1]
    have hbase := (sq_le_sq₀ (abs_nonneg (f (t i)-g (t i)))
      (mul_nonneg hC.le (pow_nonneg (abs_nonneg (t i-a)) h))).mpr hi.2
    rw [mul_pow, sq_abs] at hbase
    rw [Nat.mul_comm 2 h, pow_mul, ← mul_assoc]
    exact mul_le_mul_of_nonneg_right hbase (hw i)
  · rw [indicator_of_notMem (show i ∉ t ⁻¹' V from hi)]
    exact mul_nonneg (sq_nonneg _) (moment_nonneg hw U t a h i)

/-- Separating all jets is unnecessary at any node with finite
local precision moment of some order. -/
theorem criterion_except (hK : IsCompact K) (ht : ∀ i, t i ∈ K) (hw : ∀ i, 0 ≤ w i)
    (hf : ∀ a ∈ K, ∀ h : ℕ, ContDiffAt ℝ h f a)
    (hg : ∀ a ∈ K, ∀ h : ℕ, ContDiffAt ℝ h g a)
    (hid : ∀ a ∈ K, (∀ h, crit t w a h) →
      (∀ h, iteratedDeriv h f a = iteratedDeriv h g a) → f = g) :
    Summable (fun i => (f (t i)-g (t i))^2 * w i) ↔
      ∀ a ∈ K, ∀ h, crit t w a h → iteratedDeriv h f a = iteratedDeriv h g a := by
  constructor
  · exact fun hs a ha _ => from_energy hw (hf a ha) (hg a ha) hs
  intro hmatch
  by_cases heq : f = g
  · simp [heq]
  apply compact_energy hK ht (fun i => mul_nonneg (sq_nonneg _) (hw i))
  intro a ha
  by_cases hd : ∃ h, iteratedDeriv h f a ≠ iteratedDeriv h g a
  · exact local_energy hw (hf a ha) (hg a ha) hd (hmatch a ha)
  push Not at hd
  have hn : ¬∀ h, crit t w a h := fun h => heq (hid a ha h hd)
  unfold crit at hn
  push Not at hn
  obtain ⟨h,U,hU,hs⟩ := hn
  exact flat_energy hw (hf a ha h) (hg a ha h) (fun j _ => hd j) hU hs

/-- The test at time zero can be omitted entirely when all derivatives
there agree and the design has one finite even moment near zero. -/
theorem horizon_criterion (hK : IsCompact K) (ht : ∀ i, t i ∈ K) (hw : ∀ i, 0 ≤ w i)
    (hf : ∀ a ∈ K, ∀ h : ℕ, ContDiffAt ℝ h f a)
    (hg : ∀ a ∈ K, ∀ h : ℕ, ContDiffAt ℝ h g a)
    (hid : ∀ a ∈ K, a ≠ 0 → (∀ h, iteratedDeriv h f a = iteratedDeriv h g a) → f = g)
    (hflat : ∀ h, iteratedDeriv h f 0 = iteratedDeriv h g 0)
    (hfinite : ∃ m : ℕ, ∃ U ∈ 𝓝 (0 : ℝ),
      Summable (fun i => U.indicator (fun z => |z|^(2*m)) (t i) * w i)) :
    Summable (fun i => (f (t i)-g (t i))^2 * w i) ↔
      ∀ a ∈ K, a ≠ 0 → ∀ h, crit t w a h → iteratedDeriv h f a = iteratedDeriv h g a := by
  have hsep : ∀ a ∈ K, (∀ h, crit t w a h) →
      (∀ h, iteratedDeriv h f a = iteratedDeriv h g a) → f = g := by
    intro a ha hc
    apply hid a ha
    rintro rfl
    obtain ⟨m,U,hU,hs⟩ := hfinite
    exact hc m U hU (by simpa only [sub_zero] using hs)
  rw [criterion_except hK ht hw hf hg hsep]
  constructor
  · exact fun h a ha _ => h a ha
  · intro h a ha m hm
    by_cases heq : a = 0
    · rw [heq]
      exact hflat m
    exact h a ha heq m hm

#print axioms flat_energy
#print axioms criterion_except
#print axioms horizon_criterion
end BranchJet

end
end HorizonPart

section NoisePart

/-!
# A common event for extracting Taylor coefficients

A design fixes a finite set of samples at each resolution, their precision
weights w and the column v. In the application v i = (t i - a)^h for
Taylor order h at a node a. The second moment of the normalized projection
is the reciprocal of the weighted column energy. No independence between
different resolutions is needed.
-/

open MeasureTheory Filter Set Topology
open scoped ENNReal
noncomputable section
namespace Noise

def energy (s : Finset ℕ) (w v : ℕ → ℝ) : ℝ :=
  ∑ i ∈ s, w i * v i ^ 2

def project (s : Finset ℕ) (w v z : ℕ → ℝ) : ℝ :=
  (∑ i ∈ s, (w i * v i) * z i) / energy s w v

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
  {ξ : ℕ → Ω → ℝ} {w v : ℕ → ℝ}

/-- The required moment assumptions hold, in particular, for independent
mean-zero errors with variance (w i)⁻¹. -/
structure Moments (μ : Measure Ω) (ξ : ℕ → Ω → ℝ) (w : ℕ → ℝ) : Prop where
  positive : ∀ i, 0 < w i
  integrable : ∀ i j, Integrable (fun x => ξ i x * ξ j x) μ
  value : ∀ i j, (∫ x, ξ i x * ξ j x ∂μ) = if i = j then (w i)⁻¹ else 0

theorem sum_second (hm : Moments μ ξ w) (s : Finset ℕ) (c : ℕ → ℝ) :
    Integrable (fun x => (∑ i ∈ s, c i * ξ i x)^2) μ ∧
    (∫ x, (∑ i ∈ s, c i * ξ i x)^2 ∂μ) = ∑ i ∈ s, c i ^ 2 * (w i)⁻¹ := by
  let f (i j : ℕ) (x : Ω) := (c i * c j) * (ξ i x * ξ j x)
  have he : (fun x => (∑ i ∈ s, c i * ξ i x)^2) =
      (fun x => ∑ i ∈ s, ∑ j ∈ s, f i j x) := by
    funext x
    rw [sq, Finset.sum_mul_sum]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    unfold f
    ring
  have hf (i j : ℕ) : Integrable (f i j) μ := (hm.integrable i j).const_mul _
  have hi (i : ℕ) : Integrable (fun x => ∑ j ∈ s, f i j x) μ :=
    integrable_finsetSum s (fun j _ => hf i j)
  rw [he, integral_finsetSum s (fun i _ => hi i)]
  refine ⟨integrable_finsetSum s (fun i _ => hi i), Finset.sum_congr rfl ?_⟩
  intro i hi'
  rw [integral_finsetSum s (fun j _ => hf i j)]
  simp only [f, integral_const_mul, hm.value, mul_ite, mul_zero]
  rw [Finset.sum_ite_eq, ite_eq_left hi', sq]

theorem second (hm : Moments μ ξ w) {s : Finset ℕ} (h : 0 < energy s w v) :
    Integrable (fun x => (project s w v (fun i => ξ i x))^2) μ ∧
    (∫ x, (project s w v (fun i => ξ i x))^2 ∂μ) = (energy s w v)⁻¹ := by
  obtain ⟨hi, he⟩ := sum_second hm s (fun i => w i * v i)
  have heq : (∑ i ∈ s, (w i * v i)^2 * (w i)⁻¹) = energy s w v := by
    apply Finset.sum_congr rfl
    intro i _
    have hw := (hm.positive i).ne'
    field_simp
  simp only [project, div_pow]
  refine ⟨hi.div_const _, ?_⟩
  rw [integral_div, he, heq]
  field_simp

theorem summable_squares {Z : ℕ → Ω → ℝ}
    (hi : ∀ n, Integrable (fun x => Z n x ^ 2) μ)
    (hs : Summable (fun n => ∫ x, Z n x ^ 2 ∂μ)) :
    ∀ᵐ x ∂μ, Tendsto (fun n => Z n x) atTop (𝓝 0) := by
  let f (n : ℕ) (x : Ω) := ENNReal.ofReal (Z n x ^ 2)
  have hf (n : ℕ) : AEMeasurable (f n) μ := (hi n).aemeasurable.ennreal_ofReal
  have hn (n : ℕ) : 0 ≤ (∫ x, Z n x ^ 2 ∂μ) :=
    integral_nonneg (fun x => sq_nonneg _)
  have ht : (∫⁻ x, ∑' n, f n x ∂μ) ≠ ∞ := by
    rw [lintegral_tsum hf]
    have e (n : ℕ) : (∫⁻ x, f n x ∂μ) = ENNReal.ofReal (∫ x, Z n x ^ 2 ∂μ) :=
      (ofReal_integral_eq_lintegral_ofReal (hi n) (Eventually.of_forall fun _ => sq_nonneg _)).symm
    simp_rw [e]
    rw [← ENNReal.ofReal_tsum_of_nonneg hn hs]
    exact ENNReal.ofReal_ne_top
  filter_upwards [ae_lt_top' (AEMeasurable.tsum hf) ht] with x hx
  have hsq := (ENNReal.hasSum_toReal (ne_of_lt hx)).summable.tendsto_atTop_zero
  simp only [f, ENNReal.toReal_ofReal (sq_nonneg _)] at hsq
  apply (tendsto_zero_iff_abs_tendsto_zero _).mpr
  simpa only [Function.comp_def, Real.sqrt_sq_eq_abs, Real.sqrt_zero] using hsq.sqrt

theorem projection_ae (hm : Moments μ ξ w) {S : ℕ → Finset ℕ}
    (hd : ∀ n, 0 < energy (S n) w v)
    (hs : Summable fun n => (energy (S n) w v)⁻¹) :
    ∀ᵐ x ∂μ, Tendsto (fun n => project (S n) w v (fun i => ξ i x)) atTop (𝓝 0) := by
  apply summable_squares (Z := fun n x => project (S n) w v (fun i => ξ i x))
    (fun n => (second hm (hd n)).1)
  exact hs.congr fun n => (second hm (hd n)).2.symm

theorem project_add (s : Finset ℕ) (w v f g : ℕ → ℝ) :
    project s w v (fun i => f i + g i) = project s w v f + project s w v g := by
  simp only [project, mul_add, Finset.sum_add_distrib, add_div]

theorem project_bound (hw : ∀ i, 0 < w i) {s : Finset ℕ} (hd : 0 < energy s w v)
    {f : ℕ → ℝ} {b δ : ℝ} (hf : ∀ i ∈ s, |f i - b * v i| ≤ δ * |v i|) :
    |project s w v f - b| ≤ δ := by
  have hid : project s w v f - b =
      (∑ i ∈ s, (w i * v i) * (f i - b * v i)) / energy s w v := by
    unfold project
    rw [div_sub' hd.ne']
    unfold energy
    rw [Finset.sum_mul, ← Finset.sum_sub_distrib]
    congr 1
    refine Finset.sum_congr rfl fun i _ => ?_
    ring
  rw [hid, abs_div, abs_of_pos hd]
  apply (div_le_iff₀ hd).mpr
  unfold energy
  rw [Finset.mul_sum]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum ?_)
  intro i hi
  rw [abs_mul]
  refine (mul_le_mul_of_nonneg_left (hf i hi) (abs_nonneg _)).trans_eq ?_
  rw [abs_mul, abs_of_pos (hw i)]
  calc
    _ = δ * (w i * |v i| ^ 2) := by ring
    _ = _ := by rw [sq_abs]

theorem project_tendsto (hw : ∀ i, 0 < w i) {S : ℕ → Finset ℕ}
    (hd : ∀ n, 0 < energy (S n) w v)
    {f e : ℕ → ℝ} {b : ℝ}
    (hf : ∀ δ > 0, ∀ᶠ n in atTop, ∀ i ∈ S n, |f i - b * v i| ≤ δ * |v i|)
    (he : Tendsto (fun n => project (S n) w v e) atTop (𝓝 0)) :
    Tendsto (fun n => project (S n) w v (fun i => f i + e i)) atTop (𝓝 b) := by
  have ht : Tendsto (fun n => project (S n) w v f) atTop (𝓝 b) := by
    apply Metric.tendsto_nhds.mpr
    intro δ hδ
    filter_upwards [hf (δ/2) (half_pos hδ)] with n hn
    rw [Real.dist_eq]
    exact (project_bound hw (hd n) hn).trans_lt (half_lt_self hδ)
  simp only [project_add]
  simpa only [add_zero] using ht.add he

abbrev Schedule := ℕ → ℕ → Finset ℕ

def column (u : ℕ → ℝ) (h i : ℕ) := u i ^ h

def lower (u : ℕ → ℝ) (h : ℕ) (b : Fin h → ℝ) (i : ℕ) : ℝ :=
  ∑ j : Fin h, b j * u i ^ j.val

/-- No branch label or noise path is used to select the estimator. The
real limsup gives a total measurable function even off the convergence set. -/
def coefficient (w u : ℕ → ℝ) (S : Schedule) (h : ℕ) (y : ℕ → ℝ) : ℝ :=
  limsup (fun n => project (S h n) w (column u h)
    (fun i => y i - lower u h (fun j => coefficient w u S j.val y) i)) atTop
termination_by h
decreasing_by exact Fin.isLt _

theorem coefficient_measurable (w u : ℕ → ℝ) (S : Schedule) (h : ℕ) :
    Measurable (coefficient w u S h) := by
  induction h using Nat.strong_induction_on with
  | h h ih =>
    conv in coefficient w u S h => change (fun y => coefficient w u S h y)
    simp_rw [show (coefficient w u S h) = (fun y => limsup
      (fun n => project (S h n) w (column u h)
        (fun i => y i - lower u h (fun j => coefficient w u S j.val y) i)) atTop)
      from funext (fun y => coefficient.eq_1 _ _ _ _ _)]
    apply Measurable.limsup
    intro n
    unfold project
    apply Measurable.div_const
    apply Finset.measurable_sum
    intro i _
    apply Measurable.const_mul
    apply (measurable_pi_apply i).sub
    unfold lower
    exact Finset.measurable_sum _ fun j _ => (ih j j.isLt).mul_const _

/-- A finite observation schedule for each order and resolution. -/
structure Adequate (w u : ℕ → ℝ) (S : Schedule) (h : ℕ) : Prop where
  positive : ∀ n, 0 < energy (S h n) w (column u h)
  reciprocal : Summable fun n => (energy (S h n) w (column u h))⁻¹
  close : ∀ δ > 0, ∀ᶠ n in atTop, ∀ i ∈ S h n, |u i| < δ

/-- The Peano remainder after order h. The statement includes u i = 0. -/
def Taylor (u f b : ℕ → ℝ) (h : ℕ) : Prop :=
  ∀ δ > 0, ∃ r > 0, ∀ i, |u i| < r →
    |(f i - lower u h (fun j => b j) i) - b h * column u h i| ≤ δ * |column u h i|

theorem correct {S : Schedule} {u e : ℕ → ℝ} {H : Set ℕ}
    (hw : ∀ i, 0 < w i)
    (hinit : ∀ h ∈ H, ∀ j < h, j ∈ H)
    (hdesign : ∀ h ∈ H, Adequate w u S h)
    (hnoise : ∀ h ∈ H, Tendsto (fun n => project (S h n) w (column u h) e) atTop (𝓝 0))
    {f b : ℕ → ℝ} (hf : ∀ h ∈ H, Taylor u f b h) :
    ∀ h ∈ H, coefficient w u S h (fun i => f i + e i) = b h := by
  intro h
  induction h using Nat.strong_induction_on with
  | h h ih =>
    intro hh
    have D := hdesign h hh
    have early : (fun j : Fin h => coefficient w u S j (fun i => f i + e i)) =
        (fun j : Fin h => b j) := funext fun j => ih j j.isLt (hinit h hh j j.isLt)
    let p := lower u h (fun j => b j)
    have bound : ∀ δ > 0, ∀ᶠ n in atTop, ∀ i ∈ S h n,
        |(f i - p i) - b h * column u h i| ≤ δ * |column u h i| := by
      intro δ hδ
      obtain ⟨r, hr, hb⟩ := hf h hh δ hδ
      filter_upwards [D.close r hr] with n hn
      exact fun i hi => hb i (hn i hi)
    have lim := project_tendsto (f := fun i => f i - p i) hw D.positive bound (hnoise h hh)
    rw [coefficient, early]
    have push : (fun i => f i + e i - p i) = (fun i => (f i - p i) + e i) :=
      funext fun i => by ring
    rw [push]
    exact lim.limsup_eq

/-- The same event works for every signal satisfying the Taylor hypotheses.
The event depends only on the selected orders and the design. -/
theorem recover {S : Schedule} {u : ℕ → ℝ} {H : Set ℕ}
    (hm : Moments μ ξ w)
    (hinit : ∀ h ∈ H, ∀ j < h, j ∈ H)
    (hdesign : ∀ h ∈ H, Adequate w u S h) :
    ∀ᵐ x ∂μ, ∀ (f b : ℕ → ℝ), (∀ h ∈ H, Taylor u f b h) →
      ∀ h ∈ H, coefficient w u S h (fun i => f i + ξ i x) = b h := by
  have all : ∀ᵐ x ∂μ, ∀ h ∈ H, Tendsto
      (fun n => project (S h n) w (column u h) (fun i => ξ i x)) atTop (𝓝 0) := by
    refine ae_all_iff.mpr fun h => ae_all_iff.mpr fun hh => ?_
    exact projection_ae hm (hdesign h hh).positive (hdesign h hh).reciprocal
  exact all.mono fun _ hx _ _ hf => correct hm.positive hinit hdesign hx hf

#print axioms sum_second
#print axioms second
#print axioms summable_squares
#print axioms projection_ae
#print axioms project_add
#print axioms project_bound
#print axioms project_tendsto
#print axioms coefficient_measurable
#print axioms correct
#print axioms recover
end Noise

end
end NoisePart

section GaussianNoisePart

/-!
# Independent Gaussian observations on countable records

An infinite product of centered normal laws supplies the moments in
Noise.recover. Translation by the signal gives the product law of the
observed readings.
-/

open MeasureTheory ProbabilityTheory Filter Set Topology
open scoped ENNReal NNReal
noncomputable section
namespace GaussianNoise

abbrev Record := ℕ → ℝ

def centered (v : ℕ → ℝ≥0) : Measure Record :=
  Measure.infinitePi fun i => gaussianReal 0 (v i)

def precision (v : ℕ → ℝ≥0) (i : ℕ) : ℝ := (v i : ℝ)⁻¹

variable {v : ℕ → ℝ≥0}

theorem marginal (v : ℕ → ℝ≥0) (i : ℕ) :
    Measure.map (fun x : Record => x i) (centered v) = gaussianReal 0 (v i) :=
  Measure.infinitePi_map_eval (fun j => gaussianReal 0 (v j)) i

theorem independent (v : ℕ → ℝ≥0) :
    iIndepFun (fun i (x : Record) => x i) (centered v) := by
  rw [iIndepFun_iff_measure_inter_preimage_eq_mul]
  intro S B hB
  have h : (⋂ i ∈ S, (fun x : Record => x i) ⁻¹' B i) = (S : Set ℕ).pi B := by
    ext x
    simp [Set.mem_pi]
  rw [h]
  refine (Measure.infinitePi_pi (fun j => gaussianReal 0 (v j)) hB).trans ?_
  refine Finset.prod_congr rfl fun i hi => ?_
  rw [← Measure.map_apply (measurable_pi_apply i) (hB i hi), marginal]

theorem mean (v : ℕ → ℝ≥0) (i : ℕ) :
    (∫ x : Record, x i ∂centered v) = 0 := by
  have h := integral_map (μ := centered v) (f := fun x : ℝ => x)
    (measurable_pi_apply i).aemeasurable (by fun_prop)
  rw [marginal, integral_id_gaussianReal] at h
  exact h.symm

theorem diagonal (v : ℕ → ℝ≥0) (i : ℕ) :
    (∫ x : Record, x i * x i ∂centered v) = (v i : ℝ) := by
  have h := integral_map (μ := centered v) (f := fun x : ℝ => x ^ 2)
    (measurable_pi_apply i).aemeasurable (by fun_prop)
  rw [marginal] at h
  have hvar := variance_fun_id_gaussianReal (μ := 0) (v := v i)
  rw [variance_eq_integral measurable_id'.aemeasurable, integral_id_gaussianReal] at hvar
  simp only [sub_zero] at hvar
  simpa only [sq] using h.symm.trans hvar

theorem lp (v : ℕ → ℝ≥0) (i : ℕ) : MemLp (fun x : Record => x i) 2 (centered v) := by
  have h := memLp_id_gaussianReal' (μ := 0) (v := v i) 2 (by norm_num)
  exact h.comp_measurePreserving
    (measurePreserving_eval_infinitePi (fun j => gaussianReal 0 (v j)) i)

theorem moments (hv : ∀ i, v i ≠ 0) :
    Noise.Moments (centered v) (fun i (x : Record) => x i) (precision v) where
  positive i := inv_pos.mpr (NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr (hv i)))
  integrable i j := (lp v i).integrable_mul (lp v j)
  value i j := by
    by_cases hij : i = j
    · subst j
      simp only [ite_true, precision, inv_inv, diagonal]
    · have h := ((independent v).indepFun hij).integral_mul_eq_mul_integral
        (lp v i).aestronglyMeasurable (lp v j).aestronglyMeasurable
      simpa only [Pi.mul_apply, mean, zero_mul, hij, ite_false] using h

theorem shift (v : ℕ → ℝ≥0) (f : Record) :
    Measure.map (fun x : Record => fun i => f i + x i) (centered v) =
      Measure.infinitePi (fun i => gaussianReal (f i) (v i)) := by
  unfold centered
  rw [Measure.infinitePi_map_pi _ (f := fun i (z : ℝ) => f i + z) (by fun_prop)]
  simp only [gaussianReal_map_const_add, zero_add]

/-- Statement with the actual signal-dependent product observation law. -/
theorem recover {S : Noise.Schedule} {u f b : Record} {H : Set ℕ}
    (hv : ∀ i, v i ≠ 0)
    (hinit : ∀ h ∈ H, ∀ j < h, j ∈ H)
    (hdesign : ∀ h ∈ H, Noise.Adequate (precision v) u S h)
    (hf : ∀ h ∈ H, Noise.Taylor u f b h) :
    ∀ᵐ y ∂Measure.infinitePi (fun i => gaussianReal (f i) (v i)),
      ∀ h ∈ H, Noise.coefficient (precision v) u S h y = b h := by
  rw [← shift v f]
  have he : MeasurableSet {y : Record | ∀ h ∈ H,
      Noise.coefficient (precision v) u S h y = b h} := by
    simp only [Set.ofPred_forall]
    refine MeasurableSet.iInter fun h => MeasurableSet.iInter fun _ => ?_
    exact measurableSet_eq_fun (Noise.coefficient_measurable _ _ _ _) measurable_const
  have hshift : Measurable (fun x : Record => fun i => f i + x i) :=
    measurable_pi_iff.mpr fun i => measurable_const.add (measurable_pi_apply i)
  rw [ae_map_iff hshift.aemeasurable he]
  exact (Noise.recover (moments hv) hinit hdesign).mono fun _ hx => hx f b hf

#print axioms marginal
#print axioms independent
#print axioms mean
#print axioms diagonal
#print axioms lp
#print axioms moments
#print axioms shift
#print axioms recover
end GaussianNoise

end
end GaussianNoisePart

section BridgePart

/-!
# Recovering every critical jet from a single noisy record

Schedules depend only on the sampling times, weights and node.
One event of full measure works for every smooth signal at once.
-/

open MeasureTheory Set Filter Topology
noncomputable section
namespace BranchJet

variable {t w : ℕ → ℝ} {a : ℝ} {h : ℕ}

def offset (t : ℕ → ℝ) (a : ℝ) (i : ℕ) : ℝ := t i - a

def normalized (f : ℝ → ℝ) (a : ℝ) (h : ℕ) : ℝ :=
  iteratedDeriv h f a / (h.factorial : ℝ)

theorem critical_init (hw : ∀ i, 0 ≤ w i) (hc : crit t w a h) {j : ℕ} (hj : j < h) :
    crit t w a j := by
  intro U hU hs
  let V := U ∩ Metric.ball a 1
  apply hc V (inter_mem hU (Metric.ball_mem_nhds _ zero_lt_one))
  refine Summable.of_nonneg_of_le (moment_nonneg hw V t a h) ?_ hs
  intro i
  by_cases hi : t i ∈ V
  · rw [indicator_of_mem hi, indicator_of_mem hi.1]
    have h1 : |t i-a| ≤ 1 := le_of_lt (by simpa only [Metric.mem_ball,Real.dist_eq] using hi.2)
    exact mul_le_mul_of_nonneg_right
      (pow_le_pow_of_le_one (abs_nonneg _) h1 (Nat.mul_le_mul_left 2 hj.le)) (hw i)
  · rw [indicator_of_notMem hi, zero_mul]
    exact moment_nonneg hw U t a j i

theorem finite_block (hw : ∀ i, 0 ≤ w i) (hc : crit t w a h) (n : ℕ) :
    ∃ s : Finset ℕ, (2:ℝ)^n ≤ Noise.energy s w (Noise.column (offset t a) h) ∧
      ∀ i ∈ s, |offset t a i| < (2:ℝ)⁻¹ ^ n := by
  classical
  let V := Metric.ball a ((2:ℝ)⁻¹ ^ n)
  by_contra hbad
  apply hc V (Metric.ball_mem_nhds _ (by positivity))
  apply summable_of_sum_le (c := (2:ℝ)^n) (moment_nonneg hw V t a h)
  intro u
  let s := u.filter fun i => t i ∈ V
  have he : Noise.energy s w (Noise.column (offset t a) h) =
      ∑ i ∈ u, V.indicator (fun z => |z-a|^(2*h)) (t i) * w i := by
    rw [Noise.energy,show s = u.filter (fun i => t i ∈ V) from rfl,Finset.sum_filter]
    refine Finset.sum_congr rfl ?_
    intro i _
    by_cases hi : t i ∈ V
    · rw [ite_eq_left hi,indicator_of_mem hi]
      rw [Noise.column,offset,Nat.mul_comm 2 h,pow_mul,← abs_pow,sq_abs,mul_comm]
    · rw [ite_eq_right hi,indicator_of_notMem hi,zero_mul]
  rw [← he]
  refine le_of_not_gt fun hgt => hbad ⟨s,hgt.le,?_⟩
  intro i hi
  simpa only [V,Metric.mem_ball,Real.dist_eq,offset] using (Finset.mem_filter.mp hi).2

theorem schedule_exists (t w : ℕ → ℝ) (a : ℝ) :
    ∃ S : Noise.Schedule, (∀ i, 0 ≤ w i) → ∀ h, crit t w a h →
      Noise.Adequate w (offset t a) S h := by
  classical
  by_cases hw : ∀ i, 0 ≤ w i
  · have hex (h n : ℕ) : ∃ s : Finset ℕ, crit t w a h →
        (2:ℝ)^n ≤ Noise.energy s w (Noise.column (offset t a) h) ∧
        ∀ i ∈ s, |offset t a i| < (2:ℝ)⁻¹ ^ n := by
      by_cases hc : crit t w a h
      · obtain ⟨s,hs⟩ := finite_block hw hc n
        exact ⟨s,fun _ => hs⟩
      · exact ⟨∅,fun hh => (hc hh).elim⟩
    choose S hS using hex
    refine ⟨S,fun _ h hc => ?_⟩
    have hp (n : ℕ) : 0 < Noise.energy (S h n) w (Noise.column (offset t a) h) :=
      lt_of_lt_of_le (by positivity) (hS h n hc).1
    refine ⟨hp,?_,?_⟩
    · have hgeom := summable_geometric_of_lt_one (r := (2:ℝ)⁻¹) (by norm_num) (by norm_num)
      refine Summable.of_nonneg_of_le (fun n => (inv_pos.mpr (hp n)).le) ?_ hgeom
      intro n
      rw [inv_pow]
      exact inv_anti₀ (by positivity) (hS h n hc).1
    · intro δ hδ
      have ht := tendsto_pow_atTop_nhds_zero_of_lt_one
        (r := (2:ℝ)⁻¹) (by norm_num) (by norm_num)
      filter_upwards [ht.eventually_lt_const hδ] with n hn
      exact fun i hi => ((hS h n hc).2 i hi).trans hn
  · exact ⟨fun _ _ => ∅,fun h => (hw h).elim⟩

def schedule (t w : ℕ → ℝ) (a : ℝ) := Classical.choose (schedule_exists t w a)

theorem adequate (hw : ∀ i, 0 ≤ w i) (hc : crit t w a h) :
    Noise.Adequate w (offset t a) (schedule t w a) h :=
  Classical.choose_spec (schedule_exists t w a) hw h hc

#print axioms critical_init
#print axioms finite_block
#print axioms schedule_exists
#print axioms adequate

theorem sampled_taylor (t : ℕ → ℝ) {f : ℝ → ℝ} (hf : ContDiffAt ℝ h f a) :
    Noise.Taylor (offset t a) (fun i => f (t i)) (normalized f a) h := by
  intro δ hδ
  obtain ⟨U,hU,hfU⟩ := hf.contDiffOn le_rfl (by simp)
  obtain ⟨R,hR,hball⟩ := Metric.mem_nhds_iff.mp hU
  have ha : a ∈ Metric.ball a R := Metric.mem_ball_self hR
  have ht := taylor_isLittleO (convex_ball a R) ha (hfU.mono hball)
  rw [nhdsWithin_eq_nhds.mpr (Metric.ball_mem_nhds a hR)] at ht
  obtain ⟨r,hr,hbound⟩ := Metric.eventually_nhds_iff.mp (ht.def hδ)
  refine ⟨r,hr,?_⟩
  intro i hi
  have hb := hbound (show dist (t i) a < r by simpa only [Real.dist_eq,offset] using hi)
  have heq : taylorWithinEval f h (Metric.ball a R) a (t i) =
      Noise.lower (offset t a) h (fun j => normalized f a j) i +
        normalized f a h * Noise.column (offset t a) h i := by
    rw [taylor_within_apply,Finset.sum_range_succ,Finset.sum_range]
    congr 1
    · refine Finset.sum_congr rfl ?_
      intro j _
      rw [iteratedDerivWithin_of_isOpen Metric.isOpen_ball ha]
      simp only [smul_eq_mul,normalized,offset,div_eq_mul_inv]
      ring
    · rw [iteratedDerivWithin_of_isOpen Metric.isOpen_ball ha]
      simp only [smul_eq_mul,normalized,offset,Noise.column,div_eq_mul_inv]
      ring
  rw [sub_sub,← heq]
  simpa only [Real.norm_eq_abs, Noise.column,offset] using hb

def decoder (t w : ℕ → ℝ) (a : ℝ) (y : ℕ → ℝ) (h : ℕ) : ℝ :=
  Noise.coefficient w (offset t a) (schedule t w a) h y * (h.factorial : ℝ)

theorem decoder_measurable (t w : ℕ → ℝ) (a : ℝ) : Measurable (decoder t w a) :=
  measurable_pi_iff.mpr fun h =>
    (Noise.coefficient_measurable w (offset t a) (schedule t w a) h).mul_const _

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {ξ : ℕ → Ω → ℝ}

theorem decode_ae (hm : Noise.Moments μ ξ w) (t : ℕ → ℝ) (a : ℝ) :
    ∀ᵐ x ∂μ, ∀ f : ℝ → ℝ, (∀ n : ℕ, ContDiffAt ℝ n f a) →
      ∀ h, crit t w a h →
        decoder t w a (fun i => f (t i) + ξ i x) h = iteratedDeriv h f a := by
  have hw (i : ℕ) := (hm.positive i).le
  have hrec := Noise.recover (H := {j | crit t w a j}) hm
    (fun _ hc _ hj => critical_init hw hc hj) (fun _ hc => adequate hw hc)
  filter_upwards [hrec] with x hx
  intro f hf h hc
  have hb := hx (fun i => f (t i)) (normalized f a)
    (fun j _ => sampled_taylor t (hf j)) h hc
  rw [decoder,hb,normalized,div_mul_cancel₀ _ (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero h))]

theorem decode_countable {ι : Type*} [Countable ι] (hm : Noise.Moments μ ξ w)
    (t : ℕ → ℝ) (a : ι → ℝ) :
    ∀ᵐ x ∂μ, ∀ j, ∀ f : ℝ → ℝ, (∀ n : ℕ, ContDiffAt ℝ n f (a j)) →
      ∀ h, crit t w (a j) h →
        decoder t w (a j) (fun i => f (t i) + ξ i x) h = iteratedDeriv h f (a j) :=
  ae_all_iff.mpr fun j => decode_ae hm t (a j)

#print axioms sampled_taylor
#print axioms decoder_measurable
#print axioms decode_ae
#print axioms decode_countable
end BranchJet

end
end BridgePart

section GaussianJetPart

/-! # Critical jets under the product observation law -/

open MeasureTheory ProbabilityTheory Set Filter Topology GaussianNoise
open scoped NNReal
namespace BranchJet

variable {v : ℕ → ℝ≥0} {f : ℝ → ℝ}

theorem gaussian (hv : ∀ i, v i ≠ 0) (t : ℕ → ℝ) (a : ℝ)
    (hf : ∀ n : ℕ, ContDiffAt ℝ n f a) :
    ∀ᵐ y ∂Measure.infinitePi (fun i => gaussianReal (f (t i)) (v i)),
      ∀ h, crit t (precision v) a h →
        decoder t (precision v) a y h = iteratedDeriv h f a := by
  let w := precision v
  have hw (i : ℕ) : 0 ≤ w i := ((moments hv).positive i).le
  have hr := recover (f := fun i => f (t i)) (b := normalized f a)
      (H := {j | crit t w a j}) hv (fun _ hc _ hj => critical_init hw hc hj)
      (fun _ hc => adequate hw hc) (fun j _ => sampled_taylor t (hf j))
  filter_upwards [hr] with y hy
  intro h hc
  rw [decoder,hy h hc,normalized,div_mul_cancel₀ _ (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero h))]

theorem gaussian_countable {ι : Type*} [Countable ι]
    (hv : ∀ i, v i ≠ 0) (t : ℕ → ℝ) (a : ι → ℝ)
    (hf : ∀ j, ∀ n : ℕ, ContDiffAt ℝ n f (a j)) :
    ∀ᵐ y ∂Measure.infinitePi (fun i => gaussianReal (f (t i)) (v i)),
      ∀ j h, crit t (precision v) (a j) h →
        decoder t (precision v) (a j) y h = iteratedDeriv h f (a j) :=
  ae_all_iff.mpr fun j => gaussian hv t (a j) (hf j)

#print axioms gaussian
#print axioms gaussian_countable
end BranchJet

end GaussianJetPart

section VisiblePart

/-!
# An infinite set of critical coordinates separates traces

At every point of the compact design region, distinct traces have
a first unequal derivative. This gives an isolating neighborhood for
a possible equality of the values and a finite bound on the critical
orders there. A finite subcover proves the claim.
-/

open Set Filter Topology
noncomputable section
namespace BranchJet

def visible (t w : ℕ → ℝ) (K : Set ℝ) : Set (ℝ × ℕ) :=
  {p | p.1 ∈ K ∧ crit t w p.1 p.2}

variable {K : Set ℝ} {t w : ℕ → ℝ} {f g : ℝ → ℝ} {a : ℝ}

theorem critical_le (hw : ∀ i, 0 ≤ w i) {j h : ℕ} (hc : crit t w a h)
    (hj : j ≤ h) : crit t w a j := by
  rcases hj.eq_or_lt with rfl | hlt
  · exact hc
  · exact critical_init hw hc hlt

theorem visible_local (hw : ∀ i, 0 ≤ w i)
    (hf : ∀ h : ℕ, ContDiffAt ℝ h f a) (hg : ∀ h : ℕ, ContDiffAt ℝ h g a)
    (hd : ∃ h, iteratedDeriv h f a ≠ iteratedDeriv h g a)
    (hm : ∀ p ∈ visible t w K, iteratedDeriv p.2 f p.1 = iteratedDeriv p.2 g p.1) :
    ∃ U ∈ 𝓝 a, ∃ k : ℕ,
      ∀ p ∈ visible t w K, p.1 ∈ U → p.1 = a ∧ p.2 < k := by
  obtain ⟨k,hk,hne,_⟩ := first_difference hd
  obtain ⟨c,_,hc,_,hbound⟩ := bounds (hf k) (hg k) hk hne
  let U := {u : ℝ | c * |u-a|^k ≤ |f u-g u|}
  have hU : U ∈ 𝓝 a := hbound.mono fun _ he => he.1
  refine ⟨U,hU,k,?_⟩
  rintro ⟨b,m⟩ ⟨hb,hcrit⟩ hu
  change b ∈ K at hb
  change crit t w b m at hcrit
  change c * |b-a|^k ≤ |f b-g b| at hu
  have h0 : f b = g b := by
    have he := hm (b,0) ⟨hb,critical_le hw hcrit (Nat.zero_le m)⟩
    simpa using he
  have hba : b = a := by
    by_contra hn
    have hpos := mul_pos hc (pow_pos (abs_pos.mpr (sub_ne_zero.mpr hn)) k)
    rw [h0,sub_self,abs_zero] at hu
    exact (not_lt_of_ge hu) hpos
  subst b
  refine ⟨rfl,lt_of_not_ge ?_⟩
  intro hkm
  exact hne (hm (a,k) ⟨hb,critical_le hw hcrit hkm⟩)

theorem visible_finite (hK : IsCompact K) (hw : ∀ i, 0 ≤ w i)
    (hf : ∀ a ∈ K, ∀ h : ℕ, ContDiffAt ℝ h f a)
    (hg : ∀ a ∈ K, ∀ h : ℕ, ContDiffAt ℝ h g a)
    (hd : ∀ a ∈ K, ∃ h, iteratedDeriv h f a ≠ iteratedDeriv h g a)
    (hm : ∀ p ∈ visible t w K, iteratedDeriv p.2 f p.1 = iteratedDeriv p.2 g p.1) :
    (visible t w K).Finite := by
  classical
  choose U hU k hk using fun a ha => visible_local hw (hf a ha) (hg a ha) (hd a ha) hm
  obtain ⟨T,hT⟩ := hK.elim_nhds_subcover' U hU
  let points (a : K) := (Finset.range (k a a.property)).image (Prod.mk a.val)
  apply (T.biUnion points).finite_toSet.subset
  intro p hp
  obtain ⟨a,ha,hu⟩ := mem_iUnion₂.mp (hT hp.1)
  obtain ⟨he,hl⟩ := hk a a.property p hp hu
  apply Finset.mem_biUnion.mpr
  exact ⟨a,ha,Finset.mem_image.mpr ⟨p.2,Finset.mem_range.mpr hl,
    Prod.ext he.symm rfl⟩⟩

#print axioms critical_le
#print axioms visible_local
#print axioms visible_finite
end BranchJet

end
end VisiblePart

section RecoverablePart

/-!
# Precisely which measurable quantities can be recovered without error?

If one measurable index can be decoded almost surely under every law,
and equal indices give absolutely continuous laws, then a measurable
quantity can be decoded exactly if and only if it is constant on those
fibers. The factor through the index is measurable on the whole ambient
space when the image is measurable. The conditional conclusions here
do not assert statistical sufficiency for general noisy inference.
-/
open MeasureTheory MeasurableSpace Set
noncomputable section
namespace Recoverable

variable {C Ω J T : Type*} [MeasurableSpace Ω] [MeasurableSpace J] [MeasurableSpace T]
  {P : C → Measure Ω} {Q : C → J} {g : C → T}

/-- A single decoder. The null set in each observation law may differ. -/
def exactFor (P : C → Measure Ω) (g : C → T) : Prop :=
  ∃ D : Ω → T, Measurable D ∧ ∀ c, ∀ᵐ y ∂P c, D y = g c

/-- No measurable choice of representatives from the fibers is required. -/
theorem factor [MeasurableSpace C] [StandardBorelSpace C]
    [CountablySeparated (range Q)] [Nonempty T]
    (hQ : Measurable Q) (hr : MeasurableSet (range Q))
    (hg : Measurable g) (hf : ∀ c d, Q c = Q d → g c = g d) :
    ∃ f : J → T, Measurable f ∧ ∀ c, f (Q c) = g c := by
  let q := rangeFactorization Q
  have hs : Function.Surjective q := rangeFactorization_surjective
  let a : range Q → T := fun z => g (Function.surjInv hs z)
  have he : a ∘ q = g := by
    funext c
    exact hf _ _ (congrArg Subtype.val (Function.surjInv_eq hs (q c)))
  have ha : Measurable a := by
    apply (hQ.rangeFactorization.measurable_comp_iff_of_surjective hs).mp
    rw [show rangeFactorization Q = q from rfl, he]
    exact hg
  obtain ⟨b⟩ := ‹Nonempty T›
  let defaultValue : J → T := fun _ => b
  refine ⟨Function.extend Subtype.val a defaultValue,
    (MeasurableEmbedding.subtype_coe hr).measurable_extend ha measurable_const, ?_⟩
  intro c
  exact (Subtype.val_injective.extend_apply a defaultValue (q c)).trans (congrFun he c)

theorem compose (hdec : exactFor P Q)
    (hf : ∃ f : J → T, Measurable f ∧ ∀ c, f (Q c) = g c) : exactFor P g := by
  obtain ⟨D,hD,hc⟩ := hdec
  obtain ⟨f,hf,he⟩ := hf
  refine ⟨f ∘ D, hf.comp hD, fun c => ?_⟩
  filter_upwards [hc c] with y hy
  exact (congrArg f hy).trans (he c)

/-- Two different exact answers force mutually singular observation laws. -/
theorem singular (hdec : exactFor P g) {c d : C} (h : g c ≠ g d) :
    P c ⟂ₘ P d := by
  obtain ⟨D,_,hD⟩ := hdec
  refine Measure.MutuallySingular.mk (ae_iff.mp (hD c)) (ae_iff.mp (hD d)) ?_
  intro y _
  by_cases he : D y = g c
  · exact Or.inr fun hd => h (he.symm.trans hd)
  · exact Or.inl he

omit [MeasurableSpace J] in
theorem necessary [∀ c, IsProbabilityMeasure (P c)]
    (hdec : exactFor P g) (hac : ∀ c d, Q c = Q d → P c ≪ P d) :
    ∀ c d, Q c = Q d → g c = g d := by
  obtain ⟨D,_,hD⟩ := hdec
  intro c d h
  have hd : ∀ᵐ y ∂P c, D y = g d := (hac c d h).ae_le (hD d)
  obtain ⟨y,hc,hd'⟩ := ((hD c).and hd).exists
  exact hc.symm.trans hd'

theorem classification [MeasurableSpace C] [StandardBorelSpace C]
    [CountablySeparated (range Q)] [Nonempty T] [∀ c, IsProbabilityMeasure (P c)]
    (hQ : Measurable Q) (hr : MeasurableSet (range Q))
    (hdec : exactFor P Q) (hac : ∀ c d, Q c = Q d → P c ≪ P d)
    (hg : Measurable g) :
    exactFor P g ↔ ∀ c d, Q c = Q d → g c = g d :=
  ⟨fun h => necessary h hac, fun hf => compose hdec (factor hQ hr hg hf)⟩

theorem factor_iff [MeasurableSpace C] [StandardBorelSpace C]
    [CountablySeparated (range Q)] [Nonempty T] [∀ c, IsProbabilityMeasure (P c)]
    (hQ : Measurable Q) (hr : MeasurableSet (range Q))
    (hdec : exactFor P Q) (hac : ∀ c d, Q c = Q d → P c ≪ P d)
    (hg : Measurable g) :
    exactFor P g ↔ ∃ f : J → T, Measurable f ∧ ∀ c, f (Q c) = g c :=
  ⟨fun h => factor hQ hr hg (necessary h hac), compose hdec⟩

#print axioms factor
#print axioms compose
#print axioms singular
#print axioms necessary
#print axioms classification
#print axioms factor_iff
end Recoverable

end
end RecoverablePart

section GaussianDensityPart

/-!
# An elementary change-of-mean estimate for finite Gaussian observations

All variance parameters are strictly positive. The reflected mean
2f − g supplies a third density whose integral is one. This gives a
uniform small-set inequality without a limiting likelihood ratio.
-/

open MeasureTheory ProbabilityTheory Set
open scoped NNReal ENNReal
noncomputable section

namespace Tidal

variable {ι : Type} [Fintype ι]

def density (f : ι → ℝ) (v : ι → ℝ≥0) (x : ι → ℝ) : ℝ :=
  ∏ i, gaussianPDFReal (f i) (v i) (x i)

def base (ι : Type) [Fintype ι] : Measure (ι → ℝ) :=
  Measure.pi fun _ => (volume : Measure ℝ)

theorem density_nonneg (f : ι → ℝ) (v : ι → ℝ≥0) (x : ι → ℝ) :
    0 ≤ density f v x :=
  Finset.prod_nonneg fun _ _ => gaussianPDFReal_nonneg _ _ _

theorem density_integrable (f : ι → ℝ) (v : ι → ℝ≥0) :
    Integrable (density f v) (base ι) := by
  exact Integrable.fintype_prod_dep (μ := fun _ : ι => (volume : Measure ℝ))
    (f := fun i => gaussianPDFReal (f i) (v i)) (fun _ => integrable_gaussianPDFReal _ _)

theorem density_law (f : ι → ℝ) (v : ι → ℝ≥0) (hv : ∀ i, v i ≠ 0) :
    (Measure.pi fun i => gaussianReal (f i) (v i)) =
    (base ι).withDensity (fun x => ENNReal.ofReal (density f v x)) := by
  apply Measure.pi_eq
  intro s hs
  rw [withDensity_apply _ (MeasurableSet.univ_pi hs),
    ← ofReal_integral_eq_lintegral_ofReal (density_integrable f v).restrict
      (Filter.Eventually.of_forall (density_nonneg f v))]
  unfold base density
  rw [Measure.restrict_pi_pi, integral_fintype_prod_eq_prod
    (f := fun i => gaussianPDFReal (f i) (v i)), ENNReal.ofReal_prod_of_nonneg]
  · exact Finset.prod_congr rfl (fun i _ => (gaussianReal_apply_eq_integral (f i) (hv i) _).symm)
  · exact fun i _ => integral_nonneg (gaussianPDFReal_nonneg _ _)

theorem density_apply (f : ι → ℝ) (v : ι → ℝ≥0) (hv : ∀ i, v i ≠ 0)
    {A : Set (ι → ℝ)} (hA : MeasurableSet A) :
    (Measure.pi fun i => gaussianReal (f i) (v i)).real A =
      ∫ x in A, density f v x ∂base ι := by
  rw [Measure.real, density_law f v hv, withDensity_apply _ hA,
    ← ofReal_integral_eq_lintegral_ofReal (density_integrable f v).restrict
      (Filter.Eventually.of_forall (density_nonneg f v)),
    ENNReal.toReal_ofReal (integral_nonneg (density_nonneg _ _))]

theorem square_id (f g : ι → ℝ) (v : ι → ℝ≥0) (x : ι → ℝ) :
    density f v x ^ 2 =
      Real.exp (∑ i, (f i - g i)^2 * (v i : ℝ)⁻¹) *
      density g v x * density (fun i => 2 * f i - g i) v x := by
  unfold density
  rw [← Finset.prod_pow, Real.exp_sum, ← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
  apply Finset.prod_congr rfl
  intro i _
  simp only [gaussianPDFReal_def]
  set C := (Real.sqrt (2 * Real.pi * (v i : ℝ)))⁻¹
  rw [mul_pow, ← Real.exp_nat_mul]
  have h : (2 : ℕ) * (-(x i - f i) ^ 2 / (2 * (v i : ℝ))) =
      (f i - g i)^2 * (v i : ℝ)⁻¹ + (-(x i - g i)^2 / (2 * (v i : ℝ))) +
      (-(x i - (2 * f i - g i))^2 / (2 * (v i : ℝ))) := by
    push_cast
    simp only [div_eq_mul_inv, mul_inv_rev]
    ring
  rw [h,Real.exp_add,Real.exp_add]
  ring

#print axioms density_nonneg
#print axioms density_integrable
#print axioms density_law
#print axioms density_apply
#print axioms square_id
end Tidal

end
end GaussianDensityPart

section GaussianBoundPart

open MeasureTheory ProbabilityTheory Set
open scoped NNReal ENNReal
noncomputable section
namespace Tidal
variable {ι : Type} [Fintype ι]

theorem density_bound (f g : ι → ℝ) (v : ι → ℝ≥0) (x : ι → ℝ)
    {M K : ℝ} (hM : 0 < M) (hK : Real.exp (∑ i, (f i - g i)^2 * (v i : ℝ)⁻¹) ≤ K) :
    density f v x ≤ M * density g v x + (K / M) * density (fun i => 2*f i-g i) v x := by
  let H := density (fun i => 2*f i-g i) v x
  have hH : 0 ≤ H := density_nonneg _ _ _
  have hG := density_nonneg g v x
  have hk : 0 ≤ K := (Real.exp_pos _).le.trans hK
  let a := M * density g v x
  let b := K / M * H
  have ha : 0 ≤ a := mul_nonneg hM.le hG
  have hb : 0 ≤ b := mul_nonneg (div_nonneg hk hM.le) hH
  have h : density f v x ^ 2 ≤ a * b := by
    rw [square_id]
    calc
      _ ≤ K * density g v x * H :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hK hG) hH
      _ = a * b := by unfold a b; field_simp
  change density f v x ≤ a + b
  by_contra! hlt
  exact (not_lt.mpr h) (lt_of_le_of_lt
    (show a * b ≤ (a + b)^2 by nlinarith [mul_nonneg ha hb])
    (pow_lt_pow_left₀ hlt (add_nonneg ha hb) (by decide : (2:ℕ) ≠ 0)))

theorem finite_bound (f g : ι → ℝ) (v : ι → ℝ≥0) (hv : ∀ i, v i ≠ 0)
    {M K : ℝ} (hM : 0 < M) (hK : Real.exp (∑ i, (f i - g i)^2 * (v i : ℝ)⁻¹) ≤ K)
    {A : Set (ι → ℝ)} (hA : MeasurableSet A) :
    (Measure.pi fun i => gaussianReal (f i) (v i)).real A ≤
    M * (Measure.pi fun i => gaussianReal (g i) (v i)).real A + K / M := by
  let h : ι → ℝ := fun i => 2*f i-g i
  have hk : 0 ≤ K := (Real.exp_pos _).le.trans hK
  have hu : (∫ x in A, density h v x ∂base ι) ≤ 1 := by
    rw [← density_apply h v hv hA]
    exact (measureReal_mono (subset_univ A)).trans (by simp)
  rw [density_apply f v hv hA,density_apply g v hv hA]
  have hfg := integral_mono ((density_integrable f v).restrict (s := A))
    (((density_integrable g v).restrict.const_mul M).add
     ((density_integrable h v).restrict.const_mul (K/M)))
    (fun x => density_bound f g v x hM hK)
  simp only [Pi.add_apply] at hfg
  rw [integral_add ((density_integrable g v).restrict.const_mul M)
      ((density_integrable h v).restrict.const_mul (K/M)),
      integral_const_mul,integral_const_mul] at hfg
  exact hfg.trans (add_le_add le_rfl (mul_le_of_le_one_right (div_nonneg hk hM.le) hu))

#print axioms density_bound
#print axioms finite_bound
end Tidal

end
end GaussianBoundPart

section EquivalentPart

/-!
# Equivalence of Gaussian observations at finite energy

Cylinder approximation for the sum of two measures suffices to pass
the finite small-set bound to the entire product sigma algebra.
-/
open MeasureTheory ProbabilityTheory Set
open scoped NNReal ENNReal symmDiff
noncomputable section
namespace Tidal

abbrev Record := ℕ → ℝ
abbrev Variances := ℕ → ℝ≥0

def law (v : Variances) (f : Record) : Measure Record :=
  Measure.infinitePi (fun i => gaussianReal (f i) (v i))

instance (v : Variances) (f : Record) : IsProbabilityMeasure (law v f) := by
  unfold law
  infer_instance

def precision (v : Variances) (i : ℕ) : ℝ := (v i : ℝ)⁻¹

def energy (v : Variances) (f g : Record) (i : ℕ) : ℝ :=
  (f i - g i)^2 * precision v i

theorem extend_ac {P Q : Measure Record} [IsFiniteMeasure P] [IsFiniteMeasure Q]
    {K : ℝ} (hk : 0 < K)
    (hbound : ∀ M : ℝ, 0 < M → ∀ C ∈ measurableCylinders (fun _ : ℕ => ℝ),
       P.real C ≤ M * Q.real C + K / M) :
    P ≪ Q := by
  apply Measure.AbsolutelyContinuous.mk
  intro A hA hq
  apply (measureReal_eq_zero_iff (measure_ne_top _ _)).mp
  by_contra hne
  have hp : 0 < P.real A := lt_of_le_of_ne measureReal_nonneg (Ne.symm hne)
  let M := 2*K / P.real A
  have hm : 0 < M := by unfold M; positivity
  have he : K / M = P.real A / 2 := by unfold M; field_simp
  let δ := P.real A / (2*(1+M))
  have hd : 0 < δ := by unfold δ; positivity
  have hsum : 2*(1+M)*δ = P.real A := by
    unfold δ
    field_simp
  have hcover : ∃ D : Set (Set Record), D.Countable ∧
      D ⊆ measurableCylinders (fun _ : ℕ => ℝ) ∧ (P + Q) (⋃₀ D)ᶜ = 0 :=
    ⟨{univ}, countable_singleton _, singleton_subset_iff.mpr (univ_mem_measurableCylinders _),
      by simp⟩
  obtain ⟨C,hC,hdiff⟩ := exists_measure_symmDiff_lt_of_generateFrom_isSetRing
    isSetRing_measurableCylinders hcover generateFrom_measurableCylinders.symm hA
      (ENNReal.ofReal_pos.mpr hd)
  have hsmall : P.real (C ∆ A) + Q.real (C ∆ A) < δ := by
    rw [← measureReal_add_apply]
    have h := (ENNReal.toReal_lt_toReal (measure_ne_top _ _) ENNReal.ofReal_ne_top).mpr hdiff
    simpa only [Measure.real, ENNReal.toReal_ofReal hd.le] using h
  have h1 : P.real A ≤ P.real C + P.real (C ∆ A) := by
    refine (measureReal_mono ?_).trans (measureReal_union_le _ _)
    intro x hx
    by_cases h : x ∈ C
    · exact Or.inl h
    · exact Or.inr (mem_symmDiff.mpr (Or.inr ⟨hx,h⟩))
  have h2 : Q.real C ≤ Q.real A + Q.real (C ∆ A) := by
    refine (measureReal_mono ?_).trans (measureReal_union_le _ _)
    intro x hx
    by_cases h : x ∈ A
    · exact Or.inl h
    · exact Or.inr (mem_symmDiff.mpr (Or.inl ⟨hx,h⟩))
  rw [(measureReal_eq_zero_iff (measure_ne_top _ _)).mpr hq, zero_add] at h2
  have pd : P.real (C ∆ A) < δ := (le_add_of_nonneg_right measureReal_nonneg).trans_lt hsmall
  have qd : Q.real C < δ := h2.trans_lt ((le_add_of_nonneg_left measureReal_nonneg).trans_lt hsmall)
  have hc := hbound M hm C hC
  rw [he] at hc
  linarith only [h1, pd, hc, mul_lt_mul_of_pos_left qd hm, hsum]

theorem law_ac {v : Variances} (hv : ∀ i, v i ≠ 0)
    {f g : Record} (hs : Summable (energy v f g)) : law v f ≪ law v g := by
  apply extend_ac (Real.exp_pos (∑' i, energy v f g i))
  intro M hM C hC
  obtain ⟨I,S,hS,rfl⟩ := (mem_measurableCylinders C).mp hC
  have hK : Real.exp (∑ i : I, energy v f g i) ≤ Real.exp (∑' i, energy v f g i) := by
    rw [Finset.sum_coe_sort]
    exact Real.exp_le_exp.mpr (hs.sum_le_tsum I (fun i _ => by unfold energy precision; positivity))
  unfold law
  rw [Measure.real, Measure.real, Measure.infinitePi_cylinder _ hS, Measure.infinitePi_cylinder _ hS]
  exact finite_bound (fun i : I => f i) (fun i : I => g i) (fun i : I => v i)
    (fun i => hv i) hM hK hS

theorem equivalent {v : Variances} (hv : ∀ i, v i ≠ 0)
    {f g : Record} (hs : Summable (energy v f g)) : law v f ≪ law v g ∧ law v g ≪ law v f := by
  have he : energy v g f = energy v f g := by
    funext i
    simp only [energy,sub_sq_comm (g i) (f i)]
  exact ⟨law_ac hv hs,law_ac hv (he.symm ▸ hs)⟩

#print axioms extend_ac
#print axioms law_ac
#print axioms equivalent
end Tidal

end
end EquivalentPart

section ExperimentPart

/-!
# Exact information in one noisy tidal history

The class of smooth traces and the deterministic sampling design are
inputs. The observation laws are the actual countable products of normal
laws, with separate known strictly positive variances. Full jets are
required to identify the trace only at points where every order is
visible. This permits a flat endpoint with a finite local moment.
-/

open MeasureTheory ProbabilityTheory Set Filter TopologicalSpace Recoverable
open scoped NNReal ENNReal
noncomputable section
namespace Tidal

structure Experiment (C : Type*) [TopologicalSpace C] where
  K : Set ℝ
  t : Record
  v : Variances
  F : C → Trace
  compact : IsCompact K
  inside : ∀ i, t i ∈ K
  pos : ∀ i, v i ≠ 0
  smooth : ∀ c, ∀ a ∈ K, ∀ h : ℕ, ContDiffAt ℝ h (F c) a
  cont : ∀ p : Index, p.1 ∈ K → Continuous (fun c => value (F c) p)

namespace Experiment
variable {C : Type*} [TopologicalSpace C] (E : Experiment C)

def coords := visible E.K E.t (precision E.v)
def data (c : C) := fun i => E.F c (E.t i)
def obs (c : C) := law E.v (E.data c)
instance (c : C) : IsProbabilityMeasure (E.obs c) := by unfold obs; infer_instance

def compatible (c d : C) :=
  ∀ a ∈ E.K, (∀ h, BranchJet.crit E.t (precision E.v) a h) →
    (∀ h, iteratedDeriv h (E.F c) a = iteratedDeriv h (E.F d) a) → E.F c = E.F d

theorem energy_iff {c d : C} (hid : E.compatible c d) :
    Summable (energy E.v (E.data c) (E.data d)) ↔ agree E.coords (E.F c) (E.F d) := by
  have hw (i : ℕ) : 0 ≤ precision E.v i := by unfold precision; positivity
  have h := BranchJet.criterion_except E.compact E.inside hw (E.smooth c)
    (E.smooth d) hid
  exact h.trans ⟨fun H p hp => H _ hp.1 _ hp.2, fun H a ha j hj => H (a,j) ⟨ha,hj⟩⟩

theorem pair_ac {c d : C} (hid : E.compatible c d) (h : agree E.coords (E.F c) (E.F d)) :
    E.obs c ≪ E.obs d ∧ E.obs d ≪ E.obs c :=
  equivalent E.pos ((E.energy_iff hid).mpr h)

def estimate (D : Set Index) (y : Record) (p : D) :=
  BranchJet.decoder E.t (precision E.v) p.val.1 y p.val.2

theorem estimate_measurable (D : Set Index) : Measurable (E.estimate D) :=
  Measurable.of_eval fun p => (measurable_pi_apply p.val.2).comp
    (BranchJet.decoder_measurable _ _ _)

/-- The same null set of additive noise works simultaneously for all labels. -/
theorem common {D : Set Index} (hs : D ⊆ E.coords) (hc : D.Countable) :
    ∀ᵐ ξ ∂GaussianNoise.centered E.v, ∀ c,
      E.estimate D (fun i => E.data c i + ξ i) = readout D E.F c := by
  have : Countable D := hc.to_subtype
  have hr := BranchJet.decode_countable (GaussianNoise.moments E.pos) E.t
    (fun p : D => p.val.1)
  filter_upwards [hr] with ξ hξ
  intro c
  exact funext fun p => hξ p (E.F c) (E.smooth c _ (hs p.property).1) _ (hs p.property).2

theorem decoded {D : Set Index} (hs : D ⊆ E.coords) (hc : D.Countable) :
    exactFor E.obs (readout D E.F) := by
  have : Countable D := hc.to_subtype
  refine ⟨E.estimate D,E.estimate_measurable D,?_⟩
  intro c
  have hr := BranchJet.gaussian_countable (f := E.F c) E.pos E.t
    (fun p : D => p.val.1) (fun p => E.smooth c _ (hs p.property).1)
  filter_upwards [hr] with y hy
  exact funext fun p => hy p _ (hs p.property).2

theorem pair_singular {c d : C} (h : ¬agree E.coords (E.F c) (E.F d)) :
    E.obs c ⟂ₘ E.obs d := by
  unfold agree at h
  push Not at h
  obtain ⟨p,hp,hn⟩ := h
  have hr := E.decoded (singleton_subset_iff.mpr hp) (countable_singleton p)
  exact singular hr (fun he : readout {p} E.F c = readout {p} E.F d =>
    hn (congrFun he ⟨p,mem_singleton p⟩))

#print axioms energy_iff
#print axioms pair_ac
#print axioms estimate_measurable
#print axioms common
#print axioms decoded
#print axioms pair_singular
end Experiment
end Tidal

end
end ExperimentPart

section ClassificationPart

/-!
# Classification of exact information

The target need not be the full parameter. For an uncalibrated
instrument the parameter includes the fixed axis, and the target can
forget it. Separation is then needed only across different branches.
-/

open MeasureTheory Set Filter TopologicalSpace MeasurableSpace Recoverable
noncomputable section
namespace Tidal.Experiment

variable {C : Type*} [TopologicalSpace C] (E : Experiment C)
    {T : Type*} [MeasurableSpace T]

theorem compatible_of_finite (h : E.coords.Finite) (c d : C) : E.compatible c d := by
  intro a ha hcrit
  have hu : (range (fun j : ℕ => (a,j))).Infinite :=
    infinite_range_of_injective (fun _ _ he => congrArg Prod.snd he)
  exact (hu (h.subset (by rintro _ ⟨j,rfl⟩; exact ⟨ha,hcrit j⟩))).elim

theorem necessary_pair {g : C → T} (h : exactFor E.obs g) {c d : C}
    (he : agree E.coords (E.F c) (E.F d)) (hp : E.compatible c d) : g c = g d := by
  obtain ⟨D,_,hD⟩ := h
  have hd : ∀ᵐ y ∂E.obs c, D y = g d := (E.pair_ac hp he).1.ae_le (hD d)
  obtain ⟨y,hc,hd'⟩ := ((hD c).and hd).exists
  exact hc.symm.trans hd'

theorem separates {c d : C}
    (hd : ∀ a ∈ E.K, ∃ h, iteratedDeriv h (E.F c) a ≠ iteratedDeriv h (E.F d) a)
    (hi : E.coords.Infinite) :
    ¬agree E.coords (E.F c) (E.F d) := by
  intro h
  exact hi (BranchJet.visible_finite E.compact
    (fun i => (GaussianNoise.moments E.pos).positive i |>.le) (E.smooth c) (E.smooth d) hd h)

variable [SecondCountableTopology C] [MeasurableSpace C] [BorelSpace C]
  [StandardBorelSpace C] [CompactSpace C] [Nonempty T]

/-- A single Borel rule works on one common event of centered errors
for all labels simultaneously. -/
theorem sufficient {g : C → T} (hg : Measurable g)
    (hf : ∀ c d, agree E.coords (E.F c) (E.F d) → g c = g d) :
    ∃ D : Record → T, Measurable D ∧
      (∀ c, ∀ᵐ y ∂E.obs c, D y = g c) ∧
      ∀ᵐ ξ ∂GaussianNoise.centered E.v, ∀ c, D (fun i => E.data c i + ξ i) = g c := by
  obtain ⟨S,hs,hc,he⟩ := Tidal.select E.coords E.F (fun p h => E.cont p h.1)
  have : Countable S := hc.to_subtype
  have hq : Continuous (readout S E.F) :=
    continuous_pi fun p => E.cont p.val (hs p.property).1
  obtain ⟨a,ha,hag⟩ := Recoverable.factor hq.measurable (isCompact_range hq).measurableSet
    hg (fun c d h => hf c d ((he c d).mp h))
  refine ⟨a ∘ E.estimate S, ha.comp (E.estimate_measurable S),?_,?_⟩
  · intro c
    have hr := BranchJet.gaussian_countable (f := E.F c) E.pos E.t
      (fun p : S => p.val.1) (fun p => E.smooth c _ (hs p.property).1)
    filter_upwards [hr] with y hy
    have hy' : E.estimate S y = readout S E.F c :=
      funext fun p => hy p _ (hs p.property).2
    exact (congrArg a hy').trans (hag c)
  · filter_upwards [E.common hs hc] with ξ hξ
    intro c
    exact (congrArg a (hξ c)).trans (hag c)

/-- Exactly the measurable targets constant on the visible-coordinate
fibres are recoverable, under the stated compatibility condition. -/
theorem exact_iff {g : C → T} (hg : Measurable g)
    (hc : ∀ c d, g c ≠ g d → E.compatible c d) :
    exactFor E.obs g ↔ ∀ c d, agree E.coords (E.F c) (E.F d) → g c = g d := by
  constructor
  · intro h c d he
    by_contra hn
    exact hn (E.necessary_pair h he (hc c d hn))
  · intro hf
    obtain ⟨D,hm,hD,_⟩ := E.sufficient hg hf
    exact ⟨D,hm,hD⟩

theorem finite_iff {g : C → T} (hg : Measurable g) (hc : E.coords.Finite) :
    exactFor E.obs g ↔ ∀ c d, agree E.coords (E.F c) (E.F d) → g c = g d :=
  E.exact_iff hg (fun c d _ => E.compatible_of_finite hc c d)

/-- In the application g is the branch and C can include an unknown axis.
The last hypothesis is finite-query ambiguity, stated only for the finite
list of actually visible coordinates when that list is finite. -/
theorem full_iff {g : C → T} (hg : Measurable g)
    (hsep : ∀ c d, g c ≠ g d → ∀ a ∈ E.K, ∃ h,
      iteratedDeriv h (E.F c) a ≠ iteratedDeriv h (E.F d) a)
    (hrich : E.coords.Finite → ∃ c d, g c ≠ g d ∧ agree E.coords (E.F c) (E.F d)) :
    exactFor E.obs g ↔ E.coords.Infinite := by
  constructor
  · intro hr hf
    obtain ⟨c,d,hne,hm⟩ := hrich hf
    exact hne ((E.finite_iff hg hf).mp hr c d hm)
  · intro hi
    obtain ⟨D,hD,h,_⟩ := E.sufficient hg (fun c d h => by
      by_contra hne
      exact E.separates (hsep c d hne) hi h)
    exact ⟨D,hD,h⟩

#print axioms compatible_of_finite
#print axioms necessary_pair
#print axioms separates
#print axioms sufficient
#print axioms exact_iff
#print axioms finite_iff
#print axioms full_iff
end Tidal.Experiment

end
end ClassificationPart

section BranchesPart

/-!
# Observable branching, allowing fixed nuisance parameters

Here b forgets a nuisance parameter such as the unknown rest axis.
Richness is a statement about exact noiseless queries at arbitrary
finitely many interior coordinates, independent of sampling or noise.
The distinguished set need not be measurable.
-/

open MeasureTheory Set Filter TopologicalSpace Recoverable
noncomputable section
namespace Tidal.Experiment
variable {C L : Type*} [TopologicalSpace C] (E : Experiment C)

def distinctJets (b : C → L) : Prop :=
  ∀ c d, b c ≠ b d → ∀ a ∈ E.K, ∃ h,
    iteratedDeriv h (E.F c) a ≠ iteratedDeriv h (E.F d) a

def rich (b : C → L) (S : Set C) : Prop :=
  ∀ D : Set Index, D.Finite → (∀ p ∈ D, p.1 ∈ E.K) →
    ∃ P : (ℕ → Bool) → C, (∀ u, P u ∈ S) ∧ Function.Injective (b ∘ P) ∧
      ∀ u v, agree D (E.F (P u)) (E.F (P v))

theorem indistinguishable {b : C → L} {S : Set C} (hr : E.rich b S) (hf : E.coords.Finite) :
    ∃ P : (ℕ → Bool) → C, (∀ u, P u ∈ S) ∧ Function.Injective (b ∘ P) ∧
      ∀ u v, E.obs (P u) ≪ E.obs (P v) ∧ E.obs (P v) ≪ E.obs (P u) := by
  obtain ⟨P,hP,hi,hm⟩ := hr E.coords hf (fun _ hp => hp.1)
  exact ⟨P,hP,hi,fun u v => E.pair_ac (E.compatible_of_finite hf _ _) (hm u v)⟩

theorem cannot_decode_on_selection {b : C → L} {S : Set C} (hr : E.rich b S)
    (hf : E.coords.Finite) (D : Record → L)
    (hs : ∀ c ∈ S, ∀ᵐ y ∂E.obs c, D y = b c) : False := by
  obtain ⟨P,hP,hi,hm⟩ := E.indistinguishable hr hf
  let u : ℕ → Bool := fun _ => true
  let v : ℕ → Bool := fun _ => false
  have he : ∀ᵐ y ∂E.obs (P u), D y = b (P v) := (hm u v).1.ae_le (hs _ (hP v))
  obtain ⟨_,hu,hv⟩ := ((hs _ (hP u)).and he).exists
  have h := congrFun (hi (hu.symm.trans hv)) 0
  exact (by decide : true ≠ false) h

variable [SecondCountableTopology C] [MeasurableSpace C] [BorelSpace C]
  [StandardBorelSpace C] [CompactSpace C]

theorem question {b : C → L} (hd : E.distinctJets b)
    {T : Type*} [MeasurableSpace T] [Nonempty T] (φ : L → T)
    (hm : Measurable (φ ∘ b)) :
    exactFor E.obs (φ ∘ b) ↔ ∀ c d, agree E.coords (E.F c) (E.F d) → φ (b c) = φ (b d) := by
  apply E.exact_iff hm
  intro c d h a ha _ he
  obtain ⟨j,hj⟩ := hd c d (fun hcd => h (congrArg φ hcd)) a ha
  exact (hj (he j)).elim

/-- Equivalence for the full family and for any distinguished subfamily
meeting one continuum-sized fibre for each finite list of coordinates. -/
theorem branch_iff [MeasurableSpace L] [Nonempty L] {b : C → L} (hb : Measurable b)
    (hd : E.distinctJets b) {S : Set C} (hr : E.rich b S) :
    (exactFor E.obs b ↔ E.coords.Infinite) ∧
    ((∃ D : Record → L, Measurable D ∧ ∀ c ∈ S, ∀ᵐ y ∂E.obs c, D y = b c) ↔
      E.coords.Infinite) := by
  have full : exactFor E.obs b ↔ E.coords.Infinite := by
    apply E.full_iff hb hd
    intro hf
    obtain ⟨P,_,hi,he⟩ := hr _ hf (fun _ hp => hp.1)
    let u : ℕ → Bool := fun _ => true
    let v : ℕ → Bool := fun _ => false
    exact ⟨P u,P v,fun h => (by decide : true ≠ false) (congrFun (hi h) 0),he _ _⟩
  refine ⟨full,?_,?_⟩
  · rintro ⟨D,_,h⟩ hf
    exact E.cannot_decode_on_selection hr hf D h
  · intro hi
    obtain ⟨D,hD,h⟩ := full.mpr hi
    exact ⟨D,hD,fun c _ => h c⟩

#print axioms indistinguishable
#print axioms cannot_decode_on_selection
#print axioms question
#print axioms branch_iff
end Tidal.Experiment

end
end BranchesPart
