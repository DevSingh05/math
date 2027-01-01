import Mathlib.Analysis.Normed.Group.Constructions
import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.Finset.Sort
import Mathlib.Data.Matrix.Mul
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.RingTheory.KrullDimension.Field
import Mathlib.RingTheory.KrullDimension.Polynomial
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Topology.Compactness.Lindelof
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Topology.MetricSpace.ProperSpace.Real

section HeightsPart

/-!
# Simultaneous polynomial cuts with arbitrary parameter restrictions

For each of countably many experiments fix an arbitrary set of allowed
parameter tuples. The failure condition at a given time must be a
polynomial equation in that tuple. The polynomial may depend arbitrarily
on time. We do not require a parameter set to be closed or semialgebraic.

A prime is relevant if it lies below evaluation at some allowed point.
By avoiding one exceptional set per relevant minimal prime we increase
the height of every relevant prime that contains all the sampled equations.
-/

open Set

noncomputable section
namespace SampleHeight

abbrev Point (d : ℕ) := Fin d → ℝ
abbrev Poly (d : ℕ) := MvPolynomial (Fin d) ℝ

variable {d : ℕ}

def pointIdeal (x : Point d) : Ideal (Poly d) := RingHom.ker (MvPolynomial.eval x)

theorem point_prime (x : Point d) : (pointIdeal x).IsPrime :=
  RingHom.ker_isPrime (MvPolynomial.eval x)

theorem point_height (x : Point d) : (pointIdeal x).height ≤ (d : ℕ∞) := by
  have : (pointIdeal x).IsPrime := point_prime x
  have h := Ideal.height_le_ringKrullDim_of_isPrime (I := pointIdeal x)
  rw [MvPolynomial.ringKrullDim_of_isNoetherianRing_of_finite,
      ringKrullDim_eq_zero_of_field, zero_add, Nat.card_fin] at h
  exact WithBot.coe_le_coe.mp (by simpa only [WithBot.coe_natCast] using h)

def relevant (A : Set (Point d)) (p : Ideal (Poly d)) : Prop :=
  ∃ x ∈ A, p ≤ pointIdeal x

def level (A : Set (Point d)) (F : ℝ → Poly d) (n : ℕ) (t : ℕ → ℝ) : Prop :=
  ∀ p : Ideal (Poly d), p.IsPrime → relevant A p →
    (∀ i < n, F (t i) ∈ p) → (n : ℕ∞) ≤ p.height

def sampled (F : ℝ → Poly d) (n : ℕ) (t : ℕ → ℝ) : Ideal (Poly d) :=
  Ideal.span (F '' (t '' Iio n))

def exceptional (A : Set (Point d)) (F : ℝ → Poly d) (n : ℕ) (t : ℕ → ℝ)
    (W : Set ℝ) : Set ℝ :=
  ⋃ p ∈ (sampled F n t).minimalPrimes, {s ∈ W | relevant A p ∧ F s ∈ p}

theorem countable_exceptional {A : Set (Point d)} {F : ℝ → Poly d}
    {W : Set ℝ} (hF : ∀ x ∈ A, {s ∈ W | MvPolynomial.eval x (F s) = 0}.Countable)
    (n : ℕ) (t : ℕ → ℝ) : (exceptional A F n t W).Countable := by
  refine ((sampled F n t).finite_minimalPrimes_of_isNoetherianRing).countable.biUnion ?_
  intro p _
  by_cases hr : relevant A p
  · obtain ⟨x, hx, he⟩ := hr
    refine Set.Countable.mono ?_ (hF x hx)
    rintro z ⟨hz, -, hm⟩
    exact ⟨hz, RingHom.mem_ker.mp (he hm)⟩
  · simp [hr]

theorem raise_level {A : Set (Point d)} {F : ℝ → Poly d}
    {n : ℕ} {t : ℕ → ℝ} {W : Set ℝ} {s : ℝ}
    (h : level A F n t) (hs : s ∈ W)
    (hgood : s ∉ exceptional A F n t W) :
    level A F (n+1) (Function.update t n s) := by
  intro p hp hrel hroots
  have old (i : ℕ) (hi : i < n) : F (t i) ∈ p := by
    simpa only [Function.update_of_ne hi.ne] using hroots i (by omega)
  have hsub : sampled F n t ≤ p := by
    apply Ideal.span_le.mpr
    rintro _ ⟨_, ⟨i, hi, rfl⟩, rfl⟩
    exact old i hi
  obtain ⟨q,hq,hqp⟩ := Ideal.exists_minimalPrimes_le hsub
  have hprime : q.IsPrime := hq.1.1
  obtain ⟨x,hx,hle⟩ := hrel
  have hrelq : relevant A q := ⟨x,hx,hqp.trans hle⟩
  have hheight : (n : ℕ∞) ≤ q.height := by
    apply h q hprime hrelq
    intro i hi
    exact hq.1.2 (Ideal.subset_span ⟨_, ⟨i, hi, rfl⟩, rfl⟩)
  have hne : F s ∉ q :=
    fun he => hgood (mem_iUnion₂.mpr ⟨q,hq,hs,hrelq,he⟩)
  have hmem : F s ∈ p := by simpa using hroots n (Nat.lt_succ_self _)
  have hlt : q < p := lt_of_le_not_ge hqp (fun hle => hne (hle hmem))
  rw [Nat.cast_add_one]
  exact (add_le_add_left hheight 1).trans (Ideal.height_add_one_le_of_lt_of_isPrime hlt)

#print axioms point_prime
#print axioms point_height
#print axioms countable_exceptional
#print axioms raise_level

end SampleHeight

end
end HeightsPart

section FivePart

/-!
# Simultaneous sampling

For a countable system of polynomial equality obstructions in d parameters,
one can choose d+1 distinct times in prescribed uncountable sets. Each
successive choice avoids a countable set determined by the previous choices.
-/

open Set Filter Topology MeasureTheory
noncomputable section

namespace SampleHeight

theorem isolated_countable {W : Set ℝ} {f : ℝ → ℝ}
    (h : ∀ t ∈ W, ∀ᶠ s in 𝓝[≠] t, f s ≠ 0) :
    {t ∈ W | f t = 0}.Countable := by
  apply (HereditarilyLindelofSpace.isLindelof _).countable_of_isDiscrete
  apply isDiscrete_iff_nhdsNE.mpr
  intro t ht
  apply inf_principal_eq_bot.mpr
  exact (h t ht.1).mono fun _ hs hmem => hs hmem.2

theorem interval_uncountable {a b : ℝ} (h : a < b) : ¬(Ioo a b).Countable := by
  intro hc
  have hz := hc.measure_zero volume
  rw [Real.volume_Ioo] at hz
  exact (ne_of_gt (ENNReal.ofReal_pos.mpr (sub_pos.mpr h))) hz

variable {d : ℕ} {ι : Type*} [Countable ι]
    {A : ι → Set (Point d)} {F : ι → ℝ → Poly d} {W : Set ℝ}

theorem schedule_level
    (hz : ∀ i, ∀ x ∈ A i, {s ∈ W | MvPolynomial.eval x (F i s) = 0}.Countable)
    (D : ℕ → Set ℝ) (hc : ∀ n, ¬(D n).Countable) (hw : ∀ n, D n ⊆ W)
    (n : ℕ) :
    ∃ t : ℕ → ℝ, (∀ i < n, t i ∈ D i) ∧ (Iio n).InjOn t ∧
      ∀ i, level (A i) (F i) n t := by
  induction n with
  | zero =>
    exact ⟨fun _ => 0, by simp, by simp, fun _ _ _ _ _ => by simp⟩
  | succ n ih =>
    obtain ⟨t,ht,hinj,hl⟩ := ih
    let B := (⋃ i, exceptional (A i) (F i) n t W) ∪ range t
    have hB : B.Countable :=
      (countable_iUnion (fun i => countable_exceptional (hz i) n t)).union
        (countable_range t)
    obtain ⟨s,hs,hout⟩ := Set.not_subset.mp (show ¬D n ⊆ B from fun h => hc n (Set.Countable.mono h hB))
    have hne (i : ℕ) : t i ≠ s := fun he => hout (Or.inr ⟨i,he⟩)
    refine ⟨Function.update t n s, ?_, ?_, fun i => raise_level (hl i) (hw n hs) ?_⟩
    · intro j hj
      rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ hj) with rfl|hlt
      · simpa using hs
      · simpa only [Function.update_of_ne hlt.ne] using ht j hlt
    · intro i hi j hj he
      change i < n + 1 at hi
      change j < n + 1 at hj
      by_cases ei : i = n
      · subst i
        by_cases ej : j = n
        · exact ej.symm
        · rw [Function.update_self,Function.update_of_ne ej] at he
          exact (hne j he.symm).elim
      · by_cases ej : j = n
        · subst j
          rw [Function.update_self,Function.update_of_ne ei] at he
          exact (hne i he).elim
        · rw [Function.update_of_ne ei,Function.update_of_ne ej] at he
          exact hinj (show i < n by omega) (show j < n by omega) he
    · exact fun h => hout (Or.inl (mem_iUnion.mpr ⟨i,h⟩))

theorem simultaneous
    (hz : ∀ i, ∀ x ∈ A i, {s ∈ W | MvPolynomial.eval x (F i s) = 0}.Countable)
    (D : ℕ → Set ℝ) (hc : ∀ n, ¬(D n).Countable) (hw : ∀ n, D n ⊆ W) :
    ∃ t : Fin (d+1) → ℝ, Function.Injective t ∧ (∀ j : Fin (d+1), t j ∈ D j) ∧
      ∀ i, ∀ x ∈ A i, ∃ j, MvPolynomial.eval x (F i (t j)) ≠ 0 := by
  obtain ⟨t,ht,hinj,hl⟩ := schedule_level hz D hc hw (d+1)
  refine ⟨fun j => t j.val, fun i j he => Fin.ext (hinj i.isLt j.isLt he),
    fun j => ht j j.isLt, ?_⟩
  intro i x hx
  by_contra! hall
  have hh := hl i (pointIdeal x) (point_prime x) ⟨x,hx,le_rfl⟩
    (fun j hj => RingHom.mem_ker.mpr (hall ⟨j,hj⟩))
  exact (Nat.not_succ_le_self d) (ENat.natCast_le_natCast.mp (hh.trans (point_height x)))

theorem five {A : ι → Set (Point 4)} {F : ι → ℝ → Poly 4}
    (h : ∀ i, ∀ x ∈ A i, ∀ t ∈ W, ∀ᶠ s in 𝓝[≠] t, MvPolynomial.eval x (F i s) ≠ 0)
    (a b : ℕ → ℝ) (ha : ∀ n, a n < b n) (hw : ∀ n, Ioo (a n) (b n) ⊆ W) :
    ∃ t : Fin 5 → ℝ, Function.Injective t ∧ (∀ j : Fin 5, t j ∈ Ioo (a j) (b j)) ∧
      ∀ i, ∀ x ∈ A i, ∃ j, MvPolynomial.eval x (F i (t j)) ≠ 0 :=
  simultaneous (F := F) (fun i x hx => isolated_countable (h i x hx))
    (fun n => Ioo (a n) (b n)) (fun n => interval_uncountable (ha n)) hw

#print axioms isolated_countable
#print axioms interval_uncountable
#print axioms schedule_level
#print axioms simultaneous
#print axioms five
end SampleHeight

end
end FivePart

section SpherePart

/-!
# A single two-coordinate chart suffices for every unoriented rest axis

The omitted pole of stereographic projection has the same quadratic
readings as its antipode. All scale factors in the chart are nonzero.
-/

noncomputable section
namespace AxisSamples

abbrev Vector (R : Type) := Fin 3 → R
abbrev Coeff (R : Type) := Fin 3 → Fin 3 → R

def quad {R : Type} [CommRing R] (Q : Coeff R) (v : Vector R) : R :=
  ∑ i, ∑ j, Q i j * v i * v j

def numer {R : Type} [CommRing R] (x y : R) : Vector R := ![2*x, 2*y, 1-x^2-y^2]

def denom {R : Type} [CommRing R] (x y : R) : R := 1+x^2+y^2

def unit (v : Vector ℝ) : Prop := v 0 ^ 2 + v 1 ^ 2 + v 2 ^ 2 = 1

theorem denom_pos (x y : ℝ) : 0 < denom x y := by
  unfold denom
  positivity

theorem quad_scale (Q : Coeff ℝ) (u v : Vector ℝ) (c : ℝ)
    (h : ∀ i, v i = c * u i) : quad Q v = c^2 * quad Q u := by
  unfold quad
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [h i,h j]
  ring

theorem stereographic (v : Vector ℝ) (hv : unit v) :
    ∃ x y : ℝ, ∀ Q : Coeff ℝ, quad Q (numer x y) = denom x y ^ 2 * quad Q v := by
  unfold unit at hv
  by_cases hz : 1 + v 2 = 0
  · have h₂ : v 2 = -1 := by linarith only [hz]
    rw [h₂] at hv
    have h₀ : v 0 = 0 := by nlinarith [sq_nonneg (v 1)]
    have h₁ : v 1 = 0 := by nlinarith [sq_nonneg (v 0)]
    refine ⟨0, 0, fun Q => ?_⟩
    have h : ∀ i, numer 0 0 i = (-1:ℝ) * v i := by
      intro i
      fin_cases i <;> norm_num [numer,h₀,h₁,h₂]
    rw [quad_scale Q v _ (-1) h]
    norm_num [denom]
  · let x := v 0 / (1 + v 2)
    let y := v 1 / (1 + v 2)
    have hd : denom x y = 2 / (1 + v 2) := by
      unfold denom x y
      field_simp
      nlinarith only [hv]
    refine ⟨x,y,fun Q => quad_scale Q v _ _ ?_⟩
    intro i
    rw [hd]
    fin_cases i
    · simp [numer,x]; ring
    · simp [numer,y]; ring
    · simp [numer,x,y]
      field_simp
      nlinarith only [hv]

#print axioms denom_pos
#print axioms quad_scale
#print axioms stereographic
end AxisSamples

end
end SpherePart

section ChartsPart

/-!
# Polynomial equations for equality of two scalar tidal readings

The two axes can be chosen independently. The comparison coefficients
are arbitrary, so this step does not assume linearity in any branch label.
-/
open MvPolynomial SampleHeight
noncomputable section

namespace AxisSamples

def chart (Q : Coeff ℝ) (x y : Poly 4) : Poly 4 :=
  quad (fun i j => C (Q i j)) (numer x y)

def comparePoly (Q R : Coeff ℝ) : Poly 4 :=
  chart Q (X 0) (X 1) * denom (X 2) (X 3) ^ 2 -
  chart R (X 2) (X 3) * denom (X 0) (X 1) ^ 2

theorem eval_numer (p : Point 4) (x y : Poly 4) (i : Fin 3) :
    eval p (numer x y i) = numer (eval p x) (eval p y) i := by
  fin_cases i <;> simp [numer]

theorem eval_chart (p : Point 4) (Q : Coeff ℝ) (x y : Poly 4) :
    eval p (chart Q x y) = quad Q (numer (eval p x) (eval p y)) := by
  simp [chart, quad, eval_numer]

theorem eval_denom (p : Point 4) (x y : Poly 4) :
    eval p (denom x y) = denom (eval p x) (eval p y) := by
  simp [denom]

theorem chart_exists (u v : Vector ℝ) (hu : unit u) (hv : unit v) :
    ∃ p : Point 4, ∀ Q R : Coeff ℝ, eval p (comparePoly Q R) = 0 ↔ quad Q u = quad R v := by
  obtain ⟨a,b,ha⟩ := stereographic u hu
  obtain ⟨c,d,hc⟩ := stereographic v hv
  refine ⟨![a,b,c,d], fun Q R => ?_⟩
  simp only [comparePoly, map_sub, map_mul, map_pow, eval_chart, eval_denom, eval_X]
  change quad Q (numer a b) * denom c d ^ 2 -
    quad R (numer c d) * denom a b ^ 2 = 0 ↔ _
  have hn : denom a b ^ 2 * denom c d ^ 2 ≠ 0 :=
    mul_ne_zero (pow_ne_zero _ (denom_pos a b).ne') (pow_ne_zero _ (denom_pos c d).ne')
  rw [ha,hc, show denom a b ^ 2 * quad Q u * denom c d ^ 2 -
    denom c d ^ 2 * quad R v * denom a b ^ 2 =
    (denom a b ^ 2 * denom c d ^ 2) * (quad Q u - quad R v) by ring,
    mul_eq_zero, or_iff_right hn, sub_eq_zero]

#print axioms eval_numer
#print axioms eval_chart
#print axioms eval_denom
#print axioms chart_exists
end AxisSamples

end
end ChartsPart

section AxisSamplesPart

/-!
# Five simultaneous samples with independent unknown axes

The nuisance vector on each branch is fixed through the observation.
No measurability or continuity assumption is imposed on the time
dependence of the matrices. The five times do not depend on either axis.
-/

open Set Filter Topology SampleHeight
noncomputable section
namespace AxisSamples

variable {ι : Type*} [Countable ι] {W : Set ℝ}

/-- A single tuple simultaneously separates every pair of unit vectors
for which the equality set in W is countable. The index ι can name
arbitrary countably many ordered pairs of experiments. -/
theorem five_axes (Q R : ι → ℝ → Coeff ℝ)
    (a b : ℕ → ℝ) (ha : ∀ n, a n < b n) (hw : ∀ n, Ioo (a n) (b n) ⊆ W) :
    ∃ t : Fin 5 → ℝ, Function.Injective t ∧ (∀ j : Fin 5, t j ∈ Ioo (a j) (b j)) ∧
      ∀ i, ∀ u v, unit u → unit v →
        {s ∈ W | quad (Q i s) u = quad (R i s) v}.Countable →
        ∃ j, quad (Q i (t j)) u ≠ quad (R i (t j)) v := by
  let F (i : ι) (s : ℝ) : Poly 4 := comparePoly (Q i s) (R i s)
  let A (i : ι) : Set (Point 4) :=
    {p | {s ∈ W | MvPolynomial.eval p (F i s) = 0}.Countable}
  obtain ⟨t,ht,hs,cut⟩ := simultaneous (F := F) (A := A) (fun _ _ h => h)
    (fun n => Ioo (a n) (b n)) (fun n => interval_uncountable (ha n)) hw
  refine ⟨t,ht,hs,?_⟩
  intro i u v hu hv h
  obtain ⟨p,hp⟩ := chart_exists u v hu hv
  have ha' : p ∈ A i := by
    refine Set.Countable.mono ?_ h
    exact fun s he => ⟨he.1, (hp _ _).mp he.2⟩
  obtain ⟨j,hj⟩ := cut i p ha'
  exact ⟨j,fun he => hj ((hp _ _).mpr he)⟩

/-- Direct reading interface for a countable set of branches and
a fixed launch.  A branch may have its own axis type and frame.
The equality check refers to the observed signal, not a parameter label. -/
theorem simultaneous_readings {Axis : ι → Type*}
    (Y : ∀ i, Axis i → ℝ → ℝ) (Q : ι → ℝ → Coeff ℝ)
    (model : ∀ i, ∀ e : Axis i, ∃ u, unit u ∧ ∀ s ∈ W, Y i e s = quad (Q i s) u)
    (sep : ∀ i j, i ≠ j → ∀ (e : Axis i) (f : Axis j),
      ∀ t ∈ W, ∀ᶠ s in 𝓝[≠] t, Y i e s ≠ Y j f s)
    (a b : ℕ → ℝ) (ha : ∀ n, a n < b n) (hw : ∀ n, Ioo (a n) (b n) ⊆ W) :
    ∃ t : Fin 5 → ℝ, Function.Injective t ∧ (∀ j : Fin 5, t j ∈ Ioo (a j) (b j)) ∧
      ∀ i j, i ≠ j → ∀ (e : Axis i) (f : Axis j), ∃ l, Y i e (t l) ≠ Y j f (t l) := by
  obtain ⟨t,ht,hs,cut⟩ :=
    five_axes (fun p : ι × ι => Q p.1) (fun p => Q p.2) a b ha hw
  refine ⟨t,ht,hs,?_⟩
  intro i j hij e f
  obtain ⟨u,hu,he⟩ := model i e
  obtain ⟨v,hv,hf⟩ := model j f
  have hzero := isolated_countable (f := fun s => Y i e s - Y j f s) (W := W)
    (fun z hz => (sep i j hij e f z hz).mono fun _ hne => sub_ne_zero.mpr hne)
  have hz : {s ∈ W | quad (Q i s) u = quad (Q j s) v}.Countable := by
    refine Set.Countable.mono ?_ hzero
    intro s h
    exact ⟨h.1, sub_eq_zero.mpr ((he s h.1).trans (h.2.trans (hf s h.1).symm))⟩
  obtain ⟨l,hl⟩ := cut (i,j) u v hu hv hz
  refine ⟨l,?_⟩
  rw [he _ (hw l (hs l)), hf _ (hw l (hs l))]
  exact hl

#print axioms five_axes
#print axioms simultaneous_readings
end AxisSamples

end
end AxisSamplesPart

section TidePart

/-!
# A tidal contraction in a transported three-dimensional rest frame

The four-index contraction uses the order R(v,e,v,e). Neither a
symmetry of R nor a field equation is used in its reduction.
-/

open scoped Matrix
noncomputable section
namespace AxisSamples

abbrev Vec4 := Fin 4 → ℝ
abbrev Tensor := Fin 4 → Fin 4 → Fin 4 → Fin 4 → ℝ
abbrev Frame := Matrix (Fin 4) (Fin 3) ℝ
abbrev Haul := Matrix (Fin 4) (Fin 4) ℝ

def curvature (R : Tensor) (v e : Vec4) : ℝ :=
  ∑ i, ∑ j, ∑ k, ∑ l, R i j k l * v i * e j * v k * e l

def pullTide (R : Tensor) (v : Vec4) (E : Frame) : Coeff ℝ :=
  fun a b => ∑ i, ∑ j, ∑ k, ∑ l, R i j k l * v i * E j a * v k * E l b

theorem move_sum (f : Fin 3 → Fin 3 → Fin 4 → ℝ) :
    (∑ a, ∑ b, ∑ i, f a b i) = ∑ i, ∑ a, ∑ b, f a b i := by
  calc
    _ = ∑ a, ∑ i, ∑ b, f a b i := Finset.sum_congr rfl fun _ _ => Finset.sum_comm
    _ = _ := Finset.sum_comm

theorem pullTide_eq (R : Tensor) (v : Vec4) (E : Frame) (u : Vector ℝ) :
    curvature R v (E *ᵥ u) = quad (pullTide R v E) u := by
  unfold curvature quad pullTide
  simp only [Finset.sum_mul]
  rw [move_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [move_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [move_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [move_sum]
  refine Finset.sum_congr rfl fun l _ => ?_
  simp only [Matrix.mulVec_apply_eq_sum, Finset.mul_sum]
  rw [Finset.sum_comm]
  simp only [Finset.sum_mul]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
  ring

theorem transported (R : Tensor) (v e e₀ : Vec4) (H : Haul) (F : Frame)
    (u : Vector ℝ) (h₀ : e₀ = F *ᵥ u) (h : e = H *ᵥ e₀) :
    curvature R v e = quad (pullTide R v (H * F)) u := by
  rw [h,h₀,Matrix.mulVec_mulVec,pullTide_eq]

#print axioms move_sum
#print axioms pullTide_eq
#print axioms transported
end AxisSamples

end
end TidePart

section AxisMarginPart

/-!
# Positive deterministic noise tolerance for finite alphabets

The same decoder works for all unit vectors and every perturbation inside
one common radius. Distances on five-tuples use the maximum metric.
-/
open Set
noncomputable section
namespace AxisSamples

def sphere : Set (Vector ℝ) := {u | unit u}

theorem compact_sphere : IsCompact sphere := by
  have closed : IsClosed sphere := by
    unfold sphere unit
    exact isClosed_eq (by fun_prop) continuous_const
  apply (isCompact_Icc (a := fun _ : Fin 3 => (-1:ℝ)) (b := fun _ => 1)).of_isClosed_subset closed
  intro u hu
  change u 0 ^ 2 + u 1 ^ 2 + u 2 ^ 2 = 1 at hu
  have h (i : Fin 3) : -1 ≤ u i ∧ u i ≤ 1 := by
    have h' : (u i)^2 ≤ 1 := by
      fin_cases i
      · change (u 0)^2 ≤ 1
        linarith only [hu, sq_nonneg (u 1), sq_nonneg (u 2)]
      · change (u 1)^2 ≤ 1
        linarith only [hu, sq_nonneg (u 0), sq_nonneg (u 2)]
      · change (u 2)^2 ≤ 1
        linarith only [hu, sq_nonneg (u 0), sq_nonneg (u 1)]
    constructor <;> nlinarith
  exact ⟨fun i => (h i).1,fun i => (h i).2⟩

theorem sphere_nonempty : sphere.Nonempty := by
  exact ⟨![0,0,1], by norm_num [sphere, unit]⟩

abbrev Batch := Fin 5 → ℝ

def values (Q : Fin 5 → Coeff ℝ) (u : Vector ℝ) : Batch :=
  fun l => quad (Q l) u

theorem values_continuous (Q : Fin 5 → Coeff ℝ) : Continuous (values Q) := by
  refine continuous_pi fun _ => ?_
  unfold values quad
  exact continuous_finsetSum _ fun _ _ => continuous_finsetSum _ fun _ _ =>
    (continuous_const.mul (continuous_apply _)).mul (continuous_apply _)

theorem compact_margin {X Z : Type*} [TopologicalSpace X] [MetricSpace Z]
    {f g : X → Z} {S : Set X} (hc : IsCompact S) (hs : S.Nonempty)
    (hf : Continuous f) (hg : Continuous g)
    (h : ∀ u ∈ S, ∀ v ∈ S, f u ≠ g v) :
    ∃ d > (0:ℝ), ∀ u ∈ S, ∀ v ∈ S, d ≤ dist (f u) (g v) := by
  let F (p : X × X) := dist (f p.1) (g p.2)
  have cont : Continuous F :=
    (hf.comp continuous_fst).dist (hg.comp continuous_snd)
  obtain ⟨p, hp, hmin⟩ := (hc.prod hc).exists_isMinOn (hs.prod hs) cont.continuousOn
  refine ⟨F p,dist_pos.mpr (h p.1 hp.1 p.2 hp.2),?_⟩
  intro u hu v hv
  exact hmin (show (u,v) ∈ S ×ˢ S from ⟨hu,hv⟩)

theorem margin {Q R : Fin 5 → Coeff ℝ}
    (h : ∀ u v, unit u → unit v → values Q u ≠ values R v) :
    ∃ d > (0:ℝ), ∀ u v, unit u → unit v → d ≤ dist (values Q u) (values R v) := by
  obtain ⟨d,hd,hc⟩ := compact_margin compact_sphere sphere_nonempty
    (values_continuous Q) (values_continuous R) (fun u hu v hv => h u v hu hv)
  exact ⟨d,hd,fun u v hu hv => hc u hu v hv⟩

variable {ι : Type*} [Finite ι]

theorem common_margin (Q : ι → Fin 5 → Coeff ℝ)
    (h : ∀ i j, i ≠ j → ∀ u v, unit u → unit v → values (Q i) u ≠ values (Q j) v) :
    ∃ d > (0:ℝ), ∀ i j, i ≠ j → ∀ u v, unit u → unit v →
      d ≤ dist (values (Q i) u) (values (Q j) v) := by
  classical
  let _ := Fintype.ofFinite ι
  suffices aux : ∀ s : Finset (ι × ι), ∃ d > (0:ℝ), ∀ i j, (i,j) ∈ s → i ≠ j →
      ∀ u v, unit u → unit v → d ≤ dist (values (Q i) u) (values (Q j) v) by
    obtain ⟨d,hd,hs⟩ := aux Finset.univ
    exact ⟨d,hd,fun i j => hs i j (Finset.mem_univ _)⟩
  intro s
  induction s using Finset.induction_on with
  | empty => exact ⟨1,one_pos,fun _ _ h => (Finset.notMem_empty _ h).elim⟩
  | @insert a s _ ih =>
    obtain ⟨d,hd,hs⟩ := ih
    obtain ⟨i,j⟩ := a
    have hp : ∃ e > (0:ℝ), i ≠ j → ∀ u v, unit u → unit v →
        e ≤ dist (values (Q i) u) (values (Q j) v) := by
      by_cases hij : i = j
      · exact ⟨1, one_pos, fun hn => (hn hij).elim⟩
      · obtain ⟨e,he,he'⟩ := margin (h i j hij)
        exact ⟨e,he,fun _ => he'⟩
    obtain ⟨e,he,he'⟩ := hp
    refine ⟨min d e,lt_min hd he,?_⟩
    intro l m hl ne u v hu hv
    rcases Finset.mem_insert.mp hl with eq|old
    · cases eq
      exact (min_le_right _ _).trans (he' ne _ _ hu hv)
    · exact (min_le_left _ _).trans (hs l m old ne _ _ hu hv)

theorem decoder (Q : ι → Fin 5 → Coeff ℝ)
    (h : ∀ i j, i ≠ j → ∀ u v, unit u → unit v → values (Q i) u ≠ values (Q j) v) :
    ∃ ε > (0:ℝ), ∃ D : Batch → Option ι, ∀ i u, unit u → ∀ y,
      dist y (values (Q i) u) ≤ ε → D y = some i := by
  classical
  obtain ⟨d,hd,hgap⟩ := common_margin Q h
  let hits (y : Batch) (i : ι) := ∃ u, unit u ∧ dist y (values (Q i) u) ≤ d / 3
  let D (y : Batch) : Option ι :=
    if h : ∃ i, hits y i then some (Classical.choose h) else none
  refine ⟨d / 3,by positivity,D,?_⟩
  intro i u hu y hy
  have hex : ∃ j, hits y j := ⟨i,u,hu,hy⟩
  dsimp only [D]
  rw [dite_eq_left hex, Option.some.injEq]
  by_contra hne
  obtain ⟨v,hv,hv'⟩ := Classical.choose_spec hex
  have h₁ := hgap _ _ hne v u hv hu
  have h₂ := dist_triangle (values (Q (Classical.choose hex)) v) y (values (Q i) u)
  rw [dist_comm _ y] at h₂
  linarith

#print axioms compact_sphere
#print axioms sphere_nonempty
#print axioms values_continuous
#print axioms compact_margin
#print axioms margin
#print axioms common_margin
#print axioms decoder
end AxisSamples

end
end AxisMarginPart

section TidalBridgePart

/-!
# Simultaneous distinction and finite decoding of four-index readings

Fix the observer. The free data below are the curvature, velocity, linear
parallel transport, and a three-column rest frame at launch for each branch.
The separation hypothesis quantifies over independently chosen fixed axes.
The matrices may change with time and no information about the branch is
passed to the decoder besides the measured five-tuple.
-/

open Set Filter Topology
open scoped Matrix

noncomputable section
namespace AxisSamples

variable {ι : Type*} {W : Set ℝ}

structure Apparatus (ι : Type*) where
  tensor : ι → ℝ → Tensor
  velocity : ι → ℝ → Vec4
  haul : ι → ℝ → Haul
  frame : ι → Frame

namespace Apparatus

variable (G : Apparatus ι)

def read (i : ι) (u : Vector ℝ) (s : ℝ) : ℝ :=
  curvature (G.tensor i s) (G.velocity i s) (G.haul i s *ᵥ (G.frame i *ᵥ u))

def Q (i : ι) (s : ℝ) := pullTide (G.tensor i s) (G.velocity i s) (G.haul i s * G.frame i)

theorem read_eq (i : ι) (u : Vector ℝ) (s : ℝ) : G.read i u s = quad (G.Q i s) u :=
  transported _ _ _ _ _ _ _ rfl rfl

def separate (W : Set ℝ) : Prop :=
  ∀ i j, i ≠ j → ∀ u v, unit u → unit v →
    ∀ t ∈ W, ∀ᶠ s in 𝓝[≠] t, G.read i u s ≠ G.read j v s

theorem samples [Countable ι]
    (h : G.separate W) (a b : ℕ → ℝ)
    (ha : ∀ n, a n < b n) (hw : ∀ n, Ioo (a n) (b n) ⊆ W) :
    ∃ t : Fin 5 → ℝ, Function.Injective t ∧ (∀ j : Fin 5, t j ∈ Ioo (a j) (b j)) ∧
      ∀ i j, i ≠ j → ∀ u v, unit u → unit v →
        ∃ l, G.read i u (t l) ≠ G.read j v (t l) := by
  let Y (i : ι) (u : sphere) := G.read i u.val
  have hm (i : ι) (u : sphere) :
      ∃ v, unit v ∧ ∀ s ∈ W, Y i u s = quad (G.Q i s) v :=
    ⟨u.val,u.property,fun s _ => G.read_eq _ _ s⟩
  obtain ⟨t,ht,hs,hd⟩ := simultaneous_readings (Axis := fun _ => sphere) Y G.Q hm
    (fun i j ne u v => h i j ne u.val v.val u.property v.property) a b ha hw
  exact ⟨t,ht,hs,fun i j ne u v hu hv => hd i j ne ⟨u,hu⟩ ⟨v,hv⟩⟩

theorem robust [Finite ι]
    (h : G.separate W) (a b : ℕ → ℝ)
    (ha : ∀ n, a n < b n) (hw : ∀ n, Ioo (a n) (b n) ⊆ W) :
    ∃ t : Fin 5 → ℝ, Function.Injective t ∧ (∀ j : Fin 5, t j ∈ Ioo (a j) (b j)) ∧
      ∃ ε > (0:ℝ), ∃ D : Batch → Option ι,
        ∀ i u, unit u → ∀ y : Batch,
          (∀ l, |y l - G.read i u (t l)| ≤ ε) → D y = some i := by
  obtain ⟨t,ht,hs,hd⟩ := G.samples h a b ha hw
  let C (i : ι) (l : Fin 5) := G.Q i (t l)
  have eq (i : ι) (u : Vector ℝ) (l : Fin 5) :
      values (C i) u l = G.read i u (t l) := (G.read_eq i u _).symm
  have hne (i j : ι) (ne : i ≠ j) (u v : Vector ℝ) (hu : unit u) (hv : unit v) :
      values (C i) u ≠ values (C j) v := by
    obtain ⟨l,hl⟩ := hd i j ne u v hu hv
    exact fun same => hl ((eq _ _ _).symm.trans ((congrFun same l).trans (eq _ _ _)))
  obtain ⟨ε,hε,D,hD⟩ := decoder C hne
  refine ⟨t,ht,hs,ε,hε,D,?_⟩
  intro i u hu y hy
  refine hD i u hu y ((dist_pi_le_iff hε.le).mpr ?_)
  intro l
  rw [Real.dist_eq,eq]
  exact hy l

#print axioms read_eq
#print axioms samples
#print axioms robust
end Apparatus
end AxisSamples

end
end TidalBridgePart

section AllCutsPart

/-!
# Simultaneous sparse agreement

Choose any finite number of times so that every subcollection improves
the height by its cardinality whenever a relevant prime survives.
For two different readings, equality can then occur in at most four slots.
-/
open Set Filter Topology SampleHeight
noncomputable section
namespace SampleHeight

def listing (s : Finset ℕ) (t : ℕ → ℝ) (i : ℕ) : ℝ :=
  if h : i < s.card then t ((s.orderIsoOfFin rfl) ⟨i,h⟩).val else 0

theorem listed {P : ℝ → Prop} (s : Finset ℕ) (t : ℕ → ℝ) :
    (∀ i < s.card, P (listing s t i)) ↔ ∀ j ∈ s, P (t j) := by
  constructor
  · intro h j hj
    obtain ⟨i,hi⟩ := (s.orderIsoOfFin rfl).surjective ⟨j,hj⟩
    have ht := h i.val i.isLt
    simpa only [listing,dite_eq_left i.isLt,Fin.eta,hi] using ht
  · intro h i hi
    rw [listing,dite_eq_left hi]
    exact h _ (Subtype.property _)

variable {d : ℕ} {ι : Type*} [Countable ι]
    {A : ι → Set (Point d)} {F : ι → ℝ → Poly d} {W : Set ℝ}

theorem all_levels
    (hz : ∀ i, ∀ x ∈ A i, {s ∈ W | MvPolynomial.eval x (F i s) = 0}.Countable)
    (D : ℕ → Set ℝ) (hc : ∀ n, ¬(D n).Countable) (hw : ∀ n, D n ⊆ W)
    (n : ℕ) :
    ∃ t : ℕ → ℝ, (∀ i < n, t i ∈ D i) ∧ (Iio n).InjOn t ∧
      ∀ (S : Finset ℕ), S ⊆ Finset.range n →
        ∀ i, level (A i) (F i) S.card (listing S t) := by
  induction n with
  | zero =>
    refine ⟨fun _ => 0, by simp, by simp, ?_⟩
    intro S hS i p _ _ _
    have he : S = ∅ := Finset.eq_empty_iff_forall_notMem.mpr fun a ha => by
      simpa using hS ha
    simp [he]
  | succ n ih =>
    obtain ⟨t,ht,hinj,hl⟩ := ih
    let B := (⋃ S : Finset ℕ, ⋃ i, exceptional (A i) (F i) S.card (listing S t) W) ∪ range t
    have hB : B.Countable :=
      (countable_iUnion fun S : Finset ℕ => countable_iUnion
        (fun i => countable_exceptional (hz i) S.card (listing S t))).union (countable_range t)
    obtain ⟨s,hs,hout⟩ := Set.not_subset.mp
      (show ¬D n ⊆ B from fun h => hc n (Set.Countable.mono h hB))
    have hne (i : ℕ) : t i ≠ s := fun he => hout (Or.inr ⟨i,he⟩)
    refine ⟨Function.update t n s, ?_, ?_, ?_⟩
    · intro j hj
      rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ hj) with rfl|hlt
      · simpa using hs
      · simpa only [Function.update_of_ne hlt.ne] using ht j hlt
    · intro i hi j hj he
      change i < n + 1 at hi
      change j < n + 1 at hj
      by_cases ei : i = n
      · subst i
        by_cases ej : j = n
        · exact ej.symm
        · rw [Function.update_self,Function.update_of_ne ej] at he
          exact (hne j he.symm).elim
      · by_cases ej : j = n
        · subst j
          rw [Function.update_self,Function.update_of_ne ei] at he
          exact (hne i he).elim
        · rw [Function.update_of_ne ei,Function.update_of_ne ej] at he
          exact hinj (show i < n by omega) (show j < n by omega) he
    · intro S hS i p hp hrel hroots
      let U := S.erase n
      have hU : U ⊆ Finset.range n := by
        intro j hj
        obtain ⟨hne',hj'⟩ := Finset.mem_erase.mp hj
        have hlt := Finset.mem_range.mp (hS hj')
        exact Finset.mem_range.mpr (by omega)
      have hall := (listed (P := fun r => F i r ∈ p) S _).mp hroots
      have hold : ∀ j < U.card, F i (listing U t j) ∈ p := by
        refine (listed (P := fun r => F i r ∈ p) U _).mpr ?_
        intro j hj
        obtain ⟨hej,hj'⟩ := Finset.mem_erase.mp hj
        simpa only [Function.update_of_ne hej] using hall j hj'
      by_cases hn : n ∈ S
      · have hgood : s ∉ exceptional (A i) (F i) U.card (listing U t) W :=
          fun hh => hout (Or.inl (mem_iUnion.mpr ⟨U,mem_iUnion.mpr ⟨i,hh⟩⟩))
        rw [← Finset.card_erase_add_one hn]
        refine raise_level (hl U hU i) (hw n hs) hgood p hp hrel ?_
        intro j hj
        rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ hj) with rfl|hlt
        · simpa using hall n hn
        · simpa only [Function.update_of_ne hlt.ne] using hold j hlt
      · have he : U = S := Finset.erase_eq_of_notMem hn
        simpa only [he] using hl U hU i p hp hrel hold

theorem bounded_agreement
    (hz : ∀ i, ∀ x ∈ A i, {s ∈ W | MvPolynomial.eval x (F i s) = 0}.Countable)
    (D : ℕ → Set ℝ) (hc : ∀ n, ¬(D n).Countable) (hw : ∀ n, D n ⊆ W)
    (N : ℕ) :
    ∃ t : ℕ → ℝ, (∀ i < N, t i ∈ D i) ∧ (Iio N).InjOn t ∧
      ∀ i, ∀ x ∈ A i, ∀ S : Finset ℕ, S ⊆ Finset.range N →
        (∀ j ∈ S, MvPolynomial.eval x (F i (t j)) = 0) → S.card ≤ d := by
  obtain ⟨t,ht,hi,hl⟩ := all_levels hz D hc hw N
  refine ⟨t,ht,hi,?_⟩
  intro i x hx S hS he
  have he' := (listed (P := fun r => MvPolynomial.eval x (F i r) = 0) S t).mpr he
  have hh := hl S hS i (pointIdeal x) (point_prime x) ⟨x,hx,le_rfl⟩
    (fun j hj => RingHom.mem_ker.mpr (he' j hj))
  exact ENat.natCast_le_natCast.mp (hh.trans (point_height x))

#print axioms listed
#print axioms all_levels
#print axioms bounded_agreement
end SampleHeight

end
end AllCutsPart

section CorrectionsPart

/-!
# Five good coordinates suffice in the presence of erasures and substitutions

A single schedule can make every five slots separating. If two different
labels fit one received word, they agree off the erased slots and both
sets of erroneous coordinates. At most four such coordinates can remain.
-/
open Set Filter Topology SampleHeight
noncomputable section
namespace AxisSamples.Apparatus

variable {ι : Type*} [Countable ι] {W : Set ℝ}

theorem agreement (G : Apparatus ι) (h : G.separate W)
    (a b : ℕ → ℝ) (ha : ∀ n, a n < b n) (hw : ∀ n, Ioo (a n) (b n) ⊆ W) (N : ℕ) :
    ∃ t : ℕ → ℝ, (∀ i < N, t i ∈ Ioo (a i) (b i)) ∧ (Iio N).InjOn t ∧
      ∀ i j, i ≠ j → ∀ u v, unit u → unit v →
        ∀ S : Finset ℕ, S ⊆ Finset.range N →
          (∀ l ∈ S, G.read i u (t l) = G.read j v (t l)) → S.card ≤ 4 := by
  let F (p : ι × ι) (s : ℝ) := comparePoly (G.Q p.1 s) (G.Q p.2 s)
  let A (i : ι × ι) : Set (Point 4) :=
    {p | {s ∈ W | MvPolynomial.eval p (F i s) = 0}.Countable}
  obtain ⟨t,ht,hs,cut⟩ := bounded_agreement (F := F) (A := A) (fun _ _ h => h)
    (fun n => Ioo (a n) (b n)) (fun n => interval_uncountable (ha n)) hw N
  refine ⟨t,ht,hs,?_⟩
  intro i j hij u v hu hv S hS hs'
  obtain ⟨p,hp⟩ := chart_exists u v hu hv
  have hz := isolated_countable
    (f := fun s => G.read i u s - G.read j v s) (W := W)
    (fun z hz => (h i j hij u v hu hv z hz).mono fun _ hne => sub_ne_zero.mpr hne)
  have ha' : p ∈ A (i,j) := by
    refine Set.Countable.mono ?_ hz
    intro s he
    refine ⟨he.1,sub_eq_zero.mpr ?_⟩
    rw [read_eq,read_eq]
    exact (hp _ _).mp he.2
  refine cut (i,j) p ha' S hS ?_
  intro l hl
  exact (hp _ _).mpr (by simpa only [read_eq] using hs' l hl)

/-- A received word y has arbitrary values in erased slots E and in
at most e further slots. Erasure locations must be shared by all fits. -/
def fits (G : Apparatus ι) (N e : ℕ) (t y : ℕ → ℝ) (E : Finset ℕ) (i : ι) : Prop :=
  ∃ (u : Vector ℝ) (B : Finset ℕ), unit u ∧ B.card ≤ e ∧
    ∀ l < N, l ∉ E → l ∉ B → y l = G.read i u (t l)

theorem correct (G : Apparatus ι) (h : G.separate W)
    (a b : ℕ → ℝ) (ha : ∀ n, a n < b n) (hw : ∀ n, Ioo (a n) (b n) ⊆ W) (N : ℕ) :
    ∃ t : ℕ → ℝ, (∀ i < N, t i ∈ Ioo (a i) (b i)) ∧ (Iio N).InjOn t ∧
      ∀ (E : Finset ℕ) (e : ℕ), 5 + 2 * e + E.card ≤ N →
        ∀ y i j, G.fits N e t y E i → G.fits N e t y E j → i = j := by
  obtain ⟨t,ht,hs,cut⟩ := G.agreement h a b ha hw N
  refine ⟨t,ht,hs,?_⟩
  intro E e hsize y i j hi hj
  by_contra hij
  obtain ⟨u,B,hu,hB,h₁⟩ := hi
  obtain ⟨v,C,hv,hC,h₂⟩ := hj
  let bad := E ∪ B ∪ C
  let S := Finset.range N \ bad
  have hS : S ⊆ Finset.range N := Finset.sdiff_subset
  have heq (l : ℕ) (hl : l ∈ S) : G.read i u (t l) = G.read j v (t l) := by
    have hlt := Finset.mem_range.mp (hS hl)
    have hn := (Finset.mem_sdiff.mp hl).2
    simp only [bad, Finset.mem_union, not_or] at hn
    exact (h₁ l hlt hn.1.1 hn.1.2).symm.trans (h₂ l hlt hn.1.1 hn.2)
  have hsmall := cut i j hij u v hu hv S hS heq
  have hbad : bad.card ≤ E.card + B.card + C.card :=
    (Finset.card_union_le _ _).trans (Nat.add_le_add_right (Finset.card_union_le _ _) _)
  have hbig : N ≤ S.card + bad.card := by
    have hinc : Finset.range N ⊆ S ∪ bad := by
      intro l hl
      by_cases hm : l ∈ bad
      · exact Finset.mem_union_right _ hm
      · exact Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨hl,hm⟩)
    simpa only [Finset.card_range] using
      (Finset.card_le_card hinc).trans (Finset.card_union_le _ _)
  omega

/-- The decoder receives the error budget, the known erased locations and
the received values. Its output is correct whenever the actual branch fits.
The schedule is independent of the pattern of errors. -/
theorem correction_decoder (G : Apparatus ι) (h : G.separate W)
    (a b : ℕ → ℝ) (ha : ∀ n, a n < b n) (hw : ∀ n, Ioo (a n) (b n) ⊆ W) (N : ℕ) :
    ∃ t : ℕ → ℝ, (∀ i < N, t i ∈ Ioo (a i) (b i)) ∧ (Iio N).InjOn t ∧
      ∃ D : Finset ℕ → ℕ → (ℕ → ℝ) → Option ι,
      ∀ (E : Finset ℕ) (e : ℕ), 5 + 2 * e + E.card ≤ N →
        ∀ y i, G.fits N e t y E i → D E e y = some i := by
  classical
  obtain ⟨t,ht,hs,unique⟩ := G.correct h a b ha hw N
  let D (E : Finset ℕ) (e : ℕ) (y : ℕ → ℝ) :=
    if h : ∃ i, G.fits N e t y E i then some (Classical.choose h) else none
  refine ⟨t,ht,hs,D,?_⟩
  intro E e hsize y i hi
  have hex : ∃ j, G.fits N e t y E j := ⟨i,hi⟩
  dsimp only [D]
  rw [dite_eq_left hex,Option.some.injEq]
  exact unique E e hsize y _ _ (Classical.choose_spec hex) hi

#print axioms correction_decoder
#print axioms agreement
#print axioms correct
end AxisSamples.Apparatus

end
end CorrectionsPart
