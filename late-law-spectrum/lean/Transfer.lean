import Mathlib.Analysis.PSeries
import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic
import Mathlib.Tactic.Linarith
import Mathlib.MeasureTheory.Measure.Real
import Mathlib.MeasureTheory.OuterMeasure.BorelCantelli
import Mathlib.MeasureTheory.Integral.Lebesgue.Add

/-!
# Comparing cell masses to neighborhood masses

At each depth there is a finite list of cells and a list of enlarged
sets. For a dyadic partition one may enlarge each cell by its two
neighbors. Only a bound of three on the resulting overlap is used.
The sampling law σ need not be absolutely continuous with respect to the
target ρ or the witness ζ used for the lower bound.
-/

open MeasureTheory Set Filter Topology
open scoped ENNReal Function

namespace LocalTransfer

variable {X : Type*} [MeasurableSpace X] {σ ρ : Measure X}

/-- A pointwise overlap bound gives a bound on the sum of masses. -/
theorem overlap_cost [IsFiniteMeasure ρ] {T : Type*} [Fintype T] {B : T → Set X}
    (hm : ∀ t, MeasurableSet (B t))
    (ho : ∀ x, (∑ t, (B t).indicator (fun _ => (1 : ℝ≥0∞)) x) ≤ 3) :
    (∑ t, ρ.real (B t)) ≤ 3 * ρ.real univ := by
  have h : (∫⁻ x, ∑ t, (B t).indicator (fun _ => (1 : ℝ≥0∞)) x ∂ρ) ≤
      ∫⁻ _x, (3 : ℝ≥0∞) ∂ρ := lintegral_mono ho
  rw [lintegral_finsetSum _ (fun t _ => measurable_const.indicator (hm t)),
    lintegral_const] at h
  have hint (t : T) : (∫⁻ x, (B t).indicator (fun _ => (1 : ℝ≥0∞)) x ∂ρ) = ρ (B t) := by
    rw [lintegral_indicator_const (hm t), one_mul]
  simp_rw [hint] at h
  have h' := ENNReal.toReal_mono (ENNReal.mul_ne_top (by norm_num)
    (measure_ne_top ρ univ) : (3 : ℝ≥0∞) * ρ univ ≠ ∞) h
  rw [ENNReal.toReal_sum (fun _ _ => measure_ne_top _ _), ENNReal.toReal_mul,
    ENNReal.toReal_ofNat] at h'
  exact h'

variable {T : ℕ → Type*} [∀ n, Fintype (T n)] {I B : ∀ n, T n → Set X}

/-- At almost every source point, every sufficiently deep enlarged cell
has target mass bounded by a quadratic factor times the source cell mass.
The enlarged cells need not form a partition. -/
theorem eventual_comparison [IsFiniteMeasure σ] [IsFiniteMeasure ρ]
    (I : ∀ n, T n → Set X) (hcost : ∀ n, (∑ t, ρ.real (B n t)) ≤ 3 * ρ.real univ) :
    ∀ᵐ x ∂σ, ∀ᶠ n in atTop, ∀ t, x ∈ I n t →
      ρ.real (B n t) ≤ ((n : ℝ) + 1)^2 * σ.real (I n t) := by
  classical
  let E : ∀ n, T n → Set X := fun n t =>
    if ((n : ℝ) + 1)^2 * σ.real (I n t) < ρ.real (B n t) then I n t else ∅
  have hpiece (n : ℕ) (t : T n) :
      ((n : ℝ) + 1)^2 * σ.real (E n t) ≤ ρ.real (B n t) := by
    dsimp [E]
    split_ifs with h
    · exact h.le
    · rw [measureReal_empty, mul_zero]
      exact measureReal_nonneg
  have hbound (n : ℕ) : σ.real (⋃ t, E n t) ≤
      (3 * ρ.real univ) * (((n : ℝ) + 1)^2)⁻¹ := by
    rw [← div_eq_mul_inv, le_div_iff₀ (by positivity), mul_comm]
    refine (mul_le_mul_of_nonneg_left (measureReal_iUnion_fintype_le (E n))
      (sq_nonneg _)).trans ?_
    rw [Finset.mul_sum]
    exact (Finset.sum_le_sum fun t _ => hpiece n t).trans (hcost n)
  have hinv : Summable (fun n : ℕ => (((n : ℝ) + 1)^2)⁻¹) := by
    simpa only [Nat.cast_add, Nat.cast_one] using
      (summable_nat_add_iff 1).2 (Real.summable_nat_pow_inv (p := 2) |>.mpr (by norm_num))
  have hs := Summable.of_nonneg_of_le (fun _ => measureReal_nonneg) hbound
    (hinv.mul_left (3 * ρ.real univ))
  have heq := ENNReal.ofReal_tsum_of_nonneg (fun _ => measureReal_nonneg) hs
  simp only [measureReal_def, ENNReal.ofReal_toReal (measure_ne_top _ _)] at heq
  have hsmall : (∑' n, σ (⋃ t, E n t)) ≠ ∞ := heq.symm.trans_ne ENNReal.ofReal_ne_top
  filter_upwards [ae_eventually_notMem hsmall] with x hx
  filter_upwards [hx] with n hn
  intro t ht
  by_contra! h
  exact hn (mem_iUnion.mpr ⟨t, by simpa only [E, ite_eq_left h] using ht⟩)

/-- A ball of the chosen radius lies between the cell of its center
and its enlargement. Measure domination supplies the lower bound. -/
theorem neighborhood_sandwich [PseudoMetricSpace X] {ζ : Measure X}
    [IsFiniteMeasure σ] [IsFiniteMeasure ρ] [IsFiniteMeasure ζ]
    {c : ℝ} (hc : 0 < c) (hdom : ENNReal.ofReal c • ζ ≤ ρ)
    (hm : ∀ n t, MeasurableSet (B n t))
    (ho : ∀ n x, (∑ t, (B n t).indicator (fun _ => (1 : ℝ≥0∞)) x) ≤ 3)
    (radius : ℕ → ℝ)
    (hgeo : ∀ n t x, x ∈ I n t →
      I n t ⊆ Metric.ball x (radius n) ∧ Metric.ball x (radius n) ⊆ B n t) :
    ∀ᵐ x ∂σ, ∀ᶠ n in atTop, ∀ t, x ∈ I n t →
      c * ζ.real (I n t) ≤ ρ.real (Metric.ball x (radius n)) ∧
      ρ.real (Metric.ball x (radius n)) ≤ ((n : ℝ) + 1)^2 * σ.real (I n t) := by
  have hcost (n : ℕ) : (∑ t, ρ.real (B n t)) ≤ 3 * ρ.real univ :=
    overlap_cost (hm n) (ho n)
  filter_upwards [eventual_comparison (σ := σ) I hcost] with x hx
  filter_upwards [hx] with n hn
  intro t ht
  obtain ⟨hsub, hsup⟩ := hgeo n t x ht
  have hd := ENNReal.toReal_mono (measure_ne_top ρ _) (Measure.le_iff'.mp hdom (I n t))
  rw [Measure.smul_apply, smul_eq_mul, ENNReal.toReal_mul, ENNReal.toReal_ofReal hc.le] at hd
  exact ⟨hd.trans (measureReal_mono hsub), (measureReal_mono hsup).trans (hn t ht)⟩

/-- Half-open dyadic cells. -/
def cell (n : ℕ) (i : Fin (2^n)) : Set ℝ :=
  {x | (i.val : ℝ) ≤ x * 2^n ∧ x * 2^n < (i.val : ℝ) + 1}

/-- The open interval obtained by adding one cell width on each side. -/
def enlarged (n : ℕ) (i : Fin (2^n)) : Set ℝ :=
  {x | (i.val : ℝ) - 1 < x * 2^n ∧ x * 2^n < (i.val : ℝ) + 2}

theorem enlarged_measurable (n : ℕ) (i : Fin (2^n)) : MeasurableSet (enlarged n i) := by
  have h : Measurable (fun x : ℝ => x * 2^n) := measurable_id.mul_const _
  exact (measurableSet_lt measurable_const h).inter (measurableSet_lt h measurable_const)

/-- A point can only occur in enlargements with indices between one
below and one above its integer grid coordinate. -/
theorem enlarged_overlap (n : ℕ) (x : ℝ) :
    (∑ i, (enlarged n i).indicator (fun _ => (1 : ℝ≥0∞)) x) ≤ 3 := by
  classical
  let k : ℤ := ⌊x * 2^n⌋
  let S := Finset.univ.filter (fun i => x ∈ enlarged n i)
  have hcard : S.card ≤ (Finset.Icc (k - 1) (k + 1)).card := by
    apply Finset.card_le_card_of_injOn (fun i : Fin (2^n) => (i.val : ℤ))
    · intro i hi
      have hi' : x ∈ enlarged n i := (Finset.mem_filter.mp hi).2
      have hl : (k : ℝ) ≤ x * 2^n := Int.floor_le _
      have hu : x * 2^n < (k : ℝ) + 1 := Int.lt_floor_add_one _
      have h1 : (k : ℝ) - 2 < (i.val : ℝ) := by linarith [hi'.2]
      have h2 : (i.val : ℝ) < (k : ℝ) + 2 := by linarith [hi'.1]
      have h3 : k - 2 < (i.val : ℤ) := by exact_mod_cast h1
      have h4 : (i.val : ℤ) < k + 2 := by exact_mod_cast h2
      change (i.val : ℤ) ∈ Finset.Icc (k-1) (k+1)
      exact Finset.mem_Icc.mpr (by omega)
    · intro i _ j _ hij
      change (i.val : ℤ) = (j.val : ℤ) at hij
      exact Fin.ext (by exact_mod_cast hij)
  rw [Int.card_Icc] at hcard
  have hs : S.card ≤ 3 := by omega
  simp only [indicator_apply, Finset.sum_boole]
  exact_mod_cast hs

theorem cell_geometry (n : ℕ) (i : Fin (2^n)) (x : ℝ) (hx : x ∈ cell n i) :
    cell n i ⊆ Metric.ball x ((2 : ℝ)^n)⁻¹ ∧
    Metric.ball x ((2 : ℝ)^n)⁻¹ ⊆ enlarged n i := by
  have hpos : (0 : ℝ) < 2^n := by positivity
  have hdist (y : ℝ) : y ∈ Metric.ball x ((2 : ℝ)^n)⁻¹ ↔
      -1 < y * 2^n - x * 2^n ∧ y * 2^n - x * 2^n < 1 := by
    rw [Metric.mem_ball, Real.dist_eq, inv_eq_one_div, lt_div_iff₀ hpos,
      ← abs_of_pos hpos, ← abs_mul, abs_of_pos hpos, sub_mul, abs_lt]
  constructor
  · intro y hy
    exact (hdist y).mpr ⟨by linarith [hy.1, hx.2], by linarith [hx.1, hy.2]⟩
  · intro y hy
    obtain ⟨h1, h2⟩ := (hdist y).mp hy
    exact ⟨by linarith [hx.1], by linarith [hx.2]⟩

theorem cell_cover (n : ℕ) {x : ℝ} (hx : x ∈ Ico (0 : ℝ) 1) :
    ∃ i, x ∈ cell n i := by
  have hpos : (0 : ℝ) < 2^n := by positivity
  have hfloor := Nat.floor_le (mul_nonneg hx.1 hpos.le)
  have hlt : (⌊x * 2^n⌋₊ : ℝ) < 2^n := hfloor.trans_lt
    ((mul_lt_mul_of_pos_right hx.2 hpos).trans_eq (one_mul _))
  exact ⟨⟨⌊x * 2^n⌋₊, by exact_mod_cast hlt⟩, hfloor, Nat.lt_floor_add_one _⟩

/-- The upper bound samples x from σ, while the lower bound only
requires ρ to dominate cζ. In particular σ may be a fiber measure
singular with respect to both ζ and ρ. -/
theorem dyadic_fiber_sandwich {σ ρ ζ : Measure ℝ}
    [IsFiniteMeasure σ] [IsFiniteMeasure ρ] [IsFiniteMeasure ζ]
    {c : ℝ} (hc : 0 < c) (hdom : ENNReal.ofReal c • ζ ≤ ρ) :
    ∀ᵐ x ∂σ, x ∈ Ico (0 : ℝ) 1 → ∀ᶠ n : ℕ in atTop, ∃ i, x ∈ cell n i ∧
      c * ζ.real (cell n i) ≤ ρ.real (Metric.ball x ((2 : ℝ)^n)⁻¹) ∧
      ρ.real (Metric.ball x ((2 : ℝ)^n)⁻¹) ≤ ((n : ℝ) + 1)^2 * σ.real (cell n i) := by
  have h := neighborhood_sandwich (σ := σ) (I := cell) hc hdom enlarged_measurable enlarged_overlap
    (fun n => ((2 : ℝ)^n)⁻¹) cell_geometry
  filter_upwards [h] with x hh
  intro hx
  filter_upwards [hh] with n hn
  obtain ⟨i, hi⟩ := cell_cover n hx
  exact ⟨i, hi, hn i hi⟩

/-- At source-almost every point in [0,1), balls of dyadic radius for
the dominating law and dyadic cells for the source differ by at most a
polynomial factor, with a constant lower bound. -/
theorem dyadic_sandwich {σ ρ : Measure ℝ} [IsFiniteMeasure σ] [IsFiniteMeasure ρ]
    {c : ℝ} (hc : 0 < c) (hdom : ENNReal.ofReal c • σ ≤ ρ) :
    ∀ᵐ x ∂σ, x ∈ Ico (0 : ℝ) 1 → ∀ᶠ n : ℕ in atTop, ∃ i, x ∈ cell n i ∧
      c * σ.real (cell n i) ≤ ρ.real (Metric.ball x ((2 : ℝ)^n)⁻¹) ∧
      ρ.real (Metric.ball x ((2 : ℝ)^n)⁻¹) ≤ ((n : ℝ) + 1)^2 * σ.real (cell n i) := by
  exact dyadic_fiber_sandwich (σ := σ) hc hdom

#print axioms LocalTransfer.dyadic_fiber_sandwich
#print axioms LocalTransfer.enlarged_measurable
#print axioms LocalTransfer.enlarged_overlap
#print axioms LocalTransfer.cell_geometry
#print axioms LocalTransfer.cell_cover
#print axioms LocalTransfer.dyadic_sandwich
#print axioms LocalTransfer.overlap_cost
#print axioms LocalTransfer.eventual_comparison
#print axioms LocalTransfer.neighborhood_sandwich

end LocalTransfer
