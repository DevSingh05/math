import Mathlib.Analysis.Asymptotics.AsymptoticEquivalent
import Mathlib.Topology.Order.MonotoneConvergence
import Mathlib.Tactic.Linarith

/-!
Finite products for independent Bernoulli trials. We allow arbitrary real
success probabilities. The only assumptions are nonnegativity and a total
sum strictly below one.
-/

open Filter Topology Asymptotics
noncomputable section

namespace BernoulliBlocks

/-- Sum of the first n individual success probabilities. -/
def partialSum (d : ℕ → ℝ) (n : ℕ) : ℝ := ∑ j ∈ Finset.range n, d j

/-- Probability of no success among the first n independent trials. -/
def survival (d : ℕ → ℝ) (n : ℕ) : ℝ := ∏ j ∈ Finset.range n, (1 - d j)

/-- The limit is constructed as the infimum of the finite products. -/
def residual (d : ℕ → ℝ) : ℝ := ⨅ n, survival d n

structure Trials (d : ℕ → ℝ) (α : ℝ) : Prop where
  nonneg : ∀ n, 0 ≤ d n
  converges : Tendsto (partialSum d) atTop (𝓝 α)
  small : α < 1

variable {d : ℕ → ℝ} {α : ℝ}

private theorem sum_step (d : ℕ → ℝ) (n : ℕ) :
    partialSum d (n + 1) = partialSum d n + d n :=
  Finset.sum_range_succ d n

private theorem product_step (d : ℕ → ℝ) (n : ℕ) :
    survival d (n + 1) = survival d n * (1 - d n) :=
  Finset.prod_range_succ (fun j => 1 - d j) n

variable (h : Trials d α)
include h

theorem Trials.sum_monotone : Monotone (partialSum d) := by
  apply monotone_nat_of_le_succ
  intro n
  rw [sum_step]
  exact le_add_of_nonneg_right (h.nonneg n)

theorem Trials.sum_le (n : ℕ) : partialSum d n ≤ α :=
  h.sum_monotone.ge_of_tendsto h.converges n

theorem Trials.finite_bounds (n : ℕ) :
    1 - partialSum d n ≤ survival d n ∧ survival d n ≤ 1 := by
  induction n with
  | zero => simp [partialSum, survival]
  | succ n ih =>
    have hp : 0 ≤ survival d n :=
      (sub_nonneg.mpr ((h.sum_le n).trans h.small.le)).trans ih.1
    have h₁ := mul_le_mul_of_nonneg_right ih.2 (h.nonneg n)
    have h₂ := mul_nonneg hp (h.nonneg n)
    rw [sum_step, product_step, mul_sub, mul_one]
    constructor
    · linarith only [h₁, ih.1]
    · linarith only [h₂, ih.2]

theorem Trials.survival_floor (n : ℕ) : 1 - α ≤ survival d n :=
  (sub_le_sub_left (h.sum_le n) 1).trans (h.finite_bounds n).1

theorem Trials.product_antitone : Antitone (survival d) := by
  apply antitone_nat_of_succ_le
  intro n
  have hp : 0 ≤ survival d n := (sub_nonneg.mpr h.small.le).trans (h.survival_floor n)
  rw [product_step, mul_sub, mul_one]
  exact sub_le_self _ (mul_nonneg hp (h.nonneg n))

theorem Trials.product_limit : Tendsto (survival d) atTop (𝓝 (residual d)) := by
  apply tendsto_atTop_ciInf h.product_antitone
  refine ⟨1 - α, ?_⟩
  rintro _ ⟨n, rfl⟩
  exact h.survival_floor n

theorem Trials.residual_floor : 1 - α ≤ residual d :=
  ge_of_tendsto h.product_limit (Eventually.of_forall h.survival_floor)

theorem Trials.residual_pos : 0 < residual d :=
  (sub_pos.mpr h.small).trans_le h.residual_floor

/-- Each increment of the sum is weighted by the product just before that trial. -/
theorem Trials.finite_gap {n m : ℕ} (hnm : n ≤ m) :
    survival d m * (partialSum d m - partialSum d n) ≤ survival d n - survival d m ∧
    survival d n - survival d m ≤ survival d n * (partialSum d m - partialSum d n) := by
  induction m, hnm using Nat.le_induction with
  | base => simp
  | succ m hnm ih =>
    have hl := mul_le_mul_of_nonneg_right (h.product_antitone (Nat.le_succ m))
      (sub_nonneg.mpr (h.sum_monotone (Nat.le.step hnm)))
    have hu := mul_le_mul_of_nonneg_right (h.product_antitone hnm) (h.nonneg m)
    constructor
    · apply hl.trans
      rw [sum_step, product_step]
      linarith only [ih.1]
    · rw [sum_step, product_step]
      linarith only [ih.2, hu]

/-- The coefficients of the two tail bounds have the same positive limit. -/
theorem Trials.tight_gap (n : ℕ) :
    residual d * (α - partialSum d n) ≤ survival d n - residual d ∧
    survival d n - residual d ≤ survival d n * (α - partialSum d n) := by
  have hs := h.converges.sub_const (partialSum d n)
  have hp := h.product_limit.const_sub (survival d n)
  constructor
  · exact le_of_tendsto_of_tendsto (h.product_limit.mul hs) hp
      ((eventually_ge_atTop n).mono fun _ hnm => (h.finite_gap hnm).1)
  · exact le_of_tendsto_of_tendsto hp (hs.const_mul (survival d n))
      ((eventually_ge_atTop n).mono fun _ hnm => (h.finite_gap hnm).2)

theorem Trials.gap_bounds (n : ℕ) :
    (1 - α) * (α - partialSum d n) ≤ survival d n - residual d ∧
    survival d n - residual d ≤ α - partialSum d n := by
  have htail := sub_nonneg.mpr (h.sum_le n)
  refine ⟨(mul_le_mul_of_nonneg_right h.residual_floor htail).trans (h.tight_gap n).1,
    (h.tight_gap n).2.trans ?_⟩
  simpa using mul_le_mul_of_nonneg_right (h.finite_bounds n).2 htail

/-- The error in the linear approximation is at most the squared remaining sum. -/
theorem Trials.gap_remainder (n : ℕ) :
    0 ≤ survival d n - residual d - residual d * (α - partialSum d n) ∧
    survival d n - residual d - residual d * (α - partialSum d n) ≤
      (α - partialSum d n) ^ 2 := by
  refine ⟨sub_nonneg.mpr (h.tight_gap n).1, ?_⟩
  have hh := mul_le_mul_of_nonneg_right (h.gap_bounds n).2 (sub_nonneg.mpr (h.sum_le n))
  linarith only [hh, (h.tight_gap n).2]

/-- When each tail is positive, the ratio converges to the positive residual mass. -/
theorem Trials.gap_ratio (htail : ∀ n, partialSum d n < α) :
    Tendsto (fun n => (survival d n - residual d) / (α - partialSum d n))
      atTop (𝓝 (residual d)) := by
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h.product_limit
  · exact fun n => (le_div_iff₀ (sub_pos.mpr (htail n))).mpr (h.tight_gap n).1
  · exact fun n => (div_le_iff₀ (sub_pos.mpr (htail n))).mpr (h.tight_gap n).2

/-- Asymptotic equivalence is expressed using little-o, so this also holds
when all but finitely many trial probabilities vanish. -/
theorem Trials.gap_equivalent :
    (fun n => survival d n - residual d) ~[atTop]
      (fun n => residual d * (α - partialSum d n)) := by
  rw [IsEquivalent, isLittleO_iff]
  intro ε hε
  have he := mul_pos hε h.residual_pos
  have ht := h.product_limit.sub_const (residual d)
  rw [sub_self] at ht
  filter_upwards [ht.eventually (gt_mem_nhds he)] with n hn
  have htail := sub_nonneg.mpr (h.sum_le n)
  have hp := mul_nonneg h.residual_pos.le htail
  have hgap := h.tight_gap n
  rw [Pi.sub_apply, Real.norm_eq_abs, Real.norm_eq_abs,
    abs_of_nonneg (sub_nonneg.mpr hgap.1), abs_of_nonneg hp]
  have hh := mul_le_mul_of_nonneg_right hn.le htail
  linarith only [hh, hgap.2]

#print axioms sum_step
#print axioms product_step
#print axioms Trials.sum_monotone
#print axioms Trials.sum_le
#print axioms Trials.finite_bounds
#print axioms Trials.survival_floor
#print axioms Trials.product_antitone
#print axioms Trials.product_limit
#print axioms Trials.residual_floor
#print axioms Trials.residual_pos
#print axioms Trials.finite_gap
#print axioms Trials.tight_gap
#print axioms Trials.gap_bounds
#print axioms Trials.gap_remainder
#print axioms Trials.gap_ratio
#print axioms Trials.gap_equivalent

end BernoulliBlocks
