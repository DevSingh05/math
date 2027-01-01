import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.Linarith

/-!
Exchange of the count sum and the late-time limit.
For each cutoff m, h n m counts the first m terms. A uniform weighted
error bound K gives the assumed tail bound K / (m + 1).
-/

open Filter Topology
namespace LateCounts

/-- If all finite heads converge, the same uniform tail estimate passes to
their limits. Consequently the limiting heads converge to the total limit. -/
theorem exchange {a b : ℕ → ℝ} {h : ℕ → ℕ → ℝ} {L K : ℝ}
    (ha : Tendsto a atTop (𝓝 L))
    (hh : ∀ m, Tendsto (fun n => h n m) atTop (𝓝 (b m)))
    (ht : ∀ m, ∀ᶠ n in atTop,
      0 ≤ a n - h n m ∧ ((m : ℝ) + 1) * (a n - h n m) ≤ K) :
    Tendsto b atTop (𝓝 L) := by
  have hgap : ∀ m : ℕ, 0 ≤ L - b m ∧ ((m : ℝ) + 1) * (L - b m) ≤ K := by
    intro m
    have lim := ha.sub (hh m)
    exact ⟨ge_of_tendsto lim ((ht m).mono fun _ h' => h'.1),
      le_of_tendsto (lim.const_mul ((m : ℝ)+1)) ((ht m).mono fun _ h' => h'.2)⟩
  rw [Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨n, hn⟩ := exists_nat_gt (K / ε)
  filter_upwards [eventually_ge_atTop n] with m hm
  have hmn : (n : ℝ) ≤ m := Nat.cast_le.mpr hm
  have hml : K < ((m : ℝ) + 1) * ε :=
    (div_lt_iff₀ hε).mp (hn.trans (by linarith))
  rw [Real.dist_eq, abs_sub_comm, abs_of_nonneg (hgap m).1]
  have hp : (0 : ℝ) < (m : ℝ) + 1 := by positivity
  exact (mul_lt_mul_iff_right₀ hp).mp ((hgap m).2.trans_lt hml)

#print axioms LateCounts.exchange
end LateCounts
