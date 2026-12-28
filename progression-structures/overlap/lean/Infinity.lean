import Mathlib.Tactic

/-!
The passage from finite feasible budgets to one summable global budget
in the divisor criterion. Enumerate the steps by natural numbers, with
repetitions permitted. The coordinates are the reduced denominators.
-/
namespace DivisorTest
open Finset Filter Topology

variable {Q : Type*} [Countable Q]

/-- Every finite initial segment has a budget of total at most L, extended
by zero outside its rows. No zero coordinate may occur inside an active
constraint. The theorem takes a common limit without increasing L. -/
theorem exhaustion (s : ℕ → Finset Q) (a : Q → ℕ → ℝ) (L : ℝ)
    (hrow : ∀ q, ∃ d, q ∈ s d ∧ a q d ≠ 0)
    (hfinite : ∀ n : ℕ, ∃ b : Q → ℝ,
      (∀ q, 0 ≤ b q) ∧ (∀ u : Finset Q, ∑ q ∈ u, b q ≤ L) ∧
      (∀ d ≤ n, (∀ q ∈ s d, 0 < b q) ∧
         ∑ q ∈ s d, (a q d)^2 / b q ≤ 1)) :
    ∃ β : Q → ℝ, (∀ q, 0 < β q) ∧ Summable β ∧ (∑' q, β q) ≤ L ∧
      ∀ d, ∑ q ∈ s d, (a q d)^2 / β q ≤ 1 := by
  classical
  choose b hn hsum htest using hfinite
  have hc : IsCompact {v : Q → ℝ | ∀ q, v q ∈ Set.Icc 0 L} :=
    isCompact_pi_infinite (s := fun _ : Q => Set.Icc (0:ℝ) L)
      (fun _ => isCompact_Icc)
  have hb : ∀ n, b n ∈ {v : Q → ℝ | ∀ q, v q ∈ Set.Icc 0 L} := by
    intro n q
    exact ⟨hn n q, by simpa using hsum n {q}⟩
  obtain ⟨β, hβ, φ, hφ, hlim⟩ := hc.tendsto_subseq hb
  have ht (q : Q) : Tendsto (fun n => b (φ n) q) atTop (𝓝 (β q)) :=
    tendsto_pi_nhds.mp hlim q
  have eventually_active (d : ℕ) : ∀ᶠ n in atTop, d ≤ φ n :=
    hφ.tendsto_atTop.eventually (eventually_ge_atTop d)
  have hp (q : Q) : 0 < β q := by
    obtain ⟨d, hq, ha⟩ := hrow q
    refine lt_of_lt_of_le (sq_pos_of_ne_zero ha) (ge_of_tendsto (ht q) ?_)
    filter_upwards [eventually_active d] with n hd
    obtain ⟨hpos, hbound⟩ := htest (φ n) d hd
    have h1 : (a q d)^2 / b (φ n) q ≤ 1 := by
      apply le_trans _ hbound
      exact single_le_sum (f := fun i => (a i d)^2 / b (φ n) i)
        (fun i _ => div_nonneg (sq_nonneg _) (hn (φ n) i)) hq
    exact (div_le_one (hpos q hq)).mp h1
  have hs (u : Finset Q) : ∑ q ∈ u, β q ≤ L := by
    have hm : Tendsto (fun n => ∑ q ∈ u, b (φ n) q) atTop (𝓝 (∑ q ∈ u, β q)) :=
      tendsto_finsetSum u (fun q _ => ht q)
    exact le_of_tendsto hm (Eventually.of_forall fun n => hsum (φ n) u)
  have htSum : Summable β := summable_of_sum_le (fun q => (hp q).le) hs
  refine ⟨β,hp,htSum,htSum.tsum_le_of_sum_le hs,?_⟩
  intro d
  have hd : Tendsto (fun n => ∑ q ∈ s d, (a q d)^2 / b (φ n) q)
      atTop (𝓝 (∑ q ∈ s d, (a q d)^2 / β q)) :=
    tendsto_finsetSum (s d) (fun q _ => tendsto_const_nhds.div (ht q) (hp q).ne')
  apply le_of_tendsto hd
  filter_upwards [eventually_active d] with n hn'
  exact (htest (φ n) d hn').2

#print axioms exhaustion
end DivisorTest
