import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.Linarith

/-!
# Recovering a limit from eventually correct finite simulations

At a given stage only the first few coordinates of the approximation can
be trusted. Their number need not be given, even asymptotically. We select
the last member of the longest initial segment passing all pairwise tests.
-/

open Filter Topology

noncomputable section
namespace Coherence

variable {E : Type*} [MetricSpace E]

def valid (y : ℕ → E) (m : ℕ) :=
  ∀ i ≤ m, ∀ j ≤ m, dist (y i) (y j) ≤ (1/2 : ℝ)^i + (1/2 : ℝ)^j

open scoped Classical in
def index (y : ℕ → E) (s : ℕ) := Nat.findGreatest (valid y) s

/-- Each fixed initial segment is eventually both correct and accepted. -/
theorem stabilizes {x : E} {v : ℕ → E} {a : ℕ → ℕ → E}
    (hv : ∀ i, dist (v i) x ≤ (1/2 : ℝ)^i)
    (ha : ∀ i, ∀ᶠ s in atTop, a s i = v i)
    (m : ℕ) :
    ∀ᶠ s in atTop, m ≤ index (a s) s ∧ valid (a s) (index (a s) s) := by
  classical
  have all : ∀ᶠ s in atTop, ∀ i ∈ Finset.range (m+1), a s i = v i :=
    (eventually_all_finset _).mpr fun i _ => ha i
  filter_upwards [all, eventually_ge_atTop m] with s h hs
  have ok : valid (a s) m := by
    intro i hi j hj
    rw [h i (Finset.mem_range.mpr (Nat.lt_succ_of_le hi)),
        h j (Finset.mem_range.mpr (Nat.lt_succ_of_le hj))]
    exact (dist_triangle_right _ _ x).trans (add_le_add (hv i) (hv j))
  exact ⟨Nat.le_findGreatest hs ok, Nat.findGreatest_spec hs ok⟩

/-- No rate of stabilization is required. -/
theorem consistent_limit {x : E} {v : ℕ → E} {a : ℕ → ℕ → E}
    (hv : ∀ i, dist (v i) x ≤ (1/2 : ℝ)^i)
    (ha : ∀ i, ∀ᶠ s in atTop, a s i = v i) :
    Tendsto (fun s => a s (index (a s) s)) atTop (𝓝 x) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  have hz := tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0:ℝ) ≤ 1/2)
    (by norm_num : (1/2:ℝ) < 1)
  obtain ⟨m, hm⟩ := (hz.eventually (gt_mem_nhds (show 0 < ε/3 by linarith))).exists
  filter_upwards [stabilizes hv ha m, ha m] with s h htrue
  let k := index (a s) s
  have hk : (1/2:ℝ)^k ≤ (1/2:ℝ)^m :=
    pow_le_pow_of_le_one (by norm_num) (by norm_num) h.1
  have hc := h.2 k le_rfl m h.1
  rw [htrue] at hc
  apply lt_of_le_of_lt (dist_triangle (a s k) (v m) x)
  linarith only [hc,hk,hv m,hm]

#print axioms stabilizes
#print axioms consistent_limit
end Coherence
