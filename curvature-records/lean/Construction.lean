import Operator
import Widths

/-! A single realization, with bounds at all orders. Readings of arbitrary
controls need not be square summable in the chosen width normalization.
Only the synthesized rapid series are used to identify the limit. -/
noncomputable section
open Filter Topology
namespace HorizonTrace

variable {V W : Type*} [NormedAddCommGroup V]

theorem coord_limit {x : ℕ → Record V} {y : Record V} (hx : Tendsto x atTop (𝓝 y)) (i : ℕ) :
    Tendsto (fun n => x n i) atTop (𝓝 (y i)) := by
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  filter_upwards [Metric.tendsto_nhds.mp hx ε hε] with j hj
  rw [dist_eq_norm] at hj ⊢
  exact (lp.norm_apply_le_norm (by norm_num) (x j - y) i).trans_lt hj

def weight (t : ℕ → ℝ) (d : ℕ) (i : ℕ) : ℝ := (t i ^ d)⁻¹ ^ 2

theorem mono_weight {t : ℕ → ℝ} (ht : ∀ i, 0 < t i) (hm : Antitone t)
    (d : ℕ) : Monotone (weight t d) := by
  intro i j hij
  have h₁ := one_div_le_one_div_of_le (pow_pos (ht j) d) (pow_le_pow_left₀ (ht j).le (hm hij) d)
  simp only [one_div] at h₁
  exact pow_le_pow_left₀ (inv_pos.mpr (pow_pos (ht i) d)).le h₁ 2

theorem finite_weight {t : ℕ → ℝ} (ht : ∀ i, 0 < t i) (hs : Summable t)
    {x : Record V} (hx : Flat t x) (d : ℕ) : Summable (weightedSq (weight t d) x) := by
  have he : weightedSq (weight t d) x = fun i => (‖x i‖ / t i^d)^2 := by
    funext i
    simp [weightedSq, weight, div_eq_mul_inv, mul_pow, mul_comm]
  rw [he]
  obtain ⟨C,_,hc⟩ := hx d
  apply Summable.of_nonneg_of_le (fun i => sq_nonneg _)
    _ ((flat_summable ht hs hx d).mul_left C)
  intro i
  rw [sq]
  exact mul_le_mul_of_nonneg_right ((div_le_iff₀ (pow_pos (ht i) d)).mpr (hc i))
    (div_nonneg (norm_nonneg _) (pow_pos (ht i) d).le)

theorem diff_flat {t : ℕ → ℝ} {x y : Record V} (hx : Flat t x) (hy : Flat t y) :
    Flat t (x-y) := by
  intro d
  obtain ⟨B,hB,hx'⟩ := hx d
  obtain ⟨C,hC,hy'⟩ := hy d
  refine ⟨B+C,add_nonneg hB hC,fun i => ?_⟩
  rw [add_mul]
  exact (norm_sub_le (x i) (y i)).trans (add_le_add (hx' i) (hy' i))

/-- The hypotheses concern the linear synthesis and coordinatewise
convergence of its readings. No solution is assumed for an infinite
prescribed stream. -/
structure Synthesis (t : ℕ → ℝ) (r : ℝ) (F : Record V → Record V)
    (H : Record V → W) (readout : W → ℕ → V)
    (p : ℕ → W → W → ℝ) (B : ℕ → ℝ) : Prop where
  base : ∀ x, Flat t x → p 0 (H x) (H 0) ≤ B 0 * ‖x‖
  nonneg : ∀ d, 0 ≤ B d
  lift : ∀ x, ‖x‖ ≤ r → Flat t x → ∀ i, Tendsto
    (fun n => (cut n x + F (cut n x)) i) atTop (𝓝 (readout (H x) i))
  cost : ∀ x y, Flat t x → Flat t y → ∀ d,
    p d (H x) (H y) ^ 2 ≤ (B d)^2 * ∑' i, weightedSq (weight t d) (x-y) i

variable [CompleteSpace V]

theorem Local.section_all_orders {t : ℕ → ℝ} {r C : ℝ} {F : Record V → Record V}
    {H : Record V → W} {readout : W → ℕ → V} {p : ℕ → W → W → ℝ} {B : ℕ → ℝ}
    (h : Local t C r F) (a : Synthesis t r F H readout p B) :
    ∃ R : Record V → W, ∀ y, ‖y‖ ≤ r/2 → Flat t y →
      readout (R y) = (fun i => y i) ∧ p 0 (R y) (H 0) ≤ B 0*r ∧
      ∀ z, ‖z‖ ≤ r/2 → Flat t z → ∀ d : ℕ,
        p d (R y) (R z) ^ 2 ≤ (2*B d)^2 * ∑' i, weightedSq (weight t d) (y-z) i := by
  obtain ⟨S,hs⟩ := uniform_section h.pos h.anti h.total h.data
  refine ⟨fun y => H (S y),fun y hy fy => ?_⟩
  obtain ⟨hx,hf,hlim,hw⟩ := hs y hy
  have fx := hf.mp fy
  refine ⟨?_, (a.base _ fx).trans (mul_le_mul_of_nonneg_left hx (a.nonneg _)),?_⟩
  · funext i
    exact tendsto_nhds_unique (a.lift _ hx fx i) (coord_limit hlim i)
  · intro z hz fz d
    have hh := (hw z hz).2 _ (mono_weight h.pos h.anti d)
      (sq_nonneg _) (finite_weight h.pos h.total (diff_flat fy fz) d)
    exact (a.cost _ _ fx ((hs z hz).2.1.mp fz) d).trans
      ((mul_le_mul_of_nonneg_left hh.2 (sq_nonneg (B d))).trans_eq (by ring))

#print axioms coord_limit
#print axioms mono_weight
#print axioms finite_weight
#print axioms diff_flat
#print axioms Local.section_all_orders
end HorizonTrace
