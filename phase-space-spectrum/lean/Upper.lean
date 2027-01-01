import Geometry
import Mathlib.Topology.MetricSpace.HausdorffDimension

/-!
# Dimension bounds from heavy dyadic balls

At a fixed scale, the centers of heavy balls are covered by finitely
many half-open cells. Repeated visits give a Hausdorff bound by summing
over all later scales. Eventual visits give a countable cover with a
uniform bound on the number of cells at every sufficiently fine scale.
-/

open MeasureTheory MeasureTheory.Measure Set Filter Topology Metric
open scoped ENNReal NNReal

namespace PhaseGeometry

noncomputable section

variable {D : ℕ}

/-- In the supremum metric the diameter of each grid cell is at most
its side length. -/
theorem cell_ediam (n : ℕ) (k : Fin D → ℤ) :
    ediam (cell n k) ≤ ENNReal.ofReal (side n) := by
  apply ediam_le_of_forall_dist_le
  intro x hx y hy
  have hx' : x ∈ closedCell n k := fun j => ⟨(hx j).1, (hx j).2.le⟩
  exact mem_closedBall.mp ((cell_geometry hy).1 hx')

theorem side_antitone : Antitone side := by
  intro n m h
  exact inv_anti₀ (by positivity : (0 : ℝ) < 2^n) (pow_le_pow_right₀ (by norm_num) h)

/-- Heavy balls at a fixed scale are covered by central cells. The
count applies throughout the unbounded space. -/
theorem heavy_cover (ρ : Measure (Fin D → ℝ)) [IsFiniteMeasure ρ] (n : ℕ)
    {b : ℝ} (hb : 0 < b) :
    ∃ S : Finset (Fin D → ℤ), (S.card : ℝ) ≤ 3^D * ρ.real univ / b ∧
      {x | b ≤ ρ.real (ball x (side n))} ⊆ ⋃ k ∈ S, cell n k := by
  have hfin : (3 : ℝ≥0∞)^D * ρ univ ≠ ∞ :=
    ENNReal.mul_ne_top (by finiteness) (measure_ne_top ρ _)
  have hpos := (ENNReal.ofReal_pos.mpr hb).ne'
  obtain ⟨hs, hc⟩ := ENNReal.finset_card_const_le_le_of_tsum_le hfin (overlap_cost ρ n) hpos
  refine ⟨hs.toFinset, ?_, ?_⟩
  · have h := ENNReal.toReal_mono (ENNReal.div_ne_top hfin hpos) hc
    rw [ENNReal.toReal_natCast, ENNReal.toReal_div, ENNReal.toReal_mul, ENNReal.toReal_pow,
        ENNReal.toReal_ofNat, ENNReal.toReal_ofReal hb.le] at h
    exact h
  · intro x hx
    have hm := cell_mem n x
    have h : ENNReal.ofReal b ≤ ρ (ball x (side n)) :=
      (ENNReal.ofReal_le_ofReal hx).trans ENNReal.ofReal_toReal_le
    exact mem_iUnion₂.mpr ⟨index n x, hs.mem_toFinset.mpr
      (h.trans (measure_mono (cell_geometry hm).2)), hm⟩

/-- The eventual heavy property yields a countable cover. Each piece
has the stated bound on the number of grid cells at all late scales. -/
theorem eventual_heavy_cover (ρ : Measure (Fin D → ℝ)) [IsFiniteMeasure ρ]
    {E : Set (Fin D → ℝ)} {s : ℝ}
    (hh : ∀ x ∈ E, ∀ᶠ n : ℕ in atTop, side n ^ s ≤ ρ.real (ball x (side n))) :
    ∃ F : ℕ → Set (Fin D → ℝ), E ⊆ ⋃ i, F i ∧
      ∀ i, ∀ n ≥ i, ∃ S : Finset (Fin D → ℤ),
        (S.card : ℝ) ≤ 3^D * ρ.real univ / side n ^ s ∧ F i ⊆ ⋃ k ∈ S, cell n k := by
  refine ⟨fun i => {x | ∀ n ≥ i, side n ^ s ≤ ρ.real (ball x (side n))}, ?_, ?_⟩
  · intro x hx
    exact mem_iUnion.mpr (eventually_atTop.1 (hh x hx))
  · intro i n hn
    obtain ⟨S, hc, hs⟩ := heavy_cover ρ n (Real.rpow_pos_of_pos (side_pos n) s)
    exact ⟨S, hc, fun _ hx => hs (hx n hn)⟩

/-- Geometric decay of the diameter cost once the exponent is larger
than the growth exponent of the cell count. -/
theorem side_cost {s d : ℝ} (hsd : s < d) {C : ℝ} (hC : 0 ≤ C)
    (S : ℕ → Finset (Fin D → ℤ))
    (hc : ∀ n, ((S n).card : ℝ) ≤ C / side n ^ s) :
    (∑' i : Σ n, ↥(S n), ENNReal.ofReal (side i.1 ^ d)) ≠ ∞ := by
  let q := (2 : ℝ)⁻¹ ^ (d - s)
  have hq : 0 < q := Real.rpow_pos_of_pos (by norm_num) _
  have hq' : q < 1 := Real.rpow_lt_one (by norm_num) (by norm_num) (sub_pos.mpr hsd)
  have hg : Summable (fun n : ℕ => C * q^n) :=
    (summable_geometric_of_lt_one hq.le hq').mul_left C
  have hfin : (∑' n : ℕ, ENNReal.ofReal (C * q^n)) ≠ ∞ := by
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun n => mul_nonneg hC (pow_nonneg hq.le n)) hg]
    exact ENNReal.ofReal_ne_top
  rw [ENNReal.tsum_sigma']
  apply ne_top_of_le_ne_top hfin
  apply ENNReal.tsum_le_tsum
  intro n
  simp only [tsum_fintype, Finset.sum_const, Finset.card_univ, Fintype.card_coe, nsmul_eq_mul]
  have hpow : q ^ n = side n ^ d / side n ^ s := by
    have hp : (0 : ℝ) ≤ 2⁻¹ := by norm_num
    rw [← Real.rpow_sub (side_pos n)]
    unfold q side
    rw [← inv_pow, ← Real.rpow_mul_natCast hp, mul_comm, Real.rpow_natCast_mul hp]
  have hreal : ((S n).card : ℝ) * side n ^ d ≤ C * q ^ n := by
    rw [hpow, ← mul_div_assoc, mul_comm C, mul_div_assoc, mul_comm]
    exact mul_le_mul_of_nonneg_left (hc n) (Real.rpow_nonneg (side_pos n).le _)
  have h := ENNReal.ofReal_le_ofReal hreal
  rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_natCast] at h
  exact h


/-- A limsup of families with the indicated count has finite
d-dimensional Hausdorff measure whenever d is strictly larger than s. -/
theorem hausdorff_limsup_cells {E : Set (Fin D → ℝ)}
    {s d C : ℝ} (hd : 0 ≤ d) (hsd : s < d) (hC : 0 ≤ C)
    (S : ℕ → Finset (Fin D → ℤ))
    (hc : ∀ n, ((S n).card : ℝ) ≤ C / side n ^ s)
    (he : ∀ x ∈ E, ∃ᶠ n : ℕ in atTop, x ∈ ⋃ k ∈ S n, cell n k) :
    μH[d] E ≠ ∞ := by
  let T := Σ n, ↥(S n)
  let B (N : ℕ) (i : T) : Set (Fin D → ℝ) :=
    if N ≤ i.1 then cell i.1 i.2.val else ∅
  have hsize (N : ℕ) (i : T) :
      ediam (B N i) ≤ ENNReal.ofReal (side N) ∧ ediam (B N i) ≤ ENNReal.ofReal (side i.1) := by
    unfold B
    split_ifs with h
    · have hs := cell_ediam i.1 i.2.val
      exact ⟨hs.trans (ENNReal.ofReal_le_ofReal (side_antitone h)), hs⟩
    · simp
  have hcover (N : ℕ) : E ⊆ ⋃ i : T, B N i := by
    intro x hx
    obtain ⟨n, hn, hx'⟩ := frequently_atTop.mp (he x hx) N
    obtain ⟨k, hk, hxk⟩ := mem_iUnion₂.mp hx'
    exact mem_iUnion.mpr ⟨⟨n, k, hk⟩, by simpa only [B, ite_eq_left hn] using hxk⟩
  have hlim : Tendsto (fun n => ENNReal.ofReal (side n)) atTop (𝓝 0) := by
    simpa only [ENNReal.ofReal_zero] using ENNReal.tendsto_ofReal side_tendsto
  have hup := hausdorffMeasure_le_liminf_tsum (ι := fun _ : ℕ => T) d E _ hlim B
    (Eventually.of_forall fun N i => (hsize N i).1) (Eventually.of_forall hcover)
  refine ne_top_of_le_ne_top (side_cost hsd hC S hc) (hup.trans ?_)
  refine liminf_le_of_frequently_le ?_
  apply Eventually.frequently
  apply Eventually.of_forall
  intro N
  apply ENNReal.tsum_le_tsum
  intro i
  rw [← ENNReal.ofReal_rpow_of_nonneg (side_pos i.1).le hd]
  exact ENNReal.rpow_le_rpow (hsize N i).2 hd

/-- An upper bound for every set whose points have arbitrarily late
heavy dyadic balls for every exponent above a. No measurability
assumption on E is required. -/
theorem dimH_le_heavy (ρ : Measure (Fin D → ℝ)) [IsFiniteMeasure ρ]
    {E : Set (Fin D → ℝ)} {a : ℝ≥0}
    (hh : ∀ x ∈ E, ∀ s : ℝ, (a : ℝ) < s →
      ∃ᶠ n : ℕ in atTop, side n ^ s ≤ ρ.real (ball x (side n))) :
    dimH E ≤ a := by
  apply dimH_le
  intro d hd
  rw [ENNReal.coe_le_coe, ← NNReal.coe_le_coe]
  by_contra! h
  obtain ⟨s, has, hsd⟩ := exists_between h
  choose S hc hs using fun n => heavy_cover ρ n (Real.rpow_pos_of_pos (side_pos n) s)
  have he (x : Fin D → ℝ) (hx : x ∈ E) :
      ∃ᶠ n : ℕ in atTop, x ∈ ⋃ k ∈ S n, cell n k :=
    (hh x hx s has).mono fun n h' => hs n h'
  exact hausdorff_limsup_cells d.property hsd (mul_nonneg (by positivity) measureReal_nonneg)
    S hc he hd

end

end PhaseGeometry

#print axioms PhaseGeometry.cell_ediam
#print axioms PhaseGeometry.side_antitone
#print axioms PhaseGeometry.heavy_cover
#print axioms PhaseGeometry.eventual_heavy_cover
#print axioms PhaseGeometry.side_cost
#print axioms PhaseGeometry.hausdorff_limsup_cells
#print axioms PhaseGeometry.dimH_le_heavy
