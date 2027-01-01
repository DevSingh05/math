import Geometry
import Mathlib.Topology.MetricSpace.HausdorffDimension
import Mathlib.Analysis.SpecialFunctions.Log.Base

/-!
# Hausdorff and covering lower estimates for grid witnesses

The witness measure need not be supported on the proposed level set.
A positive outer mass suffices. All cubes in this file are half open.
-/

open MeasureTheory Metric PhaseGeometry Filter Topology Set
open scoped ENNReal NNReal
noncomputable section
namespace PhaseLower
variable {D : ℕ}
abbrev Space (D : ℕ) := Fin D → ℝ

private theorem in_neighbors {n : ℕ} {x y : Space D} (h : dist x y < side n)
    (j : Fin D) :
    index n y j ∈ Finset.Icc (index n x j - 1) (index n x j + 1) := by
  have hx := cell_mem n x j
  have hy := (cell_geometry (cell_mem n y)).2 (Metric.mem_ball.mpr h) j
  have h₁ : (index n x j : ℝ) - 2 < (index n y j : ℝ) := by linarith [hx.1,hy.2]
  have h₂ : (index n y j : ℝ) < (index n x j : ℝ) + 2 := by linarith [hx.2,hy.1]
  have h₃ : index n x j - 2 < index n y j := by exact_mod_cast h₁
  have h₄ : index n y j < index n x j + 2 := by exact_mod_cast h₂
  exact Finset.mem_Icc.mpr (by omega)

theorem small_set (μ : Measure (Space D)) [IsFiniteMeasure μ] (n : ℕ)
    {M : ℝ} (hq : ∀ i, μ.real (cell n i) ≤ M)
    {S : Set (Space D)} (hS : ediam S < ENNReal.ofReal (side n)) :
    μ.real S ≤ (3 : ℝ) ^ D * M := by
  classical
  have hm : 0 ≤ M := measureReal_nonneg.trans (hq 0)
  rcases S.eq_empty_or_nonempty with e | ⟨x,hx⟩
  · rw [e,measureReal_empty]
    positivity
  let T := Fintype.piFinset (fun j => Finset.Icc (index n x j - 1) (index n x j + 1))
  have card : T.card = 3 ^ D := by
    unfold T
    rw [Fintype.card_piFinset]
    have three (j : Fin D) : (Finset.Icc (index n x j - 1) (index n x j + 1)).card = 3 := by
      rw [Int.card_Icc]
      omega
    simp [three]
  have cover : S ⊆ ⋃ i ∈ T, cell n i := by
    intro y hy
    have near := (edist_le_ediam_of_mem hx hy).trans_lt hS
    rw [edist_dist, ENNReal.ofReal_lt_ofReal_iff (side_pos n)] at near
    exact mem_iUnion₂.mpr ⟨index n y, Fintype.mem_piFinset.mpr
      (fun j => in_neighbors near j), cell_mem n y⟩
  calc
    _ ≤ μ.real (⋃ i ∈ T, cell n i) := measureReal_mono cover (measure_ne_top μ _)
    _ ≤ ∑ i ∈ T, μ.real (cell n i) := measureReal_biUnion_finset_le _ _
    _ ≤ ∑ _i ∈ T, M := Finset.sum_le_sum fun i _ => hq i
    _ = _ := by simp [card, nsmul_eq_mul]

theorem hausdorff (μ : Measure (Space D)) [IsFiniteMeasure μ]
    {E : Set (Space D)} (he : μ E ≠ 0) {s : ℝ≥0} (hs : 0 < s)
    {M : ℕ → ℝ} (hM : ∀ᶠ n : ℕ in atTop, ∀ i, μ.real (cell n i) ≤ M n)
    (hcost : ∀ᶠ n : ℕ in atTop, (3:ℝ) ^ D * M n ≤ side (n+1) ^ (s:ℝ)) :
    (s : ℝ≥0∞) ≤ dimH E := by
  classical
  have hs' : (0:ℝ) < s := by exact_mod_cast hs
  obtain ⟨N,hN⟩ := eventually_atTop.mp (hM.and hcost)
  have tending : Tendsto (fun n : ℕ => side (n+1) ^ (s:ℝ)) atTop (𝓝 0) := by
    have h := ((Real.continuous_rpow_const hs'.le).tendsto (0:ℝ)).comp
      (side_tendsto.comp (tendsto_add_atTop_nat 1))
    simpa only [Function.comp_def, Real.zero_rpow hs'.ne'] using h
  have bound : μ ≤ μH[(s:ℝ)] := by
    apply Measure.le_hausdorffMeasure _ μ (ENNReal.ofReal (side N / 2))
      (ENNReal.ofReal_pos.mpr (half_pos (side_pos _)))
    intro S hS
    by_cases hzero : μ S = 0
    · rw [hzero]; exact bot_le
    have hpos : 0 < μ.real S := ENNReal.toReal_pos hzero (measure_ne_top _ _)
    have hfind : ∃ n : ℕ, N ≤ n ∧ side (n+1) ^ (s:ℝ) < μ.real S :=
      ((eventually_ge_atTop N).and (tending.eventually (gt_mem_nhds hpos))).exists
    let k := Nat.find hfind
    have hk := Nat.find_spec hfind
    have wide : ENNReal.ofReal (side k) ≤ ediam S := by
      by_contra! hsmall
      exact hk.2.not_ge ((small_set μ k (hN k hk.1).1 hsmall).trans (hN k hk.1).2)
    have hnk : N < k := by
      refine lt_of_le_of_ne hk.1 ?_
      intro hEq
      have half : ENNReal.ofReal (side N/2) < ENNReal.ofReal (side k) := by
        rw [← hEq, ENNReal.ofReal_lt_ofReal_iff (side_pos N)]
        exact half_lt_self (side_pos N)
      exact half.not_ge (wide.trans hS)
    have hprev : μ.real S ≤ side k ^ (s:ℝ) := by
      have hmin := Nat.find_min hfind (m := k-1) (show k-1 < k by omega)
      have no := not_lt.mp fun h => hmin ⟨by omega,h⟩
      rwa [Nat.sub_add_cancel (by omega : 1 ≤ k)] at no
    calc
      _ = ENNReal.ofReal (μ.real S) := (ofReal_measureReal (μ := μ) (s := S)).symm
      _ ≤ ENNReal.ofReal (side k ^ (s:ℝ)) := ENNReal.ofReal_le_ofReal hprev
      _ = (ENNReal.ofReal (side k)) ^ (s:ℝ) :=
        (ENNReal.ofReal_rpow_of_nonneg (side_pos k).le hs'.le).symm
      _ ≤ _ := ENNReal.rpow_le_rpow wide hs'.le
  exact le_dimH_of_hausdorffMeasure_ne_zero <|
    ne_of_gt ((pos_iff_ne_zero.mpr he).trans_le (Measure.le_iff'.mp bound E))

#print axioms in_neighbors
#print axioms small_set
#print axioms hausdorff

end PhaseLower
