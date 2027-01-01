import Mathlib.Analysis.PSeries
import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic
import Mathlib.Tactic.Linarith
import Mathlib.MeasureTheory.Measure.Real
import Mathlib.MeasureTheory.OuterMeasure.BorelCantelli
import Mathlib.MeasureTheory.Integral.Lebesgue.Add
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-!
# Dyadic comparison on a phase chart

Use the supremum metric on `Fin D → ℝ`. The grid runs through all
integer labels, including negative transverse coordinates. A closed
cube is used for the lower test, an open enlargement for the upper
estimate and a half-open cube for sampling. The sampling and target
measures may be mutually singular.
-/

open MeasureTheory Set Filter Topology
open scoped ENNReal

namespace PhaseGeometry

noncomputable section

variable {D : ℕ}

def side (n : ℕ) : ℝ := ((2 : ℝ)^n)⁻¹

def index (n : ℕ) (x : Fin D → ℝ) (j : Fin D) : ℤ := ⌊x j * 2^n⌋

def cell (n : ℕ) (k : Fin D → ℤ) : Set (Fin D → ℝ) :=
  {x | ∀ j, (k j : ℝ) ≤ x j * 2^n ∧ x j * 2^n < (k j : ℝ) + 1}

def closedCell (n : ℕ) (k : Fin D → ℤ) : Set (Fin D → ℝ) :=
  {x | ∀ j, (k j : ℝ) ≤ x j * 2^n ∧ x j * 2^n ≤ (k j : ℝ) + 1}

def enlarged (n : ℕ) (k : Fin D → ℤ) : Set (Fin D → ℝ) :=
  {x | ∀ j, (k j : ℝ) - 1 < x j * 2^n ∧ x j * 2^n < (k j : ℝ) + 2}

theorem side_pos (n : ℕ) : 0 < side n := by unfold side; positivity

theorem side_tendsto : Tendsto side atTop (𝓝 0) := by
  unfold side
  simpa only [inv_pow] using
    tendsto_pow_atTop_nhds_zero_of_lt_one (r := (2 : ℝ)⁻¹) (by norm_num) (by norm_num)

theorem cell_mem (n : ℕ) (x : Fin D → ℝ) : x ∈ cell n (index n x) :=
  fun _ => ⟨Int.floor_le _, Int.lt_floor_add_one _⟩

theorem cell_measurable (n : ℕ) (k : Fin D → ℤ) : MeasurableSet (cell n k) := by
  rw [cell, ofPred_forall]
  apply MeasurableSet.iInter
  intro j
  have h : Measurable (fun x : Fin D → ℝ => x j * 2^n) := (measurable_pi_apply j).mul_const _
  exact (measurableSet_le measurable_const h).inter (measurableSet_lt h measurable_const)

theorem closedCell_measurable (n : ℕ) (k : Fin D → ℤ) : MeasurableSet (closedCell n k) := by
  rw [closedCell, ofPred_forall]
  apply MeasurableSet.iInter
  intro j
  have h : Measurable (fun x : Fin D → ℝ => x j * 2^n) := (measurable_pi_apply j).mul_const _
  exact (measurableSet_le measurable_const h).inter (measurableSet_le h measurable_const)

theorem enlarged_measurable (n : ℕ) (k : Fin D → ℤ) : MeasurableSet (enlarged n k) := by
  rw [enlarged, ofPred_forall]
  apply MeasurableSet.iInter
  intro j
  have h : Measurable (fun x : Fin D → ℝ => x j * 2^n) := (measurable_pi_apply j).mul_const _
  exact (measurableSet_lt measurable_const h).inter (measurableSet_lt h measurable_const)

/-- Both inclusions are valid even at grid boundaries. -/
theorem cell_geometry {n : ℕ} {k : Fin D → ℤ} {x : Fin D → ℝ} (hx : x ∈ cell n k) :
    closedCell n k ⊆ Metric.closedBall x (side n) ∧
    Metric.ball x (side n) ⊆ enlarged n k := by
  have hpos : (0 : ℝ) < 2^n := by positivity
  constructor
  · intro y hy
    rw [Metric.mem_closedBall, dist_pi_le_iff (side_pos n).le]
    intro j
    rw [Real.dist_eq, side, inv_eq_one_div, le_div_iff₀ hpos,
      ← abs_of_pos hpos, ← abs_mul, sub_mul, abs_le]
    constructor <;> linarith [(hy j).1, (hy j).2, (hx j).1, (hx j).2]
  · intro y hy j
    have h := (dist_pi_lt_iff (side_pos n)).mp (Metric.mem_ball.mp hy) j
    rw [Real.dist_eq, side, inv_eq_one_div, lt_div_iff₀ hpos,
      ← abs_of_pos hpos, ← abs_mul, sub_mul, abs_lt] at h
    constructor <;> linarith [h.1, h.2, (hx j).1, (hx j).2]

/-- The only possible labels are the coordinatewise neighbors of the floor. -/
theorem enlarged_overlap (n : ℕ) (x : Fin D → ℝ) :
    (∑' k, (enlarged n k).indicator (fun _ => (1 : ℝ≥0∞)) x) ≤ 3^D := by
  classical
  let S := Fintype.piFinset (fun j => Finset.Icc (index n x j - 1) (index n x j + 1))
  have hmem (k : Fin D → ℤ) (hk : x ∈ enlarged n k) : k ∈ S := by
    apply Fintype.mem_piFinset.mpr
    intro j
    have hx := cell_mem n x j
    have h₁ : (index n x j : ℝ) - 2 < (k j : ℝ) := by linarith [hx.1, (hk j).2]
    have h₂ : (k j : ℝ) < (index n x j : ℝ) + 2 := by linarith [hx.2, (hk j).1]
    have h₃ : index n x j - 2 < k j := by exact_mod_cast h₁
    have h₄ : k j < index n x j + 2 := by exact_mod_cast h₂
    exact Finset.mem_Icc.mpr (by omega)
  have hcard : S.card = 3^D := by
    unfold S
    rw [Fintype.card_piFinset]
    have hthree (j : Fin D) :
        (Finset.Icc (index n x j - 1) (index n x j + 1)).card = 3 := by
      rw [Int.card_Icc]
      omega
    simp [hthree]
  rw [tsum_eq_sum (s := S) (fun k hk => indicator_of_notMem (mt (hmem k) hk) _)]
  calc
    _ ≤ ∑ _k ∈ S, (1 : ℝ≥0∞) := Finset.sum_le_sum fun _ _ => by
      simp only [indicator_apply]
      split <;> simp
    _ = 3^D := by simp [hcard]

/-- Integrating the overlap gives a bound uniform in the depth. -/
theorem overlap_cost (ρ : Measure (Fin D → ℝ)) (n : ℕ) :
    (∑' k, ρ (enlarged n k)) ≤ 3^D * ρ univ := by
  have h : (∫⁻ x, ∑' k, (enlarged n k).indicator (fun _ => (1 : ℝ≥0∞)) x ∂ρ) ≤
      ∫⁻ _x, (3 : ℝ≥0∞)^D ∂ρ := lintegral_mono (enlarged_overlap n)
  rw [lintegral_tsum (fun k => (measurable_const.indicator
    (enlarged_measurable n k)).aemeasurable), lintegral_const] at h
  have hi (k : Fin D → ℤ) :
      (∫⁻ x, (enlarged n k).indicator (fun _ => (1 : ℝ≥0∞)) x ∂ρ) = ρ (enlarged n k) := by
    rw [lintegral_indicator_const (enlarged_measurable n k), one_mul]
  simp_rw [hi] at h
  exact h

/-- The sampling law controls enlarged target cells outside a summable
sequence of bad unions. No absolute continuity is assumed. -/
theorem eventual_comparison (σ ρ : Measure (Fin D → ℝ))
    [IsFiniteMeasure σ] [IsFiniteMeasure ρ] :
    ∀ᵐ x ∂σ, ∀ᶠ n : ℕ in atTop, ∀ k, x ∈ cell n k →
      ρ.real (enlarged n k) ≤ (n : ℝ)^2 * σ.real (cell n k) := by
  classical
  let E (n : ℕ) (k : Fin D → ℤ) : Set (Fin D → ℝ) :=
    if 0 < n ∧ (n : ℝ)^2 * σ.real (cell n k) < ρ.real (enlarged n k) then cell n k else ∅
  let w (n : ℕ) : ℝ := ((n : ℝ)^2)⁻¹
  have hw (n : ℕ) : 0 ≤ w n := by unfold w; positivity
  have hpiece (n : ℕ) (k : Fin D → ℤ) :
      σ (E n k) ≤ ENNReal.ofReal (w n) * ρ (enlarged n k) := by
    have h : σ.real (E n k) ≤ w n * ρ.real (enlarged n k) := by
      dsimp [E]
      split_ifs with h'
      · have hn := h'.1
        unfold w
        rw [inv_mul_eq_div, le_div_iff₀ (by positivity), mul_comm]
        exact h'.2.le
      · rw [measureReal_empty]
        exact mul_nonneg (hw n) measureReal_nonneg
    have h' := ENNReal.ofReal_mono h
    rw [ENNReal.ofReal_mul (hw n), measureReal_def, measureReal_def,
        ENNReal.ofReal_toReal (measure_ne_top _ _), ENNReal.ofReal_toReal (measure_ne_top _ _)] at h'
    exact h'
  have hbound (n : ℕ) : σ (⋃ k, E n k) ≤ ENNReal.ofReal (w n) * (3^D * ρ univ) := by
    refine (measure_iUnion_le _).trans ((ENNReal.tsum_le_tsum (hpiece n)).trans ?_)
    rw [ENNReal.tsum_mul_left]
    exact mul_le_mul_of_nonneg_left (overlap_cost ρ n) zero_le
  have hs : Summable w := (Real.summable_nat_pow_inv (p := 2)).mpr (by norm_num)
  have hsmall : (∑' n, σ (⋃ k, E n k)) ≠ ∞ := by
    refine ne_top_of_le_ne_top ?_ (ENNReal.tsum_le_tsum hbound)
    rw [ENNReal.tsum_mul_right, ← ENNReal.ofReal_tsum_of_nonneg hw hs]
    exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top
      (ENNReal.mul_ne_top (by finiteness) (measure_ne_top ρ _))
  filter_upwards [ae_eventually_notMem hsmall] with x hx
  filter_upwards [hx, eventually_gt_atTop (0 : ℕ)] with n hn hpos
  intro k hk
  by_contra! h
  exact hn (mem_iUnion.mpr ⟨k, by simpa only [E, ite_eq_left (And.intro hpos h)] using hk⟩)

/-- At almost every sample, the target mass of the dyadic ball is bounded
by a quadratic factor times the sample mass of the central half-open cell. -/
theorem dyadic_upper (σ ρ : Measure (Fin D → ℝ))
    [IsFiniteMeasure σ] [IsFiniteMeasure ρ] :
    ∀ᵐ x ∂σ, ∀ᶠ n : ℕ in atTop,
      ρ.real (Metric.ball x (side n)) ≤ (n : ℝ)^2 * σ.real (cell n (index n x)) := by
  filter_upwards [eventual_comparison σ ρ] with x hx
  filter_upwards [hx] with n hn
  have hm := cell_mem n x
  exact (measureReal_mono (cell_geometry hm).2).trans (hn _ hm)


section Chart

variable {X : Type*} [PseudoMetricSpace X] [MeasurableSpace X]
    {ψ : X → (Fin D → ℝ)} {Q U : Set X} {r L R : ℝ}

/-- A local upper estimate uses the whole target restricted to a
neighborhood. The center need only be an interior point of this set. -/
theorem chart_upper (σ : Measure (Fin D → ℝ)) (ν : Measure X)
    [IsFiniteMeasure σ] [IsFiniteMeasure ν]
    (hψ : Measurable ψ) (hr : 0 < r)
    (hf : ∀ v ∈ U, ∀ z ∈ U, r * dist (ψ v) (ψ z) ≤ dist v z) :
    ∀ᵐ x ∂σ, ∀ z ∈ interior U, ψ z = x → ∀ᶠ n : ℕ in atTop,
      ν.real (Metric.ball z (r * side n)) ≤ (n : ℝ)^2 * σ.real (cell n (index n x)) := by
  filter_upwards [dyadic_upper σ ((ν.restrict U).map ψ)] with x hx
  rintro z hz rfl
  obtain ⟨ε, hε, hsub⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp hz)
  have hlim : Tendsto (fun n => r * side n) atTop (𝓝 0) := by
    simpa only [mul_zero] using side_tendsto.const_mul r
  filter_upwards [hx, hlim.eventually (gt_mem_nhds hε)] with n hn hsmall
  apply le_trans _ hn
  rw [measureReal_def, measureReal_def, Measure.map_apply hψ measurableSet_ball,
      Measure.restrict_apply (hψ measurableSet_ball)]
  apply ENNReal.toReal_mono (measure_ne_top _ _)
  apply measure_mono
  intro v hv
  have hv' : v ∈ U := hsub (Metric.ball_subset_ball (le_of_lt hsmall) hv)
  exact ⟨Metric.mem_ball.mpr (lt_of_mul_lt_mul_left
    ((hf v hv' z (interior_subset hz)).trans_lt (Metric.mem_ball.mp hv)) hr.le), hv'⟩

/-- A closed cell in the lower test pulls back to an open phase ball
once the radius factor strictly exceeds the inverse Lipschitz bound.
The auxiliary measure need only be dominated by the singular part. -/
theorem chart_lower {η νs : Measure X} [IsFiniteMeasure νs]
    (hη : η ≤ νs) (hψ : Measurable ψ) (hL : 0 ≤ L) (hR : L < R)
    (hi : ∀ v ∈ Q, ∀ z ∈ Q, dist v z ≤ L * dist (ψ v) (ψ z))
    {z : X} (hz : z ∈ Q) (n : ℕ) :
    ((η.restrict Q).map ψ).real (closedCell n (index n (ψ z))) ≤
      νs.real (Metric.ball z (R * side n)) := by
  rw [measureReal_def, measureReal_def, Measure.map_apply hψ (closedCell_measurable _ _),
      Measure.restrict_apply (hψ (closedCell_measurable _ _))]
  apply ENNReal.toReal_mono (measure_ne_top _ _)
  refine (Measure.le_iff'.mp hη _).trans (measure_mono ?_)
  rintro v ⟨hv, hv'⟩
  have hd : dist (ψ v) (ψ z) ≤ side n :=
    Metric.mem_closedBall.mp ((cell_geometry (cell_mem n (ψ z))).1 hv)
  exact Metric.mem_ball.mpr (((hi v hv' z hz).trans
    (mul_le_mul_of_nonneg_left hd hL)).trans_lt (mul_lt_mul_of_pos_right hR (side_pos n)))

end Chart

section Product

variable {h : ℕ}

/-- Concatenation of scalar and transverse coordinates. -/
def join (p : ℝ × (Fin h → ℝ)) : Fin (h+1) → ℝ :=
  Fin.cons p.1 p.2

theorem measurable_join : Measurable (join (h := h)) := by
  apply Measurable.of_eval
  intro j
  cases j using Fin.cases with
  | zero => simpa only [join, Fin.cons_zero] using
      (measurable_fst : Measurable (@Prod.fst ℝ (Fin h → ℝ)))
  | succ i => simpa only [join, Fin.cons_succ, Function.comp_def] using
      (measurable_pi_apply i).comp (measurable_snd :
        Measurable (@Prod.snd ℝ (Fin h → ℝ)))

def interval (n : ℕ) (i : ℤ) : Set ℝ :=
  {t | (i : ℝ) ≤ t * 2^n ∧ t * 2^n < (i : ℝ) + 1}

theorem join_preimage_cell (n : ℕ) (k : Fin (h+1) → ℤ) :
    join ⁻¹' cell n k = interval n (k 0) ×ˢ cell n (fun j => k j.succ) := by
  ext p
  simp only [mem_preimage, cell, mem_ofPred_eq, Fin.forall_fin_succ, join,
    Fin.cons_zero, Fin.cons_succ, mem_prod, interval]

theorem cell_volume (n : ℕ) (k : Fin h → ℤ) :
    volume.real (cell n k) = side n ^ h := by
  let a (j : Fin h) := (k j : ℝ) / 2^n
  let b (j : Fin h) := ((k j : ℝ) + 1) / 2^n
  have hd (j : Fin h) : b j - a j = side n := by
    dsimp [a, b, side]
    rw [← sub_div, add_sub_cancel_left, one_div]
  have hab : a ≤ b := fun j => sub_nonneg.mp ((side_pos n).le.trans_eq (hd j).symm)
  have hcell : cell n k = univ.pi (fun j => Ico (a j) (b j)) := by
    ext x
    have hp : (0 : ℝ) < 2^n := by positivity
    simp only [cell, mem_ofPred_eq, mem_univ_pi, mem_Ico, a, b, div_le_iff₀ hp, lt_div_iff₀ hp]
  rw [hcell, measureReal_def, Real.volume_pi_Ico_toReal hab]
  simp [hd]

/-- A restricted transverse box can only reduce the cell volume.
No alignment or endpoint assumption on the restriction is needed. -/
theorem product_cell_bound (ξ : Measure ℝ) (Y : Set (Fin h → ℝ))
    (n : ℕ) (k : Fin (h+1) → ℤ) :
    ((ξ.prod (volume.restrict Y)).map join).real (cell n k) ≤
      ξ.real (interval n (k 0)) * side n ^ h := by
  rw [measureReal_def, Measure.map_apply measurable_join (cell_measurable _ _),
    join_preimage_cell, Measure.prod_prod, ENNReal.toReal_mul]
  refine mul_le_mul_of_nonneg_left ?_ ENNReal.toReal_nonneg
  change (volume.restrict Y).real _ ≤ _
  rw [measureReal_restrict_apply (cell_measurable _ _), ← cell_volume n (fun j => k j.succ)]
  have hfin : volume (cell n (fun j => k j.succ)) ≠ ∞ := by
    have hp := cell_volume n (fun j => k j.succ)
    rw [measureReal_def] at hp
    exact ENNReal.toReal_pos_iff.mp (hp.trans_gt (pow_pos (side_pos n) _)) |>.2.ne
  exact measureReal_mono inter_subset_left hfin

end Product


/-- The two phase balls are measured by different measures. Here η
is a restriction dominated by the singular part νs, while the upper
target ν is the full measure on a larger chart. The conclusion holds
for almost every pair sampled from the specified scalar law and
transverse volume, simultaneously for every lift in the smaller chart. -/
theorem phase_sandwich {h : ℕ} {X : Type*} [PseudoMetricSpace X] [MeasurableSpace X]
    {ψ : X → (Fin (h+1) → ℝ)} {Q U : Set X} {r L R : ℝ}
    (ξ : Measure ℝ) [IsFiniteMeasure ξ] (Y : Set (Fin h → ℝ)) (hY : volume Y ≠ ∞)
    (ν : Measure X) [IsFiniteMeasure ν] {η νs : Measure X} [IsFiniteMeasure νs]
    (hη : η ≤ νs) (hψ : Measurable ψ) (hQ : Q ⊆ interior U)
    (hr : 0 < r) (hL : 0 ≤ L) (hR : L < R)
    (hf : ∀ v ∈ U, ∀ z ∈ U, r * dist (ψ v) (ψ z) ≤ dist v z)
    (hi : ∀ v ∈ Q, ∀ z ∈ Q, dist v z ≤ L * dist (ψ v) (ψ z)) :
    ∀ᵐ p ∂ξ.prod (volume.restrict Y), ∀ z ∈ Q, ψ z = join p → ∀ᶠ n : ℕ in atTop,
      ((η.restrict Q).map ψ).real (closedCell n (index n (join p))) ≤
        νs.real (Metric.ball z (R * side n)) ∧
      ν.real (Metric.ball z (r * side n)) ≤
        (n : ℝ)^2 * (ξ.real (interval n ⌊p.1 * 2^n⌋) * side n ^ h) := by
  let : IsFiniteMeasure (volume.restrict Y) := isFiniteMeasure_restrict.mpr hY
  have hu := chart_upper ((ξ.prod (volume.restrict Y)).map join) ν hψ hr hf
  filter_upwards [ae_of_ae_map measurable_join.aemeasurable hu] with p hp
  intro z hz he
  filter_upwards [hp z (hQ hz) he] with n hn
  constructor
  · rw [← he]
    exact chart_lower hη hψ hL hR hi hz n
  · have hv := product_cell_bound ξ Y n (index n (join p))
    simp only [index, join, Fin.cons_zero] at hv
    exact hn.trans (mul_le_mul_of_nonneg_left hv (sq_nonneg _))

end

end PhaseGeometry

#print axioms PhaseGeometry.side_pos
#print axioms PhaseGeometry.side_tendsto
#print axioms PhaseGeometry.cell_mem
#print axioms PhaseGeometry.cell_measurable
#print axioms PhaseGeometry.closedCell_measurable
#print axioms PhaseGeometry.enlarged_measurable
#print axioms PhaseGeometry.cell_geometry
#print axioms PhaseGeometry.enlarged_overlap
#print axioms PhaseGeometry.overlap_cost
#print axioms PhaseGeometry.eventual_comparison
#print axioms PhaseGeometry.dyadic_upper
#print axioms PhaseGeometry.chart_upper
#print axioms PhaseGeometry.chart_lower
#print axioms PhaseGeometry.measurable_join
#print axioms PhaseGeometry.join_preimage_cell
#print axioms PhaseGeometry.cell_volume
#print axioms PhaseGeometry.product_cell_bound
#print axioms PhaseGeometry.phase_sandwich
