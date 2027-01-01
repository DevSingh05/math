import Lower
import UpperRates
import Mathlib.Tactic.FieldSimp

/-!
# Packing bounds through the modified upper box dimension

We take the infimum of exponents allowing countable covers by pieces
with an eventual dyadic open-ball count bound, with a constant for each
piece. The countable-cover characterization of packing dimension identifies
this infimum with packing dimension on Euclidean spaces.
-/
open MeasureTheory Metric PhaseGeometry PhaseDimension PhaseLower Filter Topology Set
open scoped ENNReal NNReal
noncomputable section
namespace PhasePacking
variable {D : ℕ}

def Allows (E : Set (Space D)) (s : ℝ) :=
  0 ≤ s ∧ ∃ F : ℕ → Set (Space D), E ⊆ ⋃ i, F i ∧
    ∀ i, ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ n : ℕ in atTop,
    ∃ S : Finset (Space D), (S.card : ℝ) ≤ C / side n ^ s ∧
      F i ⊆ ⋃ x ∈ S, ball x (side n)

def packingDim (E : Set (Space D)) : ℝ := sInf {s | Allows E s}

theorem upper {ρ : Measure (Space D)} [IsFiniteMeasure ρ] {E : Set (Space D)}
    {a b s : ℝ} (hp : ∀ x ∈ E, localPair ρ x a b) (hb : 0 < b) (hs : b < s) :
    Allows E s := by
  obtain ⟨F,hF,ht⟩ := ball_cover_of_localPair hb hp hs
  exact ⟨(hb.trans hs).le, F, hF, fun i => ⟨_,mul_nonneg (by positivity) measureReal_nonneg,
    eventually_atTop.mpr ⟨i,ht i⟩⟩⟩

private theorem side_add (n m : ℕ) : side (n+m) = side n * side m := by
  simp [side, pow_add, mul_comm]

private theorem image_bound {ψ : Space D → Space D} {Q : Set (Space D)} {K : ℝ≥0}
    (hψ : LipschitzOnWith K ψ Q) {m : ℕ} (hm : (K:ℝ) * (2 * side m) < 1)
    (n : ℕ) (x : Space D) :
    ediam (ψ '' (Q ∩ ball x (side (n+m)))) < ENNReal.ofReal (side n) := by
  let r := (K : ℝ) * (2 * side (n+m))
  have hlt : r < side n := by
    dsimp [r]
    rw [side_add]
    nlinarith only [mul_lt_mul_of_pos_right hm (side_pos n)]
  apply lt_of_le_of_lt _ ((ENNReal.ofReal_lt_ofReal_iff (side_pos n)).mpr hlt)
  apply Metric.ediam_le
  rintro _ ⟨v,hv,rfl⟩ _ ⟨w,hw,rfl⟩
  rw [edist_dist]
  apply ENNReal.ofReal_le_ofReal
  apply (hψ.dist_le_mul v hv.1 w hw.1).trans
  apply mul_le_mul_of_nonneg_left _ K.coe_nonneg
  linarith [dist_triangle_right v w x,mem_ball.mp hv.2,mem_ball.mp hw.2]

/-- Any countable cover leaves one piece with positive image mass. -/
private theorem positive_piece (μ : Measure (Space D)) (ψ : Space D → Space D)
    {A : Set (Space D)} (hA : μ (ψ '' A) ≠ 0)
    (F : ℕ → Set (Space D)) (hF : A ⊆ ⋃ i, F i) :
    ∃ i, μ (ψ '' (A ∩ F i)) ≠ 0 := by
  by_contra! h
  apply hA
  refine measure_mono_null ?_ (measure_iUnion_null h)
  rintro _ ⟨x,hx,rfl⟩
  obtain ⟨i,hi⟩ := mem_iUnion.mp (hF hx)
  exact mem_iUnion.mpr ⟨i,x,⟨hx,hi⟩,rfl⟩

theorem excludes {μ : Measure (Space D)} [IsFiniteMeasure μ]
    {Q E : Set (Space D)} {ψ : Space D → Space D} {K : ℝ≥0}
    (hψ : LipschitzOnWith K ψ Q) (hQ : Q ⊆ E) (hq : μ (ψ '' Q) ≠ 0)
    {M : ℕ → ℝ} (hM : ∀ᶠ n : ℕ in atTop, ∀ i, μ.real (cell n i) ≤ M n)
    {s : ℝ} (hsmall : ∀ ε : ℝ, 0 < ε → ∃ᶠ n : ℕ in atTop, M n / side n ^ s < ε) :
    ¬ Allows E s := by
  classical
  rintro ⟨_,F,hF,hcov⟩
  obtain ⟨i, hi⟩ := positive_piece μ ψ hq F (hQ.trans hF)
  obtain ⟨C,hC,hS⟩ := hcov i
  obtain ⟨m,hm⟩ := (((side_tendsto.const_mul 2).const_mul (K:ℝ)).eventually
    (gt_mem_nhds (by simp : (K:ℝ) * (2 * 0) < 1))).exists
  let c := (C+1) * (3:ℝ)^D / (side m)^s
  have hsm : 0 < side m := side_pos _
  have hc : 0 < c := by unfold c; positivity
  have hpos : 0 < μ.real (ψ '' (Q ∩ F i)) := ENNReal.toReal_pos hi (measure_ne_top _ _)
  obtain ⟨n, hn, hmn, hsn⟩ := ((hsmall _ (div_pos hpos hc)).and_eventually
    (hM.and ((tendsto_add_atTop_nat m).eventually hS))).exists
  obtain ⟨S,hcard,hcover⟩ := hsn
  have hsub : ψ '' (Q ∩ F i) ⊆ ⋃ x ∈ S, ψ '' (Q ∩ ball x (side (n+m))) := by
    rintro _ ⟨z,hz,rfl⟩
    obtain ⟨x,hx,hxz⟩ := mem_iUnion₂.mp (hcover hz.2)
    exact mem_iUnion₂.mpr ⟨x,hx,z,⟨hz.1,hxz⟩,rfl⟩
  have hnn : 0 ≤ M n := measureReal_nonneg.trans (hmn 0)
  have hsn' : 0 < side n := side_pos _
  have hcard' : (S.card : ℝ) ≤ (C+1) / side (n+m)^s :=
    hcard.trans (div_le_div_of_nonneg_right (by linarith)
      (Real.rpow_nonneg (side_pos _).le _))
  apply ((lt_div_iff₀ hc).mp hn).not_ge
  calc
    _ ≤ μ.real (⋃ x ∈ S, ψ '' (Q ∩ ball x (side (n+m)))) :=
      measureReal_mono hsub (measure_ne_top _ _)
    _ ≤ ∑ x ∈ S, μ.real (ψ '' (Q ∩ ball x (side (n+m)))) :=
      measureReal_biUnion_finset_le _ _
    _ ≤ ∑ _x ∈ S, (3 : ℝ)^D * M n :=
      Finset.sum_le_sum fun x _ => small_set μ n hmn (image_bound hψ hm n x)
    _ = S.card * ((3 : ℝ)^D * M n) := by rw [Finset.sum_const,nsmul_eq_mul]
    _ ≤ (C+1) / side (n+m)^s * ((3:ℝ)^D * M n) :=
      mul_le_mul_of_nonneg_right hcard' (by positivity)
    _ = M n / side n ^ s * c := by
      rw [side_add,Real.mul_rpow hsn'.le hsm.le]
      unfold c
      field_simp

#print axioms upper
#print axioms side_add
#print axioms image_bound
#print axioms positive_piece
#print axioms excludes
end PhasePacking
