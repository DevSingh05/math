import Geometry
import Sections

/-!
# Alignment of the two cell tests

A coarser-first enumeration supplies a grid for the projected-section test.
Rational face nullity gives the chart mass equality used in the transfer test.
Shrinkage gives its cofinality premise at each chart point.
-/

open MeasureTheory Set Filter Topology

namespace PhaseGeometry

noncomputable section

variable {D : ℕ}

/-- Dyadic intervals are nested across depths, including at negative labels. -/
theorem interval_alignment {n m : ℕ} {a b : ℤ} {x : ℝ}
    (hnm : n ≤ m) (ha : x ∈ interval n a) (hb : x ∈ interval m b) :
    interval m b ⊆ interval n a := by
  obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le hnm
  intro y hy
  change (a : ℝ) ≤ x * 2^n ∧ x * 2^n < (a : ℝ) + 1 at ha
  change (b : ℝ) ≤ x * 2^(n+r) ∧ x * 2^(n+r) < (b : ℝ) + 1 at hb
  change (b : ℝ) ≤ y * 2^(n+r) ∧ y * 2^(n+r) < (b : ℝ) + 1 at hy
  rw [pow_add, ← mul_assoc] at hb hy
  have hp : (0 : ℝ) < 2^r := by positivity
  have hlo : (a : ℝ) * 2^r ≤ b := by
    have h := (mul_le_mul_of_nonneg_right ha.1 hp.le).trans_lt hb.2
    have hi : a * 2^r < b + 1 := by exact_mod_cast h
    have hj : a * 2^r ≤ b := by omega
    exact_mod_cast hj
  have hhi : (b : ℝ) + 1 ≤ ((a : ℝ) + 1) * 2^r := by
    have h := hb.1.trans_lt (mul_lt_mul_of_pos_right ha.2 hp)
    have hi : b < (a + 1) * 2^r := by exact_mod_cast h
    have hj : b + 1 ≤ (a + 1) * 2^r := by omega
    exact_mod_cast hj
  exact ⟨(mul_le_mul_iff_left₀ hp).mp (hlo.trans hy.1),
    (mul_lt_mul_iff_left₀ hp).mp (hy.2.trans_le hhi)⟩

theorem cell_alignment {n m : ℕ} (hnm : n ≤ m) (k l : Fin D → ℤ) :
    Disjoint (cell n k) (cell m l) ∨ cell m l ⊆ cell n k := by
  rcases disjoint_or_nonempty_inter (cell n k) (cell m l) with h | ⟨x, hx, hx'⟩
  · exact .inl h
  exact .inr fun _ hy j => interval_alignment (x := x j) (a := k j) (b := l j)
    hnm (hx j) (hx' j) (hy j)

/-- Any enumeration in order of nondecreasing depth is valid. The measurable
map p can be the concatenation of scalar and transverse coordinates. -/
def alignedGrid {X : Type*} [MeasurableSpace X] (p : X → Fin D → ℝ) (hp : Measurable p)
    (depth : ℕ → ℕ) (hd : Monotone depth) (key : ℕ → Fin D → ℤ) :
    ProjectedSections.Grid X where
  cell n := p ⁻¹' cell (depth n) (key n)
  hull n := p ⁻¹' closedCell (depth n) (key n)
  measurable n := hp (cell_measurable (depth n) (key n))
  inside _ _ hx j := ⟨(hx j).1, (hx j).2.le⟩
  nested i j hij := (cell_alignment (hd hij.le) (key i) (key j)).imp
    (fun h => h.preimage p) (fun h => preimage_mono h)

variable {Z : Type*} [MeasurableSpace Z]

/-- Rational face nullity in chart coordinates suffices for every depth
and every integer label. -/
theorem face_equality (ν : Measure Z) (ψ : Z → Fin D → ℝ) (Q : Set Z)
    (hface : ∀ j : Fin D, ∀ q : ℚ, ν (Q ∩ {z | ψ z j = (q : ℝ)}) = 0)
    (n : ℕ) (k : Fin D → ℤ) :
    ν (Q ∩ ψ ⁻¹' closedCell n k) = ν (Q ∩ ψ ⁻¹' cell n k) := by
  let q (j : Fin D) := ((k j : ℚ) + 1) / 2^n
  let F (j : Fin D) := Q ∩ {z | ψ z j = (q j : ℝ)}
  have hz : ν (⋃ j, F j) = 0 := measure_iUnion_null_iff.mpr fun j => hface j (q j)
  apply le_antisymm
  · have hsub : Q ∩ ψ ⁻¹' closedCell n k ⊆ (Q ∩ ψ ⁻¹' cell n k) ∪ (⋃ j, F j) := by
      rintro z ⟨hzQ, hzc⟩
      by_cases h : z ∈ ⋃ j, F j
      · exact Or.inr h
      refine Or.inl ⟨hzQ, fun j => ⟨(hzc j).1, lt_of_le_of_ne (hzc j).2 ?_⟩⟩
      intro he
      apply h
      refine mem_iUnion.mpr ⟨j, hzQ, ?_⟩
      change ψ z j = (q j : ℝ)
      unfold q
      push_cast
      exact (eq_div_iff (by positivity : (2 : ℝ)^n ≠ 0)).mpr he
    exact (measure_mono hsub).trans ((measure_union_le _ _).trans (by rw [hz, add_zero]))
  exact measure_mono fun z hz => ⟨hz.1, fun j => ⟨(hz.2 j).1, (hz.2 j).2.le⟩⟩

omit [MeasurableSpace Z] in
/-- A closed chart cell of sufficiently fine depth around ψ z pulls back
inside any prescribed open neighborhood of z. -/
theorem chart_cofinal [PseudoMetricSpace Z] (ψ : Z → Fin D → ℝ) (Q : Set Z)
    (L : ℝ) (hL : 0 ≤ L) (hi : ∀ v ∈ Q, ∀ z ∈ Q, dist v z ≤ L * dist (ψ v) (ψ z))
    {z : Z} (hz : z ∈ Q) {U : Set Z} (hU : IsOpen U) (hu : z ∈ U) :
    ∀ᶠ n : ℕ in atTop, Q ∩ ψ ⁻¹' closedCell n (index n (ψ z)) ⊆ U := by
  obtain ⟨ε, hε, hsub⟩ := Metric.mem_nhds_iff.mp (hU.mem_nhds hu)
  have hlim : Tendsto (fun n => L * side n) atTop (𝓝 0) := by
    simpa only [mul_zero] using side_tendsto.const_mul L
  filter_upwards [hlim.eventually_lt_const hε] with n hn
  rintro v ⟨hv, hvc⟩
  have hd : dist (ψ v) (ψ z) ≤ side n :=
    Metric.mem_closedBall.mp ((cell_geometry (cell_mem n (ψ z))).1 hvc)
  exact hsub (Metric.mem_ball.mpr (((hi v hv z hz).trans
    (mul_le_mul_of_nonneg_left hd hL)).trans_lt hn))

#print axioms interval_alignment
#print axioms cell_alignment
#print axioms alignedGrid
#print axioms face_equality
#print axioms chart_cofinal

end

end PhaseGeometry
