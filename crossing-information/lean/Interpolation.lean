import Inference
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Real.Cardinality
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.Choose

section ExpansionPart

/-!
# Triangular readings of a Hilbert cube

After subtracting a common reference and dividing by a positive step
size, the first n+1 coordinates occur as a polynomial with a controlled
error. The scale u is independent of physical time.
-/
open Set Filter Topology Tidal
noncomputable section
namespace Crossing

abbrev Cube := ℕ → Set.Icc (0:ℝ) 1
def coord (c : Cube) (j : ℕ) : ℝ := (c j).val

def initial (c : Cube) (x : ℝ) (k : ℕ) : ℝ :=
  ∑ j ∈ Finset.range k, coord c j * x^j

def normed (H s : Record) (f : Record) (i : ℕ) := (f i - H i) / s i

def Encodes (F : Cube → Record) (H s u : Record) : Prop :=
  ∀ c i, |normed H s (F c) i - initial c (u i) (i+1)| ≤ u i ^ (i+1)

structure Radii (u : Record) : Prop where
  pos : ∀ i, 0 < u i
  half : ∀ i, u i ≤ 1 / 2
  tend : Tendsto u atTop (𝓝 0)

theorem initial_succ (c : Cube) (x : ℝ) (k : ℕ) :
    initial c x (k+1) = initial c x k + coord c k * x^k :=
  Finset.sum_range_succ _ k

theorem tail_bound (c : Cube) {x : ℝ} (hx : 0 < x) (hx' : x ≤ 1/2)
    {k n : ℕ} (hkn : k ≤ n) :
    |initial c x n - initial c x k| ≤ 2*x^k - 2*x^n := by
  induction n, hkn using Nat.le_induction with
  | base => simp
  | succ n _ ih =>
    have h0 : 0 ≤ coord c n := (c n).property.1
    have h1 : coord c n ≤ 1 := (c n).property.2
    have h2 : 0 ≤ x^n := pow_nonneg hx.le _
    rw [initial_succ, add_sub_right_comm, pow_succ]
    apply (abs_add_le _ _).trans
    rw [abs_of_nonneg (mul_nonneg h0 h2)]
    linarith only [ih,mul_le_mul_of_nonneg_right h1 h2,mul_le_mul_of_nonneg_left hx' h2]

theorem initial_bound (c : Cube) {x : ℝ} (hx : 0 < x) (hx' : x ≤ 1/2) (n : ℕ) :
    |initial c x n| ≤ 2 := by
  have h := tail_bound c hx hx' (Nat.zero_le n)
  have he : initial c x 0 = 0 := by simp [initial]
  rw [he, sub_zero, pow_zero] at h
  linarith [pow_nonneg hx.le n]

variable {F : Cube → Record} {H s u : Record}

theorem Encodes.estimate (hf : Encodes F H s u) (hu : Radii u) (c : Cube)
    {i k : ℕ} (hk : k ≤ i+1) :
    |normed H s (F c) i - initial c (u i) k| ≤ 2 * u i ^ k := by
  have ht := tail_bound c (hu.pos i) (hu.half i) hk
  apply (abs_sub_le _ (initial c (u i) (i+1)) _).trans
  linarith only [hf c i,ht,pow_nonneg (hu.pos i).le (i+1)]

theorem small_radius (hu : Radii u) (h : ℕ) {δ : ℝ} (hδ : 0 < δ) :
    ∃ r : ℝ, 0 < r ∧ r ≤ δ/2 ∧ ∀ j < h, r ≤ u j := by
  induction h with
  | zero => exact ⟨δ/2,by positivity,le_rfl,by simp⟩
  | succ k ih =>
    obtain ⟨r,hr,hd,hu'⟩ := ih
    refine ⟨min r (u k), lt_min hr (hu.pos k), min_le_of_left_le hd, ?_⟩
    intro j hj
    rcases (Nat.lt_succ_iff.mp hj).eq_or_lt with h|h
    · exact h.symm ▸ min_le_right _ _
    · exact min_le_of_left_le (hu' j h)

theorem Encodes.taylor (hf : Encodes F H s u) (hu : Radii u) (c : Cube) (h : ℕ) :
    Noise.Taylor u (normed H s (F c)) (coord c) h := by
  intro δ hδ
  obtain ⟨r,hr,hd,hl⟩ := small_radius hu h hδ
  refine ⟨r,hr,?_⟩
  intro i hi
  rw [abs_of_pos (hu.pos i)] at hi
  have hik : h ≤ i := le_of_not_gt (fun hlt => (not_le.mpr hi) (hl i hlt))
  have heq : Noise.lower u h (fun j => coord c j) i = initial c (u i) h :=
    Fin.sum_univ_eq_sum_range (fun j => coord c j * u i ^ j) h
  rw [heq, Noise.column, sub_sub, ← initial_succ, abs_of_pos (pow_pos (hu.pos i) h)]
  apply (hf.estimate hu c (Nat.succ_le_succ hik)).trans
  rw [pow_succ, mul_comm (u i ^ h), ← mul_assoc]
  exact mul_le_mul_of_nonneg_right (by linarith) (pow_nonneg (hu.pos i).le _)

#print axioms initial_succ
#print axioms tail_bound
#print axioms initial_bound
#print axioms Encodes.estimate
#print axioms small_radius
#print axioms Encodes.taylor
end Crossing

end
end ExpansionPart

section NestedFitsPart

/-!
# Simultaneous open conditions along a sequence of restricted stages

Only the centers at stage n must belong to A n. A requirement G j can be
imposed by arbitrarily small changes of a center once the center belongs
to the closed set Ready j n. At stage n we preserve the open alternatives
G j ∪ (Ready j n)ᶜ for every j ≤ n. Their validity at the limiting point
and eventual readiness there give every G j.
-/

open Filter Metric Set Topology

namespace CrossingFits

/-- Finitely many open conditions can be met successively, while staying in
an arbitrary set of possible centers and preserving an open neighborhood. -/
theorem finite_open_refinement {X : Type*} [TopologicalSpace X]
    (A : Set X) (H : ℕ → Set X) (hopen : ∀ j, IsOpen (H j))
    (hdense : ∀ j x, x ∈ A → ∀ U : Set X, IsOpen U → x ∈ U →
      ∃ y ∈ A, y ∈ U ∧ y ∈ H j)
    (U : Set X) (hU : IsOpen U) (hne : ∃ x ∈ A, x ∈ U) (K : Finset ℕ) :
    ∃ V : Set X, IsOpen V ∧ V ⊆ U ∧ (∀ j ∈ K, V ⊆ H j) ∧ ∃ y ∈ A, y ∈ V := by
  induction K using Finset.induction_on with
  | empty => exact ⟨U, hU, Subset.rfl, by simp, hne⟩
  | @insert j K _ ih =>
    obtain ⟨V, hV, hVU, hVH, x, hx, hxV⟩ := ih
    obtain ⟨y, hy, hyV, hyH⟩ := hdense j x hx V hV hxV
    refine ⟨V ∩ H j, hV.inter (hopen j), inter_subset_left.trans hVU, ?_, y, hy, hyV, hyH⟩
    intro i hi
    rcases Finset.mem_insert.mp hi with rfl | hi
    · exact inter_subset_right
    · exact inter_subset_left.trans (hVH i hi)

variable {X : Type*} [MetricSpace X] [CompleteSpace X]

/-- Starting in any prescribed open neighborhood, choose a single limit and
a positive scale for every stage. The open fit at each stage and all of the
open comparison conditions hold at the same point. No stage domain needs
to be closed, nested, or dense in the ambient space. -/
theorem nested_fits_in_open
    (A G : ℕ → Set X) (Ready : ℕ → ℕ → Set X)
    (Fit : ℕ → ℝ → Set X) (ceiling : ℕ → ℝ)
    (x₀ : X) (hx₀ : x₀ ∈ A 0) (U₀ : Set X) (hU₀ : IsOpen U₀) (hmem : x₀ ∈ U₀)
    (hG : ∀ j, IsOpen (G j))
    (hclosed : ∀ j n, IsClosed (Ready j n))
    (hready : ∀ (j : ℕ) (x : X), ∀ᶠ n in atTop, x ∈ Ready j n)
    (hFit : ∀ n s, IsOpen (Fit n s)) (hceiling : ∀ n, 0 < ceiling n)
    (hstep : ∀ n x, x ∈ A n → ∀ U : Set X, IsOpen U → x ∈ U →
      ∃ (s : ℝ) (y : X), 0 < s ∧ s < ceiling n ∧ y ∈ A (n + 1) ∧ y ∈ U ∧ y ∈ Fit n s)
    (hperturb : ∀ j n y, y ∈ A (n + 1) → y ∈ Ready j n →
      ∀ U : Set X, IsOpen U → y ∈ U → ∃ z ∈ A (n + 1), z ∈ U ∧ z ∈ G j) :
    ∃ x ∈ U₀, ∃ s : ℕ → ℝ, ∀ n, x ∈ G n ∧ 0 < s n ∧ s n < ceiling n ∧ x ∈ Fit n (s n) := by
  classical
  let B : ℕ → ℝ := fun n => min (ceiling n) (1 / 2 / 2 ^ n)
  have hB (n : ℕ) : 0 < B n :=
    lt_min (hceiling n) (div_pos (half_pos one_pos) (pow_pos zero_lt_two n))
  have step : ∀ n (x : X) (r : ℝ), x ∈ A n → 0 < r →
      ∃ q : X × ℝ, q.1 ∈ A (n + 1) ∧ 0 < q.2 ∧ q.2 ≤ B (n + 1) ∧
        closedBall q.1 q.2 ⊆ closedBall x r ∧
        ∃ s : ℝ, 0 < s ∧ s < ceiling n ∧ ∀ z ∈ closedBall q.1 q.2,
          z ∈ Fit n s ∧ ∀ j ≤ n, z ∈ Ready j n → z ∈ G j := by
    intro n x r hx hr
    obtain ⟨s, y, hs, hs', hy, hyU, hyF⟩ :=
      hstep n x hx (ball x r) isOpen_ball (mem_ball_self hr)
    let H : ℕ → Set X := fun j => G j ∪ (Ready j n)ᶜ
    have hH (j : ℕ) : IsOpen (H j) := (hG j).union (hclosed j n).isOpen_compl
    have hD : ∀ j u, u ∈ A (n + 1) → ∀ U : Set X, IsOpen U → u ∈ U →
        ∃ v ∈ A (n + 1), v ∈ U ∧ v ∈ H j := by
      intro j u hu U hU huU
      by_cases h : u ∈ Ready j n
      · obtain ⟨v, hv, hvU, hvG⟩ := hperturb j n u hu h U hU huU
        exact ⟨v, hv, hvU, Or.inl hvG⟩
      · exact ⟨u, hu, huU, Or.inr h⟩
    obtain ⟨V, hV, hVU, hVH, v, hv, hvV⟩ := finite_open_refinement
      (A (n + 1)) H hH hD (ball x r ∩ Fit n s) (isOpen_ball.inter (hFit n s))
      ⟨y, hy, hyU, hyF⟩ (Finset.range (n + 1))
    obtain ⟨t, ht, htV⟩ := nhds_basis_closedBall.mem_iff.mp (hV.mem_nhds hvV)
    let ρ := min t (B (n + 1))
    have hρ : closedBall v ρ ⊆ V :=
      (closedBall_subset_closedBall (min_le_left _ _)).trans htV
    refine ⟨(v, ρ), hv, lt_min ht (hB _), min_le_right _ _, ?_, s, hs, hs', ?_⟩
    · exact fun _ hz => ball_subset_closedBall (hVU (hρ hz)).1
    intro z hz
    refine ⟨(hVU (hρ hz)).2, ?_⟩
    intro j hj hR
    exact (hVH j (Finset.mem_range_succ_iff.mpr hj) (hρ hz)).resolve_right (fun h => h hR)
  have : Nonempty X := ⟨x₀⟩
  choose! nextBall hnext using step
  obtain ⟨ε, hε, hεU⟩ := nhds_basis_closedBall.mem_iff.mp (hU₀.mem_nhds hmem)
  let r₀ := min ε (B 0)
  let p : ℕ → X × ℝ :=
    fun n => Nat.rec (x₀, r₀) (fun i q => nextBall i q.1 q.2) n
  let c : ℕ → X := fun n => (p n).1
  let r : ℕ → ℝ := fun n => (p n).2
  let K : ℕ → Set X := fun n => closedBall (c n) (r n)
  have hstage (n : ℕ) : c n ∈ A n ∧ 0 < r n ∧ r n ≤ B n := by
    induction n with
    | zero => exact ⟨hx₀, lt_min hε (hB 0), min_le_right _ _⟩
    | succ n ih =>
      have h := hnext n (c n) (r n) ih.1 ih.2.1
      exact ⟨h.1, h.2.1, h.2.2.1⟩
  have hK : Antitone K := antitone_nat_of_succ_le fun n =>
    (hnext n (c n) (r n) (hstage n).1 (hstage n).2.1).2.2.2.1
  have hc (n : ℕ) : c n ∈ K n := mem_closedBall_self (hstage n).2.1.le
  have hdist (n : ℕ) : dist (c n) (c (n + 1)) ≤ 1 / 2 / 2 ^ n := by
    rw [dist_comm]
    exact (mem_closedBall.mp (hK (Nat.le_succ n) (hc (n + 1)))).trans
      ((hstage n).2.2.trans (min_le_right _ _))
  obtain ⟨x, hx⟩ := cauchySeq_tendsto_of_complete (cauchySeq_of_le_geometric_two hdist)
  have hxK (n : ℕ) : x ∈ K n :=
    isClosed_closedBall.mem_of_tendsto hx <|
      (eventually_ge_atTop n).mono fun m hm => hK hm (hc m)
  have hxU : x ∈ U₀ := hεU (closedBall_subset_closedBall (min_le_left _ _) (hxK 0))
  have fits (n : ℕ) : ∃ s : ℝ, 0 < s ∧ s < ceiling n ∧ x ∈ Fit n s ∧
      ∀ j ≤ n, x ∈ Ready j n → x ∈ G j := by
    obtain ⟨s, hs, hs', h⟩ :=
      (hnext n (c n) (r n) (hstage n).1 (hstage n).2.1).2.2.2.2
    exact ⟨s, hs, hs', h x (hxK (n + 1))⟩
  choose s hs hs' hfit hg using fits
  refine ⟨x, hxU, s, fun j => ⟨?_, hs j, hs' j, hfit j⟩⟩
  obtain ⟨n, hn, hr⟩ := ((eventually_ge_atTop j).and (hready j x)).exists
  exact hg n j hn hr

/-- The simultaneous choice without an initial neighborhood restriction. -/
theorem nested_fits
    (A G : ℕ → Set X) (Ready : ℕ → ℕ → Set X)
    (Fit : ℕ → ℝ → Set X) (ceiling : ℕ → ℝ)
    (x₀ : X) (hx₀ : x₀ ∈ A 0)
    (hG : ∀ j, IsOpen (G j))
    (hclosed : ∀ j n, IsClosed (Ready j n))
    (hready : ∀ (j : ℕ) (x : X), ∀ᶠ n in atTop, x ∈ Ready j n)
    (hFit : ∀ n s, IsOpen (Fit n s)) (hceiling : ∀ n, 0 < ceiling n)
    (hstep : ∀ n x, x ∈ A n → ∀ U : Set X, IsOpen U → x ∈ U →
      ∃ (s : ℝ) (y : X), 0 < s ∧ s < ceiling n ∧ y ∈ A (n + 1) ∧ y ∈ U ∧ y ∈ Fit n s)
    (hperturb : ∀ j n y, y ∈ A (n + 1) → y ∈ Ready j n →
      ∀ U : Set X, IsOpen U → y ∈ U → ∃ z ∈ A (n + 1), z ∈ U ∧ z ∈ G j) :
    ∃ (x : X) (s : ℕ → ℝ), ∀ n, x ∈ G n ∧ 0 < s n ∧ s n < ceiling n ∧ x ∈ Fit n (s n) := by
  obtain ⟨x, _, s, h⟩ := nested_fits_in_open A G Ready Fit ceiling x₀ hx₀
    univ isOpen_univ (mem_univ _) hG hclosed hready hFit hceiling hstep hperturb
  exact ⟨x, s, h⟩

/-- When the permitted depth tends to zero, a positive continuous margin
for each comparison suffices. Requiring half of that margin leaves the
strict inequality needed to perturb the center. -/
theorem nested_fits_of_positive_margin
    (A G : ℕ → Set X) (margin : ℕ → X → ℝ) (cutoff : ℕ → ℝ)
    (Fit : ℕ → ℝ → Set X) (ceiling : ℕ → ℝ)
    (x₀ : X) (hx₀ : x₀ ∈ A 0) (U₀ : Set X) (hU₀ : IsOpen U₀) (hmem : x₀ ∈ U₀)
    (hG : ∀ j, IsOpen (G j)) (hcont : ∀ j, Continuous (margin j))
    (hpos : ∀ j x, 0 < margin j x) (hlim : Tendsto cutoff atTop (𝓝 0))
    (hFit : ∀ n s, IsOpen (Fit n s)) (hceiling : ∀ n, 0 < ceiling n)
    (hstep : ∀ n x, x ∈ A n → ∀ U : Set X, IsOpen U → x ∈ U →
      ∃ (s : ℝ) (y : X), 0 < s ∧ s < ceiling n ∧ y ∈ A (n + 1) ∧ y ∈ U ∧ y ∈ Fit n s)
    (hperturb : ∀ j n y, y ∈ A (n + 1) → cutoff n < margin j y →
      ∀ U : Set X, IsOpen U → y ∈ U → ∃ z ∈ A (n + 1), z ∈ U ∧ z ∈ G j) :
    ∃ x ∈ U₀, ∃ s : ℕ → ℝ, ∀ n, x ∈ G n ∧ 0 < s n ∧ s n < ceiling n ∧ x ∈ Fit n (s n) := by
  let Ready : ℕ → ℕ → Set X := fun j n => {x | cutoff n ≤ margin j x / 2}
  have hclosed (j n : ℕ) : IsClosed (Ready j n) :=
    isClosed_le continuous_const ((hcont j).div_const 2)
  have hready (j : ℕ) (x : X) : ∀ᶠ n in atTop, x ∈ Ready j n :=
    (hlim.eventually_lt_const (half_pos (hpos j x))).mono fun _ h => h.le
  refine nested_fits_in_open A G Ready Fit ceiling x₀ hx₀ U₀ hU₀ hmem hG
    hclosed hready hFit hceiling hstep ?_
  intro j n y hy hr
  exact hperturb j n y hy (lt_of_le_of_lt hr (half_lt_self (hpos j y)))

/-- A comparison can involve a compact space of parameters, varying with
its index. Positive separately continuous depths suffice. Compactness is
only used at a fixed center to obtain eventual readiness. -/
theorem nested_fits_of_compact_depths
    (P : ℕ → Type*) [∀ j, TopologicalSpace (P j)] [∀ j, CompactSpace (P j)]
    (A G : ℕ → Set X) (depth : ∀ j, X → P j → ℝ) (cutoff : ℕ → ℝ)
    (Fit : ℕ → ℝ → Set X) (ceiling : ℕ → ℝ)
    (x₀ : X) (hx₀ : x₀ ∈ A 0) (U₀ : Set X) (hU₀ : IsOpen U₀) (hmem : x₀ ∈ U₀)
    (hG : ∀ j, IsOpen (G j))
    (hcenter : ∀ j p, Continuous fun x => depth j x p)
    (hparam : ∀ j x, Continuous (depth j x))
    (hpos : ∀ j x p, 0 < depth j x p) (hlim : Tendsto cutoff atTop (𝓝 0))
    (hFit : ∀ n s, IsOpen (Fit n s)) (hceiling : ∀ n, 0 < ceiling n)
    (hstep : ∀ n x, x ∈ A n → ∀ U : Set X, IsOpen U → x ∈ U →
      ∃ (s : ℝ) (y : X), 0 < s ∧ s < ceiling n ∧ y ∈ A (n + 1) ∧ y ∈ U ∧ y ∈ Fit n s)
    (hperturb : ∀ j n y, y ∈ A (n + 1) → (∀ p, cutoff n < depth j y p) →
      ∀ U : Set X, IsOpen U → y ∈ U → ∃ z ∈ A (n + 1), z ∈ U ∧ z ∈ G j) :
    ∃ x ∈ U₀, ∃ s : ℕ → ℝ, ∀ n, x ∈ G n ∧ 0 < s n ∧ s n < ceiling n ∧ x ∈ Fit n (s n) := by
  let Ready : ℕ → ℕ → Set X := fun j n => {x | ∀ p, cutoff n ≤ depth j x p / 2}
  have hclosed (j n : ℕ) : IsClosed (Ready j n) := by
    dsimp [Ready]
    rw [ofPred_forall]
    exact isClosed_iInter fun p => isClosed_le continuous_const ((hcenter j p).div_const 2)
  have hready (j : ℕ) (x : X) : ∀ᶠ n in atTop, x ∈ Ready j n := by
    by_cases he : (univ : Set (P j)).Nonempty
    · obtain ⟨p, _, hp⟩ := isCompact_univ.exists_isMinOn he (hparam j x).continuousOn
      refine (hlim.eventually_lt_const (half_pos (hpos j x p))).mono fun _ h q => ?_
      exact h.le.trans (div_le_div_of_nonneg_right (isMinOn_iff.mp hp q (mem_univ q))
        zero_le_two)
    · exact Eventually.of_forall fun _ q => (he ⟨q, mem_univ q⟩).elim
  refine nested_fits_in_open A G Ready Fit ceiling x₀ hx₀ U₀ hU₀ hmem hG
    hclosed hready hFit hceiling hstep ?_
  intro j n y hy hr
  exact hperturb j n y hy fun p => lt_of_le_of_lt (hr p) (half_lt_self (hpos j y p))

end CrossingFits

#print axioms CrossingFits.finite_open_refinement
#print axioms CrossingFits.nested_fits_in_open
#print axioms CrossingFits.nested_fits
#print axioms CrossingFits.nested_fits_of_positive_margin
#print axioms CrossingFits.nested_fits_of_compact_depths

end NestedFitsPart

section PulsePart

/-!
# A scalar pulse gives an open constraint with a uniform contraction bound

The data at a control centre include a real response strictly differentiable
with derivative one at the reference. The old, deeper changes have no effect
at the indicated time for the small perturbations. A local stability estimate
is stated in the original, unscaled reading units.
-/
open Set Filter Topology Tidal
noncomputable section
namespace Crossing

variable {X : Type*} [MetricSpace X]

def Close (c d : Cube) (D : ℝ) := ∀ j, |coord c j - coord d j| ≤ D

def Stable (F : X → Cube → Record) :=
  ∀ n x, ∀ ε : ℝ, 0 < ε → ∀ᶠ y in 𝓝 x,
    (∀ c, |F y c n - F x c n| ≤ ε) ∧
    ∀ c d D, Close c d D →
      |(F y c n - F x c n) - (F y d n - F x d n)| ≤ ε * D

def column (c : Cube) (n : ℕ) := coord c (2*n) - 1/2

def LocalPulse (A : ℕ → Set X) (F : X → Cube → Record) (H : Record) :=
  ∀ n x, x ∈ A n → ∃ (p : ℝ → X) (R : ℝ → ℝ),
    Tendsto p (𝓝[>] 0) (𝓝 x) ∧ R 0 = H n ∧
    HasStrictFDerivAt R (ContinuousLinearMap.id ℝ ℝ) 0 ∧
    ∀ᶠ a in 𝓝[>] (0:ℝ), p a ∈ A (n+1) ∧
      ∀ c : Cube, F (p a) c n = R (a * column c n)

def smallRow (F : X → Cube → Record) (H : Record) (n : ℕ) (a : ℝ) :=
  {x | (∀ c, |F x c n - H n - a * column c n| ≤ a/4) ∧
    ∀ c d D, Close c d D →
     |(F x c n - H n - a * column c n) -
       (F x d n - H n - a * column d n)| ≤ a/2 * D}

theorem strict_estimate {R : ℝ → ℝ}
    (hd : HasStrictFDerivAt R (ContinuousLinearMap.id ℝ ℝ) 0) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ a : ℝ, 0 < a → a < δ →
      ∀ x y : ℝ, |x| ≤ 1 → |y| ≤ 1 →
        |R (a*x) - R (a*y) - (a*x - a*y)| ≤ a/8 * |x-y| := by
  obtain ⟨δ,hδ,h⟩ := Metric.eventually_nhds_iff.mp
    (hd.isLittleO.def (by norm_num : (0:ℝ) < 1/8))
  refine ⟨δ,hδ,?_⟩
  intro a ha ha' x y hx hy
  have hel : dist (a*x,a*y) ((0:ℝ),0) < δ := by
    rw [Prod.dist_eq,Real.dist_eq,Real.dist_eq,sub_zero,sub_zero,abs_mul,abs_mul,abs_of_pos ha]
    exact max_lt ((mul_le_of_le_one_right ha.le hx).trans_lt ha')
      ((mul_le_of_le_one_right ha.le hy).trans_lt ha')
  have hc := h hel
  simp only [ContinuousLinearMap.id_apply,Real.norm_eq_abs] at hc
  refine hc.trans_eq ?_
  rw [← mul_sub,abs_mul,abs_of_pos ha]
  ring

theorem coord_bound (c : Cube) (n : ℕ) : |column c n| ≤ 1 := by
  have h0 : 0 ≤ coord c (2*n) := (c (2*n)).property.1
  have h1 : coord c (2*n) ≤ 1 := (c (2*n)).property.2
  rw [column, abs_le]
  constructor <;> linarith

variable {A : ℕ → Set X} {F : X → Cube → Record} {H b : Record}

theorem LocalPulse.step (hp : LocalPulse A F H) (hF : Stable F) (hb : ∀ n, 0 < b n)
    (n : ℕ) (x : X) (hx : x ∈ A n) (U : Set X) (ho : IsOpen U) (hm : x ∈ U) :
    ∃ (a : ℝ) (y : X), 0 < a ∧ a < b n ∧ y ∈ A (n+1) ∧ y ∈ U ∧
      y ∈ interior (smallRow F H n a) := by
  obtain ⟨p,R,ht,hr,hd,hh⟩ := hp n x hx
  obtain ⟨δ,hδ,h⟩ := strict_estimate hd
  have hs : ∀ᶠ a : ℝ in 𝓝[>] 0, 0 < a ∧ a < b n ∧ a < δ :=
    (show ∀ᶠ a : ℝ in 𝓝[>] 0, 0 < a from self_mem_nhdsWithin).and
      ((eventually_lt_nhds (hb n)).and (eventually_lt_nhds hδ) |>.filter_mono nhdsWithin_le_nhds)
  obtain ⟨a,⟨ha,hb',hδ'⟩,⟨hA,he⟩,hU⟩ := (hs.and (hh.and (ht.eventually (ho.mem_nhds hm)))).exists
  refine ⟨a,p a,ha,hb',hA,hU,mem_interior_iff_mem_nhds.mpr ?_⟩
  filter_upwards [hF n (p a) (a/8) (by positivity)] with y hy
  constructor
  · intro c
    have hz := h a ha hδ' (column c n) 0 (coord_bound _ _) (by norm_num)
    rw [mul_zero,hr,sub_zero,sub_zero,← he] at hz
    have hh' := hz.trans (mul_le_of_le_one_right (by positivity) (coord_bound c n))
    rw [show F y c n - H n - a*column c n = (F y c n - F (p a) c n) +
      (F (p a) c n - H n - a*column c n) by ring]
    exact (abs_add_le _ _).trans ((add_le_add (hy.1 c) hh').trans_eq (by ring))
  · intro c d D hD
    have hz := h a ha hδ' (column c n) (column d n) (coord_bound _ _) (coord_bound _ _)
    rw [← he, ← he] at hz
    have hd' : 0 ≤ D := (abs_nonneg _).trans (hD n)
    have hbound : |column c n - column d n| ≤ D := by
      rw [column,column,sub_sub_sub_cancel_right]
      exact hD (2*n)
    have hh' := hz.trans (mul_le_mul_of_nonneg_left hbound (by positivity))
    rw [show (F y c n - H n - a*column c n) - (F y d n - H n - a*column d n) =
        ((F y c n - F (p a) c n) - (F y d n - F (p a) d n)) +
        (F (p a) c n - F (p a) d n - (a*column c n - a*column d n)) by ring]
    apply (abs_add_le _ _).trans
    exact (add_le_add (hy.2 c d D hD) hh').trans (by nlinarith [mul_nonneg ha.le hd'])

#print axioms strict_estimate
#print axioms coord_bound
#print axioms LocalPulse.step
end Crossing

end
end PulsePart

section StabilityPart

/-!
# Stability from continuous derivatives along label segments

The label and direction spaces carry the product topology. At a fixed row,
joint continuity on the product with the control space gives uniform local
bounds on both the response and its normalized directional derivative.
The mean value theorem then bounds the change of response differences.
-/

open Set Filter Topology Tidal

noncomputable section
namespace Crossing

/-- The compact space of normalized directions of label segments. -/
abbrev SignedCube := ℕ → Icc (-1 : ℝ) 1

/-- The segment from c to d, extended continuously outside the unit interval
by projecting each coordinate back into the unit interval. -/
def labelLine (c d : Cube) (t : ℝ) : Cube := fun j =>
  projIcc 0 1 zero_le_one ((1 - t) * coord c j + t * coord d j)

theorem continuous_labelLine (c d : Cube) : Continuous (labelLine c d) := by
  apply continuous_pi
  intro j
  exact continuous_projIcc.comp
    (((continuous_const.sub continuous_id).mul continuous_const).add
      (continuous_id.mul continuous_const))

theorem coord_labelLine (c d : Cube) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) (j : ℕ) :
    coord (labelLine c d t) j = (1 - t) * coord c j + t * coord d j := by
  have h : (1 - t) * coord c j + t * coord d j ∈ Icc (0 : ℝ) 1 := by
    constructor
    · exact add_nonneg (mul_nonneg (sub_nonneg.mpr ht.2) (c j).property.1)
        (mul_nonneg ht.1 (d j).property.1)
    · apply (add_le_add (mul_le_of_le_one_right (sub_nonneg.mpr ht.2) (c j).property.2)
        (mul_le_of_le_one_right ht.1 (d j).property.2)).trans
      exact (sub_add_cancel 1 t).le
  rw [coord, labelLine, projIcc_of_mem zero_le_one h]

theorem labelLine_zero (c d : Cube) : labelLine c d 0 = c := by
  funext j
  apply Subtype.ext
  change coord (labelLine c d 0) j = coord c j
  rw [coord_labelLine c d (left_mem_Icc.mpr zero_le_one)]
  simp

theorem labelLine_one (c d : Cube) : labelLine c d 1 = d := by
  funext j
  apply Subtype.ext
  change coord (labelLine c d 1) j = coord d j
  rw [coord_labelLine c d (right_mem_Icc.mpr zero_le_one)]
  simp

theorem Close.signed_direction {c d : Cube} {L : ℝ} (hcd : Close c d L) (hL : 0 < L) :
    ∃ v : SignedCube, ∀ j, (v j : ℝ) = (coord d j - coord c j) / L := by
  have h (j : ℕ) : (coord d j - coord c j) / L ∈ Icc (-1 : ℝ) 1 := by
    apply abs_le.mp
    rw [abs_div, abs_of_pos hL, div_le_one hL, abs_sub_comm]
    exact hcd j
  exact ⟨fun j => ⟨_, h j⟩, fun _ => rfl⟩

/-- Continuity gives one neighborhood of x that works for every parameter
in a compact space. -/
theorem uniform_parameter_bound {X K : Type*} [TopologicalSpace X]
    [TopologicalSpace K] [CompactSpace K] {f : X × K → ℝ} (hf : Continuous f)
    (x : X) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ y in 𝓝 x, ∀ p : K, |f (y, p) - f (x, p)| ≤ ε := by
  let M : Set (X × K) := {z | |f z - f (x, z.2)| < ε}
  have ho : IsOpen M := isOpen_lt
    (hf.sub (hf.comp (continuous_const.prodMk continuous_snd))).abs continuous_const
  have hsub : ({x} : Set X) ×ˢ (univ : Set K) ⊆ M := by
    rintro ⟨y, p⟩ ⟨hy, _⟩
    change y = x at hy
    subst y
    change |f (x, p) - f (x, p)| < ε
    rwa [sub_self, abs_zero]
  obtain ⟨V, W, hV, _, hx, hW, hVW⟩ :=
    generalized_tube_lemma isCompact_singleton isCompact_univ ho hsub
  filter_upwards [hV.mem_nhds (hx (mem_singleton _))] with y hy
  intro p
  have h : |f (y, p) - f (x, p)| < ε :=
    hVW (show (y, p) ∈ V ×ˢ W from ⟨hy, hW (mem_univ _)⟩)
  exact h.le

/-- It suffices to have continuous scalar derivatives in normalized label
directions. The derivative identity is used only in the open segment. -/
theorem stable_of_line_derivative {X : Type*} [MetricSpace X]
    {F : X → Cube → Record} (D : ℕ → X → Cube → SignedCube → ℝ)
    (hF : ∀ n, Continuous fun z : X × Cube => F z.1 z.2 n)
    (hD : ∀ n, Continuous fun z : X × Cube × SignedCube => D n z.1 z.2.1 z.2.2)
    (hline : ∀ n x c d (L : ℝ), 0 < L → ∀ v : SignedCube,
      (∀ j, (v j : ℝ) = (coord d j - coord c j) / L) →
      ∀ t ∈ Ioo (0 : ℝ) 1, HasDerivAt (fun a => F x (labelLine c d a) n)
        (L * D n x (labelLine c d t) v) t) :
    Stable F := by
  intro n x ε hε
  filter_upwards [uniform_parameter_bound (hF n) x hε,
    uniform_parameter_bound (hD n) x hε] with y hy hyD
  refine ⟨hy, ?_⟩
  intro c d L hcd
  have hL : 0 ≤ L := (abs_nonneg _).trans (hcd 0)
  rcases hL.eq_or_lt with h | h
  · subst L
    have he : c = d := by
      funext j
      apply Subtype.ext
      exact sub_eq_zero.mp (abs_nonpos_iff.mp (hcd j))
    rw [he, sub_self, abs_zero, mul_zero]
  obtain ⟨v, hv⟩ := hcd.signed_direction h
  let f : ℝ → ℝ := fun t => F y (labelLine c d t) n - F x (labelLine c d t) n
  let g : ℝ → ℝ := fun t =>
    L * D n y (labelLine c d t) v - L * D n x (labelLine c d t) v
  have hf : Continuous f :=
    ((hF n).comp (continuous_const.prodMk (continuous_labelLine c d))).sub
      ((hF n).comp (continuous_const.prodMk (continuous_labelLine c d)))
  have hg : ∀ t ∈ Ioo (0 : ℝ) 1, HasDerivAt f (g t) t :=
    fun t ht => (hline n y c d L h v hv t ht).fun_sub (hline n x c d L h v hv t ht)
  obtain ⟨t, _, ht⟩ := exists_hasDerivAt_eq_slope f g zero_lt_one hf.continuousOn hg
  have hb : |D n y (labelLine c d t) v - D n x (labelLine c d t) v| ≤ ε :=
    hyD (labelLine c d t, v)
  dsimp only [f, g] at ht
  rw [labelLine_one, labelLine_zero, sub_zero, div_one, ← mul_sub] at ht
  rw [abs_sub_comm, ← ht, abs_mul, abs_of_pos h, mul_comm ε]
  exact mul_le_mul_of_nonneg_left hb h.le

#print axioms continuous_labelLine
#print axioms coord_labelLine
#print axioms labelLine_zero
#print axioms labelLine_one
#print axioms Close.signed_direction
#print axioms uniform_parameter_bound
#print axioms stable_of_line_derivative

end Crossing

end
end StabilityPart

section InversePart

/-!
# An exact inverse on the middle half of a Hilbert cube

Coordinate continuity is with respect to the product topology. Uniform
bounds on coordinate differences are used only for contraction estimates.
Nested compact images provide a fixed point without changing topologies.
-/

open Set Filter Topology Function
open Tidal (Record)
noncomputable section
namespace Crossing.Inverse

def T (e : Cube → Record) (c : Cube) (i : ℕ) : ℝ := coord c i + e c i

def inner (y : Cube) (i : ℕ) : ℝ := 1/4 + coord y i / 2

def Halves (g : Cube → Record) : Prop :=
  ∀ c d (D : ℝ), (∀ i, |coord c i - coord d i| ≤ D) →
    ∀ i, |g c i - g d i| ≤ D / 2

variable {e : Cube → Record}

theorem continuous_coord (i : ℕ) : Continuous (fun c => coord c i) :=
  continuous_subtype_val.comp (continuous_apply i)

theorem continuous_T (hc : ∀ i, Continuous (fun c => e c i)) :
    Continuous (T e) :=
  continuous_pi fun i => (continuous_coord i).add (hc i)

theorem continuous_inner : Continuous inner :=
  continuous_pi fun i => continuous_const.add ((continuous_coord i).div_const _)

theorem inner_injective : Injective inner := by
  intro c d h
  funext i
  apply Subtype.ext
  have he : 1/4 + coord c i / 2 = 1/4 + coord d i / 2 := congrFun h i
  change coord c i = coord d i
  linarith

theorem unit_bound (c d : Cube) (i : ℕ) :
    |coord c i - coord d i| ≤ 1 := by
  unfold coord
  have hc := (c i).property
  have hd := (d i).property
  rw [mem_Icc] at hc hd
  rw [abs_le]
  constructor <;> linarith

theorem eq_of_geometric {c d : Cube}
    (hb : ∀ n : ℕ, ∀ i, |coord c i - coord d i| ≤ (1/2 : ℝ)^n) : c = d := by
  have ht := tendsto_pow_atTop_nhds_zero_of_lt_one (r := (1/2 : ℝ))
    (by norm_num) (by norm_num)
  funext i
  apply Subtype.ext
  exact sub_eq_zero.mp (abs_nonpos_iff.mp
    (ge_of_tendsto ht (Eventually.of_forall fun n => hb n i)))

/-- Injectivity uses only the contraction estimate on the perturbation. -/
theorem injective (hl : Halves e) : Injective (T e) := by
  intro c d he
  apply eq_of_geometric
  intro n
  induction n with
  | zero => simpa only [pow_zero] using unit_bound c d
  | succ n ih =>
    intro i
    have h : coord c i + e c i = coord d i + e d i := congrFun he i
    have heq : coord c i - coord d i = e d i - e c i := by linarith
    rw [heq, abs_sub_comm, pow_succ]
    exact (hl c d _ ih i).trans_eq (by ring)

theorem closed_embedding (hc : ∀ i, Continuous (fun c => e c i)) (hl : Halves e) :
    IsClosedEmbedding (T e) :=
  (continuous_T hc).isClosedEmbedding (injective hl)

/-- The ranges of the iterates are nested nonempty compact sets. Their
coordinate diameters shrink geometrically, so their intersection is fixed. -/
theorem fixed_point {f : Cube → Cube} (hc : Continuous f)
    (hl : Halves (coord ∘ f)) : ∃ c, f c = c := by
  have hb (n : ℕ) (c d : Cube) (i : ℕ) :
      |coord (f^[n] c) i - coord (f^[n] d) i| ≤ (1/2 : ℝ)^n := by
    induction n generalizing i with
    | zero => simpa only [iterate_zero_apply, pow_zero] using unit_bound c d i
    | succ n ih =>
      rw [iterate_succ_apply', iterate_succ_apply', pow_succ]
      exact (hl _ _ _ ih i).trans_eq (by ring)
  let K (n : ℕ) := range (f^[n])
  have hn (n : ℕ) : K (n+1) ⊆ K n := by
    rintro _ ⟨a,rfl⟩
    exact ⟨f a, (iterate_succ_apply f n a).symm⟩
  have hk (n : ℕ) : IsCompact (K n) := isCompact_range (hc.iterate n)
  obtain ⟨c,hc'⟩ := IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed
    K hn (fun _ => range_nonempty _) (hk 0) (fun n => (hk n).isClosed)
  refine ⟨c,eq_of_geometric ?_⟩
  intro n i
  obtain ⟨a,ha⟩ := mem_iInter.mp hc' n
  rw [← ha, ← iterate_succ_apply' f n a, iterate_succ_apply]
  exact hb n (f a) a i

/-- At both endpoints of the middle interval the closed bounds suffice. -/
theorem onto_inner (hc : ∀ i, Continuous (fun c => e c i))
    (hb : ∀ c i, |e c i| ≤ 1/4) (hl : Halves e) (y : Cube) :
    ∃ c, T e c = inner y := by
  have hmem (c : Cube) (i : ℕ) : inner y i - e c i ∈ Icc (0:ℝ) 1 := by
    have he := abs_le.mp (hb c i)
    have hy : coord y i ∈ Icc (0:ℝ) 1 := (y i).property
    rw [mem_Icc] at hy
    rw [mem_Icc, inner]
    constructor <;> linarith
  let f : Cube → Cube := fun c i => ⟨inner y i - e c i, hmem c i⟩
  have hfc : Continuous f :=
    continuous_pi fun i => (continuous_const.sub (hc i)).subtype_mk (fun c => hmem c i)
  have hfl : Halves (coord ∘ f) := by
    intro c d D hD i
    change |(inner y i - e c i) - (inner y i - e d i)| ≤ D / 2
    rw [sub_sub_sub_cancel_left, abs_sub_comm]
    exact hl c d D hD i
  obtain ⟨c,hfix⟩ := fixed_point hfc hfl
  refine ⟨c,funext fun i => ?_⟩
  have he : inner y i - e c i = coord c i := congrArg (fun z => coord z i) hfix
  rw [T, ← he, sub_add_cancel]

/-- The inverse on the middle cube is continuous in the product topology. -/
theorem inverse (hc : ∀ i, Continuous (fun c => e c i))
    (hb : ∀ c i, |e c i| ≤ 1/4) (hl : Halves e) :
    ∃ J : Cube → Cube, Continuous J ∧ Injective J ∧
      ∀ y i, T e (J y) i = 1/4 + coord y i / 2 := by
  choose J hJ using onto_inner hc hb hl
  have he : T e ∘ J = inner := funext hJ
  refine ⟨J, ?_, ?_, fun y i => congrFun (hJ y) i⟩
  · rw [(closed_embedding hc hl).isEmbedding.continuous_iff, he]
    exact continuous_inner
  · intro c d h
    apply inner_injective
    rw [← hJ c, ← hJ d, h]

/-- All hypotheses and the reading identity in coordinates. -/
theorem exact_inverse (hc : ∀ i, Continuous (fun c => e c i))
    (hb : ∀ c i, |e c i| ≤ 1/4)
    (hl : ∀ c d (D : ℝ), (∀ i, |coord c i - coord d i| ≤ D) →
      ∀ i, |e c i - e d i| ≤ D / 2) :
    Injective (T e) ∧ ∃ J : Cube → Cube, Continuous J ∧ Injective J ∧
      ∀ y i, coord (J y) i + e (J y) i = 1/4 + coord y i / 2 :=
  ⟨injective hl, inverse hc hb hl⟩

#print axioms continuous_coord
#print axioms continuous_T
#print axioms continuous_inner
#print axioms inner_injective
#print axioms unit_bound
#print axioms eq_of_geometric
#print axioms injective
#print axioms closed_embedding
#print axioms fixed_point
#print axioms onto_inner
#print axioms inverse
#print axioms exact_inverse

end Crossing.Inverse
end

end InversePart

section SparePart

/-!
# Exact readings with independent auxiliary labels

Interleave two Hilbert cubes and perturb only the even output coordinates.
The perturbation may depend on all input coordinates. For every prescribed
sequence of readings, the odd coordinates retain a whole cube of labels.
-/

open Tidal (Record)
noncomputable section
namespace Crossing

private def weave (y : Cube × Cube) : Cube := fun j =>
  if j % 2 = 0 then y.1 (j / 2) else y.2 (j / 2)

private theorem weave_even (y : Cube × Cube) (i : ℕ) :
    weave y (2*i) = y.1 i := by
  rw [weave, ite_eq_left (by omega), show 2*i / 2 = i by omega]

private theorem weave_odd (y : Cube × Cube) (i : ℕ) :
    weave y (2*i+1) = y.2 i := by
  rw [weave, ite_eq_right (by omega), show (2*i+1) / 2 = i by omega]

private theorem weave_continuous : Continuous weave := by
  apply continuous_pi
  intro j
  by_cases hj : j % 2 = 0
  · simp only [weave, ite_eq_left hj]
    exact (continuous_apply (j / 2)).comp continuous_fst
  · simp only [weave, ite_eq_right hj]
    exact (continuous_apply (j / 2)).comp continuous_snd

private theorem weave_injective : Function.Injective weave := by
  intro x y he
  apply Prod.ext
  · funext i
    simpa only [weave_even] using congrFun he (2*i)
  · funext i
    simpa only [weave_odd] using congrFun he (2*i+1)

theorem spare {e : Cube → Record} (hc : ∀ i, Continuous (fun c => e c i))
    (hb : ∀ c i, |e c i| ≤ 1/4) (hl : Inverse.Halves e) :
    ∃ J : Cube × Cube → Cube, Continuous J ∧ Function.Injective J ∧
      ∀ y i, coord (J y) (2*i) + e (J y) i = 1/4 + coord y.1 i / 2 ∧
        coord (J y) (2*i+1) = 1/4 + coord y.2 i / 2 := by
  let g (c : Cube) (j : ℕ) := if j % 2 = 0 then e c (j / 2) else 0
  have hgc (j : ℕ) : Continuous (fun c => g c j) := by
    by_cases hj : j % 2 = 0
    · simpa only [g, ite_eq_left hj] using hc (j / 2)
    · simp only [g, ite_eq_right hj]
      exact continuous_const
  have hgb (c : Cube) (j : ℕ) : |g c j| ≤ 1/4 := by
    unfold g
    split
    · exact hb c (j / 2)
    · norm_num
  have hgl : Inverse.Halves g := by
    intro c d D hD j
    by_cases hj : j % 2 = 0
    · simpa only [g, ite_eq_left hj] using hl c d D hD (j / 2)
    · simp only [g, ite_eq_right hj, sub_self, abs_zero]
      exact div_nonneg ((abs_nonneg _).trans (hD j)) zero_le_two
  obtain ⟨_, K, hKc, hKi, hK⟩ := Inverse.exact_inverse hgc hgb hgl
  refine ⟨K ∘ weave, hKc.comp weave_continuous, hKi.comp weave_injective, ?_⟩
  intro y i
  constructor
  · have h := hK (weave y) (2*i)
    simpa only [g, ite_eq_left (show 2*i % 2 = 0 by omega), show 2*i / 2 = i by omega,
      coord, weave_even, Function.comp_apply] using h
  · have h := hK (weave y) (2*i+1)
    simpa only [g, ite_eq_right (show ¬(2*i+1) % 2 = 0 by omega), add_zero,
      coord, weave_odd, Function.comp_apply] using h

#print axioms weave_even
#print axioms weave_odd
#print axioms weave_continuous
#print axioms weave_injective
#print axioms spare

end Crossing
end

end SparePart

section SelectionPart

/-!
# Simultaneous selection from classes with countable fibres

A family of at most as many rows as labels is well ordered with small
initial segments. Every row contains an injective copy of the label space.
At each step the union of the previously used classes is too small to
cover that row. The proof uses no regularity assumption on the cardinal.
-/

open Cardinal Function Set

namespace Crossing

universe u v

variable {D I : Type u} {K : Type v}

/-- A union of fewer than #D countable classes misses a point of any
injective copy of the uncountable label space D. -/
theorem avoid_countable_classes [Uncountable D]
    (κ : D → K) (hc : ∀ k, {d | κ d = k}.Countable)
    (f : D → D) (hf : Injective f) (g : I → K) (hi : #I < #D) :
    ∃ d : D, ∀ i, κ (f d) ≠ g i := by
  classical
  let S : I → Set D := fun i => {d | κ d = g i}
  have hsmall : #(⋃ i, S i) < #D := by
    calc
      #(⋃ i, S i) ≤ Cardinal.sum (fun i => #(S i)) := mk_iUnion_le_sum_mk
      _ ≤ Cardinal.sum (fun _ : I => ℵ₀) :=
        sum_le_sum _ _ fun i => (hc (g i)).le_aleph0
      _ = #I * ℵ₀ := by simp
      _ < #D := Cardinal.mul_lt_of_lt aleph0_lt_mk.le hi aleph0_lt_mk
  by_contra h
  have hsub : range f ⊆ ⋃ i, S i := by
    rintro _ ⟨d, rfl⟩
    by_contra hm
    exact h ⟨d, fun i he => hm (mem_iUnion_of_mem i he)⟩
  exact hsmall.not_ge ((mk_range_eq f hf).symm.le.trans (mk_le_mk_of_subset hsub))

/-- Choose one point of each row so that all chosen classes are distinct.
The row maps need only be injective individually. -/
theorem select_distinct_classes [Uncountable D]
    (κ : D → K) (hc : ∀ k, {d | κ d = k}.Countable)
    (row : I → D → D) (hinj : ∀ i, Injective (row i)) (hi : #I ≤ #D) :
    ∃ b : I → D, Injective (fun i => κ (row i (b i))) := by
  classical
  obtain ⟨_, _, hord⟩ := exists_ord_eq_type_lt I
  have step (i : I) (prev : ∀ j : I, j < i → D) :
      ∃ d : D, ∀ j (h : j < i), κ (row i d) ≠ κ (row j (prev j h)) := by
    obtain ⟨d, hd⟩ := avoid_countable_classes κ hc (row i) (hinj i)
      (fun j : Iio i => κ (row j.val (prev j.val j.property)))
      ((mk_Iio_lt i hord).trans_le hi)
    exact ⟨d, fun j h => hd ⟨j, h⟩⟩
  let pick (i : I) (prev : ∀ j : I, j < i → D) : D := (step i prev).choose
  let b : I → D := wellFounded_lt.fix (C := fun _ : I => D) pick
  have sep (i j : I) (h : j < i) : κ (row i (b i)) ≠ κ (row j (b j)) := by
    have hb : b i = pick i (fun l _ => b l) :=
      WellFounded.fix_eq (C := fun _ : I => D) wellFounded_lt pick i
    rw [hb]
    exact (step i (fun l _ => b l)).choose_spec j h
  refine ⟨b, ?_⟩
  intro i j he
  rcases lt_trichotomy i j with h | h | h
  · exact (sep j i h he.symm).elim
  · exact h
  · exact (sep i j h he).elim

/-- For each first coordinate choose #D pairwise distinct classes, with
no reuse of a class across different first coordinates. -/
theorem select_injective_pairs [Uncountable D]
    (J : D × D → D) (hJ : Injective J)
    (κ : D → K) (hc : ∀ k, {d | κ d = k}.Countable) :
    ∃ B : D × D → D, Injective (fun p => κ (J (p.1, B p))) := by
  refine select_distinct_classes κ hc (fun p : D × D => fun d => J (p.1, d))
    ?_ (mk_le_of_injective hJ)
  exact fun _ _ _ he => congrArg Prod.snd (hJ he)

/-- The label cube has cardinality continuum. -/
theorem label_cube_cardinality : #(ℕ → Icc (0 : ℝ) 1) = 𝔠 := by
  rw [mk_arrow, mk_Icc_real zero_lt_one, mk_nat, lift_id, lift_id, continuum_power_aleph0]

/-- The simultaneous selection result on the Hilbert cube. -/
theorem select_cube_classes
    (J : (ℕ → Icc (0 : ℝ) 1) × (ℕ → Icc (0 : ℝ) 1) → (ℕ → Icc (0 : ℝ) 1))
    (hJ : Injective J) (κ : (ℕ → Icc (0 : ℝ) 1) → K)
    (hc : ∀ k, {d | κ d = k}.Countable) :
    ∃ B : (ℕ → Icc (0 : ℝ) 1) × (ℕ → Icc (0 : ℝ) 1) → (ℕ → Icc (0 : ℝ) 1),
      Injective (fun p => κ (J (p.1, B p))) := by
  have : Uncountable (ℕ → Icc (0 : ℝ) 1) := aleph0_lt_mk_iff.mp
    (label_cube_cardinality.symm ▸ aleph0_lt_continuum)
  exact select_injective_pairs J hJ κ hc

#print axioms avoid_countable_classes
#print axioms select_distinct_classes
#print axioms select_injective_pairs
#print axioms label_cube_cardinality
#print axioms select_cube_classes

end Crossing

end SelectionPart

section InstallPart

/-!
# Realizing a simultaneous contraction by nested strict tests

One control family and one positive scale sequence are chosen before
the target record or the noise sequence. No quantitative bound for
the norm of a right inverse is used.
-/
open Set Filter Topology Tidal
noncomputable section
namespace Crossing

def error (F : Cube → Record) (H a : Record) (c : Cube) (n : ℕ) :=
  (F c n - H n - a n * column c n) / a n

theorem install {X : Type*} [MetricSpace X] [CompleteSpace X]
    (P : ℕ → Type*) [∀ j, TopologicalSpace (P j)] [∀ j, CompactSpace (P j)]
    (A G : ℕ → Set X) (depth : ∀ j, X → P j → ℝ) (cutoff : ℕ → ℝ)
    (F : X → Cube → Record) (H b : Record)
    (x₀ : X) (hx₀ : x₀ ∈ A 0) (U₀ : Set X) (hU₀ : IsOpen U₀) (hmem : x₀ ∈ U₀)
    (hG : ∀ j, IsOpen (G j))
    (hcenter : ∀ j p, Continuous fun x => depth j x p)
    (hparam : ∀ j x, Continuous (depth j x))
    (hpos : ∀ j x p, 0 < depth j x p) (hlim : Tendsto cutoff atTop (𝓝 0))
    (hperturb : ∀ j n y, y ∈ A (n + 1) → (∀ p, cutoff n < depth j y p) →
      ∀ U : Set X, IsOpen U → y ∈ U → ∃ z ∈ A (n + 1), z ∈ U ∧ z ∈ G j)
    (hc : ∀ n, Continuous (fun z : X × Cube => F z.1 z.2 n))
    (hp : LocalPulse A F H) (hF : Stable F) (hb : ∀ n, 0 < b n) :
    ∃ x ∈ U₀, (∀ j, x ∈ G j) ∧ ∃ a : Record, (∀ n, 0 < a n ∧ a n < b n) ∧
      (∀ n, Continuous fun c => error (F x) H a c n) ∧
      (∀ c n, |error (F x) H a c n| ≤ 1/4) ∧ Inverse.Halves (error (F x) H a) := by
  obtain ⟨x,hx,a,h⟩ := CrossingFits.nested_fits_of_compact_depths P A G depth cutoff
    (fun n t => interior (smallRow F H n t)) b x₀ hx₀ U₀ hU₀ hmem hG hcenter hparam
    hpos hlim (fun _ _ => isOpen_interior) hb (hp.step hF hb) hperturb
  have ha (n : ℕ) := (h n).2.1
  have hs (n : ℕ) : x ∈ smallRow F H n (a n) := interior_subset (h n).2.2.2
  refine ⟨x,hx,fun j => (h j).1,a,fun n => ⟨ha n,(h n).2.2.1⟩,?_,?_,?_⟩
  · intro n
    have hv : Continuous fun c => F x c n :=
      (hc n).comp (continuous_const.prodMk continuous_id)
    have hu : Continuous fun c => column c n :=
      (Inverse.continuous_coord (2*n)).sub continuous_const
    exact ((hv.sub continuous_const).sub (continuous_const.mul hu)).div_const _
  · intro c n
    rw [error,abs_div,abs_of_pos (ha n),div_le_iff₀ (ha n)]
    exact ((hs n).1 c).trans_eq (by ring)
  · intro c d D hD n
    rw [error,error,← sub_div,abs_div,abs_of_pos (ha n),div_le_iff₀ (ha n)]
    exact ((hs n).2 c d D hD).trans_eq (by ring)

#print axioms install
end Crossing

end
end InstallPart

section BoxPart

/-!
# Exact realization with unused coordinates

The first input cube prescribes a normalized record. Every second
input gives a distinct realization of that same record.
-/

open Set Filter Topology Tidal
noncomputable section
namespace Crossing

def Box (F : Cube → Record) (H s : Record) :=
  ∃ J : Cube × Cube → Cube, Continuous J ∧ Function.Injective J ∧
    ∀ y i, F (J y) i = H i + s i * (2 * coord y.1 i - 1)

theorem realize {X : Type*} [MetricSpace X] [CompleteSpace X]
    (P : ℕ → Type*) [∀ j, TopologicalSpace (P j)] [∀ j, CompactSpace (P j)]
    (A G : ℕ → Set X) (depth : ∀ j, X → P j → ℝ) (cutoff : ℕ → ℝ)
    (F : X → Cube → Record) (H b : Record)
    (x₀ : X) (hx₀ : x₀ ∈ A 0) (U₀ : Set X) (hU₀ : IsOpen U₀) (hmem : x₀ ∈ U₀)
    (hG : ∀ j, IsOpen (G j))
    (hcenter : ∀ j p, Continuous fun x => depth j x p)
    (hparam : ∀ j x, Continuous (depth j x))
    (hpos : ∀ j x p, 0 < depth j x p) (hlim : Tendsto cutoff atTop (𝓝 0))
    (hperturb : ∀ j n y, y ∈ A (n + 1) → (∀ p, cutoff n < depth j y p) →
      ∀ U : Set X, IsOpen U → y ∈ U → ∃ z ∈ A (n + 1), z ∈ U ∧ z ∈ G j)
    (hc : ∀ n, Continuous (fun z : X × Cube => F z.1 z.2 n))
    (hp : LocalPulse A F H) (hF : Stable F) (hb : ∀ n, 0 < b n) :
    ∃ x ∈ U₀, (∀ j, x ∈ G j) ∧ ∃ s : Record,
      (∀ n, 0 < s n ∧ s n < b n) ∧ Box (F x) H s := by
  obtain ⟨x,hx,hg,a,ha,hc',hbd,hl⟩ :=
    install P A G depth cutoff F H b x₀ hx₀ U₀ hU₀ hmem hG hcenter hparam hpos hlim
      hperturb hc hp hF hb
  obtain ⟨J,hJ,hi,he⟩ := spare hc' hbd hl
  refine ⟨x,hx,hg,fun n => a n / 4,fun n => ⟨by linarith [(ha n).1],
    by linarith [(ha n).1,(ha n).2]⟩,J,hJ,hi,?_⟩
  intro y i
  have h := (he y i).1
  have han := (ha i).1.ne'
  unfold error column at h
  field_simp at h
  linarith

#print axioms realize
end Crossing

end
end BoxPart

section PolynomialCodePart

/-!
# Encoding a family of readings in the Hilbert cube

Positive coordinate scales preserve equalities of arbitrary continuous
signals. For truncated power series, the first appearance of the next
coefficient has a nonzero multiplier. Induction gives injectivity.
-/

open Set Function Topology
open Tidal (Record)
noncomputable section
namespace Crossing

section Scaling

variable {X : Type*} [TopologicalSpace X] {g : X → Record} {M : Record}

/-- Individual coordinates may have different bounds. -/
theorem scaled_code (hc : ∀ i, Continuous (fun x => g x i))
    (hM : ∀ i, 0 < M i) (hb : ∀ x i, 0 ≤ g x i ∧ g x i ≤ M i) :
    ∃ B : X → Cube, Continuous B ∧ (∀ x y, B x = B y ↔ g x = g y) ∧
      ∀ x i, coord (B x) i = g x i / M i := by
  have hmem (x : X) (i : ℕ) : g x i / M i ∈ Icc (0:ℝ) 1 :=
    ⟨div_nonneg (hb x i).1 (hM i).le, (div_le_one (hM i)).mpr (hb x i).2⟩
  let B : X → Cube := fun x i => ⟨g x i / M i, hmem x i⟩
  refine ⟨B, continuous_pi fun i => ((hc i).div_const _).subtype_mk
    (fun x => hmem x i), ?_, fun _ _ => rfl⟩
  intro x y
  constructor
  · intro h
    funext i
    have he : g x i / M i = g y i / M i := congrArg (fun c => coord c i) h
    exact (div_left_inj' (hM i).ne').mp he
  · intro h
    funext i
    apply Subtype.ext
    change g x i / M i = g y i / M i
    rw [h]

theorem scaled_embedding [CompactSpace X] (hc : ∀ i, Continuous (fun x => g x i))
    (hM : ∀ i, 0 < M i) (hb : ∀ x i, 0 ≤ g x i ∧ g x i ≤ M i)
    (hi : Injective g) :
    ∃ B : X → Cube, IsClosedEmbedding B ∧ ∀ x i, coord (B x) i = g x i / M i := by
  obtain ⟨B,hcB,he,hB⟩ := scaled_code hc hM hb
  exact ⟨B,hcB.isClosedEmbedding (fun x y h => hi ((he x y).mp h)),hB⟩

end Scaling

theorem initial_continuous (x : ℝ) (k : ℕ) :
    Continuous (fun c : Cube => initial c x k) := by
  unfold initial coord
  exact continuous_finsetSum _ fun j _ =>
    (continuous_subtype_val.comp (continuous_apply j)).mul continuous_const

theorem initial_nonneg (c : Cube) {x : ℝ} (hx : 0 ≤ x) (k : ℕ) :
    0 ≤ initial c x k :=
  Finset.sum_nonneg fun j _ => mul_nonneg (c j).property.1 (pow_nonneg hx j)

/-- Row i determines coefficient i once the preceding coefficients agree. -/
theorem triangular_injective {u : Record} (hp : ∀ i, 0 < u i) :
    Injective (fun c : Cube => fun i => initial c (u i) (i+1)) := by
  intro c d he
  have hcoord (i : ℕ) : coord c i = coord d i := by
    induction i using Nat.strong_induction_on with
    | h i ih =>
      have hpref : initial c (u i) i = initial d (u i) i :=
        Finset.sum_congr rfl fun j hj =>
          congrArg (fun z => z * u i ^ j) (ih j (Finset.mem_range.mp hj))
      have hrow : initial c (u i) (i+1) = initial d (u i) (i+1) := congrFun he i
      rw [initial_succ, initial_succ, hpref] at hrow
      exact mul_right_cancel₀ (pow_ne_zero i (hp i).ne') (add_left_cancel hrow)
  exact funext fun i => Subtype.ext (hcoord i)

theorem polynomial_code {u : Record} (hu : Radii u) :
    ∃ B : Cube → Cube, Continuous B ∧ Function.Injective B ∧
      ∀ c i, coord (B c) i = initial c (u i) (i+1) / 2 := by
  have hb (c : Cube) (i : ℕ) :
      0 ≤ initial c (u i) (i+1) ∧ initial c (u i) (i+1) ≤ 2 :=
    ⟨initial_nonneg c (hu.pos i).le _, (le_abs_self _).trans
      (initial_bound c (hu.pos i) (hu.half i) _)⟩
  obtain ⟨B,hB,he⟩ := scaled_embedding
    (g := fun c : Cube => fun i => initial c (u i) (i+1)) (M := fun _ => 2)
    (fun i => initial_continuous (u i) (i+1)) (fun _ => zero_lt_two)
    hb (triangular_injective hu.pos)
  exact ⟨B,hB.continuous,hB.injective,he⟩

#print axioms scaled_code
#print axioms scaled_embedding
#print axioms initial_continuous
#print axioms initial_nonneg
#print axioms triangular_injective
#print axioms polynomial_code

end Crossing
end

end PolynomialCodePart

section ChartPart

/-!
# Exact records and simultaneous selection of distinct equivalence classes

The selection is used only for counting. It carries no regularity assertion.
All embeddings of signal parameters before this selection are continuous.
-/

open Set Function Tidal
noncomputable section
namespace Crossing

variable {F : Cube → Record} {H s r u : Record}

theorem Box.distinct_classes (hb : Box F H s) {K : Type*} (κ : Cube → K)
    (hc : ∀ k, {d | κ d = k}.Countable) :
    ∃ f : Cube × Cube → Cube, Injective (κ ∘ f) ∧
      ∀ y i, F (f y) i = H i + s i * (2 * coord y.1 i - 1) := by
  obtain ⟨J,_,hi,he⟩ := hb
  obtain ⟨B,hB⟩ := select_cube_classes J hi κ hc
  exact ⟨fun y => J (y.1,B y),hB,fun y => he _⟩

/-- Narrow every row of a box independently. -/
theorem Box.narrow (hb : Box F H s) (hr : ∀ i, 0 < r i ∧ r i ≤ s i) :
    Box F H r := by
  let a (i : ℕ) := r i / s i
  have hs (i : ℕ) := (hr i).1.trans_le (hr i).2
  have ha (i : ℕ) : 0 < a i := div_pos (hr i).1 (hs i)
  have ha' (i : ℕ) : a i ≤ 1 := (div_le_one (hs i)).mpr (hr i).2
  have hm (c : Cube) (i : ℕ) : (1-a i)/2 + a i * coord c i ∈ Icc (0:ℝ) 1 := by
    have h₀ : 0 ≤ coord c i := (c i).property.1
    have h₁ : coord c i ≤ 1 := (c i).property.2
    constructor
    · linarith only [ha' i,mul_nonneg (ha i).le h₀]
    · linarith only [ha' i,mul_le_mul_of_nonneg_left h₁ (ha i).le]
  let T (c : Cube) : Cube := fun i => ⟨_,hm c i⟩
  have ht : Continuous T := by
    apply continuous_pi
    intro i
    exact (continuous_const.add (continuous_const.mul (Inverse.continuous_coord i))).subtype_mk
      (fun c => hm c i)
  have hj : Injective T := by
    intro c d h
    funext i
    have e : (1-a i)/2 + a i * coord c i = (1-a i)/2 + a i * coord d i :=
      congrArg (fun w => coord w i) h
    exact Subtype.ext (mul_left_cancel₀ (ha i).ne' (add_left_cancel e))
  obtain ⟨J,hJ,hI,he⟩ := hb
  refine ⟨fun y => J (T y.1,y.2),hJ.comp ((ht.comp continuous_fst).prodMk continuous_snd),?_,?_⟩
  · intro x y e
    have hxy := hI e
    have h2 := congrArg Prod.snd hxy
    exact Prod.ext (hj (congrArg Prod.fst hxy)) h2
  · intro y i
    rw [he]
    change H i + s i * (2*((1-a i)/2 + a i * coord y.1 i)-1) = _
    have hsi := (hs i).ne'
    unfold a
    field_simp
    ring

theorem Box.polynomial (hb : Box F H s) (hu : Radii u) :
    ∃ L : Cube → Cube, Continuous L ∧ Injective L ∧
      ∀ c n, F (L c) n = H n - s n + s n * initial c (u n) (n+1) := by
  obtain ⟨J,hJ,hi,hv⟩ := hb
  obtain ⟨B,hB,hb',he⟩ := polynomial_code hu
  refine ⟨fun c => J (B c,c),hJ.comp (hB.prodMk continuous_id),?_,?_⟩
  · intro c d h
    exact congrArg Prod.snd (hi h)
  · intro c n
    rw [hv]
    change H n + s n * (2 * coord (B c) n - 1) = _
    rw [he]
    ring

theorem Box.encode (hb : Box F H s) (hu : Radii u) (hs : ∀ n, 0 < s n) :
    ∃ L : Cube → Cube, Continuous L ∧ Injective L ∧
      Encodes (F ∘ L) (fun n => H n - s n) s u ∧
      (∀ c n, F (L c) n = H n - s n + s n * initial c (u n) (n+1)) := by
  obtain ⟨L,hL,hi,he⟩ := hb.polynomial hu
  refine ⟨L,hL,hi,?_,he⟩
  intro c i
  have hp := (hs i).ne'
  rw [normed,Function.comp_apply,he,add_sub_cancel_left,mul_div_cancel_left₀ _ hp,sub_self,abs_zero]
  exact pow_nonneg (hu.pos i).le _

#print axioms Box.distinct_classes
#print axioms Box.narrow
#print axioms Box.polynomial
#print axioms Box.encode
end Crossing

end
end ChartPart

section TransferPart

/-!
# Transporting a compact signal family into a box of readings

Each coordinate of a continuous signal on a compact parameter space
has a finite bound. The resulting scales and parameter embedding are
chosen independently of the amplitude and the error law. A single
invertible change of record works at every parameter and every error.
-/

open Set Function MeasureTheory Topology
open Tidal (Record Variances)
noncomputable section
namespace Crossing

variable {X : Type*} {F : Cube → Record} {H s k : Record} {g : X → Record}

section Compact
variable [TopologicalSpace X] [CompactSpace X]

theorem coordinate_bounds (hg : Continuous g) :
    ∃ B : Record, (∀ i, 0 < B i) ∧ ∀ x i, |g x i| ≤ B i := by
  have h (i : ℕ) : ∃ b : ℝ, 0 < b ∧ ∀ x, |g x i| ≤ b := by
    have hc : Continuous (fun x => |g x i|) := ((continuous_apply i).comp hg).abs
    obtain ⟨b,hb⟩ := (isCompact_range hc).bddAbove
    exact ⟨max b 1, zero_lt_one.trans_le (le_max_right _ _),
      fun x => (hb (mem_range_self x)).trans (le_max_left _ _)⟩
  choose B hp hb using h
  exact ⟨B,hp,fun x i => hb i x⟩

/-- The unused cube variable remains available even after the encoding. -/
theorem Box.compact_signal_spare (hb : Box F H s) (hs : ∀ i, 0 < s i)
    (hg : Continuous g) (hi : Injective g) :
    ∃ L : X × Cube → Cube, Continuous L ∧ Injective L ∧
      ∃ k : Record, (∀ i, 0 < k i) ∧
        ∀ y i, F (L y) i = H i + k i * g y.1 i := by
  obtain ⟨B,hp,hbd⟩ := coordinate_bounds hg
  let a (x : X) (i : ℕ) := g x i + B i
  have hac (i : ℕ) : Continuous (fun x => a x i) :=
    ((continuous_apply i).comp hg).add continuous_const
  have ha (x : X) (i : ℕ) : 0 ≤ a x i ∧ a x i ≤ 2 * B i := by
    have hz := abs_le.mp (hbd x i)
    unfold a
    constructor <;> linarith
  have hai : Injective a := by
    intro x y he
    exact hi (funext fun i => add_right_cancel (congrFun he i))
  obtain ⟨P,hP,he⟩ := scaled_embedding (g := a) (M := fun i => 2 * B i)
    hac (fun i => mul_pos zero_lt_two (hp i)) ha hai
  obtain ⟨J,hJ,hI,hread⟩ := hb
  refine ⟨fun y => J (P y.1,y.2),
    hJ.comp ((hP.continuous.comp continuous_fst).prodMk continuous_snd),
    ?_, fun i => s i / B i, fun i => div_pos (hs i) (hp i), ?_⟩
  · intro x y hxy
    have h := hI hxy
    have h2 := congrArg Prod.snd h
    exact Prod.ext (hP.injective (congrArg Prod.fst h)) h2
  · intro y i
    rw [hread]
    change H i + s i * (2 * coord (P y.1) i - 1) = _
    rw [he]
    unfold a
    have hbi := (hp i).ne'
    field_simp
    ring

/-- Every continuous injective compact family is realized after a positive
scale in each row. The baseline is the original center of the box. -/
theorem Box.compact_signal (hb : Box F H s) (hs : ∀ i, 0 < s i)
    (hg : Continuous g) (hi : Injective g) :
    ∃ L : X → Cube, Continuous L ∧ Injective L ∧
      ∃ k : Record, (∀ i, 0 < k i) ∧ ∀ x i, F (L x) i = H i + k i * g x i := by
  obtain ⟨J,hJ,hI,k,hk,he⟩ := hb.compact_signal_spare hs hg hi
  let c : Cube := fun _ => ⟨0, le_rfl, zero_le_one⟩
  exact ⟨fun x => J (x,c), hJ.comp (continuous_id.prodMk continuous_const),
    fun _ _ h => congrArg Prod.fst (hI h), k, hk, fun x i => he (x,c) i⟩

end Compact

namespace Transfer

/-- Coordinatewise affine transformations are homeomorphisms for the
product topology even when the scale tends to zero. -/
def affine (H r : Record) (hr : ∀ i, 0 < r i) : Record ≃ₜ Record where
  toFun y i := H i + r i * y i
  invFun y i := (y i - H i) / r i
  left_inv y := funext fun i => by
    change (H i + r i * y i - H i) / r i = y i
    rw [add_sub_cancel_left, mul_div_cancel_left₀ _ (hr i).ne']
  right_inv y := funext fun i => by
    change H i + r i * ((y i - H i) / r i) = y i
    rw [mul_div_cancel₀ _ (hr i).ne']
    ring
  continuous_toFun := continuous_pi fun i =>
    continuous_const.add (continuous_const.mul (continuous_apply i))
  continuous_invFun := continuous_pi fun i =>
    ((continuous_apply i).sub continuous_const).div_const _

def raw (f k : Record) (A : ℝ) (z : Record) (i : ℕ) : ℝ :=
  f i + k i / A * z i

def standard (g : Record) (A : ℝ) (z : Record) (i : ℕ) : ℝ :=
  A * g i + z i

variable {A : ℝ} {f : X → Record} {T : Type*} [MeasurableSpace T]

theorem recode (he : ∀ x i, f x i = H i + k i * g x i)
    (hk : ∀ i, 0 < k i) (hA : 0 < A) (x : X) (z : Record) :
    affine H (fun i => k i / A) (fun i => div_pos (hk i) hA) (standard (g x) A z) =
      raw (f x) k A z := by
  funext i
  change H i + k i / A * (A * g x i + z i) = f x i + k i / A * z i
  rw [he, mul_add, ← mul_assoc, div_mul_cancel₀ _ hA.ne', add_assoc]

def Ordinary (μ : Measure Record) (Y : X → Record → Record) (h : X → T) : Prop :=
  ∃ D : Record → T, Measurable D ∧ ∀ x, ∀ᵐ z ∂μ, D (Y x z) = h x

def Simultaneous (μ : Measure Record) (Y : X → Record → Record) (h : X → T) : Prop :=
  ∃ D : Record → T, Measurable D ∧ ∀ᵐ z ∂μ, ∀ x, D (Y x z) = h x

/-- A separate conull event for each parameter is preserved in both directions. -/
theorem ordinary_iff (he : ∀ x i, f x i = H i + k i * g x i)
    (hk : ∀ i, 0 < k i) (hA : 0 < A) (μ : Measure Record) (h : X → T) :
    Ordinary μ (fun x => raw (f x) k A) h ↔
      Ordinary μ (fun x => standard (g x) A) h := by
  let E := affine H (fun i => k i / A) (fun i => div_pos (hk i) hA)
  have eq (x : X) (z : Record) : E (standard (g x) A z) = raw (f x) k A z :=
    recode he hk hA x z
  constructor
  · rintro ⟨D,hD,hd⟩
    refine ⟨D ∘ E,hD.comp E.measurable,fun x => ?_⟩
    filter_upwards [hd x] with z hz
    exact (congrArg D (eq x z)).trans hz
  · rintro ⟨D,hD,hd⟩
    refine ⟨D ∘ E.symm,hD.comp E.symm.measurable,fun x => ?_⟩
    filter_upwards [hd x] with z hz
    rw [comp_apply, ← eq, E.symm_apply_apply]
    exact hz

/-- The same conull set of errors can be retained under the recoding. -/
theorem simultaneous_iff (he : ∀ x i, f x i = H i + k i * g x i)
    (hk : ∀ i, 0 < k i) (hA : 0 < A) (μ : Measure Record) (h : X → T) :
    Simultaneous μ (fun x => raw (f x) k A) h ↔
      Simultaneous μ (fun x => standard (g x) A) h := by
  let E := affine H (fun i => k i / A) (fun i => div_pos (hk i) hA)
  have eq (x : X) (z : Record) : E (standard (g x) A z) = raw (f x) k A z :=
    recode he hk hA x z
  constructor
  · rintro ⟨D,hD,hd⟩
    refine ⟨D ∘ E,hD.comp E.measurable,?_⟩
    filter_upwards [hd] with z hz
    exact fun x => (congrArg D (eq x z)).trans (hz x)
  · rintro ⟨D,hD,hd⟩
    refine ⟨D ∘ E.symm,hD.comp E.symm.measurable,?_⟩
    filter_upwards [hd] with z hz
    intro x
    rw [comp_apply, ← eq, E.symm_apply_apply]
    exact hz x

theorem raw_embedding (hk : ∀ i, 0 < k i) (hA : 0 < A) (a : Record) :
    MeasurableEmbedding (raw a k A) :=
  (affine a (fun i => k i / A) (fun i => div_pos (hk i) hA)).toMeasurableEquiv.measurableEmbedding

theorem standard_embedding (a : Record) (A : ℝ) :
    MeasurableEmbedding (standard a A) := by
  let E := affine (fun i => A * a i) (fun _ => 1) (fun _ => zero_lt_one)
  have he : standard a A = E := by
    funext z i
    change A * a i + z i = A * a i + 1 * z i
    rw [one_mul]
  rw [he]
  exact E.toMeasurableEquiv.measurableEmbedding

theorem law_ordinary (μ : Measure Record) {Y : X → Record → Record}
    (hm : ∀ x, MeasurableEmbedding (Y x)) (h : X → T) :
    Recoverable.exactFor (fun x => μ.map (Y x)) h ↔ Ordinary μ Y h := by
  constructor
  · rintro ⟨D,hD,hd⟩
    exact ⟨D,hD,fun x => (hm x).ae_map_iff.mp (hd x)⟩
  · rintro ⟨D,hD,hd⟩
    exact ⟨D,hD,fun x => (hm x).ae_map_iff.mpr (hd x)⟩

theorem law_iff (he : ∀ x i, f x i = H i + k i * g x i)
    (hk : ∀ i, 0 < k i) (hA : 0 < A) (μ : Measure Record) (h : X → T) :
    Recoverable.exactFor (fun x => μ.map (raw (f x) k A)) h ↔
      Recoverable.exactFor (fun x => μ.map (standard (g x) A)) h := by
  rw [law_ordinary μ (Y := fun x => raw (f x) k A) (fun x => raw_embedding hk hA _) h,
    law_ordinary μ (Y := fun x => standard (g x) A) (fun x => standard_embedding _ _) h]
  exact ordinary_iff he hk hA μ h

section Gaussian
open ProbabilityTheory

/-- Raw variances when the errors in the standard record have unit variance. -/
def variances (k : Record) (A : ℝ) : Variances :=
  fun i => ⟨(k i / A)^2, sq_nonneg _⟩

theorem variances_pos (hk : ∀ i, 0 < k i) (hA : 0 < A) (i : ℕ) :
    variances k A i ≠ 0 := by
  apply NNReal.coe_ne_zero.mp
  exact (sq_pos_of_pos (div_pos (hk i) hA)).ne'

def scaleNoise (k : Record) (A : ℝ) (z : Record) (i : ℕ) := k i / A * z i

theorem scale_embedding (hk : ∀ i, 0 < k i) (hA : 0 < A) :
    MeasurableEmbedding (scaleNoise k A) := by
  have he : scaleNoise k A = raw (fun _ => 0) k A := by
    funext z i
    rw [raw,zero_add,scaleNoise]
  rw [he]
  exact raw_embedding hk hA _

theorem scale_law (k : Record) (A : ℝ) :
    (GaussianNoise.centered (fun _ => 1)).map (scaleNoise k A) =
      GaussianNoise.centered (variances k A) := by
  unfold GaussianNoise.centered scaleNoise
  rw [Measure.infinitePi_map_pi _ (f := fun i (z : ℝ) => k i / A * z)
    (fun _ => measurable_const.mul measurable_id)]
  simp only [gaussianReal_map_const_mul, mul_zero, mul_one, variances]
  rfl

theorem raw_law (a k : Record) (A : ℝ) :
    (GaussianNoise.centered (fun _ => 1)).map (raw a k A) =
      Tidal.law (variances k A) a := by
  have hm : Measurable (fun z : Record => fun i => a i + z i) :=
    Measurable.of_eval fun i => measurable_const.add (measurable_pi_apply i)
  have hn : Measurable (scaleNoise k A) :=
    Measurable.of_eval fun i => measurable_const.mul (measurable_pi_apply i)
  rw [Tidal.law, ← GaussianNoise.shift, ← scale_law, Measure.map_map hm hn]
  rfl

theorem gaussian_ordinary_iff (he : ∀ x i, f x i = H i + k i * g x i)
    (hk : ∀ i, 0 < k i) (hA : 0 < A) (h : X → T) :
    Recoverable.exactFor (fun x => Tidal.law (variances k A) (f x)) h ↔
      Ordinary (GaussianNoise.centered (fun _ => 1)) (fun x => standard (g x) A) h := by
  have hraw : (fun x => Tidal.law (variances k A) (f x)) =
      (fun x => (GaussianNoise.centered (fun _ => 1)).map (raw (f x) k A)) :=
    funext fun x => (raw_law (f x) k A).symm
  rw [hraw, law_ordinary _ (Y := fun x => raw (f x) k A) (fun x => raw_embedding hk hA _) h]
  exact ordinary_iff he hk hA _ h

/-- The full-measure set in the raw experiment is a set of actual
additive errors with the prescribed variances. -/
theorem gaussian_simultaneous_iff (he : ∀ x i, f x i = H i + k i * g x i)
    (hk : ∀ i, 0 < k i) (hA : 0 < A) (h : X → T) :
    Simultaneous (GaussianNoise.centered (variances k A))
      (fun x z i => f x i + z i) h ↔
    Simultaneous (GaussianNoise.centered (fun _ => 1)) (fun x => standard (g x) A) h := by
  rw [← simultaneous_iff he hk hA, ← scale_law]
  constructor
  · rintro ⟨D,hD,hd⟩
    exact ⟨D,hD,(scale_embedding hk hA).ae_map_iff.mp hd⟩
  · rintro ⟨D,hD,hd⟩
    exact ⟨D,hD,(scale_embedding hk hA).ae_map_iff.mpr hd⟩

#print axioms variances_pos
#print axioms scale_embedding
#print axioms scale_law
#print axioms raw_law
#print axioms gaussian_ordinary_iff
#print axioms gaussian_simultaneous_iff
end Gaussian

#print axioms affine
#print axioms recode
#print axioms ordinary_iff
#print axioms simultaneous_iff
#print axioms raw_embedding
#print axioms standard_embedding
#print axioms law_ordinary
#print axioms law_iff
end Transfer

#print axioms coordinate_bounds
#print axioms Box.compact_signal_spare
#print axioms Box.compact_signal

end Crossing
end

end TransferPart
