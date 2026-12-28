import Mathlib.Tactic
import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-!
The last rank obstruction in Critical.tex.
A cyclic group acts on the rational function field, and the column at j
is the translate of the column at zero. The degree of the conditional
density enters only through the number of column coordinates.
-/
namespace Critical
open Finset MeasureTheory

/-- A dependence can be chosen with its zeroth coefficient nonzero.
Use the automorphism taking a nonzero coefficient to the zeroth position. -/
theorem cyclic {K J I : Type*} [Field K] [AddGroup J] [Fintype J] [Fintype I]
    (W : J → I → K) (σ : J → K ≃+* K)
    (hσ : ∀ a j i, σ a (W j i) = W (a+j) i)
    (hsize : Fintype.card I < Fintype.card J) :
    ∃ c : J → K, c 0 ≠ 0 ∧ ∀ i, ∑ j, c j * W j i = 0 := by
  classical
  have hd : ¬ LinearIndependent K W := by
    intro hi
    have bound := hi.fintype_card_le_finrank
    rw [Module.finrank_pi] at bound
    exact (not_lt_of_ge bound) hsize
  rw [Fintype.linearIndependent_iff] at hd
  push Not at hd
  obtain ⟨a,ha,j,hj⟩ := hd
  let e := Equiv.addLeft (-j)
  refine ⟨fun t => σ (-j) (a (e.symm t)), ?_, ?_⟩
  · change σ (-j) (a (- -j + 0)) ≠ 0
    simpa using hj
  intro i
  have h := congrArg (fun f : I → K => f i) ha
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at h
  have h' := congrArg (σ (-j)) h
  rw [map_sum, map_zero] at h'
  refine Eq.trans (Fintype.sum_equiv e.symm _ _ ?_) h'
  intro t
  rw [map_mul, hσ]
  have he : -j + e.symm t = t := e.apply_symm_apply t
  rw [he]

/-- Evaluation after clearing denominators. A nonzero zeroth value
cannot be isolated by a single linear functional. -/
theorem no_isolation {K J I : Type*} [Field K] [Zero J] [Fintype J]
    (W : J → I → K) (c : J → K) (hc : c 0 ≠ 0)
    (hd : ∀ i, ∑ j, c j * W j i = 0)
    (φ : (I → K) →ₗ[K] K)
    (hz : ∀ j, j ≠ 0 → φ (W j) = 0) : φ (W 0) = 0 := by
  classical
  have hv : ∑ j, c j • W j = 0 := by
    ext i
    simpa only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] using hd i
  have he := congrArg φ hv
  rw [map_sum,map_zero] at he
  rw [sum_eq_single 0] at he
  · rw [map_smul, smul_eq_mul] at he
    exact (mul_eq_zero.mp he).resolve_left hc
  · intro j _ hj
    rw [map_smul,hz _ hj,smul_zero]
  · simp

/-- The mass of any other branch of a coalescing finite-to-one map
vanishes if the starting and final atom masses have equal expectations. -/
theorem no_coalescence {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (start finish other : Ω → ℝ)
    (hs : Integrable start μ) (hf : Integrable finish μ)
    (eq : (∫ z, finish z ∂μ) = ∫ z, start z ∂μ)
    (pos : ∀ᵐ z ∂μ, 0 ≤ other z)
    (mono : ∀ᵐ z ∂μ, start z + other z ≤ finish z) :
    ∀ᵐ z ∂μ, other z = 0 := by
  have hp : 0 ≤ᵐ[μ] finish - start := by
    filter_upwards [mono,pos] with z h1 h2
    change 0 ≤ finish z - start z
    linarith
  have hi : (∫ z, (finish-start) z ∂μ) = 0 := by
    simp only [Pi.sub_apply, integral_sub hf hs, eq, sub_self]
  have h := (integral_eq_zero_iff_of_nonneg_ae hp (hf.sub hs)).mp hi
  filter_upwards [h,mono,pos] with z hz h1 h2
  change finish z - start z = 0 at hz
  linarith

/-- The mark count behind the large-interval estimate, for arbitrary
positive interval weights, before integration in the horizontal variable. -/
theorem marks {I : Type*} (s : Finset I) (a : I → ℝ) (δ : ℝ)
    (ha : ∀ i ∈ s, 0 ≤ a i) :
    let T := s.filter (fun i => δ ≤ a i)
    T.card * δ ≤ ∑ i ∈ s, a i := by
  classical
  let T := s.filter (fun i => δ ≤ a i)
  calc
    (T.card : ℝ) * δ = ∑ _i ∈ T, δ := by simp
    _ ≤ ∑ i ∈ T, a i := sum_le_sum (fun i hi => (mem_filter.mp hi).2)
    _ ≤ _ := sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun i hi _ => ha i hi)

end Critical

#print axioms Critical.cyclic
#print axioms Critical.no_isolation
#print axioms Critical.no_coalescence
#print axioms Critical.marks
