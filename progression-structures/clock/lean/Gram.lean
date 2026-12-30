import Mathlib.Tactic
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Real.Sqrt

/-! Weighted Hilbert--Schmidt testing for two families of vectors in Spread.
An array on I × J represents the entries of a rectangular matrix.
Conjugation is in the second slot of the pairing. -/

namespace CrossGram
open Finset
open scoped ComplexConjugate
noncomputable section

variable {I J K : Type*} [Fintype I] [Fintype J] [Fintype K]

def pair (x y : I → ℂ) : ℂ := ∑ a, x a * conj (y a)

def mass (x : I → ℂ) : ℝ := ∑ a, ‖x a‖ ^ 2

def outer (x : I → ℂ) (y : J → ℂ) : I × J → ℂ :=
  fun p => x p.1 * conj (y p.2)

def test (c : K → ℂ) (x : K → I → ℂ) (y : K → J → ℂ) : I × J → ℂ :=
  fun p => ∑ k, c k * outer (x k) (y k) p

def overlap (w : K → ℝ) (x : K → I → ℂ) : ℝ :=
  ∑ p : K × K, w p.1 * w p.2 * ‖pair (x p.1) (x p.2)‖ ^ 2

theorem mass_pos (x : I → ℂ) : 0 ≤ mass x := by
  unfold mass
  exact sum_nonneg fun _ _ => sq_nonneg _

theorem self_pair (x : I → ℂ) : pair x x = (mass x : ℂ) := by
  simp only [pair,mass,Complex.ofReal_sum,Complex.ofReal_pow,Complex.mul_conj']

theorem pair_bound (x y : I → ℂ) :
    ‖pair x y‖ ≤ Real.sqrt (mass x) * Real.sqrt (mass y) := by
  unfold pair
  apply le_trans (norm_sum_le _ _)
  simp only [norm_mul, Complex.norm_conj]
  exact Real.sum_mul_le_sqrt_mul_sqrt univ (fun i => ‖x i‖) (fun i => ‖y i‖)

theorem outer_pair (x u : I → ℂ) (y v : J → ℂ) :
    pair (outer x y) (outer u v) = pair x u * conj (pair y v) := by
  unfold pair outer
  rw [Fintype.sum_prod_type, map_sum, sum_mul]
  apply sum_congr rfl
  intro a _
  rw [mul_sum]
  apply sum_congr rfl
  intro b _
  simp only [map_mul, starRingEnd_self_apply]
  ring

theorem test_left (c : K → ℂ) (x : K → I → ℂ) (y : K → J → ℂ) (B : I × J → ℂ) :
    pair (test c x y) B = ∑ i, c i * pair (outer (x i) (y i)) B := by
  unfold pair test
  simp only [sum_mul, mul_sum,mul_assoc]
  exact sum_comm

theorem test_right (c : K → ℂ) (x : K → I → ℂ) (y : K → J → ℂ) (B : I × J → ℂ) :
    pair B (test c x y) = ∑ i, conj (c i) * pair B (outer (x i) (y i)) := by
  unfold pair test
  simp only [map_sum,map_mul,mul_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro i _
  apply sum_congr rfl
  intro p _
  ring

/-- The squared Hilbert--Schmidt norm as a sum of products of Gram entries. -/
theorem expansion (c : K → ℂ) (x : K → I → ℂ) (y : K → J → ℂ) :
    (mass (test c x y) : ℂ) = ∑ p : K × K,
     c p.1 * conj (c p.2) * pair (x p.1) (x p.2) * conj (pair (y p.1) (y p.2)) := by
  rw [←self_pair, test_left,Fintype.sum_prod_type]
  apply sum_congr rfl
  intro i _
  rw [test_right,mul_sum]
  apply sum_congr rfl
  intro j _
  rw [outer_pair]
  ring

theorem weighted_sum {P : Type*} [Fintype P]
    (f g u : P → ℝ) (hu : ∀ i, 0 ≤ u i) :
    ∑ i, u i * f i * g i ≤ Real.sqrt (∑ i, u i * f i^2) *
                              Real.sqrt (∑ i, u i * g i^2) := by
  have h := Real.sum_mul_le_sqrt_mul_sqrt univ
    (fun i => Real.sqrt (u i) * f i) (fun i => Real.sqrt (u i) * g i)
  simp only [mul_pow,Real.sq_sqrt (hu _)] at h
  apply le_trans _ h
  apply sum_le_sum
  intro i _
  exact le_of_eq (by rw [show Real.sqrt (u i) * f i * (Real.sqrt (u i) * g i) =
       Real.sqrt (u i)^2 * f i * g i by ring, Real.sq_sqrt (hu i)])

/-- Arbitrary complex coefficients, each dominated by its own weight. -/
theorem gram_bound (c : K → ℂ) (w : K → ℝ)
    (x : K → I → ℂ) (y : K → J → ℂ) (hc : ∀ i, ‖c i‖ ≤ w i) :
    mass (test c x y) ≤ Real.sqrt (overlap w x) * Real.sqrt (overlap w y) := by
  have hw (i : K) : 0 ≤ w i := (norm_nonneg _).trans (hc i)
  have e : mass (test c x y) = ‖(mass (test c x y) : ℂ)‖ := by
    rw [Complex.norm_real,Real.norm_of_nonneg (mass_pos _)]
  rw [e,expansion]
  apply le_trans (norm_sum_le _ _)
  refine le_trans ?_ (weighted_sum (fun p : K × K => ‖pair (x p.1) (x p.2)‖)
      (fun p => ‖pair (y p.1) (y p.2)‖) (fun p => w p.1 * w p.2)
      (fun p => mul_nonneg (hw p.1) (hw p.2)))
  apply sum_le_sum
  intro p _
  simp only [norm_mul,Complex.norm_conj]
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (mul_le_mul (hc p.1) (hc p.2) (norm_nonneg _) (hw _)) (norm_nonneg _)) (norm_nonneg _)


/-- Choose phases simultaneously. No measurability assumption is needed on this finite set. -/
theorem phase_test (w : K → ℝ) (hw : ∀ i, 0 ≤ w i)
    (x : K → I → ℂ) (y : K → J → ℂ) (B : I × J → ℂ) :
    ∃ c : K → ℂ, (∀ i, ‖c i‖ ≤ w i) ∧
      ‖pair (test c x y) B‖ = ∑ i, w i * ‖pair (outer (x i) (y i)) B‖ := by
  choose z hz ze using fun i => Complex.exists_norm_eq_mul_self (pair (outer (x i) (y i)) B)
  refine ⟨fun i => (w i : ℂ) * z i, ?_, ?_⟩
  · intro i
    rw [norm_mul,Complex.norm_real, Real.norm_of_nonneg (hw i), hz i, mul_one]
  · have e : pair (test (fun i => (w i : ℂ) * z i) x y) B =
        ((∑ i, w i * ‖pair (outer (x i) (y i)) B‖ : ℝ) : ℂ) := by
      rw [test_left,Complex.ofReal_sum]
      apply sum_congr rfl
      intro i _
      rw [Complex.ofReal_mul, ze i,mul_assoc]
    rw [e,Complex.norm_real,Real.norm_of_nonneg
      (sum_nonneg fun i _ => mul_nonneg (hw i) (norm_nonneg _))]

/-- Testing all pairs against a common matrix. The right side uses only
the two families of squared Gram overlaps and the matrix's squared norm. -/
theorem common_matrix (w : K → ℝ) (hw : ∀ i, 0 ≤ w i)
    (x : K → I → ℂ) (y : K → J → ℂ) (B : I × J → ℂ) :
    ∑ i, w i * ‖pair (outer (x i) (y i)) B‖ ≤
      Real.sqrt (Real.sqrt (overlap w x) * Real.sqrt (overlap w y)) *
        Real.sqrt (mass B) := by
  obtain ⟨c,hc,he⟩ := phase_test w hw x y B
  rw [← he]
  exact (pair_bound _ _).trans (mul_le_mul_of_nonneg_right
    (Real.sqrt_le_sqrt (gram_bound c w x y hc)) (Real.sqrt_nonneg _))

/-- A common upper estimate may be substituted before taking roots. -/
theorem common_bound (w : K → ℝ) (hw : ∀ i, 0 ≤ w i)
    (x : K → I → ℂ) (y : K → J → ℂ) (B : I × J → ℂ)
    {E A : ℝ} (hE : 0 ≤ E) (hx : overlap w x ≤ E) (hy : overlap w y ≤ E)
    (hB : mass B ≤ A) :
    ∑ i, w i * ‖pair (outer (x i) (y i)) B‖ ≤ Real.sqrt E * Real.sqrt A := by
  refine (common_matrix w hw x y B).trans ?_
  have t : Real.sqrt (overlap w x) * Real.sqrt (overlap w y) ≤ E := by
    simpa only [Real.mul_self_sqrt hE] using
      mul_le_mul (Real.sqrt_le_sqrt hx) (Real.sqrt_le_sqrt hy) (Real.sqrt_nonneg _)
        (Real.sqrt_nonneg _)
  exact mul_le_mul (Real.sqrt_le_sqrt t) (Real.sqrt_le_sqrt hB) (Real.sqrt_nonneg _)
    (Real.sqrt_nonneg _)

#print axioms mass_pos
#print axioms self_pair
#print axioms pair_bound
#print axioms outer_pair
#print axioms test_left
#print axioms test_right
#print axioms expansion
#print axioms weighted_sum
#print axioms gram_bound
#print axioms phase_test
#print axioms common_matrix
#print axioms common_bound
end
end CrossGram
