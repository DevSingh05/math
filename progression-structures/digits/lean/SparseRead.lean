import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Tactic

/-! Finite estimates in the sparse observation argument. -/
namespace SparseRead
open Finset Real

/-- Summing the two-copy error using pairwise orthogonality. -/
theorem affine_cost {ι Ω : Type*} (I : Finset ι) (A : Finset Ω)
    (z : ι → Ω → ℝ) (c : ι → ℝ) (v : ℝ)
    (hoff : ∀ i ∈ I, ∀ j ∈ I, j ≠ i → ∑ a ∈ A, z i a * z j a = 0)
    (hdiag : ∀ i ∈ I, ∑ a ∈ A, z i a ^ 2 ≤ v) :
    ∑ a ∈ A, (∑ i ∈ I, c i * z i a)^2 ≤ v * ∑ i ∈ I, c i ^ 2 := by
  classical
  calc
    _ = ∑ i ∈ I, ∑ j ∈ I, c i * c j * ∑ a ∈ A, z i a * z j a := by
      simp only [sq, sum_mul_sum]
      rw [sum_comm]
      refine sum_congr rfl fun i hi => ?_
      rw [sum_comm]
      refine sum_congr rfl fun j hj => ?_
      rw [mul_sum]
      exact sum_congr rfl fun _ _ => by ring
    _ ≤ _ := by
      rw [mul_sum]
      refine sum_le_sum fun i hi => ?_
      rw [sum_eq_single_of_mem i hi]
      · have h := mul_le_mul_of_nonneg_left (hdiag i hi) (sq_nonneg (c i))
        simpa only [sq,mul_comm v] using h
      · intro j hj hne
        rw [hoff i hi j hj hne, mul_zero]

/-- A convex combination on the same Euclidean sphere cannot move. -/
theorem sphere {ι κ : Type*} (I : Finset ι) (K : Finset κ)
    (a : ι → ℝ) (x : ι → κ → ℝ) (y : κ → ℝ)
    (ha : ∀ i ∈ I, 0 < a i)
    (hs : ∀ i ∈ I, ∑ k ∈ K, x i k ^ 2 = ∑ k ∈ K, y k ^ 2)
    (hc : ∀ k ∈ K, ∑ i ∈ I, a i * x i k = (∑ i ∈ I, a i) * y k) :
    ∀ i ∈ I, ∀ k ∈ K, x i k = y k := by
  have zero : ∑ i ∈ I, ∑ k ∈ K, a i * (x i k - y k)^2 = 0 := by
    calc
      _ = ∑ i ∈ I, (a i * (∑ k ∈ K, x i k ^ 2) +
           a i * (∑ k ∈ K, y k ^ 2) - ∑ k ∈ K, a i * x i k * (2*y k)) := by
        refine sum_congr rfl fun i hi => ?_
        rw [mul_sum,mul_sum,← sum_add_distrib,← sum_sub_distrib]
        exact sum_congr rfl fun _ _ => by ring
      _ = 0 := by
        rw [sum_sub_distrib, sum_congr (s₂:=I) (g:=fun i => a i * (∑ k ∈ K, y k ^ 2) +
          a i * (∑ k ∈ K, y k ^ 2)) rfl (fun i hi => by rw [hs i hi])]
        rw [sum_add_distrib, ← sum_mul, mul_sum, ← sum_add_distrib, sum_comm (s:=I) (t:=K)]
        apply sub_eq_zero.mpr
        refine sum_congr rfl fun k hk => ?_
        rw [← sum_mul,hc k hk]
        ring
  have nonneg (i : ι) (hi : i ∈ I) (k : κ) (_ : k ∈ K) :
      0 ≤ a i * (x i k - y k)^2 := mul_nonneg (ha i hi).le (sq_nonneg _)
  intro i hi k hk
  have hi' := (sum_eq_zero_iff_of_nonneg (fun i hi => sum_nonneg (nonneg i hi))).mp zero i hi
  have hk' := (sum_eq_zero_iff_of_nonneg (nonneg i hi)).mp hi' k hk
  exact sub_eq_zero.mp (sq_eq_zero_iff.mp ((mul_eq_zero.mp hk').resolve_left (ha i hi).ne'))

/-- If all points are close to one, a nonzero integer coefficient sum
cannot be cancelled by their displacements. -/
theorem offcentre {ι : Type*} (I : Finset ι) (a x : ι → ℝ)
    (h : 1 ≤ |∑ i ∈ I, a i|) (he : ∑ i ∈ I, |a i * (x i - 1)| < 1) :
    ∑ i ∈ I, a i * x i ≠ 0 := by
  intro bad
  have t := abs_sum_le_sum_abs (fun i => a i * (x i - 1)) I
  simp only [mul_sub,mul_one,sum_sub_distrib,bad,zero_sub,abs_neg] at t he
  linarith

/-- The elementary contraction estimate for each indicator of a large digit. -/
theorem one_hit {u p : ℝ} (hp : u ≤ p) :
    (1-p)+p/2 ≤ 1-u/2 := by linarith

theorem lower_tail {t : ℝ} (ht : 0 ≤ t) :
    t/4 * log 2 - t/2 ≤ -(t/4) := by
  have h : log 2 ≤ 1 := by linarith [Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2)]
  nlinarith

/-- Pointwise bounds for the analytic multiplier, with the positive
denominator cleared. -/
theorem positive_real {a b r : ℝ} (ha : 0 ≤ a) (hr : 0 < r) :
    a^2+b^2 ≤ a*(a+r)+b^2 ∧
    a*(a+r)+b^2 ≤ (a+r)^2+b^2 ∧
    (1/2 ≤ a → r^2 ≤ 4*r^2*((a+r)^2+b^2)) := by
  refine ⟨by nlinarith, by nlinarith, ?_⟩
  intro h
  have ht : 1 ≤ 4*((a+r)^2+b^2) := by nlinarith [sq_nonneg b]
  nlinarith [mul_le_mul_of_nonneg_left ht (sq_nonneg r)]

/-- A translated predictor matrix has bounded total squared error under
a covariance bound, after conditioning on the selected observations. -/
theorem noise_cost {ι κ : Type*} (I : Finset ι) (K : Finset κ)
    (a : ι → κ → ℝ) (cost : ι → ℝ) {V R : ℝ} (hv : 0 ≤ V)
    (he : ∀ i ∈ I, cost i ≤ V * ∑ k ∈ K, (a i k)^2)
    (hr : ∀ i ∈ I, ∑ k ∈ K, (a i k)^2 ≤ R) :
    ∑ i ∈ I, cost i ≤ I.card * (V*R) := by
  rw [← nsmul_eq_mul, ← sum_const]
  exact sum_le_sum fun i hi => (he i hi).trans (mul_le_mul_of_nonneg_left (hr i hi) hv)

/-- Combining the scale choices of the concentration proof. -/
theorem truncation_exponent {u : ℝ} (hu : 0 < u) (hl : u ≤ 1/200) :
    u/400 < 1/16 - log 4 / 32 ∧ u/400 < u/256 := by
  have hh : log 4 ≤ 3/2 := by
    rw [show (4:ℝ)=2*2 by norm_num, log_mul (by norm_num) (by norm_num)]
    linarith only [Real.log_two_lt_d9]
  constructor <;> linarith
/-- Absolute row sums suffice for the upper bound on the quadratic form
in the obstruction to forbidding all equal sums. -/
theorem gram {ι : Type*} (I : Finset ι) (A : ι → ι → ℝ) (x : ι → ℝ) (R : ℝ)
    (hs : ∀ i j, A i j = A j i) (hA : ∀ i j, 0 ≤ A i j)
    (hr : ∀ i ∈ I, ∑ j ∈ I, A i j ≤ R) :
    ∑ i ∈ I, ∑ j ∈ I, A i j * x i * x j ≤ R * ∑ i ∈ I, (x i)^2 := by
  have key : ∑ i ∈ I, ∑ j ∈ I, A i j * (x i)^2 ≤ R * ∑ i ∈ I, (x i)^2 := by
    rw [mul_sum]
    refine sum_le_sum fun i hi => ?_
    rw [← sum_mul]
    exact mul_le_mul_of_nonneg_right (hr i hi) (sq_nonneg _)
  have key' : ∑ i ∈ I, ∑ j ∈ I, A i j * (x j)^2 ≤ R * ∑ i ∈ I, (x i)^2 := by
    rw [sum_comm]
    apply le_trans _ key
    exact sum_le_sum fun i _ => sum_le_sum fun j _ => le_of_eq (by rw [hs j i])
  apply le_of_mul_le_mul_left _ (show (0:ℝ) < 2 by norm_num)
  rw [two_mul (R * _)]
  apply le_trans _ (add_le_add key key')
  rw [mul_sum, ← sum_add_distrib]
  refine sum_le_sum fun i _ => ?_
  rw [mul_sum, ← sum_add_distrib]
  exact sum_le_sum fun j _ => by nlinarith [mul_nonneg (hA i j) (sq_nonneg (x i - x j))]

/-- From a uniform finite multiplicity bound to a count for a list of
ordered k-tuples whose sums occupy an integer interval. -/
theorem few_sums {ι : Type*} (A : Finset ι) (m k d L : ℕ) (s : ι → ℕ)
    (ha : A.card = m^k) (hs : ∀ i ∈ A, s i ≤ k*L)
    (hf : ∀ j, (A.filter fun i => s i = j).card ≤ d) :
    m^k ≤ (k*L+1)*d := by
  calc
    _ = ∑ i ∈ A, ∑ j ∈ range (k*L+1), if s i = j then 1 else 0 := by
      have he (i : ι) (hi : i ∈ A) : s i ∈ range (k*L+1) :=
        mem_range.mpr (Nat.lt_succ_of_le (hs i hi))
      have hcard : m^k = ∑ _i ∈ A, (1:ℕ) := by simp [ha]
      rw [hcard]
      exact sum_congr rfl fun i hi => by simp [he i hi]
    _ ≤ _ := by
      rw [sum_comm]
      calc
        _ ≤ ∑ _j ∈ range (k*L+1), d := by
          refine sum_le_sum fun j _ => ?_
          rw [← sum_filter]
          simpa using hf j
        _ = _ := by simp
end SparseRead
#print axioms SparseRead.affine_cost
#print axioms SparseRead.sphere
#print axioms SparseRead.offcentre
#print axioms SparseRead.one_hit
#print axioms SparseRead.lower_tail
#print axioms SparseRead.positive_real
#print axioms SparseRead.noise_cost
#print axioms SparseRead.truncation_exponent
#print axioms SparseRead.gram
#print axioms SparseRead.few_sums
