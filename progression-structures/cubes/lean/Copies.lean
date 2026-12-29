import Mathlib.Tactic

/-! Merging observations with a known relative sign. -/
namespace DifferentReadings
open Finset
variable {I B : Type*} [DecidableEq B]

def combined (s : Finset I) (id : I → B) (a σ : I → ℝ) (b : B) :=
  ∑ i ∈ s, if id i = b then a i * σ i else 0

theorem regroup (s : Finset I) (t : Finset B) (id : I → B) (a σ : I → ℝ)
    (v : B → ℝ) (h : ∀ i ∈ s, id i ∈ t) :
    ∑ i ∈ s, a i * (σ i * v (id i)) = ∑ b ∈ t, combined s id a σ b * v b := by
  unfold combined
  simp_rw [sum_mul]
  rw [sum_comm]
  apply sum_congr rfl
  intro i hi
  simp [ite_mul,h i hi,mul_assoc]

omit [DecidableEq B] in
theorem move (v σ d : B → ℝ) (s : Finset B)
    (h : ∀ i ∈ s, (σ i)^2 = 1) :
    (∑ i ∈ s, (σ i * d i) * (σ i * v i)) = (∑ i ∈ s, d i * v i) ∧
    (∑ i ∈ s, (σ i * d i)^2) = ∑ i ∈ s, d i ^ 2 := by
  constructor
  · refine sum_congr rfl fun i hi => ?_
    linear_combination d i * v i * h i hi
  · refine sum_congr rfl fun i hi => ?_
    rw [mul_pow,h i hi,one_mul]

omit [DecidableEq B] in
theorem drop (s : Finset B) (v d : B → ℝ) (h : ∀ i ∈ s, (v i)^2 = 1) :
    (∑ i ∈ s, d i * v i)^2 ≤ (s.card:ℝ) * (∑ i ∈ s, d i^2) := by
  have ht := sum_mul_sq_le_sq_mul_sq s d v
  rw [sum_congr rfl (show ∀ i ∈ s, v i^2 = (1:ℝ) from h)] at ht
  simpa [mul_comm] using ht

omit [DecidableEq B] in
theorem divergence (s : Finset B) (c d : B → ℝ) {U : ℝ}
    (hu : 0 < U) (hc : ∑ i ∈ s, c i ^ 2 ≤ U)
    (ha : 1/2 ≤ ∑ i ∈ s, c i * d i) :
    1/(4*U) ≤ ∑ i ∈ s, d i ^ 2 := by
  have hb := (sum_mul_sq_le_sq_mul_sq s c d).trans
    (mul_le_mul_of_nonneg_right hc (by positivity))
  apply (div_le_iff₀ (by positivity : 0 < 4*U)).mpr
  nlinarith [pow_le_pow_left₀ (by positivity : (0:ℝ) ≤ 1/2) ha 2]

theorem frequency (p q : ℂ) (hp : ‖p‖ ≤ 2) :
    ‖1-q*p‖ ≤ ‖1-p‖ + 2*‖1-q‖ := by
  have h := norm_add_le (1-p) ((1-q)*p)
  rw [show 1-p+(1-q)*p=1-q*p by ring,norm_mul] at h
  linarith [mul_le_mul_of_nonneg_left hp (norm_nonneg (1-q))]

end DifferentReadings
#print axioms DifferentReadings.regroup
#print axioms DifferentReadings.move
#print axioms DifferentReadings.drop
#print axioms DifferentReadings.divergence
#print axioms DifferentReadings.frequency
