import Mathlib.Tactic

/-! Finite estimates for the conditional omission argument. -/
namespace Repayment
open Finset Real

/-- Conditioning the overlap on a message of mass at least b. -/
theorem cells {ι : Type*} (s : Finset ι) (p v : ι → ℝ)
    (b : ℝ) (h : ∀ i ∈ s, b ≤ p i) (hp : ∀ i ∈ s, 0 ≤ p i)
    (hv : ∀ i ∈ s, 0 ≤ v i) :
    b * (∑ i ∈ s, p i * v i) ≤ ∑ i ∈ s, p i ^ 2 * v i := by
  rw [mul_sum]
  refine sum_le_sum fun i hi => ?_
  rw [← mul_assoc, sq]
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (h i hi) (hp i hi)) (hv i hi)

/-- Truncating one factor controls a pair even at correlation one. -/
theorem truncate {t r x y : ℝ} (ht : 0 ≤ t) (hx : x ≤ t+r) :
    exp (t*x - t^2/2) * exp (t*y - t^2/2) ≤
    exp (t^2/2 + t*r) * exp (t*y - t^2/2) := by
  apply mul_le_mul_of_nonneg_right _ (exp_pos _).le
  exact exp_le_exp.mpr (by nlinarith)

/-- The two exponential tilts suppress both discarded tails. -/
theorem tails {t r x : ℝ} (hr : 0 ≤ r) :
    (x ≤ t-r → exp (t*x - t^2/2) ≤
      exp (-r^2/2) * exp ((t-r)*x - (t-r)^2/2)) ∧
    (t+r ≤ x → exp (t*x - t^2/2) ≤
      exp (-r^2/2) * exp ((t+r)*x - (t+r)^2/2)) := by
  constructor <;> intro h <;> rw [← exp_add, exp_le_exp] <;> nlinarith

/-- A positive truncated mass forces many starts. -/
theorem support {ι : Type*} (s : Finset ι) (f : ι → ℝ) (B : ℝ)
    (h : ∀ i ∈ s, f i ≤ exp B) (lo : 1/2 ≤ ∑ i ∈ s, f i) :
    exp (-B)/2 ≤ (s.card : ℝ) := by
  have ht := lo.trans (sum_le_sum h)
  rw [sum_const,nsmul_eq_mul] at ht
  rw [exp_neg, inv_eq_one_div, div_right_comm]
  exact (div_le_iff₀ (exp_pos B)).mpr ht

/-- Moving the threshold from the centred sum to both uncentred sums. -/
theorem opposite {p S Z B T : ℝ} (hp : 0 ≤ p) (hp' : p ≤ 1)
    (hS : |S| ≤ B) (hZ : T+B ≤ Z) :
    T ≤ Z + p*S ∧ T ≤ Z - (1-p)*S := by
  obtain ⟨hl,hh⟩ := abs_le.mp hS
  have hB := (abs_nonneg S).trans hS
  constructor <;> nlinarith

/-- Exact room in the exponent after exceptional-pair and tilt costs. -/
theorem room {β γ : ℝ} (hβ : 0 < β) (hγ : γ < 1)
    (h : β < sqrt (2*(1-γ))) :
    -1+γ+β^2/2 < 0 := by
  have he := sq_sqrt (show 0 ≤ 2*(1-γ) by linarith)
  nlinarith

end Repayment
#print axioms Repayment.cells
#print axioms Repayment.truncate
#print axioms Repayment.tails
#print axioms Repayment.support
#print axioms Repayment.opposite
#print axioms Repayment.room

namespace SharedMoves
open Finset

/-- A single-site move at consecutive terms changes the gap by at most one. -/
theorem gap (a d i b c : ℤ) (hb : 0 ≤ b) (hb' : b ≤ 1)
    (hc : 0 ≤ c) (hc' : c ≤ 1) :
    d-1 ≤ (a+(i+1)*d+c)-(a+i*d+b) ∧
          (a+(i+1)*d+c)-(a+i*d+b) ≤ d+1 := by
  constructor <;> linarith

/-- Directionwise comparison of the difference covariance to two row covariances. -/
theorem row {ι : Type*} (s : Finset ι) (f a b : ι → ℝ) :
    (∑ i ∈ s, f i * (a i-b i))^2 ≤
       2*((∑ i ∈ s, f i*a i)^2+(∑ i ∈ s, f i*b i)^2) := by
  simp_rw [mul_sub, sum_sub_distrib]
  nlinarith [sq_nonneg ((∑ i ∈ s, f i*a i)+(∑ i ∈ s, f i*b i))]

theorem drift {u v p : ℝ} (a : ℝ) :
    u + a*(v-u) = ((1-p)*u+p*v)+(a-p)*(v-u) := by ring

theorem enough {B D r M : ℝ} (hb : 1 ≤ B) (hd : 0 < D) (hr : 0 ≤ r)
    (hlo : 3*D ≤ B*M) (hhi : B*M ≤ 4*D*B*r + 2*D*(1-r)) :
    1/(4*B) ≤ r := by
  apply (div_le_iff₀ (by linarith : 0 < 4*B)).mpr
  apply le_of_mul_le_mul_left _ hd
  linarith only [hlo,hhi,mul_nonneg hd.le hr]

end SharedMoves
#print axioms SharedMoves.gap
#print axioms SharedMoves.row
#print axioms SharedMoves.drift
#print axioms SharedMoves.enough
