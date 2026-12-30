import Mathlib.Tactic

/-! Separation of source coefficients in the divisibility argument.
All exponents here have been multiplied by the common denominator.
The analytic estimates giving the hypotheses on the leaders are external. -/
namespace SourceMasks
open Finset

theorem unique_ratio {a b : ℝ} {p q : ℕ} (ha : 1 < a) (hb : 1 < b)
    (diff : a^q ≠ b^p) : p / Real.log a ≠ (q:ℝ) / Real.log b := by
  intro e
  apply diff
  apply Real.log_injOn_pos (by exact pow_pos (by linarith : 0 < a) _)
    (by exact pow_pos (by linarith : 0 < b) _)
  rw [Real.log_pow,Real.log_pow]
  exact ((div_eq_div_iff (Real.log_pos ha).ne' (Real.log_pos hb).ne').mp e).symm

theorem earlier {a R u v : ℝ} (ha : 1 < a) (hu : -a*R < u)
    (hv : v < -R) (hr : 0 < R) {m n : ℕ} (h : m < n) :
    v*a^n < u*a^m := by
  have ap : 0 < a := by linarith
  have step : a^(m+1) ≤ a^n := pow_le_pow_right₀ ha.le h
  refine lt_of_le_of_lt (mul_le_mul_of_nonpos_left step (by linarith : v ≤ 0)) ?_
  rw [pow_succ,show v*(a^m*a)=v*a*a^m by ring]
  exact mul_lt_mul_of_pos_right (by nlinarith) (pow_pos ap _)

theorem divisible_shape {I : Type*} [Fintype I] (v : I → ℤ) (a : I → ℤ)
    (b m : ℕ) (h : ∀ i, v i ≠ 0 → (2:ℤ)^b ∣ a i) :
    (2:ℤ)^(b*m) ∣ ∑ i, v i * a i^m := by
  rw [pow_mul]
  apply Finset.dvd_sum
  intro i _
  by_cases hi : v i = 0
  · simp [hi]
  · exact dvd_mul_of_dvd_right (pow_dvd_pow_of_dvd (h i hi) m) _

theorem last_possible {e : ℤ} {b n k m : ℕ}
    (hm : (2:ℤ)^(b*m) ∣ e) (h : ¬(2:ℤ)^(b*n+k) ∣ e) :
    b*m < b*n+k := by
  by_contra! h'
  exact h (dvd_trans (pow_dvd_pow _ h') hm)

theorem masked_sum {I : Type*} [Fintype I] (v w : I → ℤ) (a : I → ℤ)
    (b k : ℕ) (h : ∀ i, a i = 2^b*w i) :
    (2:ℤ)^(b+k) ∣ ∑ i, v i*a i ↔ (2:ℤ)^k ∣ ∑ i, v i*w i := by
  have eq : ∑ i, v i*a i = 2^b * ∑ i, v i*w i := by
    rw [mul_sum]
    exact sum_congr rfl fun i _ => by rw [h]; ring
  rw [eq,pow_add,mul_dvd_mul_iff_left (by positivity : (2:ℤ)^b ≠ 0)]

theorem odd_part {I : Type*} [Fintype I] (v a : I → ℤ)
    {n k : ℕ} (h : k ≤ n) :
    (2:ℤ)^k ∣ ∑ i, v i*a i^n ↔
      (2:ℤ)^k ∣ ∑ i, if Odd (a i) then v i*a i^n else 0 := by
  have diff : (2:ℤ)^k ∣ (∑ i, v i*a i^n) -
      ∑ i, if Odd (a i) then v i*a i^n else 0 := by
    rw [← sum_sub_distrib]
    apply dvd_sum
    intro i _
    split_ifs with hi
    · simp
    · have d := even_iff_two_dvd.mp (Int.not_odd_iff_even.mp hi)
      rw [sub_zero]
      exact dvd_mul_of_dvd_right ((pow_dvd_pow 2 h).trans (pow_dvd_pow_of_dvd d n)) _
  constructor
  · intro hp
    simpa using dvd_sub hp diff
  · intro hp
    simpa using dvd_add diff hp

variable {K I : Type*} [Field K] [Fintype I]

theorem no_isolated (x : I → ℤ → K) (c : I → K)
    (nz : ∀ i, c i ≠ 0) (background : ℤ → K) (cut : ℤ)
    (bound : ∀ e < cut, background e = 0)
    (total : ∀ e, background e + ∑ i, c i * x i e = 0)
    (leader : I → ℤ) (lead : ∀ i, x i ≠ 0 → x i (leader i) ≠ 0)
    (below : ∀ i e, e < leader i → x i e = 0)
    (early : ∀ i, x i ≠ 0 → leader i < cut)
    (distinct : Function.Injective leader) : ∀ i, x i = 0 := by
  classical
  by_contra! h
  obtain ⟨j,hj⟩ := h
  let s := univ.filter fun i => x i ≠ 0
  have hs : s.Nonempty := ⟨j,mem_filter.mpr ⟨mem_univ _, hj⟩⟩
  obtain ⟨i,hi,least⟩ := exists_min_image s leader hs
  have hx := (mem_filter.mp hi).2
  have e := total (leader i)
  rw [bound _ (early i hx),zero_add,sum_eq_single i] at e
  · exact mul_ne_zero (nz i) (lead i hx) e
  · intro b _ hbi
    by_cases h0 : x b = 0
    · simp [h0]
    have lt : leader i < leader b :=
      lt_of_le_of_ne (least b (mem_filter.mpr ⟨mem_univ _,h0⟩))
        (fun eq => hbi (distinct eq.symm))
    rw [below _ _ lt,mul_zero]
  · simp

theorem gap {N : ℕ} (y f : ℕ → K) (c : K)
    (h : ∀ n < N, y (n+1) = c * y n + f n) :
    y N = c^N*y 0 + ∑ j ∈ range N, c^(N-1-j)*f j := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [h N (by omega),ih (fun i hi => h i (by omega)),pow_succ',mul_add,
      ← mul_assoc,mul_sum,sum_range_succ]
    simp only [Nat.add_sub_cancel,Nat.sub_self,pow_zero,one_mul]
    rw [add_assoc]
    exact congrArg (fun t => c * c ^ N * y 0 + (t + f N)) (by
      apply sum_congr rfl
      intro i hi
      have hb := mem_range.mp hi
      rw [← mul_assoc,← pow_succ',show N-1-i+1=N-i by omega])

#print axioms unique_ratio
#print axioms earlier
#print axioms divisible_shape
#print axioms last_possible
#print axioms masked_sum
#print axioms odd_part
#print axioms no_isolated
#print axioms gap
end SourceMasks
