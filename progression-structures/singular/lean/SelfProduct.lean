import Mathlib.Tactic

/-! Finite estimates for signed rearrangements and the critical split. -/
namespace SelfProduct
open Finset

variable {ι κ : Type*}

theorem ratio_tail (s : Finset ι) (small big : ι → ℝ) {A : ℝ}
    (h : ∀ i ∈ s, A*small i ≤ big i) :
    A * ∑ i ∈ s, small i ≤ ∑ i ∈ s, big i := by
  rw [mul_sum]
  exact sum_le_sum h

theorem overlap_ratio [DecidableEq κ] (s : Finset ι) (t : Finset κ)
    (p : ι → ℝ) (q : κ → ℝ) (w : ι → κ → ℝ)
    (neighbours : ι → Finset κ) (D : ℕ) {A : ℝ} (ha : 0 ≤ A)
    (hq : ∀ j ∈ t, 0 ≤ q j)
    (dominates : ∀ i ∈ s, ∀ j ∈ neighbours i, A*w i j ≤ q j)
    (within : ∀ i ∈ s, neighbours i ⊆ t)
    (many : ∀ j ∈ t, (s.filter (fun i => j ∈ neighbours i)).card ≤ D)
    (split : ∀ i ∈ s, p i ≤ ∑ j ∈ neighbours i, w i j) :
    A*(∑ i ∈ s, p i) ≤ D*∑ j ∈ t, q j := by
  calc
    _ ≤ ∑ i ∈ s, ∑ j ∈ neighbours i, q j := by
      rw [mul_sum]
      exact sum_le_sum fun i hi =>
        le_trans (mul_le_mul_of_nonneg_left (split i hi) ha)
          (ratio_tail _ _ _ (dominates i hi))
    _ = ∑ i ∈ s, ∑ j ∈ t, if j ∈ neighbours i then q j else 0 := by
      refine sum_congr rfl fun i hi => ?_
      rw [← sum_filter]
      have hh : t.filter (fun j => j ∈ neighbours i) = neighbours i := by
        ext j
        simp only [mem_filter]
        exact ⟨And.right,fun h => ⟨within i hi h,h⟩⟩
      rw [hh]
    _ ≤ _ := by
      rw [sum_comm, mul_sum]
      refine sum_le_sum fun j hj => ?_
      rw [← sum_filter, sum_const, nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (many j hj)) (hq j hj)

theorem loss {a b c e f g : ℝ} (hc : c ≤ a*b) (hb : 0 ≤ b)
    (he : 0 ≤ e) (h1 : a ≤ e) (h2 : b ≤ f)
    (h3 : e*f ≤ g) : c ≤ g :=
  hc.trans ((mul_le_mul h1 h2 hb he).trans h3)

theorem small_mass (s : Finset ι) (p : ι → ℝ) {A B L : ℝ}
    (ha : 0 ≤ A) (h1 : (s.card:ℝ) ≤ A)
    (h2 : (∑ i ∈ s, p i ^ 2) ≤ B) (h3 : A*B ≤ L) :
    (∑ i ∈ s, p i)^2 ≤ L := by
  have h := sum_mul_sq_le_sq_mul_sq s (fun _ => (1:ℝ)) p
  simp at h
  exact (h.trans (mul_le_mul h1 h2 (by positivity) ha)).trans h3

theorem density_truncation (s : Finset ι) (w v : ι → ℝ) {M : ℝ}
    (hm : ∀ i ∈ s, w i ≤ M) (h0 : ∀ i ∈ s, 0 ≤ w i) :
    (∑ i ∈ s, (w i * v i)^2) ≤ M * ∑ i ∈ s, w i*(v i)^2 := by
  rw [mul_sum]
  apply sum_le_sum
  intro i hi
  have h := mul_le_mul_of_nonneg_right (hm i hi)
    (mul_nonneg (h0 i hi) (sq_nonneg (v i)))
  nlinarith only [h]

theorem sign_product (s : Finset ι) (x y z : ι → ℝ)
    (signs : ∀ i ∈ s, y i^2 = 1) :
    (∑ i ∈ s, x i * y i * z i)^2 ≤
    (∑ i ∈ s, x i ^ 2) * ∑ i ∈ s, z i ^ 2 := by
  have h := sum_mul_sq_le_sq_mul_sq s (fun i => x i * y i) z
  have q : ∑ i ∈ s, (x i * y i)^2 = ∑ i ∈ s, x i^2 := by
    apply sum_congr rfl
    intro i hi
    rw [mul_pow,signs i hi,mul_one]
  rwa [q] at h

theorem independent_product (s : Finset ι) (t : Finset κ) (x : ι → ℝ) (y : κ → ℝ) :
    (∑ i ∈ s, ∑ j ∈ t, (x i*y j)^2) =
      (∑ i ∈ s, x i^2)*(∑ j ∈ t, y j^2) := by
  simp only [mul_pow, ← mul_sum, sum_mul]

theorem disjoint_pieces [Fintype κ] [DecidableEq κ]
    (s : Finset ι) (label : ι → κ) (x : ι → ℝ) :
    (∑ u : κ, ∑ i ∈ s, if label i=u then x i^2 else 0) =
      ∑ i ∈ s, x i^2 := by
  rw [sum_comm]
  simp

theorem threshold {s q : ℝ} (h : q^2 ≤ s * (1-s)) :
    |q| ≤ 1/2 := by
  have h1 : q^2 ≤ 1/4 := by nlinarith [sq_nonneg (s-1/2)]
  rw [abs_le]
  constructor <;> nlinarith

theorem weighted {s r : ℝ} (hs : 0 ≤ s) (hr : 0 ≤ r) (h : r^2 ≤ s^2*(1-s)*r) :
    r ≤ 4/27 := by
  have h1 : s^2*(1-s) ≤ 4/27 := by
    nlinarith only [mul_nonneg (sq_nonneg (s-2/3)) (show 0 ≤ s+1/3 by positivity)]
  by_cases he : r=0
  · norm_num [he]
  have hg : 0 < r := lt_of_le_of_ne hr (Ne.symm he)
  exact le_trans (le_of_mul_le_mul_right (show r*r ≤ s^2*(1-s)*r by rwa [← sq]) hg) h1

theorem agreement {a c : ℝ} (h : 2*a=1+c) (hc : c ≤ 1/2) :
    a ≤ 3/4 := by linarith

theorem three_record {a b c r : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hc : 0 ≤ c) (h : a+b+c ≤ 3)
    (hh : r^2 ≤ (a*b+b*c+c*a)*(3-(a+b+c))) : r^2 ≤ 4/3 := by
  have step : a*b+b*c+c*a ≤ (a+b+c)^2/3 := by
    nlinarith only [sq_nonneg (a-b),sq_nonneg (b-c), sq_nonneg (c-a)]
  apply (hh.trans (mul_le_mul_of_nonneg_right step (sub_nonneg.mpr h))).trans
  nlinarith only [mul_nonneg (sq_nonneg (a+b+c-2))
    (show 0 ≤ a+b+c+1 by positivity)]

#print axioms three_record
#print axioms ratio_tail
#print axioms overlap_ratio
#print axioms loss
#print axioms small_mass
#print axioms density_truncation
#print axioms sign_product
#print axioms independent_product
#print axioms disjoint_pieces
#print axioms threshold
#print axioms weighted
#print axioms agreement
end SelfProduct
