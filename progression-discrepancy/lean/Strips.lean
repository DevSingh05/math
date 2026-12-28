import Keep
import Mathlib.Algebra.Order.BigOperators.Ring.Finset

namespace Strips
open Keep Finset

theorem slide (x : ℕ → ℤ) (a d m : ℕ) :
    height x (a+d) d m - height x a d m = x (a+m*d) - x a := by
  have h := adjacent x a d 1 m
  rw [Nat.add_comm 1,adjacent x a d m 1] at h
  simp only [height,Repeat.total,sum_range_one,zero_mul,add_zero,one_mul] at *
  omega

theorem clipped_edge {s t B : ℤ} (ht : t=s+1 ∨ t=s-1) :
    (if B ≤ min s t then t-s else 0) = max (t-B) 0 - max (s-B) 0 := by
  split <;> omega

theorem signed_edges (f : ℕ → ℤ) (B n : ℕ)
    (h : ∀ i < n, f (i+1) = f i+1 ∨ f (i+1) = f i-1) :
    ∑ i ∈ range n, (if (B:ℤ) ≤ min (f i) (f (i+1)) then f (i+1)-f i else 0) =
      max (f n-B) 0 - max (f 0-B) 0 := by
  rw [← sum_range_sub (fun i => max (f i-B) 0) n]
  exact sum_congr rfl fun i hi => clipped_edge (h i (mem_range.mp hi))

theorem mismatch {s t u B : ℤ} (hu : u=1 ∨ u= -1) (ht : t=s+1 ∨ t=s-1) :
    (if B ≤ min s t then (1:ℤ) else 0) -
        u*(if B ≤ min s t then t-s else 0) =
      (if B ≤ min s t ∧ t-s ≠ u then 2 else 0) := by
  rcases hu with rfl|rfl <;> split_ifs <;> omega

theorem loss {x : ℕ → ℤ} (a d m j : ℕ) (hx : ∀ u, x u=1 ∨ x u= -1) :
    |height x (a+j*d) d m - height x a d m| ≤ 2*j := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [Nat.succ_mul,← Nat.add_assoc]
    rw [abs_le] at ih ⊢
    have hs := slide x (a+j*d) d m
    have h := hx (a+j*d+m*d)
    have k := hx (a+j*d)
    omega

variable {ι κ : Type}
theorem gram_bound (I : Finset ι) (J : Finset κ) (x : κ → ι → ℝ)
    (b : κ → ℝ) (w : ι → ℝ) :
    (∑ j ∈ J, b j * ∑ i ∈ I, w i * x j i)^4 ≤
      (∑ i ∈ I, w i^2)^2 * ((∑ j ∈ J, b j^2)^2 *
        ∑ j ∈ J, ∑ k ∈ J, (∑ i ∈ I, x j i*x k i)^2) := by
  let v i := ∑ j ∈ J, b j*x j i
  have h₁ : (∑ j ∈ J, b j * ∑ i ∈ I, w i * x j i) =
      ∑ i ∈ I, w i * v i := by
    simp only [v,mul_sum]
    rw [sum_comm]
    exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by ring
  have h₂ : (∑ i ∈ I, v i^2) =
      ∑ p ∈ J ×ˢ J, (b p.1*b p.2) * ∑ i ∈ I, x p.1 i*x p.2 i := by
    rw [sum_product]
    simp only [v,sq,sum_mul_sum]
    simp only [mul_sum]
    rw [sum_comm]
    refine sum_congr rfl fun j _ => ?_
    rw [sum_comm]
    exact sum_congr rfl fun k _ => sum_congr rfl fun i _ => by ring
  have h₃ := sum_mul_sq_le_sq_mul_sq (J ×ˢ J)
    (fun p => b p.1*b p.2) (fun p => ∑ i ∈ I, x p.1 i*x p.2 i)
  rw [← h₂,sum_product,sum_product] at h₃
  have h₄ : (∑ j ∈ J, ∑ k ∈ J, (b j*b k)^2) = (∑ j ∈ J, b j^2)^2 := by
    rw [sq (∑ j ∈ J, b j^2),sum_mul_sum]
    simp only [mul_pow]
  rw [h₄] at h₃
  rw [h₁,show 4 = 2*2 by rfl,pow_mul]
  have h₅ := pow_le_pow_left₀ (sq_nonneg _) (sum_mul_sq_le_sq_mul_sq I w v) 2
  rw [mul_pow] at h₅
  exact h₅.trans (mul_le_mul_of_nonneg_left h₃ (sq_nonneg _))

theorem ordered_pairs (I : Finset ι) (n : ι → ℝ) :
    (∑ i ∈ I, n i)^2 ≤ (I.card : ℝ) * (2 * (∑ i ∈ I, n i*(n i-1)/2) + ∑ i ∈ I, n i) := by
  have h := sum_mul_sq_le_sq_mul_sq I (fun _ => (1:ℝ)) n
  simp at h
  have h₁ : (2 * (∑ i ∈ I, n i*(n i-1)/2) + ∑ i ∈ I, n i) = ∑ i ∈ I, n i^2 := by
    rw [mul_sum,← sum_add_distrib]
    exact sum_congr rfl fun i _ => by ring
  rw [h₁]
  exact h

theorem delayed (I : Finset ι) (J : Finset κ) (n : ι → κ → ℝ) (w : κ → ℝ)
    (M : ℝ) (hw : ∀ j ∈ J, 0 < w j) (hn : ∀ i ∈ I, ∀ j ∈ J, w j * n i j ≤ M) :
    ∑ i ∈ I, ∑ j ∈ J, n i j ≤ (I.card:ℝ) * (M * ∑ j ∈ J, (w j)⁻¹) := by
  calc
    _ ≤ ∑ _i ∈ I, M * ∑ j ∈ J, (w j)⁻¹ := by
      refine sum_le_sum fun i hi => ?_
      rw [mul_sum]
      refine sum_le_sum fun j hj => ?_
      rw [← div_eq_mul_inv]
      exact (le_div_iff₀ (hw j hj)).mpr (by rw [mul_comm]; exact hn i hi j hj)
    _ = _ := by simp

theorem cut (I : Finset ι) (J : Finset κ) (x : κ → ι → ℝ)
    (w : ι → ℝ) (B : ℝ) (hB : 0 ≤ B)
    (hb : ∀ b : κ → ℝ,
      ∑ i ∈ I, (∑ j ∈ J, b j*x j i)^2 ≤ B * ∑ j ∈ J, b j^2) :
    ∑ j ∈ J, (∑ i ∈ I, w i*x j i)^2 ≤ B * ∑ i ∈ I, w i^2 := by
  let b j := ∑ i ∈ I, w i*x j i
  let L := ∑ j ∈ J, b j^2
  by_cases h : L=0
  · change L ≤ _
    rw [h]
    exact mul_nonneg hB (sum_nonneg fun i _ => sq_nonneg _)
  have hpos : 0 < L := lt_of_le_of_ne (sum_nonneg fun j _ => sq_nonneg _) (Ne.symm h)
  let v i := ∑ j ∈ J, b j * x j i
  have hh : (∑ i ∈ I, w i*v i) = L := by
    simp only [v,mul_sum]
    rw [sum_comm]
    refine sum_congr rfl fun j _ => ?_
    calc
      _ = b j * ∑ i ∈ I, w i*x j i := by
        rw [mul_sum]
        exact sum_congr rfl fun i _ => by ring
      _ = _ := by rw [sq]
  have hh' := sum_mul_sq_le_sq_mul_sq I w v
  rw [hh,sq] at hh'
  have kk := hh'.trans (mul_le_mul_of_nonneg_left (hb b)
    (sum_nonneg fun i _ => sq_nonneg _))
  apply le_of_mul_le_mul_right _ hpos
  calc
    _ ≤ _ := kk
    _ = _ := by unfold L; ring

theorem exact_compensation {P D k : ℤ}
    (hs : 2*P - 2*D + 2*k + 4 = 2) : D = P + k + 1 := by omega

end Strips
