import Complete
import OffDiagonal
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! From a one-column leakage estimate to the finite contraction on
an actual square-summable sequence. -/
noncomputable section
open Finset
namespace HorizonTrace

def kernel (w : ℕ → ℝ) (i j : ℕ) : ℝ := if i < j then w j else 0

theorem kernel_nonneg {w : ℕ → ℝ} (hw : ∀ i, 0 ≤ w i) (i j : ℕ) :
    0 ≤ kernel w i j := by unfold kernel; split <;> simp [hw]

theorem row_bound {w : ℕ → ℝ} (hw : ∀ i, 0 ≤ w i) (s : Finset ℕ) (i : ℕ) :
    ∑ j ∈ s, kernel w i j ≤ ∑ j ∈ s, w j := by
  apply Finset.sum_le_sum
  intro j _
  unfold kernel
  split <;> simp [hw]

theorem column_bound {w : ℕ → ℝ} (hw : ∀ i, 0 ≤ w i) (hm : Antitone w)
    (s : Finset ℕ) (j : ℕ) :
    ∑ i ∈ s, kernel w i j ≤ ∑ i ∈ s, w i := by
  apply Finset.sum_le_sum
  intro i _
  unfold kernel
  split
  · next h => exact hm h.le
  exact hw _

theorem finite_schur {w : ℕ → ℝ} (hw : ∀ i, 0 ≤ w i) (hm : Antitone w)
    (s : Finset ℕ) (x : ℕ → ℝ) (h : ∑ j ∈ s, w j ≤ 1/4) :
    ∑ i ∈ s, (∑ j ∈ s, kernel w i j * x j)^2 ≤ (1/4:ℝ)^2 * ∑ j ∈ s, x j^2 := by
  have h1 (i : s) : ∑ j : s, kernel w i j ≤ 1/4 := by
    simpa only [Finset.sum_coe_sort] using (row_bound hw s i).trans h
  have h2 (j : s) : ∑ i : s, kernel w i j ≤ 1/4 := by
    rw [sum_coe_sort s (fun i => kernel w i j)]
    exact (column_bound hw hm s j).trans h
  have he := Weyl.OffDiagonal.schur (fun i j : s => kernel w i j) (fun i => x i)
    (fun i j => kernel_nonneg hw _ _) (by norm_num) h1 h2
  have hp (i : s) : (∑ j : s, kernel w i j * x j) =
      ∑ j ∈ s, kernel w i j * x j := sum_coe_sort s (fun j => kernel w i j*x j)
  simp_rw [hp] at he
  rw [sum_coe_sort s (fun i => (∑ j ∈ s, kernel w i j * x j)^2),
    sum_coe_sort s (fun j => x j ^ 2)] at he
  exact he

variable {V : Type*} [NormedAddCommGroup V]

structure Tests (F : Record V → Record V) (r : ℝ) (w b : ℕ → ℝ) : Prop where
  radius : 0 ≤ r
  zero : F 0 = 0
  nonnegative : ∀ i, 0 ≤ w i
  decreasing : Antitone w
  weight : ∀ s : Finset ℕ, ∑ i ∈ s, w i ≤ 1/4
  error : ∀ s : Finset ℕ, ∑ i ∈ s, (b i)^2 ≤ 1/16
  estimate : ∀ x y, ‖x‖ ≤ r → ‖y‖ ≤ r → ∀ s : Finset ℕ,
    (∀ i ∉ s, x i = 0) → (∀ i ∉ s, y i = 0) → ∀ i ∈ s,
    ‖(F x-F y) i‖ ≤ (∑ j ∈ s, kernel w i j * ‖(x-y) j‖) + b i * ‖x-y‖
  causal : ∀ n x, Short x → ‖x‖ ≤ r → tail n (F x) = tail n (F (tail n x))

variable {F : Record V → Record V} {r : ℝ} {w b : ℕ → ℝ}

theorem combined {s : Finset ℕ} {u v f : ℕ → ℝ} {R : ℝ}
    (hu : ∑ i ∈ s, (u i)^2 ≤ (1/4:ℝ)^2 * R^2)
    (hv : ∑ i ∈ s, (v i)^2 ≤ 1/16)
    (hf : ∀ i ∈ s, 0 ≤ f i) (h : ∀ i ∈ s, f i ≤ u i + v i * R) :
    ∑ i ∈ s, (f i)^2 ≤ (1/2 * R)^2 := by
  have hsum : ∑ i ∈ s, (f i)^2 ≤ ∑ i ∈ s, (2 * (u i)^2 + 2 * ((v i)^2 * R^2)) := by
    apply sum_le_sum
    intro i hi
    apply (pow_le_pow_left₀ (hf i hi) (h i hi) 2).trans
    linarith only [sq_nonneg (u i - v i * R)]
  rw [sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, ← Finset.sum_mul] at hsum
  linarith only [hsum,hu,mul_le_mul_of_nonneg_right hv (sq_nonneg R)]

theorem Tests.finite (h : Tests F r w b) : FiniteData F r := by
  refine ⟨h.radius,h.zero,?_,h.causal⟩
  rintro x y ⟨l,hl⟩ ⟨m,hm⟩ hx hy
  apply norm_from_sums (by positivity)
  intro u
  let s := u ∪ range (max l m)
  have hs : u ⊆ s := subset_union_left
  apply (sum_le_sum_of_subset_of_nonneg hs (fun _ _ _ => sq_nonneg _)).trans
  have off := finite_schur h.nonnegative h.decreasing s (fun j => ‖(x-y) j‖) (h.weight s)
  apply combined (off.trans (mul_le_mul_of_nonneg_left (sum_bound _ _) (sq_nonneg _)))
    (h.error s) (fun i _ => norm_nonneg ((F x-F y) i))
  apply h.estimate x y hx hy s
  · intro i hi
    apply hl
    simp [s] at hi
    omega
  · intro i hi
    apply hm
    simp [s] at hi
    omega

#print axioms kernel_nonneg
#print axioms row_bound
#print axioms column_bound
#print axioms finite_schur
#print axioms combined
#print axioms Tests.finite
end HorizonTrace
