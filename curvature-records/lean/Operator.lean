import MatrixBound
import Scale

/-! Assembling the sequence estimate. The linear contribution to
a later reading has a bound proportional to the input width. -/
noncomputable section
open Filter Topology Finset
namespace HorizonTrace
variable {V : Type*} [NormedAddCommGroup V] {F : Record V → Record V}
  {t : ℕ → ℝ} {C r : ℝ}

structure Local (t : ℕ → ℝ) (C r : ℝ) (F : Record V → Record V) : Prop where
  radius : 0 ≤ r
  coeff : 0 ≤ C
  pos : ∀ i, 0 < t i
  anti : Antitone t
  total : Summable t
  small : C * (∑' i, t i) ≤ 1/4
  zero : F 0 = 0
  output : ∀ x y, ‖x‖ ≤ r → ‖y‖ ≤ r → ∀ s : Finset ℕ,
    (∀ i ∉ s, x i = 0) → (∀ i ∉ s, y i = 0) → ∀ i ∈ s,
    ‖(F x-F y) i‖ ≤ (∑ j ∈ s, (if i < j then C * t j else 0) * ‖(x-y) j‖)
      + C * t i * ‖x-y‖
  depth : ∀ n x, Short x → ‖x‖ ≤ r → ∀ i ≥ n, F x i = F (tail n x) i

theorem sum_squared (s : Finset ℕ) (w : ℕ → ℝ) (h : ∀ i, 0 ≤ w i) :
    ∑ i ∈ s, (w i)^2 ≤ (∑ i ∈ s, w i)^2 := by
  rw [sq,Finset.mul_sum]
  apply sum_le_sum
  intro i hi
  rw [sq]
  exact mul_le_mul_of_nonneg_right (single_le_sum (fun i _ => h i) hi) (h i)

theorem Local.data (h : Local t C r F) : FiniteData F r := by
  let w : ℕ → ℝ := fun i => C*t i
  have hw (i : ℕ) : 0 ≤ w i := mul_nonneg h.coeff (h.pos i).le
  have wt (s : Finset ℕ) : ∑ i ∈ s, w i ≤ 1/4 := by
    unfold w
    rw [← Finset.mul_sum]
    exact (mul_le_mul_of_nonneg_left
      (h.total.sum_le_tsum s (fun i _ => (h.pos i).le)) h.coeff).trans h.small
  apply Tests.finite (w := w) (b := w)
  refine ⟨h.radius,h.zero,hw,fun i j hij =>
    mul_le_mul_of_nonneg_left (h.anti hij) h.coeff,wt,?_,h.output,?_⟩
  · intro s
    apply (sum_squared s w hw).trans
    exact (pow_le_pow_left₀ (sum_nonneg (fun i _ => hw i)) (wt s) 2).trans_eq (by norm_num)
  · intro n x hs hx
    apply lp.ext
    funext i
    rw [tail_apply,tail_apply]
    split
    · rfl
    · next hi => exact h.depth n x hs hx i (le_of_not_gt hi)

variable [CompleteSpace V]

theorem Local.solve (h : Local t C r F) {W : Type*} (cost : W → ℝ) (read : W → Record V)
    {B : ℝ} (hb : 0 ≤ B)
    (lift : ∀ x : Record V, ‖x‖ ≤ r →
      (∀ d : ℕ, Summable (fun i => ‖x i‖ / t i ^ d)) →
      ∃ w, cost w ≤ B*‖x‖ ∧
        Tendsto (fun n => cut n x + F (cut n x)) atTop (𝓝 (read w)))
    {y : Record V} (hy : ‖y‖ ≤ r/2) (hf : Flat t y) :
    ∃ w, cost w ≤ B*r ∧ read w = y :=
  h.data.one_control h.pos h.anti h.total cost read hb lift hy hf

#print axioms sum_squared
#print axioms Local.data
#print axioms Local.solve
end HorizonTrace
