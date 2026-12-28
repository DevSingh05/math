import Mathlib.Data.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

open Finset
namespace Chords
noncomputable section

def gain (x y z : ℝ) := (y-x)*(z-y)
def mix (t x y : ℝ) := (1-t)*x+t*y

theorem pointwise {x y z a b : ℝ}
    (hx : a ≤ x ∧ x ≤ b) (hy : a ≤ y ∧ y ≤ b) (hz : a ≤ z ∧ z ≤ b) :
    gain x y z ≤ (y-a)*(b-y) := by
  unfold gain
  rcases le_total x y with h|h
  · exact (mul_le_mul_of_nonneg_left (sub_le_sub_right hz.2 y) (sub_nonneg.mpr h)).trans
      (mul_le_mul_of_nonneg_right (sub_le_sub_left hx.1 y) (sub_nonneg.mpr hy.2))
  · rw [show (y-x)*(z-y)=(y-z)*(x-y) by ring]
    exact (mul_le_mul_of_nonneg_right (sub_le_sub_left hz.1 y) (sub_nonneg.mpr h)).trans
      (mul_le_mul_of_nonneg_left (sub_le_sub_right hx.2 y) (sub_nonneg.mpr hy.1))

theorem charge {ι : Type*} (I : Finset ι) (c u w : ι → ℝ)
    {s a b γ U M : ℝ} (hγ : 0 ≤ γ)
    (hc : ∀ i ∈ I, 0 ≤ c i) (ht : ∑ i ∈ I, c i ≤ 3/4)
    (hu : ∀ i ∈ I, a ≤ u i ∧ u i ≤ b)
    (hw : ∀ i ∈ I, a ≤ w i ∧ w i ≤ b)
    (hs : a ≤ s ∧ s ≤ b)
    (hM : U + γ * ((3/4) * ((s-a)*(b-s))) ≤ M) :
    U + γ * (∑ i ∈ I, c i * gain (u i) s (w i)) ≤ M := by
  refine le_trans ?_ hM
  apply add_le_add le_rfl
  apply mul_le_mul_of_nonneg_left _ hγ
  apply le_trans _ (mul_le_mul_of_nonneg_right ht
    (mul_nonneg (sub_nonneg.mpr hs.1) (sub_nonneg.mpr hs.2)))
  rw [sum_mul]
  exact sum_le_sum fun i hi =>
    mul_le_mul_of_nonneg_left (pointwise (hu i hi) hs (hw i hi)) (hc i hi)

theorem translated (x y z u : ℝ) : gain (x-u) (y-u) (z-u) = gain x y z := by
  unfold gain
  ring

variable {ι τ : Type*}

def form (T : Finset τ) (I : Finset ι) (c : ι → ℝ) (l r : ι → τ → τ)
    (x : τ → ℝ) : ℝ :=
  ∑ t ∈ T, (x t ^ 2 + ∑ i ∈ I, c i * gain (x (l i t)) (x t) (x (r i t)))

theorem convex (T : Finset τ) (I : Finset ι) (c : ι → ℝ) (l r : ι → τ → τ)
    (psd : ∀ z : τ → ℝ, 0 ≤ form T I c l r z) {p : ℝ} (h0 : 0 ≤ p) (h1 : p ≤ 1)
    (x y : τ → ℝ) :
    form T I c l r (fun t => mix p (x t) (y t)) ≤
      mix p (form T I c l r x) (form T I c l r y) := by
  have ident : mix p (form T I c l r x) (form T I c l r y) -
       form T I c l r (fun t => mix p (x t) (y t)) =
        p*(1-p)*form T I c l r (fun t => x t - y t) := by
    unfold form mix
    rw [mul_sum, mul_sum, ← sum_add_distrib, ← sum_sub_distrib, mul_sum]
    apply sum_congr rfl
    intro t _
    have h : (1-p) * (∑ i ∈ I, c i * gain (x (l i t)) (x t) (x (r i t))) +
        p * (∑ i ∈ I, c i * gain (y (l i t)) (y t) (y (r i t))) -
        (∑ i ∈ I, c i * gain ((1-p)*x (l i t)+p*y (l i t))
          ((1-p)*x t+p*y t) ((1-p)*x (r i t)+p*y (r i t))) =
        p*(1-p) * ∑ i ∈ I, c i * gain (x (l i t)-y (l i t)) (x t-y t)
          (x (r i t)-y (r i t)) := by
      rw [mul_sum, mul_sum, ← sum_add_distrib, ← sum_sub_distrib, mul_sum]
      apply sum_congr rfl
      intro i _
      unfold gain
      ring
    linarith only [h]
  exact sub_nonneg.mp (ident.symm ▸
    (mul_nonneg (mul_nonneg h0 (sub_nonneg.mpr h1)) (psd (fun t => x t - y t))))

theorem one_product {x y : ℝ} (h : y^2 ≤ 1) :
    2*x*(y-x) ≤ 1/2 := by
  linarith only [h,sq_nonneg (2*x-y)]

theorem cosine_expansion (c : ℕ → ℝ) :
    10000 +
      579 * (c 1 + c 1 - 1 - c 2) +
      62 * (c 1 + c 9 - 1 - c 10) +
      1467 * (c 2 + c 3 - 1 - c 5) +
      112 * (c 2 + c 8 - 1 - c 10) +
      1038 * (c 2 + c 11 - 1 - c 13) +
      96 * (c 3 + c 3 - 1 - c 6) +
      148 * (c 3 + c 14 - 1 - c 17) +
      90 * (c 4 + c 4 - 1 - c 8) +
      425 * (c 4 + c 8 - 1 - c 12) +
      147 * (c 4 + c 11 - 1 - c 15) +
      588 * (c 4 + c 13 - 1 - c 17) +
      962 * (c 5 + c 5 - 1 - c 10) +
      747 * (c 5 + c 10 - 1 - c 15) +
      575 * (c 7 + c 7 - 1 - c 14) +
      18 * (c 8 + c 8 - 1 - c 16) +
      407 * (c 8 + c 9 - 1 - c 17) =
    2539 +
      (1220) * c 1 +
      (2038) * c 2 +
      (1807) * c 3 +
      (1340) * c 4 +
      (1204) * c 5 +
      (-96) * c 6 +
      (1150) * c 7 +
      (890) * c 8 +
      (469) * c 9 +
      (-389) * c 10 +
      (1185) * c 11 +
      (-425) * c 12 +
      (-450) * c 13 +
      (-427) * c 14 +
      (-894) * c 15 +
      (-18) * c 16 +
      (-1143) * c 17 := by ring

theorem ratio (a b z : ℝ) :
    2 * ((1-z)^2-(1-a)^2-(1-b)^2+(1-z^2)-(1-a^2)-(1-b^2)) =
    4 * (a+b-1-z) := by ring

theorem transfer {H e : ℝ} (hl : 1/200 ≤ H) (he : e ≤ 4/100000000) :
    (99999/100000)*H ≤ 1-e+(H-1) := by linarith

end
end Chords
#print axioms Chords.pointwise
#print axioms Chords.charge
#print axioms Chords.translated
#print axioms Chords.convex
#print axioms Chords.ratio
#print axioms Chords.transfer
#print axioms Chords.one_product
#print axioms Chords.cosine_expansion
