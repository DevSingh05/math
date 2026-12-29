import Mathlib.Tactic

/-! Finite algebra for the matrix operator-field and compact-tower argument.
The fibre has a unitary matrix of coefficients rather than scalar characters. -/
namespace CompactTower
open Finset
variable {I : Type*} [DecidableEq I] [Fintype I]

/-- Matrix coefficients of a unitary may mix all modes. The sum over
row indices removes both off-diagonal terms and the cocycle itself. -/
theorem unitary_contract (W : I → I → ℂ)
    (hw : ∀ a b, ∑ i, star (W i a) * W i b = if a = b then 1 else 0)
    (u : I → I → ℂ) :
    ∑ i, ∑ a, ∑ b, star (W i a) * W i b * u a b = ∑ a, u a a := by
  rw [sum_comm]
  refine sum_congr rfl fun a _ => ?_
  rw [sum_comm]
  simp_rw [← sum_mul, hw]
  simp

/-- Equality on the diagonal gives Toeplitz form for the Gram entries. -/
theorem toeplitz (G : ℤ → ℤ → ℂ)
    (h : ∀ j k s, G (j+s) (k+s) = G j k) (j k : ℤ) :
    G j k = G (j-k) 0 := by
  simpa [sub_eq_add_neg] using (h j k (-k)).symm

/-- Pairing the two transformed vectors extracts a scalar eigenfunction. -/
theorem fibre_pair (W : I → I → ℂ)
    (hw : ∀ a b, ∑ i, star (W i a) * W i b = if a = b then 1 else 0)
    (v a : I → ℂ) (c : ℂ) :
    ∑ i, (c * ∑ b, W i b * v b) * star (∑ l, W i l * a l) =
              c * ∑ l, v l * star (a l) := by
  have he := unitary_contract W hw (fun i j => v j * star (a i))
  rw [← he, mul_sum]
  refine sum_congr rfl fun i _ => ?_
  rw [mul_assoc, star_sum, mul_sum]
  congr 1
  refine sum_congr rfl fun j _ => ?_
  rw [sum_mul]
  refine sum_congr rfl fun k _ => ?_
  rw [star_mul]
  ring

theorem transversal {E D : Set ℂ} (h : ∀ w ∈ E, ∀ z ∈ E, w / z ∈ D → w = z)
    {z w : ℂ} (hz : z ∈ E) (hw : w ∈ E) (hn : z ≠ 0)
    (he : w / z ∈ D) : w / z = 1 := by
  rw [h w hw z hz he, div_self hn]

theorem incompatible {f g : ℂ} (hf : f * star f = 1) (hg : g * star g = 1)
    (h : f * star g = 0) : False := by
  rcases mul_eq_zero.mp h with h1|h1
  · simp [h1] at hf
  · rw [h1, mul_zero] at hg
    exact zero_ne_one hg

omit [DecidableEq I] in
/-- On a finite homogeneous fibre the product of an eigenfunction
is an eigenfunction downstairs. -/
theorem descend (e : Equiv.Perm I) (f g : I → ℂ) (z : ℂ)
    (h : ∀ i, g (e i) = z * f i) :
    ∏ i, g i = z ^ Fintype.card I * ∏ i, f i := by
  rw [← Equiv.prod_comp e g]
  simp [h,prod_mul_distrib]

/-- On two finite supports of equal size, a surjective update cannot
identify two states. -/
theorem permutation {S : Type*} [Fintype S] (f : S → S)
    (h : Function.Surjective f) : Function.Bijective f :=
  ⟨Finite.injective_iff_surjective.mpr h, h⟩

theorem error {n q ρ η a : ℝ} (hn : 0 ≤ n) (hρ : 0 < 1-2*ρ-η)
    (hq : q ≤ ρ*n) (h : n-2*q-η*n ≤ a) :
    ((1-2*ρ-η)*n)^2 ≤ a^2 :=
  pow_le_pow_left₀ (mul_nonneg hρ.le hn) (by linarith) 2

end CompactTower
#print axioms CompactTower.unitary_contract
#print axioms CompactTower.toeplitz
#print axioms CompactTower.fibre_pair
#print axioms CompactTower.transversal
#print axioms CompactTower.incompatible
#print axioms CompactTower.descend
#print axioms CompactTower.permutation
#print axioms CompactTower.error
