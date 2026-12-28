import Mathlib.Tactic

namespace Offsets
open Finset

/-- If the off-diagonal entries are at most -η and the diagonal
entries are 1, the total is negative once the set is large enough. -/
theorem clique {ι : Type*} [DecidableEq ι] (s : Finset ι)
    (G : ι → ι → ℝ) (η : ℝ) (hη : 1 < ((s.card:ℝ)-1)*η)
    (hne : s.Nonempty)
    (diag : ∀ i ∈ s, G i i = 1)
    (pos : 0 ≤ ∑ i ∈ s, ∑ j ∈ s, G i j) :
    ∃ i ∈ s, ∃ j ∈ s, i ≠ j ∧ -η < G i j := by
  by_contra! h
  apply not_lt_of_ge pos
  refine sum_neg ?_ hne
  intro i hi
  rw [← add_sum_erase _ _ hi, diag i hi]
  have e : (∑ j ∈ s.erase i, G i j) ≤ ∑ _j ∈ s.erase i, -η := by
    apply sum_le_sum
    intro j hj
    exact h i hi j (mem_erase.mp hj).2 (mem_erase.mp hj).1.symm
  rw [sum_const, nsmul_eq_mul, card_erase_of_mem hi,
      Nat.cast_sub (card_pos.mpr hne), Nat.cast_one] at e
  linarith

/-- The lower bound is simultaneous over all nonnegative weights. -/
theorem quadratic {ι : Type*} [DecidableEq ι] (s : Finset ι)
    (G : ι → ι → ℝ) (v : ι → ℝ) (δ : ℝ) (hd : 0 ≤ δ)
    (hv : ∀ i, 0 ≤ v i) (diag : ∀ i, G i i = 1)
    (cross : ∀ i j, i ≠ j → -δ ≤ G i j) :
    (1-δ*s.card)*(∑ i ∈ s, (v i)^2) ≤
    ∑ i ∈ s, ∑ j ∈ s, v i * v j * G i j := by
  have h : ∀ i j, (if i=j then (v i)^2 else 0) -
      δ/2*((v i)^2 + (v j)^2) ≤ v i * v j * G i j := by
    intro i j
    by_cases hij : i=j
    · subst j
      rw [diag, if_pos rfl]
      nlinarith [mul_nonneg hd (sq_nonneg (v i))]
    · rw [if_neg hij]
      have e := mul_le_mul_of_nonneg_left (cross i j hij) (mul_nonneg (hv i) (hv j))
      nlinarith [mul_nonneg hd (sq_nonneg (v i-v j))]
  refine le_trans ?_ (sum_le_sum (s:=s) (fun i _ => sum_le_sum (s:=s) (fun j _ => h i j)))
  simp_rw [sum_sub_distrib]
  have e : ∀ i ∈ s, (∑ j ∈ s, if i=j then (v i)^2 else 0) = (v i)^2 := by
    intro i hi
    simp [hi]
  rw [sum_congr rfl e]
  simp_rw [← mul_sum, sum_add_distrib, sum_const, nsmul_eq_mul, ← mul_sum]
  exact le_of_eq (by ring)

/-- Relation between optimized fraction of equal pairs and squared sums. -/
theorem pair (x y : ℤ) (hx : x.natAbs = 1) (hy : y.natAbs = 1) :
    (x+y)^2 = if x=y then 4 else 0 := by
  have h₁ : x=1 ∨ x = -1 := by omega
  have h₂ : y=1 ∨ y = -1 := by omega
  rcases h₁ with rfl | rfl <;> rcases h₂ with rfl | rfl <;> norm_num

theorem triangle (x y z : ℤ)
    (hx : x.natAbs = 1) (hy : y.natAbs = 1) (hz : z.natAbs = 1) :
    (1:ℕ) ≤ (if x=y then 1 else 0)+(if y=z then 1 else 0)+(if x=z then 1 else 0) := by
  split_ifs <;> omega

#print axioms clique
#print axioms quadratic
#print axioms pair
#print axioms triangle
end Offsets
