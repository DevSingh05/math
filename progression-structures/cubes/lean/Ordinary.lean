import Mathlib.Tactic

/-! Shortening a cyclic direction, projecting a residue mask, and
the second-moment estimate for disjoint blocks. -/
namespace OrdinarySteps
open Finset
variable {G J : Type*} [AddCommGroup G] [Fintype G]

theorem translated (A : G → ℝ) (v : G) : ∑ u, A (u+v) = ∑ u, A u := by
  simpa using Equiv.sum_comp (Equiv.addRight v) A

theorem full (A : G → ℝ) :
    ∑ u, ∑ h, A u * A (u+h) = (∑ u, A u)^2 := by
  simp_rw [← mul_sum, show ∀ u : G, (∑ h, A (u+h)) = ∑ h, A h from
     fun u => by simpa using Equiv.sum_comp (Equiv.addLeft u) A]
  rw [← sum_mul,sq]

theorem shorter (A : G → ℝ) (S : Finset J) (v : J → G) :
    (S.card:ℝ)^2 * (∑ u, A u)^2 ≤
       (Fintype.card G:ℝ) * ∑ u, (∑ j ∈ S, A (u + v j))^2 := by
  have h := sum_mul_sq_le_sq_mul_sq (univ : Finset G)
    (fun _ => (1:ℝ)) (fun u => ∑ j ∈ S, A (u + v j))
  simp only [one_mul,one_pow,sum_const,nsmul_eq_mul,mul_one,card_univ] at h
  rw [sum_comm] at h
  simpa [translated, mul_pow] using h

theorem paired (A : G → ℝ) (S : Finset J) (v : J → G) :
    ∑ u, (∑ j ∈ S, A (u + v j))^2 =
       ∑ u, ∑ i ∈ S, ∑ j ∈ S, A (u+v i) * A (u+v j) := by
  simp only [sq,sum_mul,mul_sum]
  exact sum_congr rfl fun _ _ => sum_comm

theorem shift_difference (A : G → ℝ) (v w : G) :
    ∑ u, A (u+v) * A (u+w) = ∑ u, A u * A (u+(w-v)) := by
  rw [← translated (fun u => A u * A (u+(w-v))) v]
  exact sum_congr rfl fun i _ => by rw [show i+v+(w-v)=i+w by abel]

theorem centred {I : Type*} [Fintype I] (S : Finset J) (f : J → I → ℝ)
    (c : ℝ) (p : I → ℝ) (h : ∀ j ∈ S, ∑ i, p i * f j i = c) :
    (S.card:ℝ) * c = ∑ i, p i * ∑ j ∈ S, f j i := by
  simp_rw [mul_sum]
  rw [sum_comm]
  simpa using (sum_congr (s₁ := S) (s₂ := S) rfl h).symm

theorem blocks {I : Type*} [Fintype I] (S : Finset J) (f : J → I → ℝ)
    (K e : ℝ) (diag : ∀ j ∈ S, ∑ i, f j i ^ 2 ≤ K)
    (off : ∀ j ∈ S, ∀ k ∈ S, k ≠ j → ∑ i, f j i * f k i ≤ e) (he : 0 ≤ e) :
    ∑ i, (∑ j ∈ S, f j i)^2 ≤ (S.card:ℝ)*K + (S.card:ℝ)^2*e := by
  classical
  simp only [sq,sum_mul,mul_sum]
  rw [sum_comm]
  calc
    _ ≤ ∑ j ∈ S, ∑ k ∈ S, ((if k = j then K else 0)+e) := by
      refine sum_le_sum fun j hj => ?_
      rw [sum_comm]
      apply sum_le_sum
      intro k hk
      split_ifs with h
      · subst k
        simp_rw [← sq]
        exact le_trans (diag j hj) (le_add_of_nonneg_right he)
      · simpa only [zero_add] using off k hk j hj (Ne.symm h)
    _ = _ := by
      simp only [sum_add_distrib, sum_ite_eq', sum_const,nsmul_eq_mul]
      rw [sum_congr rfl (show ∀ j ∈ S, (if j ∈ S then K else 0) = K from
        fun j hj => if_pos hj)]
      simp [mul_assoc]

end OrdinarySteps
#print axioms OrdinarySteps.translated
#print axioms OrdinarySteps.full
#print axioms OrdinarySteps.shorter
#print axioms OrdinarySteps.paired
#print axioms OrdinarySteps.shift_difference
#print axioms OrdinarySteps.centred
#print axioms OrdinarySteps.blocks
