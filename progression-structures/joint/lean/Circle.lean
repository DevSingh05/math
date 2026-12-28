import Mathlib.Tactic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
Finite estimates for the conditional dimension argument in Skew.tex.
The geometric sum bound and separation of irrational rotations at
a continued-fraction denominator are inputs to the estimates.
-/
namespace CircleClock
open Finset Filter Topology
open scoped InnerProductSpace

/-- A telescoping bound for inverse squared ranks in a separated block. -/
theorem ranks (n : ℕ) :
    ∑ j ∈ range n, 1 / ((j:ℝ)+1)^2 ≤ 2 := by
  calc
    _ ≤ ∑ j ∈ range n, (2/((j:ℝ)+1)-2/(((j+1:ℕ):ℝ)+1)) := by
      refine sum_le_sum fun j _ => ?_
      push_cast
      field_simp
      linarith
    _ = 2 - 2/((n:ℝ)+1) := by
      simpa using (sum_range_sub' (fun j : ℕ => 2/((j:ℝ)+1)) n)
    _ ≤ _ := sub_le_self _ (by positivity)

/-- After omitting the nearest term, the j-th distance is at least j/(4q).
This proves the full block bound before the Fourier weight is applied. -/
theorem block (n : ℕ) (q N : ℝ) (g r : ℕ → ℝ) (hq : 0 < q)
    (head : g 0 ≤ N^2)
    (hs : ∀ j < n, ((j:ℝ)+1)/(4*q) ≤ r (j+1))
    (hg : ∀ j < n, g (j+1) ≤ 1/r (j+1)^2) :
    ∑ j ∈ range (n+1), g j ≤ N^2 + 32*q^2 := by
  rw [sum_range_succ', add_comm]
  apply add_le_add head
  calc
    _ ≤ ∑ j ∈ range n, (4*q)^2 * (1/((j:ℝ)+1)^2) := by
      refine sum_le_sum fun j hj => ?_
      have h := mem_range.mp hj
      refine (hg j h).trans ?_
      have ht : 0 < ((j:ℝ)+1)/(4*q) := by positivity
      apply le_trans (one_div_le_one_div_of_le (pow_pos ht 2)
        (pow_le_pow_left₀ ht.le (hs j h) 2))
      rw [div_pow, one_div_div]
      exact le_of_eq (by ring)
    _ ≤ _ := by
      rw [← mul_sum]
      nlinarith [mul_le_mul_of_nonneg_left (ranks n) (sq_nonneg (4*q))]

/-- Sum arbitrary finite collections of consecutive high-frequency blocks.
Fourier decay of order two produces a fourth power in the squared norm. -/
theorem high (n m : ℕ) (q N F : ℝ) (g r : ℕ → ℕ → ℝ)
    (hq : 0 < q) (hF : 0 ≤ F)
    (head : ∀ b < m, g b 0 ≤ N^2)
    (hs : ∀ b < m, ∀ j < n, ((j:ℝ)+1)/(4*q) ≤ r b (j+1))
    (hg : ∀ b < m, ∀ j < n, g b (j+1) ≤ 1/r b (j+1)^2) :
    (∑ b ∈ range m, F/(((b:ℝ)+1)*q)^4 *
      ∑ j ∈ range (n+1), g b j) ≤ 2*F*(N^2+32*q^2)/q^4 := by
  let K := F*(N^2+32*q^2)/q^4
  have hk : 0 ≤ K := by unfold K; positivity
  calc
    _ ≤ ∑ b ∈ range m, K*(1/((b:ℝ)+1)^2) := by
      refine sum_le_sum fun b hb => ?_
      have ht := mem_range.mp hb
      refine (mul_le_mul_of_nonneg_left (block n q N _ _ hq
        (head b ht) (hs b ht) (hg b ht)) (by positivity : 0 ≤ F / (((b:ℝ)+1)*q)^4)).trans ?_
      calc
        _ = K * (1 / ((b:ℝ)+1)^4) := by
          unfold K
          rw [mul_pow]
          field_simp
        _ ≤ _ := by
          apply mul_le_mul_of_nonneg_left _ hk
          exact one_div_le_one_div_of_le (by positivity)
            (pow_le_pow_right₀ (by simp) (by norm_num))
    _ ≤ _ := by
      rw [← mul_sum]
      exact (mul_le_mul_of_nonneg_left (ranks m) hk).trans_eq (by unfold K; ring)

/-- The critical length can be a small fixed multiple of q squared. -/
theorem cutoff (q N F δ : ℝ) (hq : 0 < q) (hN : 0 ≤ N)
    (hF : 0 ≤ F) (h : N ≤ δ*q^2) :
    2*F*(N^2+32*q^2)/q^4 ≤ 2*F*(δ^2+32/q^2) := by
  calc
    _ ≤ 2*F*((δ*q^2)^2+32*q^2)/q^4 := by gcongr
    _ = _ := by field_simp

/-- The last dimension step, after conditional Cauchy--Schwarz.
The sequence of ranks and lengths may vary with the tolerance. -/
theorem rank_limit (x A B : ℝ) (hx : 0 ≤ x)
    (h : ∀ ε : ℝ, 0 < ε → ∃ r N : ℕ → ℝ,
       Tendsto (fun n => r n / Real.sqrt (N n)) atTop (𝓝 0) ∧
       ∀ n, x ≤ A * Real.sqrt (r n / Real.sqrt (N n)) + ε * B) :
    x = 0 := by
  have hb (ε : ℝ) (he : 0 < ε) : x ≤ ε * B := by
    obtain ⟨r,N,hr,hn⟩ := h ε he
    have ht := (hr.sqrt.const_mul A).add_const (ε*B)
    simp only [Real.sqrt_zero, mul_zero, zero_add] at ht
    exact ge_of_tendsto ht (Eventually.of_forall hn)
  have ht : Tendsto (fun ε : ℝ => ε*B) (𝓝[>] 0) (𝓝 0) := by
    have hu : Tendsto (fun ε : ℝ => ε) (𝓝[>] 0) (𝓝 0) :=
      tendsto_id.mono_left nhdsWithin_le_nhds
    simpa using hu.mul_const B
  exact le_antisymm (ge_of_tendsto ht (Eventually.mono self_mem_nhdsWithin (fun _ hi => hb _ hi))) hx

end CircleClock

#print axioms CircleClock.ranks
#print axioms CircleClock.block
#print axioms CircleClock.high
#print axioms CircleClock.cutoff
#print axioms CircleClock.rank_limit
