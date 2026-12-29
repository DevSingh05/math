import Mathlib.Tactic

/-!
Dimension bookkeeping in the common-relation proof of Windows.
The linear algebra inputs are expressed as the quotient dimensions.
-/
namespace RankCost
open Finset

/-- H sites contain floor(H/t) disjoint runs. If every run requires
D exceptions, and fewer than k are available, the dimension cost is small. -/
theorem run (H t k D : ℕ) (ht : 0 < t) (hl : t ≤ H)
    (h : H / t * D < k) : H*D ≤ 2*k*t := by
  have hu := Nat.lt_mul_div_succ H ht
  have lo := Nat.le_div_iff_mul_le ht |>.mpr (show 1*t ≤ H by simpa)
  have hx : H ≤ 2*(H/t)*t := by nlinarith [Nat.mul_le_mul_right t lo]
  nlinarith [Nat.mul_le_mul_right D hx, Nat.mul_le_mul_right t h.le]

/-- The first crossing of the ambient dimension cannot occur. -/
theorem never (a n k H : ℕ) (deg dim : ℕ → ℕ)
    (hk : 0 < k) (hH : 4*n ≤ H) (d0 : deg 0 = 0) (v0 : dim 0 + k = n)
    (step : ∀ i < a, deg (i+1) < deg i + n)
    (lower : ∀ i ≤ a, min n (deg i) ≤ dim i)
    (growth : ∀ i < a, H*dim (i+1) + 2*k*deg i ≤ H*dim i + 2*k*deg (i+1)) :
    deg a < n := by
  have bound (i : ℕ) (hi : i ≤ a) :
      H*dim i ≤ H*dim 0 + 2*k*deg i ∧ deg i < n := by
    induction i with
    | zero => simp [d0]; omega
    | succ i ih =>
      obtain ⟨h1,h2⟩ := ih (by omega)
      have hc : H*dim (i+1) ≤ H*dim 0 + 2*k*deg (i+1) := by
        linarith [growth i hi]
      refine ⟨hc, ?_⟩
      have hd : deg (i+1) < 2*n := by linarith [step i hi]
      by_contra! bad
      have he := lower (i+1) hi
      rw [min_eq_left bad] at he
      nlinarith [Nat.mul_le_mul_left H he, Nat.mul_le_mul_right k hH,
        Nat.mul_lt_mul_of_pos_left hd (by omega : 0 < 2*k)]
  exact (bound _ le_rfl).2

/-- Product of the conditional lower bounds for choosing independent rows. -/
theorem draws (n : ℕ) (B : ℝ) (hB : 0 < B) (p : ℕ → ℝ)
    (hp : ∀ i < n, (i+1:ℝ)/B ≤ p i) :
    (n.factorial:ℝ)/B^n ≤ ∏ i ∈ range n, p i := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [prod_range_succ,Nat.factorial_succ,Nat.cast_mul,Nat.cast_add,Nat.cast_one,pow_succ]
    calc
      _ = (n.factorial:ℝ)/B^n * ((n:ℝ)+1)/B := by ring
      _ = (n.factorial:ℝ)/B^n * (((n:ℝ)+1)/B) := by ring
      _ ≤ _ := mul_le_mul (ih fun i hi => hp i (by omega))
        (hp n (by omega)) (by positivity)
        (le_trans (by positivity) (ih fun i hi => hp i (by omega)))

/-- The arithmetic-geometric mean and determinant estimates after logs.
The argument uses k equal arcs, m vectors per arc and a complementary space. -/
theorem localize (n k m : ℝ) (d g mass logtwo lognorm : ℝ)
    (hm : 0 < m)
    (hgram : -k*m*logtwo + d ≤ (n-k*m)*g + (k*m*lognorm + m*mass)) :
    d/m - k*logtwo - (n-k*m)*g/m - k*lognorm ≤ mass := by
  field_simp
  linarith

end RankCost
#print axioms RankCost.run
#print axioms RankCost.never
#print axioms RankCost.draws
#print axioms RankCost.localize
