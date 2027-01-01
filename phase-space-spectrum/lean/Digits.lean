import Frequencies
import Dimension

/-!
# The digit-count input to the dimension theorem

In a block the first three positions are control, frozen and free.
Thereafter the free count is obtained by rounding down a fixed slope.
-/
open Filter Topology PhaseDimension
noncomputable section
namespace PhaseDigits

def count (t : ℕ) (θ : ℝ) : ℝ :=
  if t < 3 then 0 else 1 + ⌊((t:ℝ)-3)*θ⌋

theorem discrepancy (t : ℕ) {θ : ℝ} (h : 0 ≤ θ ∧ θ ≤ 1) :
    |count t θ - (t:ℝ)*θ| ≤ 3 := by
  unfold count
  split
  · rename_i ht
    have ht' : (t:ℝ) < 3 := by exact_mod_cast ht
    rw [zero_sub, abs_neg,abs_of_nonneg (mul_nonneg (Nat.cast_nonneg _) h.1)]
    exact (mul_le_of_le_one_right (Nat.cast_nonneg _) h.2).trans ht'.le
  · rw [abs_le]
    constructor <;> linarith only [h.1,h.2,Int.floor_le (((t:ℝ)-3)*θ),
      Int.lt_floor_add_one (((t:ℝ)-3)*θ)]

theorem frequency_pair {N : ℕ → ℕ} {f r : ℕ → ℝ} {a b : ℝ}
    (hg : StrictMono N)
    (hN : Tendsto (fun k => (N k : ℝ) / N (k+1)) atTop (𝓝 0))
    (hf : ∀ n, 0 ≤ f n ∧ f n ≤ n)
    (hr : ∀ k, 0 ≤ r k ∧ r k ≤ 1)
    (he : ∀ k n, N k ≤ n → n ≤ N (k+1) →
      f n - f (N k) = count (n - N k) (r k))
    (hu : Tendsto (fun k => r (2 * k)) atTop (𝓝 a))
    (hv : Tendsto (fun k => r (2 * k + 1)) atTop (𝓝 b))
    (hab : a ≤ b) :
    Pair (fun n : ℕ => f n/n) a b := by
  have he' : ∀ k n, N k ≤ n → n ≤ N (k+1) →
      |f n - f (N k) - ((n : ℝ) - N k) * r k| ≤ 3 := by
    intro k n h₁ h₂
    rw [he k n h₁ h₂, ← Nat.cast_sub h₁]
    exact discrepancy _ (hr k)
  have hz : Tendsto (Frequencies.density (fun _ => 3)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  have H : Frequencies.Blocks N f r (fun _ => 3) a b := ⟨hg,hN,hf,hr,he',hz,hu,hv,hab⟩
  exact ⟨isBoundedUnder_of_eventually_ge ((H.eventual_band zero_lt_one).mono fun _ h => h.1),
    isBoundedUnder_of_eventually_le ((H.eventual_band zero_lt_one).mono fun _ h => h.2),
    H.limits.1,H.limits.2⟩

#print axioms discrepancy
#print axioms frequency_pair
end PhaseDigits
