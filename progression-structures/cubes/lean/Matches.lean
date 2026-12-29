import Mathlib.Tactic

/-! Finite identities in the pair prediction and periodic-template comparison. -/
namespace PairPrediction
open Finset

theorem recenter (u v a b : ℂ) (hu : u * star u = 1) (hv : v * star v = 1) :
    u * star v * (star u * a * star (star v * b)) = a * star b := by
  rw [star_mul, star_star]
  calc
    _ = (u * star u) * (v * star v) * (a * star b) := by ring
    _ = _ := by rw [hu, hv, one_mul, one_mul]

theorem pair_law (a b x y : ℝ) :
    (1 + a*x) / 2 * ((1 + b*y) / 2) =
      (1 + a*x + b*y + a*b*(x*y))/4 := by ring

theorem reveal {a t : ℝ} :
    ((1 + a*t)/4 - (1 - a*t)/4) / (1/2) = a*t := by ring

theorem majority (x : ℝ) : ∃ t : ℝ, (t = 1 ∨ t = -1) ∧ t*x = |x| := by
  rcases le_total 0 x with h | h
  · exact ⟨1, Or.inl rfl, by rw [one_mul, abs_of_nonneg h]⟩
  · exact ⟨-1, Or.inr rfl, by rw [neg_one_mul, abs_of_nonpos h]⟩

theorem lost_ends {N M r : ℕ} (hr : r+M ≤ N)
    (f : ℕ → ℝ) {D : ℝ} (hf : ∀ i, f i ≤ D) :
    (∑ n ∈ range N, f n) - ((N:ℝ)-M)*D ≤ ∑ b ∈ range M, f (r+b) := by
  let k := N-(r+M)
  have hk : N = r+M+k := by dsimp [k]; omega
  have hi : (∑ i ∈ range r, f i) ≤ (r:ℝ)*D := by
    simpa using (sum_le_sum (s := range r) (fun i _ => hf i))
  have hj : (∑ i ∈ range k, f (r+M+i)) ≤ (k:ℝ)*D := by
    simpa using (sum_le_sum (s := range k) (fun i _ => hf (r+M+i)))
  rw [hk, sum_range_add, sum_range_add]
  push_cast
  linarith only [hi, hj]

/-- One offset attains the mean of the scores of the pL possible block alignments.
There are M=N-pL+1 possible full-block starts. f(n) is the absolute sum of
a length L row starting at n and D bounds the size of that sum. -/
theorem offset {p L N M : ℕ} (hp : 0 < p) (hl : 0 < L)
    (hm : p*L+M = N+1) (f : ℕ → ℝ) {D : ℝ} (hf : ∀ i, f i ≤ D) :
    ∃ u < p*L,
       (∑ n ∈ range N, f n) - ((N:ℝ)-M)*D ≤
          (L:ℝ) * ∑ b ∈ range M with b % (p*L) = u, ∑ r ∈ range p, f (r+b) := by
  have he : 0 < p*L := Nat.mul_pos hp hl
  have hpl : p ≤ p*L := by simpa using Nat.mul_le_mul_left p hl
  let B := (∑ n ∈ range N, f n) - ((N:ℝ)-M)*D
  have hlo : (p:ℝ)*B ≤ ∑ b ∈ range M, ∑ r ∈ range p, f (r+b) := by
    rw [sum_comm]
    have ha : ∀ r ∈ range p, B ≤ ∑ b ∈ range M, f (r+b) := by
      intro r hr
      rw [mem_range] at hr
      exact lost_ends (by omega) f hf
    simpa using sum_le_sum ha
  by_contra! h
  have hs : (∑ u ∈ range (p*L), (L:ℝ) *
       ∑ b ∈ range M with b % (p*L) = u, ∑ r ∈ range p, f (r+b)) <
       ∑ _u ∈ range (p*L), B :=
    sum_lt_sum_of_nonempty (nonempty_range_iff.mpr he.ne') (fun i hi => h i (mem_range.mp hi))
  have hmap : ∀ b ∈ range M, b % (p*L) ∈ range (p*L) :=
    fun b _ => mem_range.mpr (Nat.mod_lt b he)
  rw [← mul_sum, sum_fiberwise_of_maps_to hmap, sum_const, card_range, nsmul_eq_mul] at hs
  rw [Nat.cast_mul] at hs
  change _ < (p:ℝ)*L*B at hs
  have := mul_le_mul_of_nonneg_left hlo (Nat.cast_nonneg (α:=ℝ) L)
  linarith only [hs, this]

end PairPrediction
#print axioms PairPrediction.recenter
#print axioms PairPrediction.pair_law
#print axioms PairPrediction.reveal
#print axioms PairPrediction.majority
#print axioms PairPrediction.lost_ends
#print axioms PairPrediction.offset
