import Mathlib.Tactic

/-!
# Finite estimates for a collection of odd rotation blocks

The geometric displacement estimate starts with an arbitrary finite list of
inverse lengths. The stable mass and aligned-sign estimates are deterministic.
-/
namespace RotationBlocks
open Finset

/-- The tail of the inverse lengths, excluding the block itself. -/
theorem tail {n : ℕ} (z : ℕ → ℝ) (hn : ∀ i ≤ n, 0 ≤ z i)
    (hs : ∀ i < n, 512 * z (i+1) ≤ z i) :
    511 * ∑ i ∈ range n, z (i+1) ≤ z 0 - z n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [sum_range_succ]
    have a := ih (fun i hi => hn i (by omega)) (fun i hi => hs i (by omega))
    linarith [hs n (by omega)]

/-- Earlier copies in the same block, plus all larger sizes. -/
theorem drift {n : ℕ} (z a : ℕ → ℝ) (p : ℝ)
    (hn : ∀ i ≤ n, 0 ≤ z i) (h0 : 0 < z 0)
    (hs : ∀ i < n, 512 * z (i+1) ≤ z i)
    (ha : ∀ i < n, a i ≤ (1+1/128) * z (i+1))
    (hp : p ≤ z 0 / 128) :
    p + ∑ i ∈ range n, a i < z 0 / 32 := by
  have b := tail z hn hs
  have c : (∑ i ∈ range n, a i) ≤ (1+1/128) * ∑ i ∈ range n, z (i+1) := by
    rw [mul_sum]
    exact sum_le_sum fun i hi => ha i (mem_range.mp hi)
  linarith [hn n le_rfl]

/-- A ceiling multiplicity buys the required sum and respects the length budget. -/
theorem copies {H Q : ℝ} (hp : 0 < Q) :
    let b : ℝ := ⌈H / (128 * Q)⌉
    b * Q < Q + H / 128 ∧ H / 128 ≤ b * Q := by
  let b : ℝ := ⌈H / (128 * Q)⌉
  have hceil : H / (128 * Q) ≤ b := Int.le_ceil _
  have hlt : b < H / (128 * Q) + 1 := Int.ceil_lt_add_one _
  have hQ : 0 < 128 * Q := by positivity
  have hx := (div_le_iff₀ hQ).mp hceil
  have hy := (lt_div_iff₀ hQ).mp (show b - 1 < H / (128 * Q) by linarith)
  change b * Q < Q + H / 128 ∧ H / 128 ≤ b * Q
  constructor <;> linarith

/-- Choosing the common direction keeps at least half the stable multiplicity. -/
theorem direction {ι : Type*} (I : Finset ι) (w s : ι → ℝ)
    (hw : ∀ i ∈ I, 0 ≤ w i) (ho : ∀ i ∈ I, 1 ≤ |s i|) :
    (∑ i ∈ I, w i) ≤ 2 * max (∑ i ∈ I, w i * max (s i) 0)
      (∑ i ∈ I, w i * max (-s i) 0) := by
  have h : (∑ i ∈ I, w i) ≤ (∑ i ∈ I, w i * max (s i) 0) +
      ∑ i ∈ I, w i * max (-s i) 0 := by
    rw [← sum_add_distrib]
    refine sum_le_sum fun i hi => ?_
    rw [← mul_add]
    have a : 1 ≤ max (s i) 0 + max (-s i) 0 := by
      refine (ho i hi).trans ?_
      rcases le_total (s i) 0 with h|h
      · rw [abs_of_nonpos h, max_eq_right h, max_eq_left (by linarith : 0 ≤ -s i)]
        simp
      · rw [abs_of_nonneg h, max_eq_left h, max_eq_right (by linarith : -s i ≤ 0)]
        simp
    exact le_mul_of_one_le_right (hw i hi) a
  exact h.trans (by generalize (∑ i ∈ I, w i * max (s i) 0) = u
                    generalize (∑ i ∈ I, w i * max (-s i) 0) = v
                    linarith [le_max_left u v, le_max_right u v])

/-- Pigeonholing scales loses only a fixed factor. -/
theorem bucket (s : ℕ) : s + 1 ≤ (2:ℕ)^s := by
  induction s with
  | zero => simp
  | succ s ih => rw [pow_succ]; omega

/-- Separating the first denominator and the next two remainders. -/
theorem two_sizes {M q r q' s q'' : ℕ}
    (hq : 0 < q) (hM : q ≤ M) (hr : r = M % q)
    (hq' : 0 < q') (hr' : q' ≤ r) (hs : s = r % q')
    (hq'' : q'' ≤ s) : 2 * r ≤ M ∧ 2 * q'' < q := by
  have split (u v : ℕ) (hv : 0 < v) (hu : v ≤ u) : 2 * (u % v) ≤ u := by
    have h := Nat.mod_lt u hv
    have b : 1 ≤ u / v := (Nat.le_div_iff_mul_le hv).mpr (by simpa)
    have c := Nat.mul_le_mul_left v b
    have d := Nat.mod_add_div u v
    omega
  have t := split M q hq hM
  have t' := split r q' hq' hr'
  have u := Nat.mod_lt M hq
  omega

#print axioms tail
#print axioms drift
#print axioms copies
#print axioms direction
#print axioms bucket
#print axioms two_sizes
end RotationBlocks
