import Mathlib.Tactic

/-! Finite estimates for the simultaneous tests in Broad. -/
namespace Broad
open Finset Real

variable {ι β : Type*}

/-- Number of pairs of centres from two grids, using the difference
map and the bound on each of its fibres. -/
theorem centre_pairs [DecidableEq β] (s : Finset ι) (diff : ι → β)
    (vals : Finset β) {g : ℕ} {d q r t : ℝ}
    (maps : ∀ a ∈ s, diff a ∈ vals)
    (fibre : ∀ b ∈ vals, (s.filter fun a => diff a = b).card ≤ g)
    (width : g * (vals.card : ℝ) ≤ 2*d*q*(r+t)) :
    (s.card : ℝ) ≤ 2*d*q*(r+t) := by
  have h := card_le_mul_card_image_of_maps_to maps g fibre
  exact le_trans (by exact_mod_cast h : (s.card : ℝ) ≤ g * (vals.card : ℝ)) width

theorem radius_overlap {r t : ℝ} (hr : 0 ≤ r) (ht : 0 ≤ t) :
    (r+t) * min r t ≤ 2*r*t := by
  rcases le_total r t with h | h
  · rw [min_eq_left h]
    nlinarith
  · rw [min_eq_right h]
    nlinarith

/-- Cost of the distinct-centre contribution for one pair of steps. -/
theorem distinct_cost {r t d q l k A m : ℝ}
    (hr : 0 ≤ r) (ht : 0 ≤ t) (hd : 0 ≤ d) (hq : 0 ≤ q)
    (hl : 0 ≤ l) (hk : 0 ≤ k) (hm : m ≤ 2*d*q*(r+t))
    (ar : d*l*r ≤ A) (at' : q*k*t ≤ A) :
    m * (2*l*k*min r t) ≤ 8*A^2 := by
  calc
    _ ≤ 2*d*q*(r+t) * (2*l*k*min r t) := by gcongr
    _ = (4*d*q*l*k) * ((r+t) * min r t) := by ring
    _ ≤ (4*d*q*l*k) * (2*r*t) :=
      mul_le_mul_of_nonneg_left (radius_overlap hr ht) (by positivity)
    _ = 8 * ((d*l*r)*(q*k*t)) := by ring
    _ ≤ 8 * (A*A) := by
      exact mul_le_mul_of_nonneg_left (mul_le_mul ar at' (by positivity)
        (le_trans (by positivity) ar)) (by norm_num)
    _ = _ := by ring

theorem equal_cost (s : Finset ι) (f : ι → ℝ) {K : ℕ} {R : ℝ}
    (hs : s.card ≤ K) (hR : 0 ≤ R)
    (lo : ∀ i ∈ s, 0 ≤ f i) (hi : ∀ i ∈ s, f i ≤ R) :
    (∑ i ∈ s, f i)^2 ≤ K*R*(∑ i ∈ s, f i) := by
  have bound : (∑ i ∈ s, f i) ≤ (K : ℝ)*R := by
    apply (sum_le_card_nsmul s f R hi).trans
    rw [nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast hs) hR
  rw [sq]
  exact mul_le_mul_of_nonneg_right bound (sum_nonneg lo)

theorem weighted_sum (s : Finset ι) (w : ι → ℝ) (cost : ι → ι → ℝ)
    {A : ℝ} (hw : ∀ i ∈ s, 0 ≤ w i)
    (h : ∀ i ∈ s, ∀ j ∈ s, cost i j ≤ 8*A^2) :
    (∑ i ∈ s, ∑ j ∈ s, w i * w j * cost i j) ≤
      (∑ i ∈ s, w i)^2 * (8*A^2) := by
  calc
    _ ≤ ∑ i ∈ s, ∑ j ∈ s, w i * w j * (8*A^2) :=
      sum_le_sum fun i hi => sum_le_sum fun j hj =>
        mul_le_mul_of_nonneg_left (h i hi j hj) (mul_nonneg (hw i hi) (hw j hj))
    _ = _ := by
      simp_rw [← sum_mul, ← mul_sum, sq]
      rw [← sum_mul]

theorem retained {W loss δ K : ℝ} {n : ℕ}
    (hs : (n:ℝ)*δ ≤ W) (hd : 0 < δ) (hk : 0 < K)
    (h : loss ≤ n * (2 / (δ*K))) :
    loss ≤ W * (2 / (δ^2*K)) := by
  apply h.trans
  field_simp
  linarith

theorem spectral_gap {a γ ε : ℝ} (ha : 0 < a) (he : 0 < ε)
    (hg : 1-ε/(2*a) < γ) : a-ε < γ*a := by
  field_simp at hg
  linarith

theorem high_starts {N m ε l v : ℝ}
    (low : N*l*(v^2+ε/2) ≤ N*(v^2*l)+m*l^2)
    (hl : 0 < l) :
    ε*N/(2*l) ≤ m := by
  rw [div_le_iff₀ (by positivity)]
  apply le_of_mul_le_mul_left _ hl
  linarith

theorem log_sq {t : ℝ} (ht : 1 ≤ t) : (log t)^2 ≤ t-1 := by
  have hx := log_nonneg ht
  have h := Real.sum_le_exp_of_nonneg hx 4
  rw [exp_log (by linarith)] at h
  norm_num [Finset.sum_range_succ, Nat.factorial] at h
  nlinarith [mul_nonneg hx (sq_nonneg (log t - 3/2))]

theorem entropy_part {p : ℝ} (hp : 0 ≤ p) (ht : p ≤ 1) :
    p * log (p⁻¹) ≤ √(p*(1-p)) := by
  rcases hp.eq_or_lt with h | h
  · subst p
    simp
  have t : 1 ≤ p⁻¹ := by rw [one_le_inv₀ h]; exact ht
  have hprod := mul_le_mul_of_nonneg_left (log_sq t) (sq_nonneg p)
  have hsq : p^2 * (p⁻¹ - 1) = p*(1-p) := by field_simp
  rw [hsq, ← mul_pow] at hprod
  exact Real.le_sqrt_of_sq_le hprod

theorem binary_bound {p : ℝ} (hp : 0 ≤ p) (ht : p ≤ 1) :
    p * log (p⁻¹) + (1-p)*log ((1-p)⁻¹) ≤ √(4*p*(1-p)) := by
  have h₁ := entropy_part hp ht
  have h₂ := entropy_part (sub_nonneg.mpr ht) (sub_le_self 1 hp)
  rw [sub_sub_cancel, mul_comm (1-p) p] at h₂
  rw [mul_assoc, sqrt_mul (by norm_num : (0:ℝ) ≤ 4), show √(4:ℝ) = 2 by norm_num]
  linarith

theorem innovation {N V H L : ℝ} (hn : 0 < N) (hv : 0 ≤ V)
    (hh : H ≤ √(N*V)) (hL : 0 ≤ L) (he : V ≤ √(N*V)*L) :
    H/N ≤ L := by
  rw [div_le_iff₀ hn]
  apply hh.trans
  rcases hv.eq_or_lt with h | h
  · subst V
    simp [mul_nonneg hL hn.le]
  apply le_of_mul_le_mul_left _ (show 0 < √(N*V) by positivity)
  rw [← sq, Real.sq_sqrt (by positivity)]
  nlinarith [mul_le_mul_of_nonneg_left he hn.le]

/-- The mass estimate produced by splitting into a small neighbourhood
and its complement forces the limiting absolutely continuous mass. -/
theorem mass_limit {η a : ℝ} (ha : 0 ≤ a)
    (h : ∀ s : ℝ, 0 < s → η ≤ √s + √(a+s)) : η ≤ √a := by
  by_contra! bad
  let d := (η - √a)/3
  have hd : 0 < d := by unfold d; linarith
  have hs : √(a+d^2) ≤ √a + d := by
    rw [Real.sqrt_le_iff]
    constructor
    · positivity
    · nlinarith [Real.sq_sqrt ha, mul_nonneg (Real.sqrt_nonneg a) hd.le]
  have hm := h (d^2) (by positivity)
  rw [Real.sqrt_sq hd.le] at hm
  unfold d at hs hm
  linarith

/-- A common score limit along a subsequence contradicts the
failure of a single integer length. -/
theorem common_length {α ε v l T : ℝ} (hl : 0 < l)
    (ha : v^2 + 2*ε = α) (he : 0 < ε)
    (low : l*(α-ε) ≤ T) : v^2*l < T := by
  nlinarith

/-- Pairing two sign words preserves flat averaged Fourier mass
under the two concatenations. -/
theorem paired (a b c d : ℝ) :
    ((a+c)^2 + (b+d)^2) + ((a-c)^2 + (b-d)^2) =
      2*((a^2+b^2) + (c^2+d^2)) := by ring

#print axioms mass_limit
#print axioms common_length
#print axioms paired
#print axioms centre_pairs
#print axioms radius_overlap
#print axioms distinct_cost
#print axioms equal_cost
#print axioms weighted_sum
#print axioms retained
#print axioms spectral_gap
#print axioms high_starts
#print axioms log_sq
#print axioms entropy_part
#print axioms binary_bound
#print axioms innovation
end Broad
