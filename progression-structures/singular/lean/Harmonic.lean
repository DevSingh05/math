import Mathlib.Tactic

/-! Finite estimates for the multiscale argument in "A half-scale bound
for returns of a sign sequence". The spectral and entropy inputs are
hypotheses. In the sums the transition from depth j to j+1 has index j. -/
open Finset
namespace ReturnBudget

/-- Discrete integration by parts with the last weight separated. -/
theorem abel (a w : ℕ → ℝ) (n : ℕ) :
    ∑ j ∈ range (n+1), w j * a j =
      w n * (∑ j ∈ range (n+1), a j) +
      ∑ i ∈ range n, (w i - w (i+1)) * ∑ j ∈ range (i+1), a j := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [sum_range_succ _ (n+1), ih, sum_range_succ _ (n+1),
        sum_range_succ (fun i => (w i - w (i+1)) * ∑ j ∈ range (i+1), a j) n]
    ring

/-- A lower bound on every prefix gives the same weighted estimate
for decreasing nonnegative weights, with a single error. -/
theorem prefix_weight (a w : ℕ → ℝ) (n : ℕ) (K : ℝ)
    (hn : 0 ≤ w n) (hd : Antitone w)
    (lp : ∀ i ≤ n, -K ≤ ∑ j ∈ range (i+1), a j) :
    -K * w 0 ≤ ∑ j ∈ range (n+1), w j * a j := by
  have h1 := mul_le_mul_of_nonneg_left (lp n le_rfl) hn
  have h2 : ∑ i ∈ range n, (w i-w (i+1)) * (-K) ≤
      ∑ i ∈ range n, (w i-w (i+1)) * ∑ j ∈ range (i+1), a j := by
    refine sum_le_sum fun i hi => mul_le_mul_of_nonneg_left (lp i ?_) ?_
    · exact le_of_lt (mem_range.mp hi)
    · exact sub_nonneg.mpr (hd (Nat.le_succ i))
  have tel : (∑ i ∈ range n, (w i-w (i+1))) = w 0 - w n := by
    have z := sum_range_sub w n
    rw [sum_sub_distrib] at z ⊢
    linarith only [z]
  rw [← sum_mul,tel] at h2
  rw [abel]
  linarith only [h1,h2]

theorem half_weight (u w : ℕ → ℝ) (n : ℕ) (K : ℝ)
    (hk : 0 ≤ K) (hn : 0 ≤ w n) (hd : Antitone w) (hu : w 0 ≤ 1)
    (lo : ∀ i ≤ n, ((i:ℝ)+1)/2-K ≤ ∑ j ∈ range (i+1), u j) :
    (∑ j ∈ range (n+1), w j)/2 - K ≤ ∑ j ∈ range (n+1), w j*u j := by
  have h := prefix_weight (fun i => u i - 1/2) w n K hn hd (by
    intro i hi
    rw [sum_sub_distrib, sum_const, card_range, nsmul_eq_mul, Nat.cast_succ]
    linarith [lo i hi])
  simp_rw [mul_sub] at h
  rw [sum_sub_distrib, ← sum_mul] at h
  nlinarith only [h,hk,hu]

/-- Dyadically clipped weights. -/
theorem clip (w : ℕ → ℝ) (hd : Antitone w) (M : ℕ) :
    Antitone (fun i => w (min (2*(i+1)) M)) := by
  intro i j hij
  apply hd
  omega

/-- The sum of the even-indexed weights controls the whole sum. -/
theorem even_sum (w : ℕ → ℝ) (hd : Antitone w) (n : ℕ) :
    (∑ i ∈ range (2*n+1), w (i+1)) ≤
    w 1 + 2 * ∑ i ∈ range n, w (2*(i+1)) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [show 2*(n+1)+1=2*n+1+1+1 by omega, sum_range_succ, sum_range_succ,
        sum_range_succ _ n]
    have h := hd (show 2*n+2 ≤ 2*n+3 by omega)
    rw [show 2*(n+1)=2*n+2 by omega]
    linarith

theorem joined (C M V H K U W : ℝ) (hc : 0 < C)
    (lo : M/2-K ≤ H) (cover : M/2-K ≤ V)
    (hi : H ≤ M-V-C*U+K) (weighted : W/2-K ≤ U) :
    C*W ≤ (6+2*C)*K := by
  nlinarith only [lo,cover,hi,mul_le_mul_of_nonneg_left weighted hc.le]

theorem tail_budget (W M T S R A B : ℝ)
    (h : W ≤ A) (hm : 0 < M) (hb : 0 ≤ B)
    (hr : M*R ≤ (T-M)*W) (ht : T ≤ B*M) (hw : 0 ≤ W)
    (total : S ≤ W+R) : S ≤ B*A := by
  apply le_of_mul_le_mul_left _ hm
  nlinarith only [hr, mul_le_mul_of_nonneg_right h (mul_nonneg hb hm.le),
    mul_le_mul_of_nonneg_right ht hw, mul_le_mul_of_nonneg_left total hm.le]

theorem gain_at_scale (x v s c : ℝ) (hs : 0 < s)
    (small : 0 < x) (h : x ≤ c*s) (cost : v = 1/x) :
    1/s ≤ c*v := by
  rw [cost]
  field_simp
  simpa only [mul_comm] using h

/-- If the next family of centres is separated by at least h and
each interval has radius r, at most one of its members can meet
the earlier interval of diameter d when d + 2r < h. -/
theorem successor {a b s t r d h : ℝ}
    (ha : |a-s| ≤ r) (hb : |t-b| ≤ r) (hst : |s-t| ≤ d)
    (gap : d + 2*r < h) : |a-b| < h := by
  rw [abs_le] at ha hb hst
  rw [abs_lt]
  constructor <;> linarith

theorem atom_energy (a d k E : ℝ) (ha : 0 ≤ a) (hd : 0 ≤ d)
    (hk : d/20 ≤ k) (bound : a*k^2 ≤ E) : a*d^2/400 ≤ E := by
  nlinarith only [bound, mul_le_mul_of_nonneg_left
    (mul_self_le_mul_self (by linarith : 0 ≤ d/20) hk) ha]

/-- The finite multiscale comparison. Here a j = 1 / C_j², u i
indicates an uncovered transition, V is the covered length and H
is the terminal entropy. The common error K includes the cost of
the O(log M) pieces. -/
theorem multiscale (a u : ℕ → ℝ) (n : ℕ) {c K V H : ℝ}
    (hc : 0 < c) (hk : 0 ≤ K) (hnn : ∀ j, 0 ≤ a j)
    (hd : Antitone a) (hu : ∀ j, a j ≤ 1)
    (prefix_count : ∀ i ≤ n, ((i:ℝ)+1)/2-K ≤ ∑ j ∈ range (i+1), u j)
    (entropy : ((n:ℝ)+1)/2-K ≤ H)
    (cover : ((n:ℝ)+1)/2-K ≤ V)
    (deficit : H ≤ (n:ℝ)+1-V-
        c*(∑ j ∈ range (n+1), a (min (2*(j+1)) (n+1))*u j) + K) :
    c*((∑ j ∈ range (n+1), a (j+1))-1) ≤ (12+4*c)*K := by
  let w := fun i => a (min (2*(i+1)) (n+1))
  have weighted := half_weight u w n K hk (hnn _) (clip a hd (n+1)) (hu _) prefix_count
  have upper := joined c ((n:ℝ)+1) V H K
    (∑ j ∈ range (n+1), w j*u j) (∑ j ∈ range (n+1), w j)
    hc entropy cover deficit weighted
  have extra : (∑ j ∈ range (n+1), a (j+1)) ≤
      ∑ j ∈ range (2*(n+1)+1), a (j+1) := by
    refine sum_le_sum_of_subset_of_nonneg ?_ (fun i _ _ => hnn _)
    exact range_mono (by omega)
  have ha : (∑ j ∈ range (n+1), a (2*(j+1))) ≤ ∑ j ∈ range (n+1), w j :=
    sum_le_sum (fun j _ => hd (min_le_left _ _))
  have cmp : (∑ j ∈ range (n+1), a (j+1))-1 ≤ 2*∑ j ∈ range (n+1), w j := by
    linarith only [hu 1, extra, even_sum a hd (n+1), ha]
  linarith only [upper, mul_le_mul_of_nonneg_left cmp hc.le]

/-- A budget small relative to the depth consumes a corresponding
proportion of harmonic weight. -/
theorem small_scales (s : Finset ℕ) (a : ℕ → ℝ) (c K : ℝ)
    (hc : 0 ≤ c) (ha : ∀ i ∈ s, 0 < a i)
    (small : ∀ i ∈ s, a i ≤ c*((i:ℝ)+1))
    (upper : ∑ i ∈ s, (1:ℝ)/a i ≤ K) :
    (∑ i ∈ s, (1:ℝ)/((i:ℝ)+1)) ≤ c*K := by
  apply le_trans _ (mul_le_mul_of_nonneg_left upper hc)
  rw [mul_sum]
  refine sum_le_sum fun i hi => ?_
  exact gain_at_scale _ _ _ _ (by positivity) (ha i hi) (small i hi) rfl

#print axioms multiscale
#print axioms small_scales
#print axioms abel
#print axioms prefix_weight
#print axioms half_weight
#print axioms clip
#print axioms even_sum
#print axioms joined
#print axioms tail_budget
#print axioms gain_at_scale
#print axioms successor
#print axioms atom_energy
end ReturnBudget
