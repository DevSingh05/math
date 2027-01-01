import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Topology.Order.LiminfLimsup
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# From displaced scales to the full local dimension pair

The upper and lower bounds need not be for the same measure or the same
radius. The variable t ranges over all real logarithmic scales.
-/
open Filter Topology
noncomputable section

namespace PhaseDimension

/-- The two endpoints, together with the eventual boundedness required
by the real-valued order-theoretic limits. -/
structure Pair {α : Type*} [Preorder α] (f : α → ℝ) (a b : ℝ) : Prop where
  boundedBelow : IsBoundedUnder (· ≥ ·) atTop f
  boundedAbove : IsBoundedUnder (· ≤ ·) atTop f
  low : liminf f atTop = a
  high : limsup f atTop = b

private theorem slack (d r ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∀ t : ℝ, |t - n| ≤ r →
      |d * (t - n)| ≤ ε * n := by
  have hlim : Tendsto (fun n : ℕ => ε * (n : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.const_mul_atTop hε
  filter_upwards [hlim.eventually (eventually_ge_atTop (|d| * r))] with n hn
  intro t ht
  rw [abs_mul]
  exact (mul_le_mul_of_nonneg_left ht (abs_nonneg d)).trans hn

private theorem plus_tends (s : ℝ) :
    Tendsto (fun n : ℕ => (n : ℝ) + s) atTop atTop := by
  rw [tendsto_atTop]
  intro a
  filter_upwards [(tendsto_natCast_atTop_atTop (R := ℝ)).eventually
    (eventually_ge_atTop (a-s))] with n hn
  exact sub_le_iff_le_add.mp hn

/-- The pointwise log mass is bracketed by two sequences evaluated at
two different offsets. The resulting exponents use *all* real scales. -/
theorem shifted {s a b : ℝ} {f : ℕ → ℝ} {H : ℝ → ℝ} {e : ℕ → ℝ}
    (hs : 0 ≤ s) (hf : Pair f a b) (he : Tendsto e atTop (𝓝 0))
    (hm : Monotone H)
    (h : ∀ᶠ n : ℕ in atTop,
      (f n - e n) * n ≤ H (n + s) ∧ H (n - s) ≤ (f n + e n) * n) :
    Pair (fun t => H t / t) a b := by
  have band (ε : ℝ) (hε : 0 < ε) : ∀ᶠ t : ℝ in atTop,
      a - ε ≤ H t / t ∧ H t / t ≤ b + ε := by
    have h3 : 0 < ε/3 := by linarith
    have lo := eventually_lt_of_lt_liminf
      (show a-ε/3 < liminf f atTop by rw [hf.low]; linarith) hf.boundedBelow
    have hi := eventually_lt_of_limsup_lt
      (show limsup f atTop < b+ε/3 by rw [hf.high]; linarith) hf.boundedAbove
    have err := he.eventually (gt_mem_nhds h3)
    obtain ⟨N,hN⟩ := eventually_atTop.mp (h.and (lo.and (hi.and (err.and
      ((slack (a-ε) (s+1) (ε/3) h3).and (slack (b+ε) (s+1) (ε/3) h3))))))
    filter_upwards [eventually_ge_atTop ((N : ℝ)+s+1)] with t ht
    have hn0 : 0 ≤ (N : ℝ) := Nat.cast_nonneg _
    have ht0 : 0 < t := by linarith
    constructor
    · let n := ⌊t-s⌋₊
      have h1 : (n : ℝ) ≤ t-s := Nat.floor_le (by linarith)
      have h2 : t-s < (n : ℝ)+1 := Nat.lt_floor_add_one _
      obtain ⟨h₁,h₂,_,h₃,h₄,_⟩ := hN n (Nat.le_floor (by linarith))
      have large := h₁.1.trans (hm (show (n : ℝ)+s ≤ t by linarith))
      have coarse := mul_le_mul_of_nonneg_right
        (show a-ε/3-ε/3 ≤ f n - e n by linarith) (Nat.cast_nonneg (α := ℝ) n)
      have adjust := (abs_le.mp (h₄ t (abs_le.mpr ⟨by linarith,by linarith⟩))).2
      rw [le_div_iff₀ ht0]
      nlinarith only [coarse,large,adjust,mul_nonneg h3.le (Nat.cast_nonneg (α := ℝ) n)]
    · let n := ⌈t+s⌉₊
      have h1 : t+s ≤ (n : ℝ) := Nat.le_ceil _
      have h2 : (n : ℝ) < t+s+1 := Nat.ceil_lt_add_one (by linarith)
      obtain ⟨h₁,_,h₂,h₃,_,h₄⟩ := hN n
        (Nat.cast_le (α := ℝ) |>.mp (by linarith))
      have small := (hm (show t ≤ (n : ℝ)-s by linarith)).trans h₁.2
      have coarse := mul_le_mul_of_nonneg_right
        (show f n + e n ≤ b+ε/3+ε/3 by linarith) (Nat.cast_nonneg (α := ℝ) n)
      have adjust := (abs_le.mp (h₄ t (abs_le.mpr ⟨by linarith,by linarith⟩))).1
      rw [div_le_iff₀ ht0]
      nlinarith only [coarse,small,adjust,mul_nonneg h3.le (Nat.cast_nonneg (α := ℝ) n)]
  have h₁ := isBoundedUnder_of_eventually_ge ((band 1 zero_lt_one).mono fun _ h' => h'.1)
  have h₂ := isBoundedUnder_of_eventually_le ((band 1 zero_lt_one).mono fun _ h' => h'.2)
  refine ⟨h₁,h₂,le_antisymm ?_ ?_,le_antisymm ?_ ?_⟩
  · apply liminf_le_of_le h₁
    intro y hy
    apply le_of_forall_sub_le
    intro ε hε
    rw [← hf.low]
    apply le_liminf_of_le hf.boundedAbove.isCoboundedUnder_ge
    have half : 0 < ε/2 := half_pos hε
    filter_upwards [h, (plus_tends (-s)).eventually hy,
      (plus_tends (-s)).eventually (eventually_gt_atTop 0),
      he.eventually (gt_mem_nhds half), slack y s _ half] with n hn hlow ht herr hadj
    rw [← sub_eq_add_neg] at hlow ht
    have low := (le_div_iff₀ ht).mp hlow
    have adj := (abs_le.mp (hadj ((n : ℝ) - s)
      (by rw [sub_right_comm,sub_self,zero_sub,abs_neg,abs_of_nonneg hs]))).1
    have hn0 : 0 < (n : ℝ) := by linarith
    apply le_of_mul_le_mul_right _ hn0
    nlinarith only [adj,hn.2,low,mul_le_mul_of_nonneg_right herr.le hn0.le]
  · apply le_of_forall_sub_le
    intro ε hε
    exact le_liminf_of_le h₂.isCoboundedUnder_ge ((band ε hε).mono fun _ z => z.1)
  · apply le_of_forall_pos_le_add
    intro ε hε
    exact limsup_le_of_le h₁.isCoboundedUnder_le ((band ε hε).mono fun _ z => z.2)
  · apply le_limsup_of_le h₂
    intro y hy
    apply le_of_forall_pos_le_add
    intro ε hε
    rw [← hf.high]
    apply limsup_le_of_le hf.boundedBelow.isCoboundedUnder_le
    have half : 0 < ε/2 := half_pos hε
    filter_upwards [h, (plus_tends s).eventually hy,
      eventually_gt_atTop (0 : ℕ), he.eventually (gt_mem_nhds half),
      slack y s _ half] with n hn hhigh ht herr hadj
    have hn0 : 0 < (n : ℝ) := Nat.cast_pos.mpr ht
    have high := (div_le_iff₀ (add_pos_of_pos_of_nonneg hn0 hs)).mp hhigh
    have adj := (abs_le.mp (hadj ((n : ℝ) + s)
      (by rw [add_sub_cancel_left,abs_of_nonneg hs]))).2
    apply le_of_mul_le_mul_right _ hn0
    nlinarith only [adj,hn.1,high,mul_le_mul_of_nonneg_right herr.le hn0.le]

#print axioms slack
#print axioms plus_tends
#print axioms shifted

end PhaseDimension
