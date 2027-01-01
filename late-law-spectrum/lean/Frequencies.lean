import Mathlib.Topology.Order.LiminfLimsup
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.Linarith

/-!
# Frequencies in alternating blocks

A block is long compared with everything preceding it. Inside the block
the cumulative count follows one target rate up to sublinear error. The
targets converge along the even and odd blocks separately. Their two
limits are the lower and upper frequencies over *all* prefix lengths.
-/

open Filter Topology
noncomputable section
namespace Frequencies

def density (F : ℕ → ℝ) (n : ℕ) : ℝ := F n / n

/-- `N k` is the number of digits before block `k`. `F n` is the cumulative
count and `r k` the target rate during that block. The error allowance `E`
can include sparse reserved positions as well as a rounding error. -/
structure Blocks (N : ℕ → ℕ) (F r E : ℕ → ℝ) (u v : ℝ) : Prop where
  growth : StrictMono N
  negligible : Tendsto (fun k => (N k : ℝ) / N (k+1)) atTop (𝓝 0)
  count : ∀ n, 0 ≤ F n ∧ F n ≤ n
  rate : ∀ k, 0 ≤ r k ∧ r k ≤ 1
  error : ∀ k n, N k ≤ n → n ≤ N (k+1) →
    |F n - F (N k) - ((n : ℝ) - N k) * r k| ≤ E n
  vanishes : Tendsto (density E) atTop (𝓝 0)
  even : Tendsto (fun k => r (2 * k)) atTop (𝓝 u)
  odd : Tendsto (fun k => r (2 * k + 1)) atTop (𝓝 v)
  ordered : u ≤ v

variable {N : ℕ → ℕ} {F r E : ℕ → ℝ} {u v : ℝ}

private theorem pair_bounds {f : ℕ → ℝ}
    (he : Tendsto (fun k => f (2 * k)) atTop (𝓝 u))
    (ho : Tendsto (fun k => f (2 * k + 1)) atTop (𝓝 v)) (huv : u ≤ v)
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ k in atTop, u - ε ≤ f k ∧ f k ≤ v + ε := by
  have a := he.eventually (Ioo_mem_nhds (sub_lt_self u hε)
    (huv.trans_lt (lt_add_of_pos_right v hε)))
  have b := ho.eventually (Ioo_mem_nhds ((sub_lt_self u hε).trans_le huv)
    (lt_add_of_pos_right v hε))
  obtain ⟨K, hK⟩ := eventually_atTop.mp (a.and b)
  filter_upwards [eventually_ge_atTop (2 * K)] with k hk
  rcases Nat.even_or_odd k with ⟨m, rfl⟩ | ⟨m, rfl⟩
  · rw [← two_mul]
    have h := (hK m (by omega)).1
    exact ⟨h.1.le, h.2.le⟩
  · have h := (hK m (by omega)).2
    exact ⟨h.1.le, h.2.le⟩

private theorem containing_block (hg : StrictMono N) {K n : ℕ} (hn : N K ≤ n) :
    ∃ k, K ≤ k ∧ N k ≤ n ∧ n < N (k + 1) := by
  let P := fun i => N i ≤ n
  let k := Nat.findGreatest P n
  have hK : K ≤ n := (hg.id_le K).trans hn
  refine ⟨k, Nat.le_findGreatest hK hn, Nat.findGreatest_spec (P := P) hK hn, ?_⟩
  by_contra! h
  exact Nat.not_succ_le_self k
    (Nat.le_findGreatest ((hg.id_le (k + 1)).trans h) h)

variable (h : Blocks N F r E u v)
include h

theorem Blocks.endpoint_error (k : ℕ) :
    |density F (N (k+1)) - r k| ≤ (N k : ℝ) / N (k+1) + density E (N (k+1)) := by
  have hn := h.growth (Nat.lt_succ_self k)
  have hp : 0 < (N (k+1) : ℝ) := Nat.cast_pos.mpr (Nat.zero_lt_of_lt hn)
  have hz : 0 ≤ (N k : ℝ) := Nat.cast_nonneg _
  have he := abs_le.mp (h.error k _ hn.le le_rfl)
  have h₁ := mul_nonneg hz (h.rate k).1
  have h₂ := mul_le_mul_of_nonneg_left (h.rate k).2 hz
  rw [density, density, div_sub' hp.ne', abs_div, abs_of_pos hp, ← add_div]
  apply div_le_div_of_nonneg_right _ hp.le
  rw [abs_le]
  constructor <;> linarith only [he.1, he.2, h₁, h₂, (h.count (N k)).1, (h.count (N k)).2]

theorem Blocks.endpoint_difference :
    Tendsto (fun k => density F (N (k+1)) - r k) atTop (𝓝 0) := by
  rw [tendsto_zero_iff_abs_tendsto_zero]
  have ht := h.negligible.add (h.vanishes.comp (h.growth.tendsto_atTop.comp
    (tendsto_add_atTop_nat 1)))
  rw [zero_add] at ht
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ht
    (fun _ => abs_nonneg _) h.endpoint_error

theorem Blocks.even_ends :
    Tendsto (fun k => density F (N (2 * k + 1))) atTop (𝓝 u) := by
  have hm : Tendsto (fun k : ℕ => 2 * k) atTop atTop :=
    tendsto_atTop_mono (fun k => show k ≤ 2 * k by omega) tendsto_id
  simpa only [Function.comp_def, sub_add_cancel, zero_add] using
    (h.endpoint_difference.comp hm).add h.even

theorem Blocks.odd_ends :
    Tendsto (fun k => density F (N (2 * k + 1 + 1))) atTop (𝓝 v) := by
  have hm : Tendsto (fun k : ℕ => 2 * k + 1) atTop atTop :=
    tendsto_atTop_mono (fun k => show k ≤ 2 * k + 1 by omega) tendsto_id
  simpa only [Function.comp_def, sub_add_cancel, zero_add] using
    (h.endpoint_difference.comp hm).add h.odd

/-- The density at an intermediate prefix is a weighted average of the
density at the start and the target, up to the normalized block error. -/
private theorem Blocks.interpolate {k n : ℕ} {a b : ℝ}
    (hk : 0 < N k) (hl : N k ≤ n) (hr : n ≤ N (k+1))
    (hstart : a ≤ density F (N k) ∧ density F (N k) ≤ b)
    (htarget : a ≤ r k ∧ r k ≤ b) :
    a - density E n ≤ density F n ∧ density F n ≤ b + density E n := by
  have h₀ : 0 < (N k : ℝ) := Nat.cast_pos.mpr hk
  have hp : 0 < (n : ℝ) := Nat.cast_pos.mpr (hk.trans_le hl)
  have hd : 0 ≤ (n : ℝ) - N k := sub_nonneg.mpr (Nat.cast_le.mpr hl)
  have he := abs_le.mp (h.error k n hl hr)
  have h₁ := (le_div_iff₀ h₀).mp hstart.1
  have h₂ := (div_le_iff₀ h₀).mp hstart.2
  have h₃ := mul_le_mul_of_nonneg_left htarget.1 hd
  have h₄ := mul_le_mul_of_nonneg_left htarget.2 hd
  unfold density
  constructor
  · rw [sub_le_iff_le_add, ← add_div, le_div_iff₀ hp]
    linarith only [h₁, h₃, he.1]
  · rw [← sub_le_iff_le_add, ← sub_div, div_le_iff₀ hp]
    linarith only [h₂, h₄, he.2]

/-- Every sufficiently long prefix has density inside the enlarged
interval, with arbitrary positive enlargement. -/
theorem Blocks.eventual_band {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n in atTop, u - ε ≤ density F n ∧ density F n ≤ v + ε := by
  have hend := pair_bounds (f := fun k => density F (N (k+1)))
    h.even_ends h.odd_ends h.ordered (half_pos hε)
  have ht := pair_bounds h.even h.odd h.ordered (half_pos hε)
  obtain ⟨K, hK⟩ := eventually_atTop.mp (hend.and ((tendsto_add_atTop_nat 1).eventually ht))
  have herr := h.vanishes.eventually (gt_mem_nhds (half_pos hε))
  filter_upwards [eventually_ge_atTop (N (K+1)), herr] with n hn he
  obtain ⟨k, hk, hl, hr⟩ := containing_block h.growth hn
  cases k with
  | zero => omega
  | succ k =>
    obtain ⟨hs, hrates⟩ := hK k (by omega)
    have hk' := Nat.zero_lt_of_lt (h.growth (Nat.lt_succ_self k))
    have hi := h.interpolate hk' hl hr.le hs hrates
    constructor <;> linarith only [hi.1, hi.2, he]

/-- The two block limits give the exact lower and upper asymptotic
densities, including equal limits and rates at either endpoint. -/
theorem Blocks.limits :
    liminf (density F) atTop = u ∧ limsup (density F) atTop = v := by
  have h₁ := isBoundedUnder_of_eventually_ge
    ((h.eventual_band zero_lt_one).mono fun _ hx => hx.1)
  have h₂ := isBoundedUnder_of_eventually_le
    ((h.eventual_band zero_lt_one).mono fun _ hx => hx.2)
  constructor
  · apply le_antisymm
    · apply liminf_le_of_le h₁
      intro b hb
      have hm : Tendsto (fun k : ℕ => 2 * k + 1) atTop atTop :=
        tendsto_atTop_mono (fun k => show k ≤ 2 * k + 1 by omega) tendsto_id
      exact ge_of_tendsto h.even_ends ((h.growth.tendsto_atTop.comp hm).eventually hb)
    · apply le_of_forall_sub_le
      intro ε hε
      exact le_liminf_of_le h₂.isCoboundedUnder_ge
        ((h.eventual_band hε).mono fun _ hx => hx.1)
  · apply le_antisymm
    · apply le_of_forall_pos_le_add
      intro ε hε
      exact limsup_le_of_le h₁.isCoboundedUnder_le
        ((h.eventual_band hε).mono fun _ hx => hx.2)
    · apply le_limsup_of_le h₂
      intro b hb
      have hm : Tendsto (fun k : ℕ => 2 * k + 1 + 1) atTop atTop :=
        tendsto_atTop_mono (fun k => show k ≤ 2 * k + 1 + 1 by omega) tendsto_id
      exact le_of_tendsto h.odd_ends ((h.growth.tendsto_atTop.comp hm).eventually hb)

omit h in
/-- In particular, rounding with discrepancy at most two per block
leaves the two limiting densities unchanged. -/
theorem bounded_discrepancy (hg : StrictMono N)
    (hN : Tendsto (fun k => (N k : ℝ) / N (k+1)) atTop (𝓝 0))
    (hf : ∀ n, 0 ≤ F n ∧ F n ≤ n)
    (hr : ∀ k, 0 ≤ r k ∧ r k ≤ 1)
    (he : ∀ k n, N k ≤ n → n ≤ N (k+1) →
      |F n - F (N k) - ((n : ℝ) - N k) * r k| ≤ 2)
    (hu : Tendsto (fun k => r (2 * k)) atTop (𝓝 u))
    (hv : Tendsto (fun k => r (2 * k + 1)) atTop (𝓝 v))
    (huv : u ≤ v) :
    liminf (density F) atTop = u ∧ limsup (density F) atTop = v := by
  have hz : Tendsto (density (fun _ => 2)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  exact Blocks.limits (E := fun _ => 2) ⟨hg, hN, hf, hr, he, hz, hu, hv, huv⟩

omit h in
/-- Up to position `n` there are at most `Nat.sqrt n` positive square
positions. This allowance plus a constant has density zero. -/
theorem square_allowance (C : ℝ) :
    Tendsto (density (fun n => C + Nat.sqrt n)) atTop (𝓝 0) := by
  have hs : Tendsto Nat.sqrt atTop atTop := by
    apply tendsto_atTop.mpr
    intro m
    filter_upwards [eventually_ge_atTop (m * m)] with n hn
    exact Nat.le_sqrt.mpr hn
  have hlim : Tendsto (fun n : ℕ => 1 / (Nat.sqrt n : ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.comp hs)
  have hr : Tendsto (fun n : ℕ => (Nat.sqrt n : ℝ) / n) atTop (𝓝 0) := by
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim
    · exact Eventually.of_forall fun n =>
        div_nonneg (Nat.cast_nonneg (Nat.sqrt n)) (Nat.cast_nonneg n)
    · filter_upwards [eventually_gt_atTop 0] with n hn
      rw [div_le_div_iff₀ (Nat.cast_pos.mpr hn)
        (Nat.cast_pos.mpr (Nat.sqrt_pos.mpr hn)), one_mul, ← Nat.cast_mul]
      exact Nat.cast_le.mpr (Nat.sqrt_le n)
  have hc : Tendsto (fun n : ℕ => C / (n : ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  change Tendsto (fun n : ℕ => (C + (Nat.sqrt n : ℝ)) / n) atTop (𝓝 0)
  simpa only [← add_div, zero_add] using hc.add hr

omit h in
/-- Assume each partial block has `s` reserved slots, `m` of them counted,
and the count on the remaining slots differs from its nominal value by
at most two. This includes both fixed and fair bits on reserved squares. -/
theorem reserved_discrepancy (hg : StrictMono N)
    (hN : Tendsto (fun k => (N k : ℝ) / N (k+1)) atTop (𝓝 0))
    (hf : ∀ n, 0 ≤ F n ∧ F n ≤ n)
    (hr : ∀ k, 0 ≤ r k ∧ r k ≤ 1)
    (he : ∀ k n, N k ≤ n → n ≤ N (k+1) →
      ∃ s m : ℕ, s ≤ Nat.sqrt n ∧ m ≤ s ∧
        |F n - F (N k) - m - ((n : ℝ) - N k - s) * r k| ≤ 2)
    (hu : Tendsto (fun k => r (2 * k)) atTop (𝓝 u))
    (hv : Tendsto (fun k => r (2 * k + 1)) atTop (𝓝 v))
    (huv : u ≤ v) :
    liminf (density F) atTop = u ∧ limsup (density F) atTop = v := by
  refine Blocks.limits (E := fun n => 2 + Nat.sqrt n)
    ⟨hg, hN, hf, hr, ?_, square_allowance 2, hu, hv, huv⟩
  intro k n hl hu'
  obtain ⟨s, m, hs, hm, he'⟩ := he k n hl hu'
  have h₁ : 0 ≤ (s : ℝ) * r k := mul_nonneg (Nat.cast_nonneg _) (hr k).1
  have h₂ := mul_le_mul_of_nonneg_left (hr k).2 (Nat.cast_nonneg (α := ℝ) s)
  have h₃ : (m : ℝ) ≤ s := Nat.cast_le.mpr hm
  have h₄ : (s : ℝ) ≤ Nat.sqrt n := Nat.cast_le.mpr hs
  rw [abs_le] at he' ⊢
  constructor <;> linarith only [he'.1, he'.2, h₁, h₂, h₃, h₄, Nat.cast_nonneg (α := ℝ) m]

/-- A concrete computable schedule of block boundaries. -/
def boundary (k : ℕ) : ℕ := 2 ^ (k * k)

omit h in
theorem boundary_growth :
    StrictMono boundary ∧
    Tendsto (fun k => (boundary k : ℝ) / boundary (k+1)) atTop (𝓝 0) := by
  refine ⟨fun _ _ hlt => Nat.pow_lt_pow_right one_lt_two (Nat.mul_self_lt_mul_self hlt), ?_⟩
  have ht : Tendsto (fun k : ℕ => 2 * k + 1) atTop atTop :=
    tendsto_atTop_mono (fun k => show k ≤ 2 * k + 1 by omega) tendsto_id
  have hpow := tendsto_pow_atTop_nhds_zero_of_lt_one
    (by norm_num : (0 : ℝ) ≤ 2⁻¹) (by norm_num)
  apply (hpow.comp ht).congr'
  filter_upwards with k
  simp only [Function.comp_apply, boundary, Nat.cast_pow, Nat.cast_ofNat]
  rw [show (k + 1) * (k + 1) = k * k + (2 * k + 1) by ring,
    pow_add (2 : ℝ) (k * k),
    div_mul_cancel_left₀ (pow_pos (by norm_num : (0 : ℝ) < 2) _).ne', inv_pow]

#print axioms pair_bounds
#print axioms containing_block
#print axioms Blocks.endpoint_error
#print axioms Blocks.endpoint_difference
#print axioms Blocks.even_ends
#print axioms Blocks.odd_ends
#print axioms Blocks.interpolate
#print axioms Blocks.eventual_band
#print axioms Blocks.limits
#print axioms bounded_discrepancy
#print axioms square_allowance
#print axioms reserved_discrepancy
#print axioms boundary_growth

end Frequencies
