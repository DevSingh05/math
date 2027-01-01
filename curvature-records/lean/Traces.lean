import Mathlib.Analysis.Normed.Lp.lpSpace
import Tail

/-! Square-summable records and their finite, tail and rapid-decay subspaces. -/
noncomputable section
open Filter Topology Finset Metric
namespace HorizonTrace

abbrev Record (V : Type*) [NormedAddCommGroup V] := lp (fun _ : ℕ => V) 2
variable {V : Type*} [NormedAddCommGroup V]

def cut (n : ℕ) (x : Record V) : Record V :=
  ∑ i ∈ range n, lp.single 2 i (x i)

theorem cut_apply (n : ℕ) (x : Record V) (i : ℕ) :
    cut n x i = if i < n then x i else 0 := by
  rw [cut,lp.coeFn_sum,Finset.sum_apply]
  simp only [lp.single_apply,Pi.single_apply]
  simp

theorem cut_norm (n : ℕ) (x : Record V) : ‖cut n x‖ ≤ ‖x‖ := by
  apply lp.norm_mono (by norm_num)
  intro i
  rw [cut_apply]
  split <;> simp

theorem cut_converges (x : Record V) :
    Tendsto (fun n => cut n x) atTop (𝓝 x) :=
  (lp.hasSum_single (by norm_num) x).tendsto_sum_nat

def tail (n : ℕ) : Record V →+ Record V where
  toFun x := x - cut n x
  map_zero' := by
    apply lp.ext
    funext i
    simp [cut_apply]
  map_add' x y := by
    apply lp.ext
    funext i
    simp only [lp.coeFn_sub, lp.coeFn_add, Pi.sub_apply, Pi.add_apply,cut_apply]
    split <;> simp

theorem tail_apply (n : ℕ) (x : Record V) (i : ℕ) :
    tail n x i = if i < n then 0 else x i := by
  change (x - cut n x) i = _
  simp only [lp.coeFn_sub, Pi.sub_apply,cut_apply]
  split <;> simp

theorem tail_bound (n : ℕ) (x : Record V) : ‖tail n x‖ ≤ ‖x‖ := by
  apply lp.norm_mono (by norm_num)
  intro i
  rw [tail_apply]
  split <;> simp

theorem tail_continuous (n : ℕ) : Continuous (tail n : Record V → Record V) := by
  apply LipschitzWith.continuous (K := 1)
  apply LipschitzWith.of_dist_le_mul
  intro x y
  rw [dist_eq_norm,dist_eq_norm,← map_sub]
  simpa using tail_bound n (x-y)

theorem cut_tail (n l : ℕ) (x : Record V) :
    cut l (tail n x) = tail n (cut l x) := by
  apply lp.ext
  funext i
  rw [cut_apply,tail_apply,tail_apply,cut_apply]
  split_ifs <;> rfl

def Short (x : Record V) : Prop := ∃ n, ∀ i ≥ n, x i = 0

theorem cut_short (n : ℕ) (x : Record V) : Short (cut n x) :=
  ⟨n,fun i hi => by simp [cut_apply,not_lt.mpr hi]⟩

theorem zero_short : Short (0 : Record V) := ⟨0,fun _ _ => rfl⟩

theorem tail_short (n : ℕ) {x : Record V} (hx : Short x) : Short (tail n x) := by
  obtain ⟨l,hl⟩ := hx
  exact ⟨l,fun i hi => by simp [tail_apply, hl i hi]⟩

theorem sq_norm (x : Record V) : ‖x‖^2 = ∑' n, ‖x n‖^2 := by
  simpa using lp.norm_rpow_eq_tsum (by norm_num) x

theorem sum_bound (x : Record V) (s : Finset ℕ) :
    ∑ i ∈ s, ‖x i‖^2 ≤ ‖x‖^2 := by
  simpa using lp.sum_rpow_le_norm_rpow (by norm_num) x s

theorem norm_from_sums {x : Record V} {r : ℝ} (hr : 0 ≤ r)
    (h : ∀ s : Finset ℕ, ∑ i ∈ s, ‖x i‖^2 ≤ r^2) : ‖x‖ ≤ r := by
  apply lp.norm_le_of_forall_sum_le (by norm_num) hr
  simpa using h

def Flat (t : ℕ → ℝ) (x : Record V) : Prop :=
  ∀ d : ℕ, ∃ C : ℝ, 0 ≤ C ∧ ∀ n, ‖x n‖ ≤ C * t n^d

theorem norm_le_series (x : Record V) {f : ℕ → ℝ} (hs : Summable f)
    (hf : ∀ i, ‖x i‖ ≤ f i) : ‖x‖ ≤ ∑' i, f i := by
  apply le_of_tendsto_of_tendsto (cut_converges x).norm hs.hasSum.tendsto_sum_nat
  refine Eventually.of_forall fun n => ?_
  unfold cut
  apply (norm_sum_le _ _).trans
  apply sum_le_sum
  intro i _
  rw [lp.norm_single (by norm_num)]
  exact hf i

theorem flat_iff {t : ℕ → ℝ} (ht : ∀ n, 0 < t n) (hm : Antitone t) (hs : Summable t)
    (x : Record V) : Flat t x ↔ Weyl.Tail.Rapid tail t x := by
  constructor
  · intro hx d
    obtain ⟨C,hc,h⟩ := hx (d+1)
    refine ⟨C * ∑' i, t i,mul_nonneg hc (tsum_nonneg fun i => (ht i).le),fun n => ?_⟩
    have e : C * (∑' i, t i) * t n ^ d = ∑' i, C * t n ^ d * t i := by
      rw [hs.tsum_mul_left]
      ring
    rw [e]
    apply norm_le_series _ (hs.mul_left _)
    intro i
    rw [tail_apply]
    split
    · rw [norm_zero]
      exact mul_nonneg (mul_nonneg hc (pow_pos (ht _) _).le) (ht _).le
    · next hni =>
      apply (h i).trans
      rw [pow_succ,← mul_assoc]
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (ht i).le (hm (le_of_not_gt hni)) _) hc) (ht i).le
  · intro hx d
    obtain ⟨C,hc,h⟩ := hx d
    refine ⟨C,hc,fun i => ?_⟩
    have hl := lp.norm_apply_le_norm (by norm_num) (tail i x) i
    simpa [tail_apply] using hl.trans (h i)

theorem flat_summable {t : ℕ → ℝ} (ht : ∀ i, 0 < t i) (hs : Summable t)
    {x : Record V} (hx : Flat t x) (d : ℕ) :
    Summable (fun i => ‖x i‖ / t i ^ d) := by
  obtain ⟨C,_,hc⟩ := hx (d+1)
  apply Summable.of_nonneg_of_le _ _ (hs.mul_left C)
  · intro i
    exact div_nonneg (norm_nonneg _) (pow_pos (ht i) d).le
  · intro i
    apply (div_le_iff₀ (pow_pos (ht i) d)).mpr
    apply (hc i).trans
    rw [pow_succ]
    exact le_of_eq (by ring)

#print axioms cut_apply
#print axioms cut_norm
#print axioms cut_converges
#print axioms tail_apply
#print axioms tail_bound
#print axioms tail_continuous
#print axioms cut_tail
#print axioms cut_short
#print axioms zero_short
#print axioms tail_short
#print axioms sq_norm
#print axioms sum_bound
#print axioms norm_from_sums
#print axioms norm_le_series
#print axioms flat_iff
#print axioms flat_summable
end HorizonTrace
