import FourthPower

/-!
Finite sums on progressions in a word of length N. Only positions below N
are used. All estimates hold for arbitrary real entries. For the final
count the logarithmic comparison is the only analytic hypothesis.
-/

open Finset Real
open scoped Classical
noncomputable section
namespace ProgressionWord

variable {x : ℕ → ℝ} {a q i t k m K X N : ℕ} {B : ℝ}

/-- Terms of the finite progression at start a, step q and length m. -/
def apSum (x : ℕ → ℝ) (a q m : ℕ) : ℝ :=
  ∑ j ∈ range m, x (a+j*q)

def internal (N a q m : ℕ) : Prop := ∀ j : ℕ, j < m → a+j*q < N

def good (x : ℕ → ℝ) (N K q : ℕ) (B : ℝ) : Prop :=
  ∀ a m : ℕ, q ≤ m → m ≤ K*q → internal N a q m →
    |apSum x a q m| ≤ B*√(q:ℝ)

lemma inside_prefix (hin : internal N a q m) (hk : k ≤ m) :
    internal N a q k :=
  fun j hj => hin j (hj.trans_le hk)

lemma inside_tail (hin : internal N a q (k+m)) :
    internal N (a+k*q) q m := by
  intro j hj
  have h := hin (k+j) (Nat.add_lt_add_left hj k)
  rwa [Nat.add_mul,← Nat.add_assoc] at h

lemma ap_add (x : ℕ → ℝ) (a q k m : ℕ) :
    apSum x a q (k+m) = apSum x a q k + apSum x (a+k*q) q m := by
  unfold apSum
  rw [sum_range_add]
  simp only [Nat.add_mul,Nat.add_assoc]

/-- A short internal segment can be padded to the left or to the right. -/
lemma padding_room (hn : 4*q^2 ≤ N) (hm : 0 < m) (hs : m < q)
    (hin : internal N a q m) :
    internal N a q (m+q) ∨
      ∃ b : ℕ, b+q*q = a ∧ internal N b q (q+m) := by
  by_cases hb : q*q ≤ a
  · right
    let b := a-q*q
    have he : b+q*q = a := Nat.sub_add_cancel hb
    refine ⟨b,he,?_⟩
    intro j hj
    by_cases hjq : j < q
    · have ha := hin 0 hm
      have hj' := Nat.mul_le_mul_right q hjq.le
      omega
    · have hh := hin (j-q) (by omega)
      rw [Nat.mul_sub_right_distrib] at hh
      have hj' := Nat.mul_le_mul_right q (le_of_not_gt hjq)
      omega
  · left
    intro j hj
    have hj' := Nat.mul_le_mul_right q (show j ≤ 2*q by omega)
    have ha := lt_of_not_ge hb
    linarith only [hn,hj',ha]

/-- Segments shorter than the prescribed step cost a factor of at most two. -/
theorem padded (hK : 2 ≤ K) (hn : 4*q^2 ≤ N) (hB : 0 ≤ B)
    (hg : good x N K q B) (hm : m ≤ K*q) (hin : internal N a q m) :
    |apSum x a q m| ≤ 2*B*√(q:ℝ) := by
  rcases Nat.eq_zero_or_pos m with rfl|hp
  · simp only [apSum,range_zero,sum_empty,abs_zero]
    positivity
  by_cases hs : q ≤ m
  · exact (hg a m hs hm hin).trans (mul_le_mul_of_nonneg_right (by linarith) (by positivity))
  have hshort : m < q := lt_of_not_ge hs
  have hlen := Nat.mul_le_mul_right q hK
  rcases padding_room hn hp hshort hin with hf|⟨b,he,hb⟩
  · have h₁ := hg a (m+q) (by omega) (by omega) hf
    have h₂ := hg (a+m*q) q le_rfl (by omega) (inside_tail hf)
    have heq : apSum x a q m = apSum x a q (m+q) - apSum x (a+m*q) q q := by
      rw [ap_add,add_sub_cancel_right]
    rw [heq]
    exact (abs_sub _ _).trans (by linarith only [h₁,h₂])
  · have h₁ := hg b (q+m) (by omega) (by omega) hb
    have h₂ := hg b q le_rfl (by omega) (inside_prefix hb (by omega))
    have heq : apSum x a q m = apSum x b q (q+m) - apSum x b q q := by
      rw [ap_add,he,add_sub_cancel_left]
    rw [heq]
    exact (abs_sub _ _).trans (by linarith only [h₁,h₂])

/-- Number of positions congruent to t modulo i in the first m positions. -/
def laneLength (m i t : ℕ) := (m+i-1-t)/i

lemma in_lane (hi : 0 < i) :
    k < laneLength m i t ↔ t+i*k < m := by
  unfold laneLength
  rw [← Nat.succ_le_iff,Nat.le_div_iff_mul_le hi,Nat.succ_mul,Nat.mul_comm k i]
  omega

lemma lane_length_le (hi : 0 < i) : laneLength m i t ≤ m := by
  by_contra! hh
  have h := (in_lane hi).mp hh
  have hle := Nat.mul_le_mul_right m hi
  omega

lemma lane_internal (hi : 0 < i) (hin : internal N a q m) (t : ℕ) :
    internal N (a+t*q) (q*i) (laneLength m i t) := by
  intro k hk
  have hh := hin (t+i*k) ((in_lane hi).mp hk)
  rw [show a+t*q+k*(q*i) = a+(t+i*k)*q by ring]
  exact hh

lemma lane_sum (hi : 0 < i) (ht : t < i) :
    apSum x (a+t*q) (q*i) (laneLength m i t) =
      ∑ j ∈ range m with j % i = t, x (a+j*q) := by
  unfold apSum
  apply sum_nbij' (fun k => t+i*k) (fun j => j/i)
  · intro k hk
    exact mem_filter.mpr ⟨mem_range.mpr ((in_lane hi).mp (mem_range.mp hk)),
      by rw [Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt ht]⟩
  · intro j hj
    obtain ⟨hj',he⟩ := mem_filter.mp hj
    rw [mem_range,in_lane hi,← he,Nat.mod_add_div]
    exact mem_range.mp hj'
  · intro k _
    rw [Nat.add_mul_div_left t k hi,Nat.div_eq_of_lt ht,zero_add]
  · intro j hj
    rw [← (mem_filter.mp hj).2,Nat.mod_add_div]
  · intro k _
    congr 1
    ring

theorem split_sum (x : ℕ → ℝ) (a q m : ℕ) (hi : 0 < i) :
    apSum x a q m =
      ∑ t ∈ range i, apSum x (a+t*q) (q*i) (laneLength m i t) := by
  have hm (j : ℕ) (_ : j ∈ range m) : j % i ∈ range i :=
    mem_range.mpr (Nat.mod_lt j hi)
  rw [apSum,← sum_fiberwise_of_maps_to hm]
  exact sum_congr rfl fun _ ht => (lane_sum hi (mem_range.mp ht)).symm

/-- A good multiple q*i controls the sums at q. Empty lanes are permitted. -/
theorem split_bound (hK : 2 ≤ K) (hn : 4*K*X^2 ≤ N) (hi : 0 < i)
    (hqi : q*i ≤ X) (hB : 0 ≤ B) (hg : good x N K (q*i) B)
    (hm : m ≤ K*q) (hin : internal N a q m) :
    |apSum x a q m| ≤ 2*B*i*√(↑(q*i):ℝ) := by
  have hn' : 4*(q*i)^2 ≤ N := by
    apply le_trans _ hn
    exact Nat.mul_le_mul (by omega) (Nat.pow_le_pow_left hqi 2)
  have hm' : m ≤ K*(q*i) := hm.trans (Nat.mul_le_mul_left K
    (by simpa only [Nat.mul_one] using Nat.mul_le_mul_left q hi))
  rw [split_sum x a q m hi]
  apply (abs_sum_le_sum_abs _ _).trans
  calc
    _ ≤ ∑ _t ∈ range i, 2*B*√(↑(q*i):ℝ) :=
      sum_le_sum fun t _ => padded hK hn' hB hg
        ((lane_length_le hi).trans hm') (lane_internal hi hin t)
    _ = _ := by rw [sum_const,card_range,nsmul_eq_mul]; ring

/-- All the normalized discrepancies in the prescribed length range.
The extra zero in peak makes the maximum well-defined for an empty family. -/
def ratios (x : ℕ → ℝ) (N K q : ℕ) : Finset ℝ :=
  (((range N) ×ˢ Icc q (K*q)).filter (fun p => internal N p.1 q p.2)).image
    fun p => |apSum x p.1 q p.2| / √(q:ℝ)

def peak (x : ℕ → ℝ) (N K q : ℕ) : ℝ :=
  (insert 0 (ratios x N K q)).max' (insert_nonempty _ _)

lemma peak_nonneg (x : ℕ → ℝ) (N K q : ℕ) : 0 ≤ peak x N K q :=
  le_max' _ _ (mem_insert_self _ _)

lemma peak_le_iff (hq : 0 < q) (hB : 0 ≤ B) :
    peak x N K q ≤ B ↔ good x N K q B := by
  have hp : 0 < √(q:ℝ) := by positivity
  constructor
  · intro h a m hlow hu hin
    have ha : a < N := by simpa using hin 0 (hq.trans_le hlow)
    have hmem : |apSum x a q m|/√(q:ℝ) ∈ ratios x N K q := by
      refine mem_image.mpr ⟨(a,m),mem_filter.mpr ⟨?_,hin⟩,rfl⟩
      exact mem_product.mpr ⟨mem_range.mpr ha,mem_Icc.mpr ⟨hlow,hu⟩⟩
    exact (div_le_iff₀ hp).mp ((le_max' _ _ (mem_insert_of_mem hmem)).trans h)
  · intro h
    apply max'_le
    intro y hy
    rcases mem_insert.mp hy with rfl|hm
    · exact hB
    obtain ⟨⟨a,m⟩,hmem,rfl⟩ := mem_image.mp hm
    obtain ⟨hpos,hin⟩ := mem_filter.mp hmem
    obtain ⟨hlow,hu⟩ := mem_Icc.mp (mem_product.mp hpos).2
    exact (div_le_iff₀ hp).mpr (h a m hlow hu hin)

/-- The squared inequality used in the counting argument, for the actual maximum. -/
theorem peak_split (hK : 2 ≤ K) (hn : 4*K*X^2 ≤ N) (hq : 0 < q) (hi : 0 < i)
    (hqi : q*i ≤ X) (hB : 0 ≤ B) (hg : good x N K (q*i) B) :
    (peak x N K q)^2 ≤ 4*B^2*(i:ℝ)^3 := by
  have hp : peak x N K q ≤ 2*B*i*√(i:ℝ) := by
    apply (peak_le_iff hq (by positivity)).mpr
    intro a m _ hm hin
    refine (split_bound hK hn hi hqi hB hg hm hin).trans_eq ?_
    rw [Nat.cast_mul,Real.sqrt_mul (by positivity)]
    ring
  refine (pow_le_pow_left₀ (peak_nonneg _ _ _ _) hp 2).trans_eq ?_
  rw [mul_pow, Real.sq_sqrt (by positivity)]
  ring

/-- Exceptional steps through the integer cutoff X. -/
def exceptional (x : ℕ → ℝ) (N K X : ℕ) (B : ℝ) : Finset ℕ :=
  (Icc 1 X).filter fun q => ¬ good x N K q B

theorem exceptional_iff :
    q ∈ exceptional x N K X B ↔
      (1 ≤ q ∧ q ≤ X) ∧ ∃ a m, q ≤ m ∧ m ≤ K*q ∧ internal N a q m ∧
        B*√(q:ℝ) < |apSum x a q m| := by
  simp [exceptional,good]

theorem exceptional_peak (hB : 0 ≤ B) :
    q ∈ exceptional x N K X B ↔ (1 ≤ q ∧ q ≤ X) ∧ B < peak x N K q := by
  simp only [exceptional,mem_filter,mem_Icc]
  by_cases hq : 0 < q
  · rw [← peak_le_iff hq hB,not_le]
  · have hz : q = 0 := by omega
    simp [hz]

theorem good_outside (hq : 0 < q) (hX : q ≤ X) (hg : q ∉ exceptional x N K X B) :
    good x N K q B := by
  by_contra hf
  exact hg (mem_filter.mpr ⟨mem_Icc.mpr ⟨hq,hX⟩,hf⟩)

/-- Excess of exceptional steps through 2Y, with Y at most X/2. -/
def excess (x : ℕ → ℝ) (N K X : ℕ) (B Y : ℝ) : ℝ :=
  ∑ q ∈ exceptional x N K X B with ((q:ℕ):ℝ) ≤ 2*Y, (1+(peak x N K q)^2)

/-- The logarithmic comparison for the actual word implies the fourth-root
count. The selection of the intermediate scale and the splitting inequality
are both proved here. -/
theorem fourth_root {C : ℝ} (hK : 2 ≤ K) (hn : 4*K*X^2 ≤ N)
    (hB : 0 ≤ B) (hC : 0 ≤ C) (hX : ProductShadow.countConstant C B < (X:ℝ))
    (hcomp : ∀ Y U : ℝ, 1 ≤ U → U ≤ Y → 2*Y ≤ (X:ℝ) →
      log (Y/U) ≤ C * (1+excess x N K X B Y/U)) :
    ((X:ℝ)/(16*ProductShadow.countConstant C B)) ^ ((1:ℝ)/4) ≤
      ((exceptional x N K X B).card:ℝ) := by
  let E := exceptional x N K X B
  let Y := (X:ℝ)/(2*((E.card:ℝ)+1))
  let S := E.filter fun q : ℕ => (q:ℝ) ≤ 2*Y
  have hy : 0 ≤ Y := by unfold Y; positivity
  have hxy : (X:ℝ) = 2*((E.card:ℝ)+1)*Y := by
    unfold Y
    field_simp
  have hupper : 2*Y ≤ (X:ℝ) := by
    apply le_trans _ hxy.symm.le
    apply mul_le_mul_of_nonneg_right _ hy
    exact le_mul_of_one_le_right (by norm_num) (le_add_of_nonneg_left (Nat.cast_nonneg _))
  have hs (q : ℕ) (hq : q ∈ S) : 0 < q :=
    (mem_Icc.mp (mem_filter.mp (mem_filter.mp hq).1).1).1
  refine ProductShadow.fourth_root (E:=E) (S:=S) hC hxy hX hs (filter_subset _ _)
    (peak x N K) ?_ (fun U hu hUy => hcomp Y U hu hUy hupper)
  intro q hq i hi hiF hg
  have hq' := hs q hq
  have hqi : q*i ≤ X := by
    refine (Nat.mul_le_mul_left q hiF).trans ?_
    have hqY := (mem_filter.mp hq).2
    have he := mul_le_mul_of_nonneg_right hqY
      (show 0 ≤ (E.card:ℝ)+1 from add_nonneg (Nat.cast_nonneg _) zero_le_one)
    have hh : (q:ℝ)*((E.card:ℝ)+1) ≤ X := by
      refine he.trans_eq ?_
      rw [hxy]
      ring
    exact_mod_cast hh
  exact peak_split hK hn hq' hi hqi hB (good_outside (Nat.mul_pos hq' hi) hqi hg)

/-- The same step witnesses survive removal of the upper bound on positions. -/
theorem infinite_fourth_root {C : ℝ} (hK : 2 ≤ K) (hn : 4*K*X^2 ≤ N)
    (hB : 0 ≤ B) (hC : 0 ≤ C) (hX : ProductShadow.countConstant C B < (X:ℝ))
    (hcomp : ∀ Y U : ℝ, 1 ≤ U → U ≤ Y → 2*Y ≤ (X:ℝ) →
      log (Y/U) ≤ C * (1+excess x N K X B Y/U)) :
    ((X:ℝ)/(16*ProductShadow.countConstant C B)) ^ ((1:ℝ)/4) ≤
      (((Icc 1 X).filter fun q : ℕ => ∃ a m, q ≤ m ∧ m ≤ K*q ∧
          B*√(q:ℝ) < |apSum x a q m|).card:ℝ) := by
  refine (fourth_root hK hn hB hC hX hcomp).trans (Nat.cast_le.mpr (card_le_card ?_))
  intro q hq
  obtain ⟨hqX,a,m,hm,hk,_,h⟩ := exceptional_iff.mp hq
  exact mem_filter.mpr ⟨mem_Icc.mpr hqX,a,m,hm,hk,h⟩

end ProgressionWord
