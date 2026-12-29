import Mathlib.Tactic

/-! Discrete time selection for shearing on the modular surface.
A and B are the exceptional sets of backward times for the two points.
The third condition excludes preimages of A under the time change.
When one displacement coefficient vanishes one can replace its logarithmic
scale by 2τ in this lemma. -/
namespace HeckeTime
open Finset

noncomputable def changed (L Q : ℝ) (t : ℤ) : ℤ :=
  ⌊min (t+L/2) ((Q+t)/2)⌋

theorem change_formula (L Q : ℝ) (t : ℤ) :
    changed L Q t = t + ⌊min L (Q-t) / 2⌋ := by
  have e : min (t+L/2) ((Q+t)/2) = (t:ℝ) + min L (Q-t) / 2 := by
    rcases le_total L (Q-t) with h | h
    · rw [min_eq_left h, min_eq_left (by linarith : (t:ℝ)+L/2 ≤ (Q+t)/2)]
    · rw [min_eq_right h, min_eq_right (by linarith : (Q+t)/2 ≤ (t:ℝ)+L/2)]
      ring
  unfold changed
  rw [e, add_comm (t:ℝ), Int.floor_add_intCast, add_comm]

theorem spacing (L Q : ℝ) {i j : ℤ} (h : i+2 ≤ j) :
    changed L Q i < changed L Q j := by
  have hr : (i:ℝ) + 2 ≤ j := by exact_mod_cast h
  have e : min (i+L/2) ((Q+i)/2) + 1 ≤ min ((j:ℝ)+L/2) ((Q+j)/2) := by
    apply le_min
    · linarith [min_le_left ((i:ℝ)+L/2) ((Q+i)/2)]
    · linarith [min_le_right ((i:ℝ)+L/2) ((Q+i)/2)]
  unfold changed
  have h' := Int.floor_le (min ((i:ℝ)+L/2) ((Q+i)/2))
  have h'' := Int.lt_floor_add_one (min ((j:ℝ)+L/2) ((Q+j)/2))
  exact_mod_cast (show (⌊min ((i:ℝ)+L/2) ((Q+i)/2)⌋:ℝ) <
    (⌊min ((j:ℝ)+L/2) ((Q+j)/2)⌋:ℝ) by linarith)

theorem at_most_two (L Q : ℝ) (s : Finset ℤ) (b : ℤ) :
    (s.filter fun t => changed L Q t = b).card ≤ 2 := by
  let A := s.filter fun t => changed L Q t = b
  rcases A.eq_empty_or_nonempty with h|h
  · change A.card ≤ 2
    simp [h]
  let a := A.min' h
  have ha : changed L Q a = b := (mem_filter.mp (min'_mem A h)).2
  have sub : A ⊆ {a,a+1} := by
    intro j hj
    have e : a ≤ j := min'_le A _ hj
    have he : changed L Q j = b := (mem_filter.mp hj).2
    have small : ¬ a+2 ≤ j := fun hle => (spacing L Q hle).ne (ha.trans he.symm)
    simp only [mem_insert, mem_singleton]
    omega
  exact (card_le_card sub).trans card_le_two

theorem good_time (L Q τ : ℝ) (A B : Finset ℤ)
    (ht : 1000 ≤ τ) (hτ : min L Q = τ)
    (hA : 1000*A.card ≤ ⌊τ⌋.toNat)
    (hB : 1000*B.card ≤ ⌊τ⌋.toNat) :
    ∃ t : ℤ, τ/8 ≤ t ∧ (t:ℝ) ≤ τ/4 ∧ τ/32 < |L-(Q-t)| ∧
      1 ≤ t ∧ t ≤ ⌊τ⌋ ∧ 1 ≤ changed L Q t ∧ changed L Q t ≤ ⌊τ⌋ ∧
      t ∉ A ∧ t ∉ B ∧ changed L Q t ∉ A := by
  classical
  let s := Icc ⌈τ/8⌉ ⌊τ/4⌋
  let w := Icc ⌊Q-L-τ/32⌋ ⌈Q-L+τ/32⌉
  let pre := s.filter (fun t => changed L Q t ∈ A)
  have hp : pre.card ≤ A.card*2 := by
    dsimp [pre]
    rw [← sum_card_fiberwise_eq_card_filter]
    apply le_trans (sum_le_sum (fun j (_ : j ∈ A) => at_most_two L Q s j))
    simp
  have h0 : 0 ≤ ⌊τ⌋ := Int.floor_nonneg.mpr (by linarith)
  have h1 : 0 ≤ ⌊τ/4⌋ + 1 - ⌈τ/8⌉ := by
    have e := Int.lt_floor_add_one (τ/4)
    have f := Int.ceil_lt_add_one (τ/8)
    exact_mod_cast (show (0:ℝ) ≤ (⌊τ/4⌋:ℝ)+1-(⌈τ/8⌉:ℝ) by linarith)
  have h2 : 0 ≤ ⌈Q-L+τ/32⌉ + 1 - ⌊Q-L-τ/32⌋ := by
    have e := Int.floor_le (Q-L-τ/32)
    have f := Int.le_ceil (Q-L+τ/32)
    exact_mod_cast (show (0:ℝ) ≤ (⌈Q-L+τ/32⌉:ℝ)+1-(⌊Q-L-τ/32⌋:ℝ) by linarith)
  have h3 : 1000*(⌈Q-L+τ/32⌉+1-⌊Q-L-τ/32⌋)+4*⌊τ⌋ <
      1000*(⌊τ/4⌋+1-⌈τ/8⌉) := by
    have e := Int.lt_floor_add_one (τ/4)
    have f := Int.ceil_lt_add_one (τ/8)
    have g := Int.ceil_lt_add_one (Q-L+τ/32)
    have j := Int.lt_floor_add_one (Q-L-τ/32)
    have i := Int.floor_le τ
    exact_mod_cast (show (1000:ℝ)*((⌈Q-L+τ/32⌉:ℝ)+1-⌊Q-L-τ/32⌋)+4*⌊τ⌋ <
      1000*((⌊τ/4⌋:ℝ)+1-⌈τ/8⌉) by linarith)
  let bad := w ∪ A ∪ B ∪ pre
  have hbad : bad.card < s.card := by
    have e := card_union_le (w ∪ A ∪ B) pre
    have f := card_union_le (w ∪ A) B
    have g := card_union_le w A
    have i : w.card = (⌈Q-L+τ/32⌉ + 1 - ⌊Q-L-τ/32⌋).toNat := Int.card_Icc _ _
    have j : s.card = (⌊τ/4⌋+1-⌈τ/8⌉).toNat := Int.card_Icc _ _
    dsimp [bad]
    omega
  obtain ⟨t,hs,hb⟩ := exists_mem_notMem_of_card_lt_card hbad
  obtain ⟨hs1,hs2⟩ := mem_Icc.mp hs
  have ht1 := Int.ceil_le.mp hs1
  have ht2 := Int.le_floor.mp hs2
  simp only [bad,mem_union,not_or,pre,mem_filter,hs,true_and] at hb
  have hoff : τ/32 < |L-(Q-t)| := by
    by_contra! h
    apply hb.1.1.1
    obtain ⟨hL,hR⟩ := abs_le.mp h
    refine mem_Icc.mpr ⟨?_,?_⟩
    · exact_mod_cast (show (⌊Q-L-τ/32⌋:ℝ) ≤ t by linarith [Int.floor_le (Q-L-τ/32)])
    · exact_mod_cast (show (t:ℝ) ≤ ⌈Q-L+τ/32⌉ by linarith [Int.le_ceil (Q-L+τ/32)])
  have hL := min_le_left L Q
  have hQ := min_le_right L Q
  have hm : min (t+L/2) ((Q+t)/2) ≤ τ := by
    rcases le_total L Q with h|h
    · rw [min_eq_left h] at hτ
      exact (min_le_left _ _).trans (by linarith)
    · rw [min_eq_right h] at hτ
      exact (min_le_right _ _).trans (by linarith)
  refine ⟨t,ht1,ht2,hoff,?_,Int.le_floor.mpr (by linarith),?_,Int.floor_mono hm,
    hb.1.1.2,hb.1.2,hb.2⟩
  · exact_mod_cast (show (1:ℝ) ≤ t by linarith)
  · unfold changed
    apply Int.le_floor.mpr
    push_cast
    apply le_min <;> linarith

end HeckeTime
#print axioms HeckeTime.change_formula
#print axioms HeckeTime.spacing
#print axioms HeckeTime.at_most_two
#print axioms HeckeTime.good_time
