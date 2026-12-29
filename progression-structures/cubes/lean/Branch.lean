import Mathlib.Tactic

/-! Fixing a random tail of digits and expressing a large dyadic step by
successive binary differences. All finite sums of errors are unnormalised. -/

namespace ParityBranch
open Finset

def toggle (i : ℕ) (x : ℕ → Bool) : ℕ → Bool :=
  fun j => if j = i then !(x j) else x j

def freeze (s : Finset ℕ) (a x : ℕ → Bool) : ℕ → Bool :=
  fun j => if j ∈ s then a j else x j

theorem commute {s : Finset ℕ} {i : ℕ} (hi : i ∉ s) (a x : ℕ → Bool) :
    freeze s a (toggle i x) = toggle i (freeze s a x) := by
  funext j
  by_cases h : j = i
  · subst j
    simp [freeze,toggle,hi]
  · simp [freeze,toggle,h]

theorem absorb {s : Finset ℕ} {i : ℕ} (hi : i ∈ s) (a x : ℕ → Bool) :
    freeze s a (toggle i x) = freeze s a x := by
  funext j
  by_cases h : j = i
  · subst j
    simp [freeze,hi]
  · simp [freeze,toggle,h]

theorem change {s : Finset ℕ} {i : ℕ} (hi : i ∉ s) (a x : ℕ → Bool) :
    freeze (insert i s) a x =
    if x i = a i then freeze s a x else toggle i (freeze s a x) := by
  funext j
  by_cases e : j = i
  · subst j
    by_cases h : x i = a i
    · simp [h,freeze,hi]
    · simp [h,freeze,toggle,hi]
      revert h
      cases x i <;> cases a i <;> decide
  · split <;> simp [freeze,toggle,e]

theorem correct {u v c w : ZMod 2} :
    (v + (c+w) ≠ u + c) ↔ (u+v ≠ w) := by
  revert u v c w
  decide

theorem one_more {P : Type*} [DecidableEq P] (s : Finset P) (f g : P → ZMod 2)
    (a : P → P) (ha : ∀ i ∈ s, a i ∈ s) (hs : Set.InjOn a (s : Set P)) :
    ∑ i ∈ s, (if f i+f (a i) ≠ g i+g (a i) then 1 else 0 : ℕ)
       ≤ 2 * ∑ i ∈ s, (if f i ≠ g i then 1 else 0 : ℕ) := by
  let b (x : P) : ℕ := if f x ≠ g x then 1 else 0
  have hh : ∑ i ∈ s, b (a i) = ∑ i ∈ s, b i := by
    have ht : s.image a = s := by
      classical
      apply eq_of_subset_of_card_le
      · exact image_subset_iff.mpr ha
      · rw [card_image_of_injOn hs]
    rw [← sum_image hs, ht]
  rw [two_mul]
  change _ ≤ ∑ i ∈ s, b i + ∑ i ∈ s, b i
  conv_rhs => rhs; rw [← hh]
  rw [← sum_add_distrib]
  apply sum_le_sum
  intro i _
  unfold b
  by_cases h : f i = g i
  · simp [h]
  · simp [h]
    split <;> omega

variable {R : Type*} [Ring R] [CharP R 2]

theorem doubling (T : R) : (T - 1)^2 = T^2 - 1 := by
  have ht : (2 : R) = 0 := by exact_mod_cast CharP.cast_eq_zero R 2
  have ha : (1 : R) + 1 = 0 := by simpa only [one_add_one_eq_two] using ht
  rw [sub_eq_add_neg, show -(1:R) = 1 by exact neg_eq_of_add_eq_zero_left ha]
  have hb : T + T = 0 := by
    simpa only [one_mul, zero_mul, add_mul] using congrArg (fun x : R => x * T) ha
  rw [sub_eq_add_neg, show -(1:R) = 1 by exact neg_eq_of_add_eq_zero_left ha]
  calc
    _ = T^2 + (T+T) + 1 := by noncomm_ring
    _ = _ := by rw [hb, add_zero]

theorem dyadic (T : R) (k : ℕ) : (T - 1)^(2^k) = T^(2^k) - 1 := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ (2:ℕ),pow_mul,ih,doubling,pow_mul]

end ParityBranch
#print axioms ParityBranch.commute
#print axioms ParityBranch.absorb
#print axioms ParityBranch.change
#print axioms ParityBranch.correct
#print axioms ParityBranch.one_more
#print axioms ParityBranch.doubling
#print axioms ParityBranch.dyadic
