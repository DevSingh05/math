import Mathlib.Tactic

/-! A common starting point for many lengths.
True means that the new sign agrees with the direction of the lead.
The conditional comparison with the uniform law is assumed. -/

open Finset

namespace WingCluster

def prepend (b : Bool) : List Bool ↪ List Bool where
  toFun w := b :: w
  inj' := fun _ _ h => (List.cons.inj h).2

/-- A match adds two to the credit. A miss costs one unit. -/
def words : ℕ → ℕ → Finset (List Bool)
  | 0, _ => {[]}
  | n+1, 0 => (words n 2).map (prepend true)
  | n+1, s+1 => (words n (s+3)).map (prepend true) ∪
      (words n s).map (prepend false)

def safe (s : ℕ) (w : List Bool) : Prop :=
  ∀ j ≤ w.length, j ≤ s + 3*(w.take j).count true

theorem first_match (s : ℕ) (w : List Bool) :
    safe s (true :: w) ↔ safe (s+2) w := by
  constructor
  · intro h j hj
    have ht := h (j+1) (by simp [hj])
    rw [List.take_succ_cons, List.count_cons_self] at ht
    omega
  · intro h j hj
    cases j with
    | zero => omega
    | succ j =>
      rw [List.take_succ_cons, List.count_cons_self]
      have ht := h j (by simpa using hj)
      omega

theorem first_miss (s : ℕ) (w : List Bool) :
    safe (s+1) (false :: w) ↔ safe s w := by
  constructor
  · intro h j hj
    have ht := h (j+1) (by simp [hj])
    rw [List.take_succ_cons, List.count_cons_of_ne (by decide : false ≠ true)] at ht
    omega
  · intro h j hj
    cases j with
    | zero => omega
    | succ j =>
      rw [List.take_succ_cons, List.count_cons_of_ne (by decide : false ≠ true)]
      have ht := h j (by simpa using hj)
      omega

theorem first_miss_at_zero (w : List Bool) : ¬safe 0 (false :: w) := by
  intro h
  have ht := h 1 (by simp)
  simp at ht

theorem mem_words (n s : ℕ) (w : List Bool) :
    w ∈ words n s ↔ w.length = n ∧ safe s w := by
  have cons (u : Bool) (x : List Bool) : prepend u x = u :: x := rfl
  induction n generalizing s w with
  | zero =>
    cases w <;> simp [words,safe]
  | succ n ih =>
    cases s <;> cases w with
    | nil => simp [words,cons]
    | cons h t =>
      cases h <;> simp [words,cons,ih,first_match,first_miss,first_miss_at_zero]

theorem branches (n s : ℕ) :
    (words (n+1) (s+1)).card = (words n (s+3)).card + (words n s).card := by
  have h : Disjoint ((words n (s+3)).map (prepend true))
      ((words n s).map (prepend false)) := by
    rw [disjoint_left]
    intro a ha hb
    obtain ⟨x, _, rfl⟩ := mem_map.mp ha
    obtain ⟨y, _, hy⟩ := mem_map.mp hb
    exact Bool.false_ne_true (List.cons.inj hy).1
  rw [words, card_union_of_disjoint h, card_map, card_map]

theorem credit_count (n s : ℕ) :
    (2:ℝ)^n * (1-(2/3:ℝ)^(s+1)) ≤ (words n s).card := by
  induction n generalizing s with
  | zero =>
    rw [words,card_singleton]
    simp
    positivity
  | succ n ih =>
    cases s with
    | zero =>
      rw [words,card_map,pow_succ]
      linarith [ih 2, show 0 ≤ (2:ℝ)^n by positivity]
    | succ s =>
      rw [branches, Nat.cast_add]
      refine le_trans ?_ (add_le_add (ih (s+3)) (ih s))
      simp only [pow_succ]
      linarith only [show 0 ≤ (2:ℝ)^n * (2/3:ℝ)^s by positivity]

theorem survival (n : ℕ) :
    (2:ℝ)^n / 3 ≤ (words n 0).card := by
  linarith only [credit_count n 0]

/-- When every departing sign is opposite, a new match scores two. -/
theorem advance {n : ℕ} {w : List Bool} (hw : w ∈ words n 0)
    (score : ℕ → ℤ)
    (step : ∀ j < n, score (j+1) = score j + if w[j]?.getD false then 2 else 0) :
    ∀ j ≤ n, score j = score 0 + 2*((w.take j).count true : ℤ) ∧
      2*(j:ℤ) ≤ 3*(score j-score 0) := by
  obtain ⟨hl,hs⟩ := (mem_words n 0 w).mp hw
  intro j hj
  have eq : score j = score 0 + 2*((w.take j).count true : ℤ) := by
    induction j with
    | zero => simp
    | succ j ih =>
      have h : j < w.length := by omega
      rw [step j hj, ih (by omega), List.take_succ_eq_append_getElem h,
        List.count_append, List.getElem?_eq_getElem h]
      cases w[j] <;> simp
      omega
  have ht := hs j (by omega)
  exact ⟨eq, by omega⟩

/-- At fixed w the event and its left marginal are compared to the
uniform product, with p equal to 2^(-w). -/
theorem comparison {c p good joint pool error : ℝ} (hc' : c ≤ 1)
    (hp : 0 ≤ p) (goodMass : c/3 ≤ good) (small : error ≤ c*p/18)
    (lower : good*p/3 - error ≤ joint) (upper : pool ≤ p+error) :
    c*p/18 ≤ joint ∧ pool ≤ 2*p := by
  constructor
  · linarith only [mul_le_mul_of_nonneg_right goodMass hp, lower, small]
  · linarith only [mul_le_mul_of_nonneg_right hc' hp, upper, small, hp]

/-- Double count successes inside the one pool shared by every length.
The parameter u denotes the number of sites multiplied by 2^(-w). -/
theorem common_starts {ι κ : Type*} (starts : Finset ι) (lengths : Finset κ)
    (success : ι → κ → Prop) [DecidableRel success]
    {u c : ℝ} (hc : 0 ≤ c) (hm : 0 < lengths.card)
    (pool : (starts.card : ℝ) ≤ 2*u)
    (each : ∀ l ∈ lengths,
       c*u/18 ≤ ((starts.filter fun a => success a l).card : ℝ)) :
    c*u/36 ≤ ((starts.filter fun a => c*lengths.card/72 ≤
      ((lengths.filter fun l => success a l).card : ℝ)).card : ℝ) := by
  let deg (a : ι) := ((lengths.filter fun l => success a l).card : ℝ)
  let many (a : ι) := c*lengths.card/72 ≤ deg a
  have sum_low : (lengths.card : ℝ)*(c*u/18) ≤ ∑ a ∈ starts, deg a := by
    calc
      _ = ∑ _l ∈ lengths, c*u/18 := by rw [sum_const, nsmul_eq_mul]
      _ ≤ ∑ l ∈ lengths, ((starts.filter fun a => success a l).card : ℝ) :=
        sum_le_sum each
      _ = _ := by
        simp only [deg, ← sum_boole]
        rw [sum_comm]
  have sum_high : ∑ a ∈ starts, deg a ≤
      (starts.card : ℝ)*(c*lengths.card/72) + (starts.filter many).card * (lengths.card : ℝ) := by
    calc
      _ ≤ ∑ a ∈ starts, (c*lengths.card/72 + if many a then (lengths.card : ℝ) else 0) := by
        refine sum_le_sum fun a _ => ?_
        by_cases h : many a
        · rw [if_pos h]
          have h' : deg a ≤ (lengths.card : ℝ) := by
            dsimp [deg]
            exact_mod_cast card_le_card (filter_subset _ _)
          exact h'.trans (le_add_of_nonneg_left (by positivity))
        · rw [if_neg h, add_zero]
          exact le_of_not_ge h
      _ = _ := by
        rw [sum_add_distrib, sum_const, nsmul_eq_mul, ← sum_filter, sum_const, nsmul_eq_mul]
  change c*u/36 ≤ ((starts.filter many).card : ℝ)
  apply le_of_mul_le_mul_right _ (show (0:ℝ) < lengths.card by exact_mod_cast hm)
  linarith only [sum_low, sum_high,
      mul_le_mul_of_nonneg_right pool (show (0:ℝ) ≤ c*lengths.card/72 by positivity)]

#print axioms comparison
#print axioms common_starts
#print axioms first_match
#print axioms first_miss
#print axioms first_miss_at_zero
#print axioms mem_words
#print axioms branches
#print axioms credit_count
#print axioms survival
#print axioms advance
end WingCluster
