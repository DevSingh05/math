import Mathlib.Tactic

/-!
The bounded-gap argument for the two scales. The passage to the limiting
correlations and the mean-square inequality are inputs.
-/
namespace ScaleSelection
open Finset

def Separate (c : ℕ → ℝ) (b : ℝ) (I : Finset ℕ) : Prop :=
  ∀ i ∈ I, ∀ j ∈ I, i < j → c (j-i) < b^2/2

theorem bound (c : ℕ → ℝ) (b : ℝ) (I : Finset ℕ)
    (hc : c 0 ≤ 1) (sep : Separate c b I)
    (hsq : (I.card:ℝ)^2 * b^2 ≤ ∑ i ∈ I, ∑ j ∈ I, c (max i j - min i j))
    (hn : 0 < I.card) : (I.card:ℝ)*b^2 ≤ 2 := by
  have row (i : ℕ) (hi : i ∈ I) :
      ∑ j ∈ I, c (max i j - min i j) ≤ 1 + (I.card:ℝ)*(b^2/2) := by
    calc
      _ ≤ ∑ j ∈ I, ((if i=j then 1 else 0) + b^2/2) := by
          refine sum_le_sum fun j hj => ?_
          rcases lt_trichotomy i j with h | h | h
          · rw [max_eq_right h.le,min_eq_left h.le,if_neg h.ne,zero_add]
            exact (sep i hi j hj h).le
          · subst j
            simp only [max_self,min_self,tsub_self,if_true]
            linarith [sq_nonneg b]
          · rw [max_eq_left h.le,min_eq_right h.le,if_neg h.ne',zero_add]
            exact (sep j hj i hi h).le
      _ = _ := by simp [sum_add_distrib,hi]
  have allrows := hsq.trans (sum_le_sum row)
  rw [sum_const,nsmul_eq_mul] at allrows
  apply le_of_mul_le_mul_left _ (show (0:ℝ) < I.card by exact_mod_cast hn)
  linarith

/-- If positive correlations above the threshold had arbitrarily large
gaps, there would be separated lists of unbounded size. -/
theorem gaps (c : ℕ → ℝ) (b : ℝ) (hb : 0 < b) (hc : c 0 ≤ 1)
    (hsq : ∀ I : Finset ℕ, (I.card:ℝ)^2*b^2 ≤ ∑ i ∈ I, ∑ j ∈ I, c (max i j-min i j)) :
    ∃ L : ℕ, ∀ n : ℕ, ∃ k : ℕ, n ≤ k ∧ k ≤ n+L ∧ b^2/2 ≤ c k := by
  by_contra! fail
  have lists (s : ℕ) : ∃ I : Finset ℕ, I.card=s+1 ∧ Separate c b I := by
    induction s with
    | zero =>
      refine ⟨{0},by simp,?_⟩
      intro i hi j hj h
      simp only [mem_singleton] at hi hj
      omega
    | succ s ih =>
      obtain ⟨I,hi,hI⟩ := ih
      have nonempty : I.Nonempty := card_pos.mp (by omega)
      let m := I.max' nonempty
      obtain ⟨n,hn⟩ := fail (m+1)
      let a := n+(m+1)
      have earlier (i) (h : i ∈ I) : i ≤ m := le_max' _ _ h
      have fresh : a ∉ I := by
        intro h
        have hh := earlier a h
        dsimp [a] at hh
        omega
      refine ⟨insert a I,by rw [card_insert_of_notMem fresh,hi],?_⟩
      intro i h j g hij
      rcases mem_insert.mp g with rfl | hj
      · have ii : i ∈ I := (mem_insert.mp h).resolve_left hij.ne
        have hh := earlier i ii
        apply hn
        all_goals omega
      · rcases mem_insert.mp h with rfl | hii
        · have hh := earlier j hj
          omega
        · exact hI i hii j hj hij
  obtain ⟨n,hn⟩ := exists_nat_gt (2/b^2)
  obtain ⟨I,hi,hI⟩ := lists n
  have hx := bound c b I hc hI (hsq I) (by omega)
  rw [hi] at hx
  push_cast at hx
  nlinarith [(div_lt_iff₀ (sq_pos_of_pos hb)).mp hn]

end ScaleSelection
#print axioms ScaleSelection.bound
#print axioms ScaleSelection.gaps
