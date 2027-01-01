import Mathlib.Basic.Real.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Card
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

section GridPart

/-!
# Avoiding a finite collection of triangular tests

For one failed test the off-pivot entries determine the whole assignment
by descending through the rows. Replacing the pivots by arbitrary new
digits then gives the counting argument without any divisibility assumptions.
-/

namespace VacuumRate.Grid

variable {T J : Type*} {m M : ℕ}

/-- A triangular implication determines the pivot values from the last row back. -/
theorem backward (p : Fin m → J) (x y : Fin m → J → Fin M)
    (off : ∀ i j, j ≠ p i → x i j = y i j)
    (step : ∀ i, (∀ k, i < k → x k (p k) = y k (p k)) → x i (p i) = y i (p i)) :
    x = y := by
  have aux : ∀ n : ℕ, ∀ i : Fin m, m - i.val ≤ n → x i (p i) = y i (p i) := by
    intro n
    induction n with
    | zero => intro i hi; omega
    | succ n ih =>
      intro i hi
      apply step i
      intro k hk
      exact ih k (by omega)
  funext i j
  by_cases hj : j = p i
  · subst j
    exact aux m i (by omega)
  · exact off i j hj

/-- Each bad test may choose its own pivot in every row. The counting
threshold is independent of the number of columns. -/
theorem avoid [Fintype T] [Fintype J]
    (p : T → Fin m → J) (bad : T → (Fin m → J → Fin M) → Prop)
    (tri : ∀ t x y, bad t x → bad t y →
      (∀ i j, j ≠ p t i → x i j = y i j) →
      ∀ i, (∀ k, i < k → x k (p t k) = y k (p t k)) → x i (p t i) = y i (p t i))
    (small : Fintype.card T < M ^ m) :
    ∃ x, ∀ t, ¬ bad t x := by
  classical
  by_contra h
  have fails : ∀ x, ∃ t, bad t x := by
    intro x
    by_contra hx
    exact h ⟨x, fun t ht => hx ⟨t, ht⟩⟩
  choose tag htag using fails
  let A := Fin m → J → Fin M
  let D := Fin m → Fin M
  let encode : A × D → T × A :=
    fun z => (tag z.1, fun i j => if j = p (tag z.1) i then z.2 i else z.1 i j)
  have inject : Function.Injective encode := by
    rintro ⟨x, r⟩ ⟨y, s⟩ he
    have ht : tag x = tag y := congrArg Prod.fst he
    have hxy : ∀ i j,
        (if j = p (tag x) i then r i else x i j) =
        (if j = p (tag x) i then s i else y i j) := by
      intro i j
      have hij := congrFun (congrFun (congrArg Prod.snd he) i) j
      simpa only [encode, ← ht] using hij
    have off : ∀ i j, j ≠ p (tag x) i → x i j = y i j := by
      intro i j hj
      simpa [hj] using hxy i j
    have hy : bad (tag x) y := ht.symm ▸ htag y
    have eqxy : x = y :=
      backward (p (tag x)) x y off (tri (tag x) x y (htag x) hy off)
    have eqrs : r = s := by
      funext i
      simpa using hxy i (p (tag x) i)
    exact Prod.ext eqxy eqrs
  have cardD : Fintype.card D = M ^ m := by simp [D]
  have posD : 0 < Fintype.card D := by rw [cardD]; exact Nat.zero_lt_of_lt small
  obtain ⟨r⟩ := Fintype.card_pos_iff.mp posD
  have posA : 0 < Fintype.card A := Fintype.card_pos_iff.mpr ⟨fun i _ => r i⟩
  have lower := Fintype.card_le_of_injective encode inject
  rw [Fintype.card_prod, Fintype.card_prod, cardD, Nat.mul_comm (Fintype.card T)] at lower
  exact (Nat.not_le_of_gt (Nat.mul_lt_mul_of_pos_left small posA)) lower

/-- Distinct grid points have separation at least one in the digit scale. -/
theorem digit_gap (i j : Fin M) (hne : i ≠ j) :
    (1 : ℝ) ≤ |(i.val : ℝ) - (j.val : ℝ)| := by
  rcases lt_or_gt_of_ne hne with h | h
  · have h' : (i.val : ℝ) + 1 ≤ j.val := by
      simpa only [Nat.cast_add, Nat.cast_one] using
        (Nat.cast_le.mpr (show i.val + 1 ≤ j.val by omega) :
          ((i.val + 1 : ℕ) : ℝ) ≤ j.val)
    exact le_trans (by linarith : (1 : ℝ) ≤ -((i.val : ℝ) - j.val)) (neg_le_abs _)
  · have h' : (j.val : ℝ) + 1 ≤ i.val := by
      simpa only [Nat.cast_add, Nat.cast_one] using
        (Nat.cast_le.mpr (show j.val + 1 ≤ i.val by omega) :
          ((j.val + 1 : ℕ) : ℝ) ≤ i.val)
    exact le_trans (by linarith : (1 : ℝ) ≤ (i.val : ℝ) - j.val) (le_abs_self _)

/-- A row with common offset and slope and two separately bounded errors.
The grid origin can be absorbed into the offset. -/
theorem affine_unique (i j : Fin M) (a b c e f ε ρ : ℝ)
    (slope : c ≤ |a|) (small : ρ + ε < c / (M : ℝ))
    (he : |e| ≤ ε) (hf : |f| ≤ ε)
    (hi : |b + a * (2 / (M : ℝ)) * i.val + e| ≤ ρ)
    (hj : |b + a * (2 / (M : ℝ)) * j.val + f| ≤ ρ) :
    i = j := by
  have hM : (0 : ℝ) < (M : ℝ) := by
    exact Nat.cast_pos.mpr (Nat.zero_lt_of_lt i.isLt)
  have bound : ∀ (k : Fin M) (d : ℝ), |d| ≤ ε →
      |b + a * (2 / (M : ℝ)) * k.val + d| ≤ ρ →
      |b + a * (2 / (M : ℝ)) * k.val| ≤ ρ + ε := by
    intro k d hd hk
    rw [abs_le] at hd hk ⊢
    constructor <;> linarith
  by_contra hne
  have upper := (abs_sub (b + a * (2 / (M : ℝ)) * i.val)
    (b + a * (2 / (M : ℝ)) * j.val)).trans
      (add_le_add (bound i e he hi) (bound j f hf hj))
  rw [show b + a * (2 / (M : ℝ)) * i.val - (b + a * (2 / (M : ℝ)) * j.val) =
        a * (2 / (M : ℝ)) * ((i.val : ℝ) - j.val) by ring,
      abs_mul, abs_mul, abs_of_pos (show (0 : ℝ) < 2 / M by positivity)] at upper
  have lower := mul_le_mul (mul_le_mul_of_nonneg_right slope
    (show (0 : ℝ) ≤ 2 / M by positivity)) (digit_gap i j hne)
    (by norm_num) (by positivity)
  have id : c * (2 / (M : ℝ)) * 1 = 2 * (c / (M : ℝ)) := by ring
  linarith

/-- The offset may depend on the nonpivot entries and later pivot entries.
The remainder can depend on the entire assignment. The conclusion is one
assignment with a large reading in at least one row of each test. -/
theorem avoid_affine [Fintype T] [Fintype J]
    (p : T → Fin m → J) (a : T → Fin m → ℝ)
    (b err : T → (Fin m → J → Fin M) → Fin m → ℝ)
    (c ε ρ : ℝ)
    (tri : ∀ t x y, (∀ i j, j ≠ p t i → x i j = y i j) →
      ∀ i, (∀ k, i < k → x k (p t k) = y k (p t k)) → b t x i = b t y i)
    (slope : ∀ t i, c ≤ |a t i|)
    (rem : ∀ t x i, |err t x i| ≤ ε)
    (narrow : ρ + ε < c / (M : ℝ))
    (small : Fintype.card T < M ^ m) :
    ∃ x : Fin m → J → Fin M, ∀ t, ∃ i,
      ρ < |b t x i + a t i * (2 / (M : ℝ)) * (x i (p t i)).val + err t x i| := by
  let bad : T → (Fin m → J → Fin M) → Prop := fun t x =>
    ∀ i, |b t x i + a t i * (2 / (M : ℝ)) * (x i (p t i)).val + err t x i| ≤ ρ
  have rule : ∀ t x y, bad t x → bad t y →
      (∀ i j, j ≠ p t i → x i j = y i j) →
      ∀ i, (∀ k, i < k → x k (p t k) = y k (p t k)) → x i (p t i) = y i (p t i) := by
    intro t x y hx hy off i later
    apply affine_unique _ _ (a t i) (b t x i) c (err t x i) (err t y i) ε ρ
      (slope t i) narrow (rem t x i) (rem t y i) (hx i)
    rw [tri t x y off i later]
    exact hy i
  obtain ⟨x, hx⟩ := avoid p bad rule small
  refine ⟨x, fun t => ?_⟩
  by_contra h
  exact hx t (fun i => le_of_not_gt (fun hi => h ⟨i, hi⟩))

#print axioms backward
#print axioms avoid
#print axioms digit_gap
#print axioms affine_unique
#print axioms avoid_affine

end VacuumRate.Grid

end GridPart
