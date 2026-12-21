import Mathlib

/-! An integer crossing certificate for arbitrary finite labelled dice.
The inequality and obstruction are independent of any specific weight table. -/
namespace IntegerCrossing

variable {α I J K : Type} [Fintype α] [Fintype I] [Fintype J] [Fintype K]

def row (f w : α → ℤ) (s : ℤ) : ℤ :=
  ∑ i, if f i = s then w i else 0

def pairs (f : α → ℤ) (w : α × α → ℤ) (s : ℤ) : ℤ :=
  ∑ p, if f p.1 = s ∧ f p.2 = s then w p else 0

theorem rows_sum (f w : α → ℤ) (S : Finset ℤ) (hs : ∀ i, f i ∈ S) :
    ∑ s ∈ S, row f w s = ∑ i, w i := by
  unfold row
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  simp [hs i]

theorem pairs_sum (f : α → ℤ) (w : α × α → ℤ)
    (S : Finset ℤ) (hs : ∀ i, f i ∈ S) :
    ∑ s ∈ S, pairs f w s = ∑ p, if f p.1 = f p.2 then w p else 0 := by
  unfold pairs
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro p _
  by_cases h : f p.1 = f p.2
  · simp [h, hs p.2]
  · have h' : ∀ s, ¬ (f p.1 = s ∧ f p.2 = s) := by
      rintro s ⟨a,b⟩
      exact h (a.trans b.symm)
    simp [h,h']

theorem row_sq (f w : α → ℤ) (s : ℤ) :
    (row f w s)^2 = pairs f (fun p => w p.1 * w p.2) s := by
  unfold row pairs
  rw [pow_two, Fintype.sum_prod_type, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro i _
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  by_cases a : f i = s <;> by_cases b : f j = s <;> simp [a,b]

def exchange : ((I × J) × (I × J)) ≃ ((I × J) × (I × J)) where
  toFun p := ((p.1.1,p.2.2),(p.2.1,p.1.2))
  invFun p := ((p.1.1,p.2.2),(p.2.1,p.1.2))
  left_inv _ := rfl
  right_inv _ := rfl

def total (x : I → ℤ) (y : J → ℤ) (p : I × J) : ℤ := x p.1 + y p.2
def diff (x : I → ℤ) (y : J → ℤ) (p : I × J) : ℤ := x p.1 - y p.2

def cost (x : I → ℤ) (y : J → ℤ) (c : I × J → ℤ) (s : ℤ) : ℤ :=
  pairs (total x y) (fun p => c (exchange p).1 * c (exchange p).2) s -
  row (total x y) c s

theorem crossing (x : I → ℤ) (y : J → ℤ) (c : I × J → ℤ)
    (S D : Finset ℤ) (hs : ∀ i, total x y i ∈ S) (hd : ∀ i, diff x y i ∈ D) :
    ∑ s ∈ S, cost x y c s =
      ∑ d ∈ D, ((row (diff x y) c d)^2 - row (diff x y) c d) := by
  unfold cost
  simp_rw [row_sq]
  rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib, rows_sum _ _ _ hs,
      rows_sum _ _ _ hd, pairs_sum _ _ _ hs, pairs_sum _ _ _ hd]
  congr 1
  apply Fintype.sum_equiv exchange
  intro p
  have h : total x y p.1 = total x y p.2 ↔
      diff x y (exchange p).1 = diff x y (exchange p).2 := by
    simp only [total, diff, exchange, Equiv.coe_fn_mk]
    omega
  simp only [h]

theorem integer_bound (z : ℤ) : 0 ≤ z^2-z := by
  rcases (show z ≤ 0 ∨ 1 ≤ z by omega) with h | h <;> nlinarith

theorem nonnegative (x : I → ℤ) (y : J → ℤ) (c : I × J → ℤ)
    (S : Finset ℤ) (hs : ∀ i, total x y i ∈ S) :
    0 ≤ ∑ s ∈ S, cost x y c s := by
  let D := Finset.univ.image (diff x y)
  have hd : ∀ i, diff x y i ∈ D := by
    intro i
    exact Finset.mem_image_of_mem _ (Finset.mem_univ _)
  rw [crossing _ _ _ S D hs hd]
  exact Finset.sum_nonneg (fun i _ => integer_bound _)

theorem obstruction (x : I → ℤ) (y : J → ℤ) (c : K → I × J → ℤ)
    (w : K → ℤ) (hw : ∀ k, 0 ≤ w k)
    (S : Finset ℤ) (hs : ∀ i, total x y i ∈ S)
    (h : ∀ s ∈ S, ∑ k, w k * cost x y (c k) s ≤ 0)
    (hstrict : ∃ s ∈ S, ∑ k, w k * cost x y (c k) s < 0) :
    False := by
  have hn : (∑ s ∈ S, ∑ k, w k * cost x y (c k) s) < 0 :=
    Finset.sum_neg' h hstrict
  rw [Finset.sum_comm] at hn
  refine (not_lt.mpr (Finset.sum_nonneg ?_)) hn
  intro k _
  rw [← Finset.mul_sum]
  exact mul_nonneg (hw k) (nonnegative x y (c k) S hs)

#print axioms crossing
#print axioms nonnegative
#print axioms obstruction
end IntegerCrossing
