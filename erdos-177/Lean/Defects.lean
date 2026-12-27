import Std
noncomputable section
/-!
Finite rare-defect law, in common-denominator units.
Each list of distinct sites uses its order to enumerate pairs.
exactly two flips: pair weight b i j
exactly one flip at i: p - incident edge weight
no flips: D - length * p + total edge weight
-/
namespace Steps.Defects

abbrev Edge := Nat → Nat → Int

def row (b : Edge) (i : Nat) : List Nat → Int
  | [] => 0
  | j :: js => b i j + row b i js

def edges (b : Edge) : List Nat → Int
  | [] => 0
  | i :: is => row b i is + edges b is

def zeroMass (D p : Int) (b : Edge) (xs : List Nat) : Int :=
  D - (xs.length : Int) * p + edges b xs

def single (p : Int) (b : Edge) (xs : List Nat) (i : Nat) : Int :=
  p - row b i xs

def singles (p : Int) (b : Edge) (xs : List Nat) : List Nat → Int
  | [] => 0
  | i :: is => single p b xs i + singles p b xs is

theorem row_bound (b : Edge) (B : Nat) (hb : ∀ i j, 0 ≤ b i j ∧ b i j ≤ (B : Int))
    (i : Nat) (xs : List Nat) :
    0 ≤ row b i xs ∧ row b i xs ≤ ((xs.length * B : Nat) : Int) := by
  induction xs with
  | nil => simp [row]
  | cons j js ih =>
    have h := hb i j
    simp only [row, List.length_cons, Nat.succ_mul]
    omega

theorem nonnegative (D p : Int) (b : Edge) (B : Nat)
    (hb : ∀ i j, 0 ≤ b i j ∧ b i j ≤ (B : Int)) (xs : List Nat)
    (h1 : ((xs.length * B : Nat) : Int) ≤ p) (h2 : (xs.length : Int) * p ≤ D) :
    0 ≤ zeroMass D p b xs ∧ ∀ i, 0 ≤ single p b xs i := by
  have he : ∀ ys, 0 ≤ edges b ys := by
    intro ys
    induction ys with
    | nil => simp [edges]
    | cons i is ih =>
      have hr := row_bound b B hb i is
      simp only [edges]
      omega
  constructor
  · have h := he xs
    unfold zeroMass
    omega
  · intro i
    have h := row_bound b B hb i xs
    unfold single
    omega

theorem no_flip_marginal (D p : Int) (b : Edge) (i : Nat) (xs : List Nat)
    (hd : b i i = 0) :
    zeroMass D p b (i::xs) + single p b (i::xs) i = zeroMass D p b xs := by
  simp [zeroMass, single, edges, row, hd, Int.add_mul]
  <;> omega

theorem one_flip_marginal (p : Int) (b : Edge) (i j : Nat) (xs : List Nat) :
    single p b (i::xs) j + b j i = single p b xs j := by
  simp [single, row]
  <;> omega

theorem singles_step (p : Int) (b : Edge) (hs : ∀ i j, b i j = b j i)
    (i : Nat) (xs ys : List Nat) :
    singles p b (i::xs) ys + row b i ys = singles p b xs ys := by
  induction ys with
  | nil => simp [singles, row]
  | cons j js ih =>
    have h := one_flip_marginal p b i j xs
    rw [hs j i] at h
    simp only [singles, row]
    omega

theorem total (D p : Int) (b : Edge) (hs : ∀ i j, b i j = b j i)
    (hd : ∀ i, b i i = 0) (xs : List Nat) :
    zeroMass D p b xs + singles p b xs xs + edges b xs = D := by
  induction xs with
  | nil => simp [zeroMass, singles, edges]
  | cons i is ih =>
    have h := no_flip_marginal D p b i is (hd i)
    have g := singles_step p b hs i is is
    rw [singles, edges]
    omega

theorem row_perm (b : Edge) (i : Nat) {xs ys : List Nat} (h : xs.Perm ys) :
    row b i xs = row b i ys := by
  induction h with
  | nil => rfl
  | cons _ _ ih => simp [row, ih]
  | swap => simp only [row]; omega
  | trans _ _ h1 h2 => exact h1.trans h2

theorem zero_perm (D p : Int) (b : Edge) (hs : ∀ i j, b i j = b j i)
    {xs ys : List Nat} (h : xs.Perm ys) : zeroMass D p b xs = zeroMass D p b ys := by
  have he : edges b xs = edges b ys := by
    induction h with
    | nil => rfl
    | cons i h ih => simp only [edges, row_perm b i h, ih]
    | swap i j xs =>
      simp only [edges, row, hs i j]
      omega
    | trans _ _ h1 h2 => exact h1.trans h2
  simp only [zeroMass, h.length_eq, he]

theorem pair_product (D p : Int) (b : Edge) (hs : ∀ i j, b i j = b j i)
    (hd : ∀ i, b i i = 0) (i j : Nat) :
    zeroMass D p b [i,j] + b i j - single p b [i,j] i - single p b [i,j] j =
      D - 4*p + 4*b i j := by
  simp [zeroMass, edges, row, single, hd, hs j i]
  <;> omega

#print axioms nonnegative
#print axioms no_flip_marginal
#print axioms one_flip_marginal
#print axioms total
#print axioms zero_perm
#print axioms pair_product
end Steps.Defects
end
