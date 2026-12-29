import Std

/-!
Finite coding and rectangle arguments for prime-swap prediction.

A deterministic binary protocol can have arbitrary input types, variable
depth and either speaker at an internal node. Bob computes an integer at a
leaf. Its table is expressed as a sum of row factors times column factors.
The coding bound uses integer weights after clearing the denominators.
-/

namespace SignPrediction

variable {A B : Type}

inductive Protocol (A B : Type) where
  | finish : (B → Int) → Protocol A B
  | alice : (A → Bool) → Protocol A B → Protocol A B → Protocol A B
  | bob : (B → Bool) → Protocol A B → Protocol A B → Protocol A B

def Protocol.depth : Protocol A B → Nat
  | .finish _ => 0
  | .alice _ p q => max p.depth q.depth + 1
  | .bob _ p q => max p.depth q.depth + 1

def Protocol.answer : Protocol A B → A → B → Int
  | .finish f, _, y => f y
  | .alice f p q, x, y => if f x then p.answer x y else q.answer x y
  | .bob f p q, x, y => if f y then p.answer x y else q.answer x y

abbrev ProductTerm (A B : Type) := (A → Int) × (B → Int)

def value : List (ProductTerm A B) → A → B → Int
  | [], _, _ => 0
  | u :: rest, x, y => u.1 x * u.2 y + value rest x y

theorem value_append (s t : List (ProductTerm A B)) (x : A) (y : B) :
    value (s ++ t) x y = value s x y + value t x y := by
  induction s with
  | nil => simp [value]
  | cons u s ih => simp [value, ih, Int.add_assoc]

def rows (f : A → Bool) (s : List (ProductTerm A B)) : List (ProductTerm A B) :=
  s.map fun u => (fun x => if f x then u.1 x else 0, u.2)

def columns (f : B → Bool) (s : List (ProductTerm A B)) : List (ProductTerm A B) :=
  s.map fun u => (u.1, fun y => if f y then u.2 y else 0)

theorem value_rows (f : A → Bool) (s : List (ProductTerm A B)) (x : A) (y : B) :
    value (rows f s) x y = if f x then value s x y else 0 := by
  induction s with
  | nil => simp [rows, value]
  | cons u s ih =>
    cases h : f x <;> simp [rows, value, h] at ih ⊢ <;> simp [ih]

theorem value_columns (f : B → Bool) (s : List (ProductTerm A B)) (x : A) (y : B) :
    value (columns f s) x y = if f y then value s x y else 0 := by
  induction s with
  | nil => simp [columns, value]
  | cons u s ih =>
    cases h : f y <;> simp [columns, value, h] at ih ⊢ <;> simp [ih]

def Protocol.terms : Protocol A B → List (ProductTerm A B)
  | .finish f => [(fun _ => 1, f)]
  | .alice f p q => rows f p.terms ++ rows (fun x => !(f x)) q.terms
  | .bob f p q => columns f p.terms ++ columns (fun y => !(f y)) q.terms

theorem exact_table (p : Protocol A B) (x : A) (y : B) :
    value p.terms x y = p.answer x y := by
  induction p with
  | finish f => simp [Protocol.terms, value, Protocol.answer]
  | alice f p q ihp ihq =>
    cases h : f x <;>
      simp [Protocol.terms, value_append, value_rows, Protocol.answer, h, ihp, ihq]
  | bob f p q ihp ihq =>
    cases h : f y <;>
      simp [Protocol.terms, value_append, value_columns, Protocol.answer, h, ihp, ihq]

theorem binary_bound {m n a b : Nat} (ha : a ≤ 2^m) (hb : b ≤ 2^n) :
    a + b ≤ 2^(max m n + 1) := by
  have hm : 2^m ≤ (2 : Nat)^max m n := Nat.pow_le_pow_right (by decide) (Nat.le_max_left m n)
  have hn : 2^n ≤ (2 : Nat)^max m n := Nat.pow_le_pow_right (by decide) (Nat.le_max_right m n)
  rw [Nat.pow_succ]
  omega

theorem number_of_terms (p : Protocol A B) : p.terms.length ≤ 2^p.depth := by
  induction p with
  | finish f => simp [Protocol.terms, Protocol.depth]
  | alice f p q ihp ihq =>
    simpa [Protocol.terms, Protocol.depth, rows] using binary_bound ihp ihq
  | bob f p q ihp ihq =>
    simpa [Protocol.terms, Protocol.depth, columns] using binary_bound ihp ihq

theorem protocol_products (p : Protocol A B) (bits : Nat) (budget : p.depth ≤ bits) :
    ∃ s : List (ProductTerm A B), s.length ≤ 2^bits ∧
      ∀ x y, value s x y = p.answer x y := by
  exact ⟨p.terms, Nat.le_trans (number_of_terms p)
    (Nat.pow_le_pow_right (by decide) budget), exact_table p⟩

theorem sum_heavy (weights : List Nat) (W slots : Nat)
    (large : ∀ w ∈ weights, W < slots * w) :
    weights.length * (W+1) ≤ slots * weights.sum := by
  induction weights with
  | nil => simp
  | cons w rest ih =>
    have hw : W + 1 ≤ slots * w := large w (by simp)
    have hr := ih (fun z hz => large z (by simp [hz]))
    simp only [List.length_cons, Nat.succ_mul, List.sum_cons, Nat.mul_add slots w]
    omega

theorem reserve_failure_message (weights : List Nat) (W bits : Nat)
    (total : weights.sum ≤ W) (large : ∀ w ∈ weights, W < 2^bits * w) :
    weights.length + 1 ≤ 2^bits := by
  have h := sum_heavy weights W (2^bits) large
  have t := Nat.mul_le_mul_left (2^bits) total
  have pos : 0 < (2 : Nat)^bits := Nat.pow_pos (by decide)
  by_cases e : weights.length = 0
  · omega
  · by_cases h' : 2^bits ≤ weights.length
    · have p := Nat.mul_le_mul_right W h'
      rw [Nat.mul_add, Nat.mul_one] at h
      omega
    · omega

#print axioms protocol_products
#print axioms reserve_failure_message

end SignPrediction
