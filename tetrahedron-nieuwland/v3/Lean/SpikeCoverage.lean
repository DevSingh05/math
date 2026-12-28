import SpikeList
namespace Tetra.Spike.Cover
open Block
set_option maxHeartbeats 20000000
set_option maxRecDepth 30000

inductive Swap where
  | abc | bac | acb | bca | cab | cba
open Swap

def perm : Swap → I → I
 | abc => ![0,1,2,3]
 | bac => ![1,0,2,3]
 | acb => ![0,2,1,3]
 | bca => ![1,2,0,3]
 | cab => ![2,0,1,3]
 | cba => ![2,1,0,3]
def inv : Swap → Swap
 | bca => cab
 | cab => bca
 | s => s

theorem pinv (p : Swap) (i : I) : perm p (perm (inv p) i) = i := by
  cases p <;> fin_cases i <;> rfl

def perms : List Swap := [abc,bac,acb,bca,cab,cba]

def pack (a b c d : Nat) : Nat := a+16*b+256*c+4096*d
def marked (a b c d : Nat) : Nat := 1 <<< pack a b c d
def bitmap {α : Type} (xs : List α) (f : α → Nat) :=
  xs.foldr (fun i total => f i ||| total) 0
def digit (s : Swap) (a : I) : Nat := 1 <<< (perm s a).val
def mask (s : Swap) : Block → Nat
 | dot i => digit s i
 | edge i j => digit s i ||| digit s j
 | face i j k => digit s i ||| digit s j ||| digit s k

def cell (t : Pattern) (p q : Swap) (i : I) := mask q (slot t (perm p i))
def orbit (t : Pattern) (p q : Swap) :=
  let a := cell t p q
  marked (a 0) (a 1) (a 2) (a 3)
def allOrbits := bitmap allCases (fun t => bitmap perms (fun p => bitmap perms (orbit t p)))

def singles : List Nat := [1,2,4,8]
def doubles : List Nat := [3,5,9,6,10,12]
def triples : List Nat := [7,11,13,14]
def direct (a b c d : List Nat) :=
  bitmap a (fun i => bitmap b (fun j => bitmap c (fun k => bitmap d (marked i j k))))
def allMasks :=
  let p := singles
  let e := doubles
  let f := triples
  direct f p p p ||| direct p f p p ||| direct p p f p ||| direct p p p f |||
  direct e e p p ||| direct e p e p ||| direct e p p e |||
  direct p e e p ||| direct p e p e ||| direct p p e e

theorem same_masks : allOrbits = allMasks := by decide +kernel

theorem bitset {α : Type} (xs : List α) (f : α → Nat) (k : Nat) :
    (bitmap xs f).testBit k = true ↔ ∃ x ∈ xs, (f x).testBit k = true := by
  induction xs with
  | nil => simp [bitmap]
  | cons x xs ih =>
    change (f x ||| bitmap xs f).testBit k = true ↔ _
    rw [Nat.testBit_or, Bool.or_eq_true,ih]
    simp

theorem marked_bit (a b c d i : Nat) :
    (marked a b c d).testBit i = true ↔ pack a b c d = i := by
  simp [marked,Nat.one_shiftLeft,Nat.testBit_two_pow]
theorem digit_bit (p : Swap) (a j : I) :
    (digit p a).testBit (perm p j).val = true ↔ a = j := by
  rw [digit,Nat.one_shiftLeft,Nat.testBit_two_pow,decide_eq_true_eq]
  constructor
  · intro h
    have eq : perm p a = perm p j := Fin.ext h
    have hp (i : I) : perm (inv p) (perm p i) = i := by cases p <;> fin_cases i <;> rfl
    exact (hp a).symm.trans ((congrArg (perm (inv p)) eq).trans (hp j))
  · rintro rfl; rfl

theorem mask_bit (p : Swap) (a : Block) (j : I) :
    (mask p a).testBit (perm p j).val = true ↔ allowed j a := by
  cases a <;> simp only [mask,Nat.testBit_or,Bool.or_eq_true,digit_bit,allowed,or_assoc]

theorem mask_small (p : Swap) (a : Block) : mask p a < 16 := by
  cases a with
  | dot i => revert i; cases p <;> decide +kernel
  | edge i j => revert i j; cases p <;> decide +kernel
  | face i j k => revert i j k; cases p <;> decide +kernel

def rowCode (v : I → Bool) : Nat :=
  (if v 0 then 1 else 0) + (if v 1 then 2 else 0) +
    (if v 2 then 4 else 0) + (if v 3 then 8 else 0)
def rowNum (v : I → Bool) : Nat :=
  (if v 0 then 1 else 0) + (if v 1 then 1 else 0) +
    (if v 2 then 1 else 0) + (if v 3 then 1 else 0)
theorem row_small (v : I → Bool) : rowCode v < 16 := by
  unfold rowCode
  split_ifs <;> decide
theorem row_bit (v : I → Bool) (j : I) : (rowCode v).testBit j.val = v j := by
  fin_cases j <;> simp only [rowCode,Fin.zero_eta,Fin.isValue,Fin.reduceFinMk] <;>
    cases h0 : v 0 <;> cases h1 : v 1 <;> cases h2 : v 2 <;> cases h3 : v 3 <;> rfl
theorem row_choice (v : I → Bool) (h : 0 < rowNum v) (k : rowNum v ≤ 3) :
    (rowNum v = 1 ∧ rowCode v ∈ singles) ∨
    (rowNum v = 2 ∧ rowCode v ∈ doubles) ∨ (rowNum v = 3 ∧ rowCode v ∈ triples) := by
  simp only [rowNum,rowCode] at *
  cases h0 : v 0 <;> cases h1 : v 1 <;> cases h2 : v 2 <;> cases h3 : v 3 <;>
    simp [h0,h1,h2,h3,singles,doubles,triples] at *
end Tetra.Spike.Cover
