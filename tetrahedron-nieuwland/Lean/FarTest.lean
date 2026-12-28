import FarTree
namespace Tetra.Far
set_option maxHeartbeats 5000000
abbrev W := I → ℤ
abbrev A := I → W

def table (v : Vertex) : A :=
  let a := D - v 0
  let b := D - v 1
  let c := D - v 2
  let d := D - v 3
  let e := D - v 4
  ![![0,D,a,b],![D,0,c,d],![a,c,0,e],![b,d,e,0]]

def inner (m : A) (a b : W) : ℤ := -(∑ i, ∑ j, a i * b j * m i j)
def transport (m : A) (a : W) : W := fun j => ∑ i, a i * m i j
def score (M : A) (a b : W) (v : Vertex) : ℤ :=
  inner (table v) (transport M a) (transport M b) - 164800 * inner (table v) a b
def rankCheck (M : A) (p q : W) (v : Vertex) : Prop :=
  let a := score M p p v
  let b := score M p q v + score M q p v
  let c := score M q q v
  0 < a ∧ b^2 < 4*a*c
instance (M : A) (p q : W) (v : Vertex) : Decidable (rankCheck M p q v) := by
  unfold rankCheck; dsimp; infer_instance

def low (x y t : ℤ) : Prop :=
  23*D*100000^2 - 18*(x+y)*100000^2 - 18*(x-y)*t*100000 + 9*t*t*D < 0
instance (x y t : ℤ) : Decidable (low x y t) := by unfold low; infer_instance

inductive Witness where
  | exclude (p : W)
  | thin (u v : ℤ)
  | gain (M : A) (p q : W)

def leaf (s : Cell) : Witness → Prop
  | .exclude p => (∑ i, p i) = 0 ∧ ∀ j, inner (table (s j)) p p < 0
  | .thin u v => ∀ j, low (s j 0) (s j 2) u ∧ low (s j 1) (s j 3) v
  | .gain M p q => (∀ i, (∀ j, 0 ≤ M i j) ∧ (∑ j, M i j) = 400) ∧
       (∑ i, p i) = 0 ∧ (∑ i, q i) = 0 ∧ ∀ j, rankCheck M p q (s j)

instance (s : Cell) (a : Witness) : Decidable (leaf s a) := by
  cases a <;> unfold leaf <;> infer_instance

def vec (x y z : ℤ) : W := ![x+y+z,x-y-z,-x+y-z,-x-y+z]
def bary (x y z : ℤ) : W := fun i => 100 + vec x y z i

def readWitness : List ℤ → Option Witness
  | [1,x,y,z] => some (.exclude (vec x y z))
  | [2,u,v] => some (.thin u v)
  | [3,x,y,z,a,b,c,d,e,f,g,h,i,j,k,l] =>
    let m := ![bary a b c, bary d e f, bary g h i, bary j k l]
    let u := if y == 0 && z == 0 then (0:ℤ) else 1
    let v := 1-u
    let X := -z*v
    let Y := z*u
    let Z := x*v-y*u
    some (.gain m (vec X Y Z) (vec (y*Z-z*Y) (z*X-x*Z) (x*Y-y*X)))
  | _ => none

def freeze (s : Cell) : Cell :=
  let row (v : Vertex) := ![v 0,v 1,v 2,v 3,v 4]
  ![row (s 0),row (s 1),row (s 2),row (s 3),row (s 4),row (s 5)]

theorem freeze_eq (s : Cell) : freeze s = s := by
  funext i j; fin_cases i <;> fin_cases j <;> rfl

abbrev Records := List (List ℤ)
def readRow (s : String) : Option (List Int) :=
  (s.splitToList (·.isWhitespace)).filter (· != "") |>.mapM String.toInt?
def readRows (s : String) : Option Records :=
  ((s.trimAscii.toString).splitOn "\n").mapM readRow

def tree : Nat → Cell → Records → Option Records
  | 0, _, _ => none
  | _+1, _, [] => none
  | fuel+1, s, r::tail =>
    match r with
    | [0,a,b] =>
      let i : J := Fin.ofNat 6 a.toNat
      let j : J := Fin.ofNat 6 b.toNat
      if i ≠ j ∧ halves s i j then
        (tree fuel (freeze (split s i j)) tail).bind fun rest =>
          tree fuel (freeze (split s j i)) rest
      else none
    | _ =>
      match readWitness r with
      | some w => if leaf s w then some tail else none
      | none => none

inductive Valid : Cell → Prop
  | finish {s : Cell} (w : Witness) (test : leaf s w) : Valid s
  | bisect {s : Cell} (i j : J) (hne : i ≠ j) (ok : halves s i j)
      (l : Valid (split s i j)) (r : Valid (split s j i)) : Valid s

theorem treeValid (n : ℕ) (s : Cell) (rs ts : Records) (h : tree n s rs = some ts) :
    Valid s := by
  induction n generalizing s rs ts with
  | zero => simp [tree] at h
  | succ n ih =>
    cases rs with
    | nil => simp [tree] at h
    | cons row more =>
      simp only [tree, freeze_eq] at h
      split at h
      · rename_i a b
        let i : J := Fin.ofNat 6 a.toNat
        let j : J := Fin.ofNat 6 b.toNat
        split at h
        · rename_i eq
          rcases Option.bind_eq_some_iff.mp h with ⟨mid,l,r⟩
          exact .bisect i j eq.1 eq.2 (ih _ _ _ l) (ih _ _ _ r)
        · contradiction
      · split at h
        · rename_i w _
          split at h
          · rename_i hw
            exact .finish w hw
          · contradiction
        · contradiction

def check (ss : List Cell) (input : String) : Bool :=
  match readRows input with
  | none => false
  | some rs =>
    match ss.foldlM (fun tail s => tree 41 s tail) rs with
    | some [] => true
    | _ => false

theorem check_sound (ss : List Cell) (input : String) (h : check ss input = true) :
    ∀ s ∈ ss, Valid s := by
  unfold check at h
  split at h
  · contradiction
  rename_i rs readEq
  clear readEq
  split at h
  · rename_i hp
    clear h
    induction ss generalizing rs with
    | nil => simp
    | cons s ss ih =>
      cases ht : tree 41 s rs with
      | none => simp [List.foldlM,ht] at hp
      | some mid =>
        simp [List.foldlM,ht] at hp
        intro t hm
        rcases List.mem_cons.mp hm with rfl | hm
        · exact treeValid _ _ _ _ ht
        · exact ih mid hp t hm
  · contradiction
end Tetra.Far
