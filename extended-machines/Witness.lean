import Mathlib.Data.List.Basic

/- Literal finite checks for Proposition 5.
   Lean 4.34.1 with Mathlib d13f23b723b8a846827a245b89c10fc7d3f11612.
   All inputs below are distinct positive integers in increasing input order.
   The relation to patterns, the machine semantics and the proofs for
   arbitrary lengths are given in Machines.tex. -/
namespace ContainerWitness

-- Inserting the new largest value after one entry creates 132 precisely
-- when some later held value exceeds the first one.
def lists (restricted : Bool) (u : Nat) (a : List Nat) : List (List Nat) :=
  match a with
  | [] => [[u]]
  | x :: t =>
    if restricted && t.any (fun y => decide (x < y))
    then [u :: x :: t]
    else [u :: x :: t, x :: u :: t]

def pops (v : Nat) : List Nat → List (List Nat)
  | [] => []
  | [x] => if v == x then [[]] else []
  | x :: y :: t => if v == x then [y :: t] else if v == y then [x :: t] else []

-- Each call consumes an input or output entry or both.
def run (r : Bool) : Nat → List Nat → List Nat → List Nat → Bool
  | _, i, a, [] => i.isEmpty && a.isEmpty
  | 0, _, _, _ :: _ => false
  | f+1, i, a, v :: t =>
    (pops v a).any (fun b => run r f i b t) ||
    match i with
    | [] => false
    | u :: l => ((u == v) && run r f l a t) ||
       (lists r u a).any (fun b => run r f l b (v :: t))

def check (r : Bool) (i o : List Nat) := run r (i.length + o.length) i [] o

set_option maxHeartbeats 8000000
set_option maxRecDepth 12000

theorem peelExample :
    check true [1,2,3,4,5] [5,1,3,2,4] = false ∧
    check false [1,2,3,4,5] [5,1,3,2,4] = true ∧
    check true [1,3,4,5] [5,1,3,4] = true := by decide +kernel

theorem basisExample :
    check true [1,2,3,4,5,6] [4,1,6,2,3,5] = false ∧
    [1,2,3,4,5,6].all (fun x =>
      check true ([1,2,3,4,5,6].erase x) ([4,1,6,2,3,5].erase x)) = true := by
  decide +kernel

#print axioms peelExample
#print axioms basisExample
end ContainerWitness
