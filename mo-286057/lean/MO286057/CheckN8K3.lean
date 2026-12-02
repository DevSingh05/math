/-
M-check (N = 8, k = 3): a stand-alone kernel computation for the explicit distribution of the
written note:  weight 0 / 5 / 1 (over 8!) according as `M ∪ π(M)` is an 8-cycle / two 4-cycles /
anything else, for the red matching {0,1},{2,3},{4,5},{6,7}.

What IS checked here (`decide +kernel`, no `native_decide`, about 20 s): for each of the 16 pairs
`(a, b)` of red-pattern representatives of ordered distinct triples, the total weight of the 120
permutations `π` with `π a = b` is exactly 120 (= 40320 / 336).

What is NOT checked: this is a computation on lists of naturals; it is not linked to the
Mathlib-level predicate `TupleUniform`, and passing from the 16 representative pairs to all
336 x 336 pairs uses the invariance of the weight under `Aut(M)` on both sides, which is not
formalised here.  The larger kernel check "4 representatives `a` x all 336 triples `b`"
(`checkRep` below, 40320 permutations per representative) was tried and stopped after 16 minutes
on the first representative, so it is left as a definition without a theorem.
(The general theorem `MO286057.main` covers N = 8, k = 3, with a different distribution.)
-/
namespace MO286057.Check

def insertions (x : Nat) : List Nat → List (List Nat)
  | [] => [[x]]
  | y :: ys => (x :: y :: ys) :: (insertions x ys).map (y :: ·)

def perms : List Nat → List (List Nat)
  | [] => [[]]
  | x :: xs => (perms xs).flatMap (insertions x)

def lookup (l : List (Nat × Nat)) (x : Nat) : Nat :=
  match l with
  | [] => 0
  | (u, v) :: t => if u == x then v else lookup t x

/-- red partner -/
def mm (x : Nat) : Nat := if x % 2 == 0 then x + 1 else x - 1

/-- weight of the permutation given by the association list `l` (pairs `(x, π x)`) -/
def weight (l : List (Nat × Nat)) : Nat :=
  let linv := l.map (fun p => (p.2, p.1))
  let rho := fun x => mm (lookup l (mm (lookup linv x)))
  let pts := [0, 1, 2, 3, 4, 5, 6, 7]
  if pts.all (fun x => rho (rho x) != x) then 0
  else if pts.all (fun x => rho x != x && rho (rho x) == x) then 5
  else 1

def total (a b : List Nat) : Nat :=
  let pts := [0, 1, 2, 3, 4, 5, 6, 7]
  let dom := pts.filter (fun x => !a.contains x)
  let cod := pts.filter (fun x => !b.contains x)
  ((perms cod).map (fun q => weight (a.zip b ++ dom.zip q))).sum

def triples : List (List Nat) :=
  let pts := [0, 1, 2, 3, 4, 5, 6, 7]
  pts.flatMap (fun x => pts.flatMap (fun y => pts.filterMap (fun z =>
    if x != y && x != z && y != z then some [x, y, z] else none)))

def checkRep (a : List Nat) : Bool := triples.all (fun b => total a b == 120)

/-- the four red-pattern representatives of ordered distinct triples -/
def reps : List (List Nat) := [[0, 2, 4], [0, 1, 2], [0, 2, 1], [2, 0, 1]]

/-- representatives on both sides: 16 pairs, 120 permutations each -/
theorem reps_reps : reps.all (fun a => reps.all (fun b => total a b == 120)) = true := by
  decide +kernel

end MO286057.Check

#print axioms MO286057.Check.reps_reps
