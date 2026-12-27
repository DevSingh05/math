import Std
noncomputable section
/-!
Denominator-cleared local sign laws. A density with respect to fair
independent signs is (D + sum_{i<j} K(i,j) x_i x_j)/D. The entries
here are integers after scaling. The diagonal is unused. The sum of
the two extension weights equals twice the old weight, so actual
probability masses with denominators D*2^n marginalize correctly.
-/
namespace Steps.Local

abbrev Site := Nat × Bool
abbrev Kernel := Nat → Nat → Int

def term (K : Kernel) (u v : Site) : Int :=
  if u.2 = v.2 then K u.1 v.1 else -K u.1 v.1

def row (K : Kernel) (u : Site) : List Site → Int
  | [] => 0
  | v :: vs => term K u v + row K u vs

def pairs (K : Kernel) : List Site → Int
  | [] => 0
  | u :: us => row K u us + pairs K us

def mass (D : Int) (K : Kernel) (us : List Site) : Int := D + pairs K us

def budget (B : Nat) : Nat → Nat
  | 0 => 0
  | n+1 => n*B + budget B n

theorem row_bound {K : Kernel} {B : Nat} (hk : ∀ i j, -(B : Int) ≤ K i j ∧ K i j ≤ B)
    (u : Site) (us : List Site) : -((us.length*B : Nat) : Int) ≤ row K u us := by
  induction us with
  | nil => simp [row]
  | cons v vs ih =>
    have h := hk u.1 v.1
    simp only [row, term, List.length_cons, Nat.succ_mul]
    split <;> omega

theorem pairs_bound {K : Kernel} {B : Nat} (hk : ∀ i j, -(B : Int) ≤ K i j ∧ K i j ≤ B)
    (us : List Site) : -(budget B us.length : Int) ≤ pairs K us := by
  induction us with
  | nil => simp [pairs, budget]
  | cons v vs ih =>
    have h := row_bound hk v vs
    simp only [pairs, List.length_cons, budget]
    omega

theorem nonnegative {D : Int} {K : Kernel} {B : Nat}
    (hk : ∀ i j, -(B : Int) ≤ K i j ∧ K i j ≤ B)
    (us : List Site) (hD : (budget B us.length : Int) ≤ D) :
    0 ≤ mass D K us := by
  have h := pairs_bound hk us
  unfold mass
  omega

theorem flip (K : Kernel) (i : Nat) (us : List Site) :
    row K (i,false) us + row K (i,true) us = 0 := by
  induction us with
  | nil => rfl
  | cons v vs ih =>
    cases v with
    | mk j b => cases b <;> simp [row, term] <;> omega

theorem marginal (D : Int) (K : Kernel) (i : Nat) (us : List Site) :
    mass D K ((i,false)::us) + mass D K ((i,true)::us) = 2 * mass D K us := by
  have h := flip K i us
  simp only [mass,pairs]
  omega

theorem row_perm (K : Kernel) (u : Site) {xs ys : List Site} (p : xs.Perm ys) :
    row K u xs = row K u ys := by
  induction p with
  | nil => rfl
  | cons _ _ ih => simp only [row, ih]
  | swap => simp only [row]; omega
  | trans _ _ ih jh => exact ih.trans jh

theorem perm {K : Kernel} (hs : ∀ i j, K i j = K j i)
    {xs ys : List Site} (p : xs.Perm ys) : pairs K xs = pairs K ys := by
  induction p with
  | nil => rfl
  | cons a h ih => simp only [pairs, row_perm K a h, ih]
  | swap a b =>
    have h : term K b a = term K a b := by
      unfold term
      rw [hs b.1 a.1]
      by_cases e : b.2 = a.2
      · simp [e]
      · simp [e, Ne.symm e]
    simp only [pairs, row, h]
    omega
  | trans _ _ ih jh => exact ih.trans jh

theorem drop_site {D : Int} {K : Kernel} (hs : ∀ i j, K i j = K j i)
    (i : Nat) (xs ys : List Site) :
    mass D K (xs ++ (i,false)::ys) + mass D K (xs ++ (i,true)::ys) =
      2 * mass D K (xs ++ ys) := by
  have move (v : Site) : mass D K (xs ++ v::ys) = mass D K (v::(xs ++ ys)) := by
    unfold mass
    apply congrArg (fun z => D + z)
    apply perm hs
    exact List.perm_middle
  rw [move, move]
  exact marginal D K i _

theorem correlation (D : Int) (K : Kernel) (i j : Nat) :
    mass D K [(i,true),(j,true)] + mass D K [(i,false),(j,false)]
      - mass D K [(i,true),(j,false)] - mass D K [(i,false),(j,true)] = 4 * K i j := by
  simp [mass, pairs, row, term]
  omega

#print axioms nonnegative
#print axioms marginal
#print axioms perm
#print axioms drop_site
#print axioms correlation
end Steps.Local
end
