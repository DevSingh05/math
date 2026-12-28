import InterlaceWeights
import Mathlib.Tactic.IntervalCases

namespace InterlaceResidues

def wt (q : ℕ) : ℕ :=
  match q % 12 with
  | 0 => 518
  | 2 | 10 => 762
  | 3 | 9 => 1070
  | 4 | 8 => 915
  | 6 => 520
  | _ => 1367

def clock (q : ℕ) : ℕ :=
  if q % 6 = 1 ∨ q % 6 = 5 then 1
  else if q % 12 = 2 ∨ q % 12 = 10 then 2
  else if q % 6 = 3 then 3 else 0

def residues := List.range 12
def units : List ℕ := [1,5,7,11]

theorem weights :
    (residues.map wt).sum = 12000 ∧
    (residues.all fun q => wt q == wt (q.gcd 12) &&
      clock q == clock (q.gcd 12) &&
      units.all fun u => wt (u*q) == wt q && clock (u*q) == clock q) = true := by
  decide +kernel

abbrev State := ℕ × ℕ
def primitive (s : State) : Bool := (s.1.gcd s.2).gcd 12 == 1
def act (u : ℕ) (s : State) : State := (u*s.1%12,u*s.2%12)
def code (s : State) : ℕ := 12*s.1+s.2
def first (s : State) : Bool := units.all fun u => decide (code s ≤ code (act u s))
def pairs := residues.flatMap fun p => residues.map fun q => (p,q)
def states := (pairs.filter primitive).filter first
def step (a : ℕ) (s : State) : State := (s.2,(s.1+a*s.2)%12)

theorem representatives :
    (pairs.filter primitive).length = 96 ∧ states.length = 24 ∧
    ((pairs.filter primitive).all fun s => units.any fun u => states.contains (act u s)) = true := by
  decide +kernel

set_option maxHeartbeats 10000000 in
theorem transitions :
    ((pairs.filter primitive).all fun s => residues.all fun a =>
      primitive (step a s) && units.all fun u => step a (act u s) == act u (step a s)) = true := by
  decide +kernel

/-- For the large-digit comparison the auxiliary clock can contribute zero. -/
noncomputable def factor (q : ℕ) (f g : ℝ) : ℝ :=
  if clock q = 1 then (998*f+2*g)/1000
  else if clock q = 2 then (46*f+954)/1000
  else if clock q = 3 then (55*f+945)/1000 else 1

theorem large {f g : ℝ} (hf : 1 ≤ f) (hg : 0 ≤ g) {q : ℕ} (hq : q < 12) :
    (518:ℝ)/1000 ≤ (wt q : ℝ)/1000 * factor q f g := by
  interval_cases q <;> norm_num [wt, factor, clock] <;> linarith

end InterlaceResidues
