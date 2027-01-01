import Mathlib.Data.List.OfFn
import Mathlib.Analysis.SpecificLimits.Basic

namespace KTail
abbrev Word := List Bool
abbrev Tape := ℕ → Bool

def stem (x : Tape) (j : ℕ) : Word :=
  List.ofFn fun i : Fin j => x i

end KTail
