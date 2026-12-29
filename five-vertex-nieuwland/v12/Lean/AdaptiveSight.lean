import SightLine
/-! The host box B stays fixed. Each hinge varies the sight line with
one transverse coordinate of the moving copy. Hinges can be nested. -/
namespace Five.Lift10
open Tetra FourVertex Box7 Box7.Pack Atlas Cells CornerHull Diamond9
set_option maxRecDepth 28000
set_option maxHeartbeats 3500000

inductive Sheet where
  | aim (s w : ℚ)
  | hinge (i : Fin 8) (low high : Sheet)

def transverse (i : Fin 8) : Prop := i ≠ 0 ∧ i ≠ 2 ∧ i ≠ 5
instance (i) : Decidable (transverse i) := by unfold transverse; infer_instance

def face (B : Box) (i : Fin 8) (c : ℤ) : Box :=
  ⟨Function.update B.lo i c, Function.update B.hi i c⟩

def verify (B : Box) (v : View) : Sheet → Box → Bool
  | .aim s w, C => decide (test B C v s w)
  | .hinge i a b, C => decide (transverse i) &&
    verify B v a (face C i (C.lo i)) && verify B v b (face C i (C.hi i))

def ok (B : Box) (v : View) (t : Sheet) : Prop :=
  boxX B ∧ valid B v ∧ v.k ≠ 0 ∧ verify B v t B = true

instance (B v t) : Decidable (ok B v t) := by unfold ok; infer_instance
end Five.Lift10
