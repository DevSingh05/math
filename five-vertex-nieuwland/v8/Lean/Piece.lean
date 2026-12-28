import HoleMass
namespace Five.Atlas
open Box7 Box7.Pack

structure Piece (B : Box) (m : ℕ) where
  plan : Plan
  eq : total (run plan B) = m

def agrees (B C : Box) := ∀ i, B.lo i = C.lo i ∧ B.hi i = C.hi i
instance (B C) : Decidable (agrees B C) := by unfold agrees;infer_instance

lemma eq_of_agrees {B C : Box} (h : agrees B C) : B = C := by
  obtain ⟨a,b⟩ := B
  obtain ⟨c,d⟩ := C
  exact congrArg₂ Box.mk (funext fun i => (h i).1) (funext fun i => (h i).2)

def merge {B C D : Box} {m p w : ℕ} (i : Fin 8) (k : ℤ)
    (l : Piece C m) (r : Piece D p)
    (ok : (B.lo i ≤ k ∧ k < B.hi i) ∧ agrees (left B i k) C ∧
      agrees (right B i k) D ∧ m+p=w) : Piece B w where
  plan := .cut i k l.plan r.plan
  eq := by
    obtain ⟨u,h,g,rfl⟩ := ok
    rw [run,ite_eq_left u,eq_of_agrees h,eq_of_agrees g]
    rw [total,List.map_append,List.sum_append]
    exact congrArg₂ Nat.add l.eq r.eq
end Five.Atlas
