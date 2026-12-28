import CoverRun
namespace Five.Atlas
open Box7 Box7.Pack Cells
set_option maxHeartbeats 1800000
set_option maxRecDepth 25000

def volume (B : Box) : ℕ :=
  let d (i : Fin 8) := (B.hi i+1-B.lo i).toNat
  d 0*(d 1*(d 2*(d 3*(d 4*(d 5*(d 6*d 7))))))

theorem volume_eq (B : Box) : (nodes B).card = volume B := by
  simp only [nodes,Fintype.card_piFinset,Int.card_Icc,Fin.prod_univ_succ,
    Fin.prod_univ_zero,mul_one,volume]
  rfl

def total (S : List Box) := (S.map volume).sum

def pool : List Box → Finset Node
  | [] => ∅
  | B::S => nodes B ∪ pool S

theorem in_pool {q : Node} {B : Box} {S : List Box}
    (m : B ∈ S) (a : InBox q B) : q ∈ pool S := by
  induction S with
  | nil => simp at m
  | cons i S ih =>
    rw [pool,Finset.mem_union]
    rcases List.mem_cons.mp m with e|p
    · subst i; exact Or.inl ((Pack.mem _ _).mpr a)
    exact Or.inr (ih p)

theorem mass (S : List Box) : (pool S).card ≤ total S := by
  induction S with
  | nil => simp [total,pool]
  | cons B t h =>
    rw [pool,show total (B::t) = volume B + total t by simp [total]]
    exact (Finset.card_union_le _ _).trans (Nat.add_le_add (volume_eq B).le h)

theorem need (T : Plan) (bad : ¬Sharp) :
    ∃ q ∈ pool (run T outer), screenQ N q ∧ order q ∧
      ∃ x : Cells.E, Core x ∧ close x q ∧ ¬rigid (geom x) := by
  obtain ⟨b,e,q,m,k⟩ := locate T bad
  exact ⟨q,in_pool e m,k⟩
#print axioms volume_eq
#print axioms need
end Five.Atlas
