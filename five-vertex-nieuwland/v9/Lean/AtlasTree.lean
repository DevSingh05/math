import Domain8Q
import TriangleQ
import CornerHull
import RadialBox

/-! A partial atlas can be checked without trusting its constructor.
A failed leaf or invalid cut retains its entire input box. -/
namespace Five.Atlas
open Box7 FourVertex Meter
open Box7.Pack (Box Node InBox)
set_option maxHeartbeats 3000000
set_option maxRecDepth 22000

inductive Tree
  | hole
  | skip
  | radial (σ : Equiv.Perm Vertex)
  | corner (c : RCard)
  | support (p : Support8.Pose)
  | cut (i : Fin 8) (k : ℤ) (l r : Tree)

def residual : Tree → Box → List Box
  | .hole, B => [B]
  | .skip, B => if Pack.skip N B then [] else [B]
  | .radial σ, B => if RadialBox.test N B σ then [] else [B]
  | .corner c, B => if CornerHull.ok N B R c then [] else [B]
  | .support p, B => if Support8.ok N B R p then [] else [B]
  | .cut i k l r, B =>
    if B.lo i ≤ k ∧ k < B.hi i then
      residual l (Pack.left B i k) ++ residual r (Pack.right B i k)
    else [B]

private lemma strict {P : Solid} (gt : Origin.scale < number (hull P)) : rigid P :=
  ⟨gt.le,fun le => (gt.not_ge le).elim⟩

theorem residual_sound {T : Tree} {B : Box} {q : Node} {x : Cells.E}
    (h : InBox q B) (s : screenQ N q) (k : Core x) (d : close x q) :
    (∃ b ∈ residual T B, InBox q b) ∨ Box7.rigid (Cells.geom x) := by
  induction T generalizing B with
  | hole => exact Or.inl ⟨B,List.mem_singleton_self _,h⟩
  | skip =>
    rw [residual,ite_eq_right (show ¬Pack.skip N B from fun e => Pack.skip_sound h e s)]
    exact Or.inl ⟨B,List.mem_singleton_self _,h⟩
  | radial σ =>
    rw [residual]
    split
    · rename_i ok
      right
      apply RadialBox.sound_any h ok
      simpa only [close,div_eq_mul_inv,one_mul] using d
    · exact Or.inl ⟨B,List.mem_singleton_self _,h⟩
  | corner c =>
    rw [residual]
    split
    · rename_i ok
      exact Or.inr (strict (discard k d (CornerHull.sound h ok)))
    · exact Or.inl ⟨B,List.mem_singleton_self _,h⟩
  | support p =>
    rw [residual]
    split
    · rename_i ok
      exact Or.inr (strict (discard k d (Support8.sound h ok)))
    · exact Or.inl ⟨B,List.mem_singleton_self _,h⟩
  | cut i a l r il ir =>
    rw [residual]
    split
    · rcases Pack.split h i a with hl|hr
      · rcases il hl with ⟨b,mem,hb⟩|ok
        · exact Or.inl ⟨b,List.mem_append.mpr (Or.inl mem),hb⟩
        · exact Or.inr ok
      · rcases ir hr with ⟨b,mem,hb⟩|ok
        · exact Or.inl ⟨b,List.mem_append.mpr (Or.inr mem),hb⟩
        · exact Or.inr ok
    · exact Or.inl ⟨B,List.mem_singleton_self _,h⟩

/-- If the comparison or its equality case fails, a residual box contains
a screened, ordered node close to a normalized counterexample. -/
theorem remaining (T : Tree) (fail : ¬Sharp) :
    ∃ b ∈ residual T outer, ∃ q : Node, InBox q b ∧ screenQ N q ∧ order q ∧
      ∃ x : Cells.E, Core x ∧ close x q ∧ ¬rigid (Cells.geom x) := by
  unfold Sharp at fail
  push Not at fail
  obtain ⟨P,full,bad⟩ := fail
  have small : number (hull P) ≤ Origin.scale := le_of_not_gt (fun h => bad (strict h))
  obtain ⟨x,k,eq,back,ball⟩ := Zone.normalize full
    (by linarith only [small,Origin.scale_interval.2])
  have unresolved : ¬rigid (Cells.geom x) := by
    rintro ⟨u,v⟩
    exact bad ⟨u.trans_eq eq,fun le => back (v (eq.trans_le le))⟩
  obtain ⟨q,_,screen,d⟩ := rounded_core k.1 (n:=N) (by norm_num [N])
  have s := (screenQ_iff N q).mpr screen
  have h : Core x := ⟨k,ball⟩
  obtain ⟨b,mem,hb⟩ := (residual_sound (T:=T) (reduced k d) s h d).resolve_right unresolved
  exact ⟨b,mem,q,hb,s,ordered k d,x,h,d,unresolved⟩

theorem sufficient {T : Tree} (e : residual T outer = []) : Box7.Sharp := by
  by_contra fail
  obtain ⟨b,mem,_⟩ := remaining T fail
  rw [e] at mem
  exact List.not_mem_nil mem

#print axioms residual_sound
#print axioms remaining
#print axioms sufficient
end Five.Atlas
