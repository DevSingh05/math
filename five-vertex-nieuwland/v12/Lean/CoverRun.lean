import Prune8
import EndQ

/-! A global search with explicit holes. A failed test retains the
box it tried to certify. The scale and denominator are fixed. -/
namespace Five.Atlas
open Tetra FourVertex Cells Box7 Box7.Pack Passage5
set_option maxHeartbeats 3300000
set_option maxRecDepth 25000

def prune (B : Box) : Prop := wrong B ∨ slab B ∨ Pack.skip N B
instance (B) : Decidable (prune B) := by unfold prune;infer_instance

inductive Plan
  | leaf (t : Tree)
  | cut (axis : Fin 8) (boundary : ℤ) (l r : Plan)
  | bisect (axis : Fin 8) (l r : Plan)

def mid (B : Box) (i : Fin 8) := (B.lo i + B.hi i) / 2
def run : Plan → Box → List Box
  | .leaf t, B => if prune B then [] else residual t B
  | .cut i k l r, B =>
    if B.lo i ≤ k ∧ k < B.hi i then
      run l (left B i k) ++ run r (right B i k)
    else [B]
  | .bisect i l r, B =>
    run l (left B i (mid B i)) ++ run r (right B i (mid B i))

theorem reach {q : Node} {x : Cells.E}
    (s : screenQ N q) (o : order q) (k : Core x) (d : close x q)
    (u : ¬rigid (geom x)) {B : Box} (h : InBox q B) (T : Plan) :
    ∃ b ∈ run T B, InBox q b := by
  induction T generalizing B with
  | leaf t =>
    have no : ¬prune B := by
      rintro (a|a|a)
      · exact wrong_sound h o a
      · have gt := slab_sound h k.1 d a
        exact u ⟨gt.le,fun l => (gt.not_ge l).elim⟩
      exact skip_sound h a s
    rw [run,ite_eq_right no]
    exact (residual_sound h s k d).resolve_right u
  | cut i v L R il ir =>
    rw [run]
    split
    · rcases Pack.split h i v with hp|hp
      · obtain ⟨b,p,e⟩ := il hp
        exact ⟨b,List.mem_append.mpr (Or.inl p),e⟩
      obtain ⟨b,p,e⟩ := ir hp
      exact ⟨b,List.mem_append.mpr (Or.inr p),e⟩
    exact ⟨B,List.mem_singleton_self _,h⟩
  | bisect i L R il ir =>
    rw [run]
    rcases Pack.split h i (mid B i) with hp|hp
    · obtain ⟨b,p,e⟩ := il hp
      exact ⟨b,List.mem_append.mpr (Or.inl p),e⟩
    obtain ⟨b,p,e⟩ := ir hp
    exact ⟨b,List.mem_append.mpr (Or.inr p),e⟩

theorem locate (T : Plan) (bad : ¬ Sharp) :
    ∃ b ∈ run T outer, ∃ q : Node, InBox q b ∧ screenQ N q ∧ order q ∧
      ∃ x : Cells.E, Core x ∧ close x q ∧ ¬rigid (geom x) := by
  obtain ⟨B,h,q,l,s,o,x,k,d,u⟩ := remaining .hole bad
  rw [residual,List.mem_singleton] at h
  subst B
  obtain ⟨b,t,a⟩ := reach s o k d u l T
  exact ⟨b,t,q,a,s,o,x,k,d,u⟩

theorem close_all {T : Plan} (proof : run T outer = []) : Sharp := by
  by_contra bad
  obtain ⟨b,t,_⟩ := locate T bad
  rw [proof] at t
  exact List.not_mem_nil t

def singletonBox (q : Node) : Box := ⟨q,q⟩
def atNode (q : Node) (spins : List EndView.Spin) : Prop :=
  (∃ σ, RadialBox.test N (singletonBox q) σ) ∨
  (∃ w ∈ spins, EndView.ok N q R w)

instance (q spins) : Decidable (atNode q spins) := by unfold atNode;infer_instance

theorem strong {x : Cells.E} {q : Node} {spins : List EndView.Spin}
    (k : Core x) (d : close x q) (h : atNode q spins) : rigid (geom x) := by
  rcases h with ⟨σ,g⟩|⟨w,_,p⟩
  · have e : dist (geom (grid N q)) (geom x) < 0.87/(N:ℝ) := by
      rw [div_eq_mul_one_div];exact d
    exact RadialBox.sound_any (fun _ => ⟨le_rfl,le_rfl⟩ : InBox q (singletonBox q)) g e
  have a := discard k d (EndView.sound p)
  exact ⟨a.le,fun t => (a.not_ge t).elim⟩

theorem exact_remaining (T : Plan) (spins : List EndView.Spin) :
    Sharp ↔ ∀ B ∈ run T outer, ∀ q, InBox q B → screenQ N q → order q →
      ¬atNode q spins → ∀ x, Core x → close x q → rigid (geom x) := by
  constructor
  · exact fun h _ _ _ _ _ _ _ _ k _ => h _ (Box7.genuine k.1.1)
  intro h
  by_contra bad
  obtain ⟨b,t,q,a,s,o,x,k,d,u⟩ := locate T bad
  exact u (h _ t q a s o (fun p => u (strong k d p)) x k d)
#print axioms close_all
#print axioms exact_remaining
end Five.Atlas
