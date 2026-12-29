import MovingSpin
import CamRegion
import DiamondView

/-! An exact rational box verifier with three types of adjustable views.
The list of open boxes is explicit. A rejection cannot close a box. -/
namespace Five.Moving
open Box7 Box7.Pack Atlas Cells Tetra FourVertex
set_option maxRecDepth 24000
set_option maxHeartbeats 3500000

inductive Recipe
  | spin (c : Rotor.Law)
  | aperture (c : Diamond9.View)
  | tilt (c : Cam.Camera)
  | fixed (c : Spin8.Rot)

def accept (B : Box) : Recipe → Bool
  | .spin c => decide (Rotor.ok B c)
  | .aperture c => decide (Diamond9.ok B c)
  | .tilt c => decide (Cam.checked B c)
  | .fixed c => decide (Spin8.ok B c)

theorem fit {B : Box} {q : Node} {w : Recipe}
    (m : InBox q B) (e : accept B w = true) :
    Witness (geom (grid N q)) (R:ℝ) := by
  cases w <;> rw [accept,decide_eq_true_eq] at e
  · exact Rotor.fit m e
  · exact Diamond9.grid_fit m e
  · exact Cam.grid_fit e m
  · exact Spin8.grid_fit m e

inductive Scheme
  | earlier (v : Plan)
  | use (v : Recipe)
  | cut (i : Fin 8) (k : ℤ) (lo hi : Scheme)

def todo : Scheme → Box → List Box
  | .earlier v, B => run v B
  | .use w, B => if accept B w then [] else [B]
  | .cut i k l r, B =>
    if B.lo i ≤ k ∧ k < B.hi i then
      todo l (left B i k) ++ todo r (right B i k)
    else [B]

theorem unresolved {q : Node} {x : Cells.E}
    (s : screenQ N q) (o : order q) (k : Atlas.Core x) (d : close x q)
    (u : ¬rigid (geom x)) {B : Box} (h : InBox q B) (T : Scheme) :
    ∃ b ∈ todo T B, InBox q b := by
  induction T generalizing B with
  | earlier t => exact reach s o k d u h t
  | use w =>
    rw [todo]
    split
    · rename_i p
      have t := discard k d (fit h p)
      exact (u ⟨t.le,fun r => (t.not_ge r).elim⟩).elim
    exact ⟨B,List.mem_singleton_self _,h⟩
  | cut i a L U il iu =>
    rw [todo]
    split
    · rcases Pack.split h i a with w|w
      · obtain ⟨b,t,e⟩ := il w
        exact ⟨b,List.mem_append.mpr (.inl t),e⟩
      obtain ⟨b,t,e⟩ := iu w
      exact ⟨b,List.mem_append.mpr (.inr t),e⟩
    exact ⟨B,List.mem_singleton_self _,h⟩

def refine (p : Plan) (t : Scheme) :=
  (run p outer).flatMap fun b => todo t b

theorem remainder (p : Plan) (t : Scheme) :
    Sharp ↔ ∀ b ∈ refine p t, ∀ q, InBox q b → screenQ N q → order q →
      ∀ x, Atlas.Core x → close x q → rigid (geom x) := by
  constructor
  · exact fun h _ _ _ _ _ _ _ k _ => h _ (Box7.genuine k.1.1)
  intro h
  by_contra bad
  obtain ⟨b,l,q,hb,s,o,x,k,d,u⟩ := Atlas.locate p bad
  obtain ⟨c,r,e⟩ := unresolved s o k d u hb t
  exact u (h c (List.mem_flatMap.mpr ⟨b,l,r⟩) q e s o x k d)

theorem complete {p : Plan} {t : Scheme} (e : refine p t = []) : Sharp := by
  rw [remainder p t,e]
  intro b h
  exact (List.not_mem_nil h).elim

#print axioms fit
#print axioms remainder
#print axioms complete
end Five.Moving
