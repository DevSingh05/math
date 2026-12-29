import SheetSound
import Camera10Data
import Corners10Cube
import Region10Ball

/-! A tree may use a new sight-line law at any leaf, or dispatch to
one of the earlier checkers. Rejection and bad cuts preserve the box. -/
namespace Five.Lift10
open Tetra FourVertex Cells Box7 Box7.Pack Atlas Diamond9
set_option maxRecDepth 32000
set_option maxHeartbeats 3400000

inductive Trace
  | older (t : Moving.Scheme)
  | camera (v : View) (w : Sheet)
  | cut (i : Fin 8) (m : ℤ) (l h : Trace)

def leftOver : Trace → Box → List Box
  | .older t, B => Moving.todo t B
  | .camera v w, B => if ok B v w then [] else [B]
  | .cut i m l h, B =>
    if B.lo i ≤ m ∧ m < B.hi i then
      leftOver l (left B i m) ++ leftOver h (right B i m)
    else [B]

def runTrace (p : Plan) (t : Trace) : List Box :=
  (run p outer).flatMap (leftOver t)

theorem survives {q : Node} {x : Cells.E}
    (s : screenQ N q) (o : order q) (k : Atlas.Core x) (d : close x q)
    (u : ¬rigid (geom x)) {B : Box} (h : InBox q B) (T : Trace) :
    ∃ b ∈ leftOver T B, InBox q b := by
  induction T generalizing B with
  | older t => exact Moving.unresolved s o k d u h t
  | camera v w =>
    rw [leftOver]
    split
    · rename_i p
      have t := discard k d (grid_fit p h)
      exact (u ⟨t.le,fun r => (t.not_ge r).elim⟩).elim
    exact ⟨B,List.mem_singleton_self _,h⟩
  | cut i m l r il ir =>
    rw [leftOver]
    split
    · rcases Pack.split h i m with w|w
      · obtain ⟨b,t,e⟩ := il w
        exact ⟨b,List.mem_append.mpr (.inl t),e⟩
      obtain ⟨b,t,e⟩ := ir w
      exact ⟨b,List.mem_append.mpr (.inr t),e⟩
    exact ⟨B,List.mem_singleton_self _,h⟩

noncomputable section

def avoid (x : Cells.E) : Prop :=
  Moving.Pending x ∧ ¬ Corners10.included x ∧
  (∀ f : Cam.Trial, Camera10.covered f → ¬ Cam.region f.block x) ∧
  (∀ B v t, ok B v t → ¬ Cam.region B x) ∧
  (∀ a b c d w r y z : ℝ, 0 < w → w ≤ 1/64 →
    (0.92*w ≤ a ∧ a ≤ w) → (0.92*w ≤ b ∧ b ≤ w) →
    (0.92*w ≤ c ∧ c ≤ w) → (0.92*w ≤ d ∧ d ≤ w) → (0 ≤ r ∧ r ≤ 1) → 0 < z →
    w*z/(5000*(1+|y|+z)) < dist (geom x) (Strip10.tent a b c d r y z))

theorem avoids {x : Cells.E} (f : Meter.Full (geom x)) (bad : ¬rigid (geom x)) :
    avoid x := by
  have u : number (hull (geom x)) ≤ Origin.scale := by
    by_contra! g
    exact bad ⟨g.le,fun e => (g.not_ge e).elim⟩
  refine ⟨Moving.necessary f bad,?_,?_,?_,?_⟩
  · intro m
    have h := (Corners10.continuous_box m).2.1
    unfold Corners10.rate at h
    linarith only [h,u,Origin.scale_interval.2]
  · intro t c r
    linarith only [(c.2 x r).2.2.1,u]
  · intro B v t c r
    have h := (clear c r f).1
    norm_num [R] at h
    linarith only [h,u,Origin.scale_interval.2]
  · intro a b c d w r y z pw thin pa pb pc pd pr pz
    by_contra! m
    have h := (Strip10.stable pw thin pa pb pc pd pr y pz m).2.1
    linarith only [h,u,Origin.scale_interval.2]

theorem remaining (p : Plan) (t : Trace) :
    Sharp ↔ ∀ b ∈ runTrace p t, ∀ q, InBox q b → screenQ N q → order q →
      ∀ x, Atlas.Core x → close x q → avoid x → rigid (geom x) := by
  constructor
  · exact fun h _ _ _ _ _ _ _ k _ _ => h _ (Box7.genuine k.1.1)
  intro h
  by_contra bad
  obtain ⟨b,l,q,hb,s,o,x,k,d,u⟩ := Atlas.locate p bad
  obtain ⟨c,r,e⟩ := survives s o k d u hb t
  exact u (h c (List.mem_flatMap.mpr ⟨b,l,r⟩) q e s o x k d (avoids (Box7.genuine k.1.1) u))

theorem sufficient {p : Plan} {t : Trace} (empty : runTrace p t = []) :
    Passage5.Target ∧ ∀ P : Solid, Meter.Full P →
      number (hull P) ≤ Origin.scale → Passage5.SameShape P := by
  apply sharp_iff.mp
  rw [remaining p t,empty]
  intro b h
  exact (List.not_mem_nil h).elim
#print axioms remaining
#print axioms sufficient
end
end Five.Lift10
