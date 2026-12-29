import RollExample
import Geo11Width
import ApertureSamples
import RankSamples

/-! Reducing any remaining comparison to the residual. The finite
roll test is exact for each fixed pair of frames and triangle.
The proposed global minimum remains an open coverage obligation. -/
noncomputable section
namespace Five.Passage11
open Tetra FourVertex Tetra.Expansion Cells Box7 Box7.Pack Atlas
set_option maxHeartbeats 4700000
set_option maxRecDepth 33000

def clears (P : Solid) : Prop :=
  ∃ (A B C D : Space) (a h : ℝ) (U V : EndView.Val),
    Ortho2 A B ∧ Ortho2 C D ∧
    ((0,0):Plane) ∈ panel P A B ∧ ((1,0):Plane) ∈ panel P A B ∧
    (a,h) ∈ panel P A B ∧ 0 < h ∧
    (∀ i, shot C D (P i) = (U i,V i)) ∧ (∃ i j, U i ≠ U j ∨ V i ≠ V j) ∧
    Roll11.finiteTest (Roll11.normals a h U V) (h/(R:ℝ))

theorem escape {P : Solid} (m : clears P) : Witness P (R:ℝ) := by
  obtain ⟨_,_,_,_,_,_,_,_,a,b,c,d,e,f,g,h,j⟩ := m
  exact Roll11.tilted a b c d e f (by norm_num [R]) g h j

lemma gridRegion {B : Box} {q : Node} (k : InBox q B) :
    Cam.region B (grid N q) := by
  intro i
  have l : (B.lo i:ℝ) ≤ q i := by exact_mod_cast (k i).1
  have u : (q i:ℝ) ≤ B.hi i := by exact_mod_cast (k i).2
  norm_num [grid,N]
  constructor <;> linarith only [l,u]

def pending (q : Node) : Prop :=
  8913899999 < q 1 ∧
  (∀ B ∈ Twin11.boxes, ¬ InBox q B) ∧
  (∀ B f, Aperture11.ok B f → ¬ InBox q B) ∧
  ¬ clears (geom (grid N q))

lemma necessary {q : Node} {x : Cells.E}
    (m : Atlas.Core x) (d : close x q) (bad : ¬rigid (geom x)) :
    pending q ∧ ¬Geo11.thinDisk x := by
  have l : number (hull (geom x)) ≤ Origin.scale := by
    by_contra! g
    exact bad ⟨g.le,fun e => (g.not_ge e).elim⟩
  refine ⟨⟨?_,?_,?_,?_⟩,?_⟩
  · by_contra! k
    linarith only [l,(Geo11.grid m d k).1,Origin.scale_interval.2]
  · intro B h k
    exact (Twin11.reject h k m d).not_ge l
  · intro B f u k
    exact (discard m d (Aperture11.fit (gridRegion k) u)).not_ge l
  · intro h
    exact (discard m d (escape h)).not_ge l
  intro h
  linarith only [l,(Geo11.exceeds m.1 h).1,Origin.scale_interval.2]

theorem outstanding (p : Plan) (t : Lift10.Trace) :
    (Passage5.Target ∧ ∀ P : Solid, Meter.Full P →
      number (hull P) ≤ Origin.scale → Passage5.SameShape P) ↔
    ∀ b ∈ Lift10.runTrace p t, ∀ q, InBox q b → screenQ N q → order q → pending q →
      ∀ x, Atlas.Core x → close x q → Lift10.avoid x → ¬ Geo11.thinDisk x →
        rigid (geom x) := by
  rw [Lift10.outstanding p t]
  constructor
  · exact fun h b i q k s o _ x m d w _ => h b i q k s o x m d w
  intro h b i q k s o x m d w
  by_contra bad
  have g := necessary m d bad
  exact bad (h b i q k s o g.1 x m d w g.2)

#print axioms outstanding
#print axioms Five.Roll11.Model.optimum
#print axioms Five.Roll11.Model.separation
#print axioms Five.Roll11.exact_test
#print axioms Five.Twin11.all
#print axioms Five.Twin11.unit_contrast
#print axioms Five.Geo11.transverse
#print axioms Five.Aperture11.all
#print axioms Five.Lift10.Ranked.all_regions
#print axioms Five.UniformBound.all_five
end Five.Passage11
