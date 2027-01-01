import Optimal13
import Correction13
import Broad13Boost
import Sweep13Samples
import Shape13All

/-! A reduction for the exact contact scale and explicit exclusions.
None of the grid counts is a hypothesis of a geometric lower bound. -/
noncomputable section
namespace Five.Passage13
open Tetra FourVertex Cells Box7 Box7.Pack Atlas Disk13 Panel13 Vertex13
set_option maxHeartbeats 5100000
set_option maxRecDepth 29000

def sufficient (P : Solid) : Prop :=
  ∃ (h d : Disk) (b : Bool) (j : Ticket),
       valid (H P h) (Q P d b) j ∧
       Origin.scale^2 ≤ sqr (answer (H P h) (Q P d b) j)

theorem four_parameters :
    Passage5.Target ↔ ∀ P : Solid, Meter.Full P → sufficient P := by
  have p : 0<Origin.scale := by linarith only [Origin.scale_interval.1]
  rw [Passage5.target_iff_all]
  exact ⟨fun u P f => (at_least f p).mp (u P f),
    fun u P f => (at_least f p).mpr (u P f)⟩

def unseen (q : Node) (x : Cells.E) :=
  Passage12.waiting q x ∧ Broad13.thick (geom x) 0.0086 ∧
  (∀ B ∈ Sweep13.boxes, ¬ InBox q B) ∧
  ∀ h b : ℝ, 0<h → 0<b → ¬Passage5.Copy (geom x) (Shape13.body h b)

lemma necessary {q : Node} {x : Cells.E}
    (k : Atlas.Core x) (m : close x q) (w : Passage12.waiting q x)
    (low : number (hull (geom x)) < Origin.scale) : unseen q x := by
  refine ⟨w,?_,?_,?_⟩
  · have std := Shape12.standard k.1
    have f := Box7.genuine k.1.1
    have p : 0 < Cells.ix x 1 2 := lt_of_lt_of_le (by norm_num : (0:ℝ)<1/260) k.1.2.2.1.1
    rw [Cells.geom_eq] at low f ⊢
    exact Broad13.forced std p f (by linarith only [low,Origin.scale_interval.2])
  · intro B h u
    exact low.not_ge (Sweep13.reject h u k m).le
  intro h b ph pb cp
  exact low.not_ge ((Shape13.all h b ph pb).1.trans_eq (Passage5.equal_of_copy cp))

theorem counterexample_iff (p : Plan) (t : Lift10.Trace) :
    ¬Passage5.Target ↔
    ∃ B ∈ Lift10.runTrace p t, ∃ q : Node, InBox q B ∧ screenQ N q ∧ order q ∧
      ∃ x, Atlas.Core x ∧ close x q ∧ unseen q x ∧
        Passage5.Global.Outstanding (geom x) ∧
        IsGreatest Passage5.Global.universalNumbers (number (hull (geom x))) ∧
        1 + 1/10^24 < number (hull (geom x)) ∧ ¬ sufficient (geom x) := by
  constructor
  · intro fail
    obtain ⟨B,j,q,l,s,o,x,k,m,w,e,g,_,bad⟩ := (Passage12.counterexample_iff p t).mp fail
    have f := Box7.genuine k.1.1
    refine ⟨B,j,q,l,s,o,x,k,m,necessary k m w bad,e,g,Strong13.uniform _ f,?_⟩
    intro h
    exact bad.not_ge ((at_least f (by linarith only [Origin.scale_interval.1] :
      0 < Origin.scale)).mpr h)
  rintro ⟨_,_,_,_,_,_,x,k,_,_,_,_,_,bad⟩ g
  exact bad (four_parameters.mp g _ (Box7.genuine k.1.1))

#print axioms four_parameters
#print axioms counterexample_iff
#print axioms Five.Strong13.all_five
#print axioms Five.Strong13.strict_minimum
#print axioms Five.Shape13.all
#print axioms Five.Disk13.largest
#print axioms Five.Disk13.at_least
#print axioms Five.Sweep13.all
#print axioms Five.Correction13.wrong_direction
end Five.Passage13
