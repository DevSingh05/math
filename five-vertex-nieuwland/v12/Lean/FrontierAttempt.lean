import SightCover
import TiltBlocks
import SecondSamples
import ReaimSharp

/-! The two global sweeps are external audits. The reduction below
keeps the remaining task explicit, with no assumption that any
particular search tree exhausts the domain. -/
noncomputable section
namespace Five.Lift10
open Tetra FourVertex Cells Box7 Box7.Pack Atlas

theorem outstanding (p : Plan) (t : Trace) :
    (Passage5.Target ∧ ∀ P : Solid, Meter.Full P →
      number (hull P) ≤ Origin.scale → Passage5.SameShape P) ↔
    ∀ b ∈ runTrace p t, ∀ q, InBox q b → screenQ N q → order q →
      ∀ x, Atlas.Core x → close x q → avoid x → rigid (geom x) :=
  sharp_iff.symm.trans (remaining p t)

#print axioms outstanding
#print axioms sufficient
#print axioms Five.Strip10.trapezoid
#print axioms Five.Strip10.stable
#print axioms Five.Camera10.whole_boxes
#print axioms Five.Camera10.obstructions
#print axioms Five.Corners10.separation
#print axioms Five.Reaim.separation
#print axioms Five.Lift10.Live.all_regions
#print axioms Five.Lift10.Examples.independent_shifts34693
#print axioms Five.UniformBound.all_five
end Five.Lift10
