import Partition
import SearchRun
import Spin8
import VerifiedBoxes

/-! Exact status of the global attempt. The existence equivalence from
the seventh edition remains unconditional. The hypothesis in finish
is an outstanding obligation on the retained tuples. -/
#print axioms Five.UniformBound.all_five
#print axioms Five.Box7.single_iff
#print axioms Five.Atlas.fraction
#print axioms Five.Atlas.still_needed
#print axioms Five.Atlas.finish
#print axioms Five.RadialBox.every_cube
#print axioms Five.RadialTube.tube
#print axioms Five.Broad8.broad
#print axioms Five.VerifiedBoxes.margin70
#print axioms Five.Spin8.sound
#print axioms Five.Atlas.exact_total

namespace Five.Atlas
open Box7 Box7.Pack
/-- The denominator refers to the full integer coordinate box, which
includes geometrically impossible tuples. -/
theorem lattice_bound :
    10000*(kept start).card < 171*(nodes outer).card :=
  fraction start measure

/-- This remaining hypothesis is open. -/
theorem gap (h : ∀ q ∈ kept start, screenQ N q → order q → doneAt q) :
    Sharp := finish start h

#print axioms lattice_bound
#print axioms gap
end Five.Atlas
