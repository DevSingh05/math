import Interlace
import InterlaceData
import InterlaceGeometry
import InterlaceWeights
import InterlaceRow
import InterlaceRoots
import InterlaceConvex
import InterlaceResidues
import InterlaceCount
import LargerLanes

#print axioms Interlace.balance
#print axioms Interlace.coupled
#print axioms Interlace.ordinary
#print axioms Interlace.path
#print axioms InterlaceData.sizes
#print axioms InterlaceData.checked
#print axioms InterlaceData.strip
#print axioms InterlaceData.triple
#print axioms InterlaceGeometry.intersections
#print axioms InterlaceGeometry.planar
#print axioms InterlaceGeometry.all_points
#print axioms InterlaceWeights.rates
#print axioms InterlaceWeights.assemble
#print axioms InterlaceWeights.margin
#print axioms InterlaceWeights.crude
#print axioms InterlaceRow.budget_eq
#print axioms InterlaceRow.charge_eq
#print axioms InterlaceRow.bounds
#print axioms InterlaceRow.valid
#print axioms InterlaceRow.row
#print axioms InterlaceRoots.checked
#print axioms InterlaceRoots.residual_eq
#print axioms InterlaceRoots.center
#print axioms InterlaceRoots.row
#print axioms InterlaceConvex.abs_mix
#print axioms InterlaceConvex.square_mix
#print axioms InterlaceConvex.bare_mix
#print axioms InterlaceConvex.blend_add
#print axioms InterlaceConvex.convex
#print axioms InterlaceConvex.centered
#print axioms InterlaceConvex.expansion
#print axioms InterlaceConvex.vertex
#print axioms InterlaceConvex.blend_deviation
#print axioms InterlaceConvex.interpolate
#print axioms InterlaceResidues.weights
#print axioms InterlaceResidues.representatives
#print axioms InterlaceResidues.transitions
#print axioms InterlaceResidues.large
#print axioms InterlaceCount.compare
#print axioms InterlaceCount.count
#print axioms LargerLanes.cancel
#print axioms LargerLanes.correctedPair
#print axioms LargerLanes.correctedTotal
#print axioms LargerLanes.oneRun
#print axioms LargerLanes.addRun
#print axioms LargerLanes.fromCuts
#print axioms LargerLanes.payRange
#print axioms LargerLanes.oldPackets
#check InterlaceGeometry.intersections
#check InterlaceData.triple
#check InterlaceRow.row
#check InterlaceConvex.convex
#check InterlaceWeights.margin
#check InterlaceCount.count
#check LargerLanes.oneRun
