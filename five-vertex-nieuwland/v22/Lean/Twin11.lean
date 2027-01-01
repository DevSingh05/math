import Twin11Largest
import Twin11A
import Twin11B
import Twin11C
import Twin11D
import Twin11Frozen
/-! A tiling of closed real boxes. Indices refer to the previous stream. -/
namespace Five.Twin11
open Box7 Box7.Pack Cam
set_option maxHeartbeats 18000000
set_option maxRecDepth 48000
def boxes : List Box := [parent98722568,parent98722570,parent98722569,parent98722571,parent98722580,parent98722584,parent98722582,parent98722586,parent98722581,parent98722585,parent98722583,parent98722587,parent98722552,parent98722556,parent98722554,parent98722558,parent98722553,parent98722557,parent98722555,parent98722559,parent98722544,parent98722560,parent98722548,parent98722564,parent98722546,parent98722562,parent98722550,parent98722566,parent98722540,parent98722545,parent98722561,parent98722542,parent98722549,parent98722565,parent98722541,parent98722547,parent98722563,parent98722543,parent98722551,parent98722567,parent98722539,parent98722596,parent98722600,parent98722598,parent98722602,parent98722597,parent98722601,parent98722599,parent98722603,parent98722572,parent98722576,parent98722574,parent98722578,parent98722573,parent98722577,parent98722575,parent98722579,parent98722484,parent98722488,parent98722486,parent98722490,parent98722485,parent98722489,parent98722487,parent98722491,parent98722469,parent98722476,parent98722492,parent98722480,parent98722496,parent98722471,parent98722478,parent98722494,parent98722474,parent98722482,parent98722498,parent98722470,parent98722477,parent98722493,parent98722473,parent98722481,parent98722497,parent98722472,parent98722479,parent98722495,parent98722475,parent98722483,parent98722499,parent98722468,parent100454851,parent100454855,parent100454853,parent100454857,parent100454847,parent100454852,parent100454849,parent100454856,parent100454848,parent100454854,parent100454850,parent100454858,parent100454846,parent98722588,parent98722592,parent98722590,parent98722594,parent98722589,parent98722593,parent98722591,parent98722595,parent100454875,parent100454879,parent100454877,parent100454881,parent98722538,parent100454859,parent100454863,parent100454861,parent100454865,parent100454860,parent100454864,parent100454862,parent100454866,parent98722500,parent98722504,parent98722502,parent98722506,parent98722501]
theorem boxes_count : boxes.length = 128 := by decide +kernel
theorem all_wins : ∀ t ∈ boxes, wins t := by
  simp only [boxes,List.forall_mem_cons,List.not_mem_nil,IsEmpty.forall_iff]
  exact ⟨covers98722568,covers98722570,covers98722569,covers98722571,covers98722580,covers98722584,covers98722582,covers98722586,covers98722581,covers98722585,covers98722583,covers98722587,covers98722552,covers98722556,covers98722554,covers98722558,covers98722553,covers98722557,covers98722555,covers98722559,covers98722544,covers98722560,covers98722548,covers98722564,covers98722546,covers98722562,covers98722550,covers98722566,covers98722540,covers98722545,covers98722561,covers98722542,covers98722549,covers98722565,covers98722541,covers98722547,covers98722563,covers98722543,covers98722551,covers98722567,covers98722539,covers98722596,covers98722600,covers98722598,covers98722602,covers98722597,covers98722601,covers98722599,covers98722603,covers98722572,covers98722576,covers98722574,covers98722578,covers98722573,covers98722577,covers98722575,covers98722579,covers98722484,covers98722488,covers98722486,covers98722490,covers98722485,covers98722489,covers98722487,covers98722491,covers98722469,covers98722476,covers98722492,covers98722480,covers98722496,covers98722471,covers98722478,covers98722494,covers98722474,covers98722482,covers98722498,covers98722470,covers98722477,covers98722493,covers98722473,covers98722481,covers98722497,covers98722472,covers98722479,covers98722495,covers98722475,covers98722483,covers98722499,covers98722468,covers100454851,covers100454855,covers100454853,covers100454857,covers100454847,covers100454852,covers100454849,covers100454856,covers100454848,covers100454854,covers100454850,covers100454858,covers100454846,covers98722588,covers98722592,covers98722590,covers98722594,covers98722589,covers98722593,covers98722591,covers98722595,covers100454875,covers100454879,covers100454877,covers100454881,covers98722538,covers100454859,covers100454863,covers100454861,covers100454865,covers100454860,covers100454864,covers100454862,covers100454866,covers98722500,covers98722504,covers98722502,covers98722506,covers98722501,fun _ => trivial⟩
#print axioms all_wins
#print axioms boxes_count

theorem all {B : Box} (h : B ∈ boxes) : wins B := all_wins B h

theorem reject {B : Box} (h : B ∈ boxes) {q : Node} (k : InBox q B)
    {x : Cells.E} (d : Atlas.Core x) (m : Atlas.close x q) :
    Origin.scale < FourVertex.number (hull (Cells.geom x)) :=
  eliminated (all h) k d m

#print axioms all
#print axioms reject
#print axioms unit_contrast
#print axioms contrast
end Five.Twin11
