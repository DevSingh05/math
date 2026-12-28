import Repeat
import Slice
import Keep
import Lanes
import Weighted
import Shadow
import AllProducts
import FourthPower
import Padding
import Chords
import ChordsWeights
import ChordsCount
import ChordsConditional
import Extreme
import Adjacent
import Strips
import Visits
import Ledger
import Adapt
import Quantiles
import Surpass
import Witness
import Example
import Controls

#print axioms Repeat.rich
#print axioms Repeat.arithmetic
#print axioms Repeat.path
#print axioms Repeat.two_blocks
#print axioms Repeat.connectors
#print axioms Repeat.return_to_state
#print axioms Repeat.nearby
#print axioms Repeat.both_sides
#print axioms Repeat.syndetic
#print axioms Repeat.groups
#print axioms Slice.prepend
#print axioms Slice.count
#print axioms Keep.adjacent
#print axioms Keep.two
#print axioms Keep.visible
#print axioms Keep.reroute
#print axioms Keep.exact_gain
#print axioms Keep.parity
#print axioms Lanes.pair_arc
#print axioms Lanes.pair_radius
#print axioms Lanes.pair_strip
#print axioms Lanes.translate_strip
#print axioms Lanes.pair_enclosure
#print axioms Lanes.triple_low
#print axioms Lanes.triple_enclosure
#print axioms Lanes.min_center
#print axioms Lanes.pair_var
#print axioms Lanes.triple_var
#print axioms Weighted.root_add
#print axioms Weighted.bridge
#print axioms Weighted.center
#print axioms Weighted.d2_point
#print axioms Weighted.d2_pair
#print axioms Weighted.d3_point
#print axioms Weighted.d3_pair
#print axioms Weighted.from_dist
#print axioms Weighted.lane2
#print axioms Weighted.lane3
#print axioms ProductShadow.den_pos
#print axioms ProductShadow.num_pos
#print axioms ProductShadow.cross
#print axioms ProductShadow.den_dvd
#print axioms ProductShadow.den_count
#print axioms ProductShadow.encounters_le
#print axioms ProductShadow.small_den
#print axioms ProductShadow.row_bound
#print axioms ProductShadow.mem_shadow
#print axioms ProductShadow.sum_multiplicity
#print axioms ProductShadow.total
#print axioms ProductShadow.multiplicity_bound
#print axioms ProductShadow.energy_bound
#print axioms ProductShadow.shadow_lower
#print axioms ProductShadow.shadow_squared
#print axioms ProductShadow.upper_den_count
#print axioms ProductShadow.upper_small_den
#print axioms ProductShadow.upper_row_bound
#print axioms ProductShadow.triangle
#print axioms ProductShadow.upper_count_fiber
#print axioms ProductShadow.arbitrary_energy
#print axioms ProductShadow.arbitrary_lower
#print axioms ProductShadow.arbitrary_squared
#print axioms ProductShadow.run_length_le
#print axioms ProductShadow.run_level
#print axioms ProductShadow.cube_by_levels
#print axioms ProductShadow.run_cube
#print axioms ProductShadow.run_cost
#print axioms ProductShadow.run_excess
#print axioms ProductShadow.first_missing
#print axioms ProductShadow.split_excess
#print axioms ProductShadow.linear_excess
#print axioms ProductShadow.fourth_power
#print axioms ProductShadow.fourth_root
#print axioms ProgressionWord.inside_prefix
#print axioms ProgressionWord.inside_tail
#print axioms ProgressionWord.ap_add
#print axioms ProgressionWord.padding_room
#print axioms ProgressionWord.padded
#print axioms ProgressionWord.in_lane
#print axioms ProgressionWord.lane_length_le
#print axioms ProgressionWord.lane_internal
#print axioms ProgressionWord.lane_sum
#print axioms ProgressionWord.split_sum
#print axioms ProgressionWord.split_bound
#print axioms ProgressionWord.peak_nonneg
#print axioms ProgressionWord.peak_le_iff
#print axioms ProgressionWord.peak_split
#print axioms ProgressionWord.exceptional_iff
#print axioms ProgressionWord.exceptional_peak
#print axioms ProgressionWord.good_outside
#print axioms ProgressionWord.fourth_root
#print axioms ProgressionWord.infinite_fourth_root
#print axioms Chords.pointwise
#print axioms Chords.charge
#print axioms Chords.translated
#print axioms Chords.convex
#print axioms Chords.one_product
#print axioms Chords.cosine_expansion
#print axioms Chords.ratio
#print axioms Chords.transfer
#print axioms ChordsWeights.assemble
#print axioms ChordsWeights.margin
#print axioms ChordsWeights.crude
#print axioms ChordsCount.compare
#print axioms ChordsCount.count
#print axioms ChordsConditional.assemble
#print axioms ChordsConditional.margin
#print axioms ChordsConditional.split
#print axioms ChordsConditional.spectral
#print axioms ChordsConditional.lower
#print axioms Extreme.total_step
#print axioms Extreme.weighted_step
#print axioms Extreme.constant_shift
#print axioms Extreme.area_step
#print axioms Extreme.area_path
#print axioms Extreme.area_loop
#print axioms Extreme.determinant
#print axioms Extreme.short_loops
#print axioms Extreme.path_difference
#print axioms Extreme.area_pair
#print axioms Extreme.grid_dot
#print axioms Extreme.equal_error
#print axioms Extreme.corner_moment
#print axioms Extreme.lift_face
#print axioms Extreme.lift_base
#print axioms Extreme.repeat_delay
#print axioms Strips.slide
#print axioms Strips.clipped_edge
#print axioms Strips.signed_edges
#print axioms Strips.mismatch
#print axioms Strips.loss
#print axioms Strips.gram_bound
#print axioms Strips.ordered_pairs
#print axioms Strips.delayed
#print axioms Strips.cut
#print axioms Strips.exact_compensation
#print axioms Visits.cs
#print axioms Visits.central
#print axioms Visits.cells
#print axioms Visits.multiscale
#print axioms Ledger.last_exit
#print axioms Ledger.adaptive
#print axioms Ledger.missing
#print axioms Adapt.expand_site
#print axioms Adapt.budget
#print axioms Adapt.retain
#print axioms Adapt.signs
#print axioms Adapt.prescribe
#print axioms Quantiles.choose
#print axioms Quantiles.rectangle
#print axioms Quantiles.tails
#print axioms Quantiles.averaging
#print axioms Surpass.run
#print axioms Surpass.upper
#print axioms Surpass.beyond
#print axioms Surpass.pulse
#print axioms Surpass.matched
#print axioms Surpass.shifted
#print axioms Surpass.move_zero
#print axioms Surpass.bracket
#print axioms Surpass.left_marker
#print axioms Witness.get
#print axioms Witness.checked
#print axioms Witness.first
#print axioms Witness.bounded
#print axioms Witness.unit
#print axioms Witness.sign
#print axioms Example.formula
#print axioms Example.cap
#print axioms Example.attain
#print axioms Example.markers
#print axioms Example.rows
#print axioms Example.brackets
#print axioms Controls.eq_height
#print axioms Controls.checked
#print axioms Controls.stable
#print axioms Controls.history
#print axioms Controls.old_range
#check Visits.central
#check Visits.multiscale
#check Ledger.last_exit
#check Adapt.budget
#check Adapt.prescribe
#check Quantiles.choose
#check Quantiles.rectangle
#check Surpass.beyond
#check Surpass.bracket
#check Witness.sign
#check Example.rows
#check Example.brackets
#check Example.cap
#check Example.attain
#check Controls.stable
#check Controls.old_range
#check ChordsWeights.margin
#check ChordsConditional.margin
#check ChordsCount.count
#check Strips.exact_compensation
#check Extreme.area_pair
