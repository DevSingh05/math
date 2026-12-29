import Cone9Arc0
import Cone9Arc1
import Cone9Arc2
import Cone9Arc3

namespace Five.Cone9.Arcs
open Five.Axial
set_option maxHeartbeats 3500000
set_option maxRecDepth 18000
theorem slice0 : Span 0 800000000000 1018000000000 :=
  (stitch (stitch segment0 segment1) (stitch segment2 segment3))

theorem slice1 : Span 800000000000 1200000000000 1010000000000 :=
  (stitch (stitch segment4 segment5) (stitch segment6 (stitch segment7 segment8)))

theorem slice2 : Span 1200000000000 1350000000000 1008450000000 :=
  (stitch segment9 (stitch segment10 segment11))

theorem slice3 : Span 1350000000000 1450000000000 1007600000000 :=
  (stitch (stitch (stitch (stitch (stitch segment12 segment13) (stitch segment14 (stitch segment15 segment16))) (stitch (stitch segment17 segment18) (stitch segment19 (stitch segment20 segment21)))) (stitch (stitch (stitch segment22 segment23) (stitch segment24 (stitch segment25 segment26))) (stitch (stitch segment27 segment28) (stitch segment29 (stitch segment30 segment31))))) (stitch (stitch (stitch (stitch segment32 segment33) (stitch segment34 (stitch segment35 segment36))) (stitch (stitch segment37 segment38) (stitch segment39 (stitch segment40 segment41)))) (stitch (stitch (stitch segment42 segment43) (stitch segment44 (stitch segment45 segment46))) (stitch (stitch segment47 (stitch segment48 segment49)) (stitch segment50 (stitch segment51 segment52))))))

theorem slice4 : Span 1450000000000 1500000000000 1007360000000 :=
  (stitch (stitch (stitch (stitch segment53 segment54) (stitch segment55 (stitch segment56 segment57))) (stitch (stitch segment58 segment59) (stitch segment60 (stitch segment61 segment62)))) (stitch (stitch (stitch segment63 segment64) (stitch segment65 (stitch segment66 segment67))) (stitch (stitch segment68 segment69) (stitch segment70 (stitch segment71 segment72)))))

theorem slice5 : Span 1500000000000 1550000000000 1007255000000 :=
  (stitch segment73 (stitch segment74 segment75))

theorem slice6 : Span 1550000000000 1570000000000 1007231000000 :=
  (stitch segment76 segment77)

theorem slice7 : Span 1570000000000 1578000000000 1007225400000 :=
  segment78

theorem slice8 : Span 1578000000000 1580230000000 1007224000000 :=
  segment79

theorem slice9 : Span 1580850000000 1585000000000 1007240000000 :=
  segment80

theorem slice10 : Span 1585000000000 1595000000000 1007460000000 :=
  segment81

theorem slice11 : Span 1595000000000 1800000000000 1007780000000 :=
  (stitch (stitch segment82 (stitch segment83 segment84)) (stitch (stitch segment85 segment86) (stitch segment87 segment88)))

theorem slice12 : Span 1800000000000 1900000000000 1009300000000 :=
  (stitch segment89 segment90)

theorem slice13 : Span 1900000000000 2200000000000 1018000000000 :=
  segment91

theorem slice14 : Span 2200000000000 4000000000000 1034000000000 :=
  (stitch segment92 (stitch segment93 segment94))

theorem slice15 : Span 4000000000000 10000000000000 1040000000000 :=
  segment95
end Five.Cone9.Arcs
