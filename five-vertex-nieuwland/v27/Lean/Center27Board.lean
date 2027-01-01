import Center27Zone0
import Center27Zone1
import Center27Zone2
import Center27Zone3
import Center27Zone4
import Center27Zone5
import Center27Zone6
import Center27Zone7
import Center27Zone8
import Center27Zone9
import Center27Zone10
import Center27Zone11
import Center27Zone12
import Center27Zone13
import Center27Zone14
import Center27Zone15
import Center27Zone16
import Center27Zone17
import Center27Zone18
import Center27Zone19
import Center27Zone20
import Center27Zone21
import Center27Band
/-! Fourteen closed strips, with overlapping endpoints along both heights. -/
namespace Five.Center27
set_option maxHeartbeats 7100000
set_option maxRecDepth 34000
open Cam
theorem near1 : covers (cell 644118 644972 644118 644836 10) := trio p1_0 p1_1 p1_2 ok1_0 ok1_1 ok1_2 (by decide +kernel)

#print axioms near1
theorem near2 : covers (cell 642932 644345 642932 644118 10) := trio p2_0 p2_1 p2_2 ok2_0 ok2_1 ok2_2 (by decide +kernel)

#print axioms near2
theorem near3 : covers (cell 641236 643396 641236 642932 10) := trio p3_0 p3_1 p3_2 ok3_0 ok3_1 ok3_2 (by decide +kernel)

#print axioms near3
theorem near4 : covers (cell 639005 642039 639005 641236 10) := trio p4_0 p4_1 p4_2 ok4_0 ok4_1 ok4_2 (by decide +kernel)

#print axioms near4
theorem near5 : covers (cell 636222 640105 636222 639005 10) := trio p5_0 p5_1 p5_2 ok5_0 ok5_1 ok5_2 (by decide +kernel)

#print axioms near5
theorem near6 : covers (cell 632877 637322 632877 636222 10) := trio p6_0 p6_1 p6_2 ok6_0 ok6_1 ok6_2 (by decide +kernel)

#print axioms near6
theorem near7 : covers (cell 628961 633977 628961 632877 10) := single p7_0 ok7_0 (by decide +kernel)

#print axioms near7
theorem near8 : covers (cell 624467 630061 624467 628961 10) := single p8_0 ok8_0 (by decide +kernel)

#print axioms near8
theorem near9 : covers (cell 619391 625567 619391 624467 10) := single p9_0 ok9_0 (by decide +kernel)

#print axioms near9
theorem near10 : covers (cell 613729 620491 613729 619391 10) := single p10_0 ok10_0 (by decide +kernel)

#print axioms near10
theorem near11 : covers (cell 607478 614829 607478 613729 10) := single p11_0 ok11_0 (by decide +kernel)

#print axioms near11
theorem near12 : covers (cell 600635 608578 600635 607478 10) := single p12_0 ok12_0 (by decide +kernel)

#print axioms near12
theorem near13 : covers (cell 600000 601735 600000 600635 10) := single p13_0 ok13_0 (by decide +kernel)

#print axioms near13
lemma strip0 : Strip 644836 645141 645275 := piece near0
lemma strip1 : Strip 644118 644836 645275 := extend (piece near1) far1_0
lemma strip2 : Strip 642932 644118 645275 := extend (piece near2) far2_0
lemma strip3 : Strip 641236 642932 645275 := extend (piece near3) far3_0
lemma strip4 : Strip 639005 641236 645275 := extend (piece near4) far4_0
lemma strip5 : Strip 636222 639005 645275 := extend (piece near5) far5_0
lemma strip6 : Strip 632877 636222 645275 := extend (piece near6) far6_0
lemma strip7 : Strip 628961 632877 645275 := extend (piece near7) far7_0
lemma strip8 : Strip 624467 628961 645275 := extend (piece near8) far8_0
lemma strip9 : Strip 619391 624467 645275 := extend (piece near9) far9_0
lemma strip10 : Strip 613729 619391 645275 := extend (extend (piece near10) far10_0) far10_1
lemma strip11 : Strip 607478 613729 645275 := extend (extend (piece near11) far11_0) far11_1
lemma strip12 : Strip 600635 607478 645275 := extend (extend (piece near12) far12_0) far12_1
lemma strip13 : Strip 600000 600635 645275 := extend (extend (piece near13) far13_0) far13_1

theorem full : Strip 600000 645141 645275 :=
  join (join (join strip13 (join strip12 strip11)) (join (join strip10 strip9) (join strip8 strip7))) (join (join strip6 (join strip5 strip4)) (join (join strip3 strip2) (join strip1 strip0)))
#print axioms full
end Five.Center27
