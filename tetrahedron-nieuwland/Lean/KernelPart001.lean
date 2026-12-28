import KernelTree
namespace Tetra.Far.Fast
set_option maxHeartbeats 2000000
set_option maxRecDepth 8192
-- 746 terminal cells.
def w135 : Proof := (.fork 2 5
(.fork 3 5
(.fork 4 5
(G (-15285) 69960 69799 (-66) 100 (-66) (-66) 66 (-100) 100 100 100 100 (-100) (-100))
(G (-30050) 93004 21149 100 (-100) (-100) (-100) 100 (-100) (-100) 100 (-100) (-100) (-100) 100))
(.fork 0 3
(G (-18878) 97340 (-12980) 66 (-100) (-66) 100 100 100 (-100) (-100) 100 100 (-66) (-66))
(G (-29668) 93965 17042 100 (-100) (-100) (-100) 100 (-100) (-100) 100 (-100) (-100) (-100) 100)))
(G (-37106) 91838 13743 100 (-100) (-100) (-100) 100 (-100) (-100) 100 (-100) (-100) (-100) 100))
theorem k136 : Valid (split (split (root ![0,1,4,2,3] 0) 0 5) 1 5) := sound (split (split (root ![0,1,4,2,3] 0) 0 5) 1 5) w135 (by decide +kernel)
def w137 : Proof := (G (-22091) 94630 23604 (-100) (-100) 100 100 100 100 (-100) 100 (-100) 100 (-100) (-100))
theorem k138 : Valid (split (split (split (split (split (split (split (root ![0,1,4,2,3] 0) 0 5) 5 1) 1 4) 2 4) 0 3) 3 4) 4 5) := sound (split (split (split (split (split (split (split (root ![0,1,4,2,3] 0) 0 5) 5 1) 1 4) 2 4) 0 3) 3 4) 4 5) w137 (by decide +kernel)
def w139 : Proof := (T 92042 8333)
theorem k140 : Valid (split (split (split (split (split (split (split (split (split (root ![0,1,4,2,3] 0) 0 5) 5 1) 1 4) 2 4) 0 3) 3 4) 5 4) 0 4) 1 4) := sound (split (split (split (split (split (split (split (split (split (root ![0,1,4,2,3] 0) 0 5) 5 1) 1 4) 2 4) 0 3) 3 4) 5 4) 0 4) 1 4) w139 (by decide +kernel)
def w141 : Proof := (T 92042 8333)
theorem k142 : Valid (split (split (split (split (split (split (split (split (split (split (root ![0,1,4,2,3] 0) 0 5) 5 1) 1 4) 2 4) 0 3) 3 4) 5 4) 0 4) 4 1) 1 3) := sound (split (split (split (split (split (split (split (split (split (split (root ![0,1,4,2,3] 0) 0 5) 5 1) 1 4) 2 4) 0 3) 3 4) 5 4) 0 4) 4 1) 1 3) w141 (by decide +kernel)
def w143 : Proof := (.fork 2 4
(.fork 0 1
(.fork 1 5
(T 91854 8333)
(.fork 1 4
(T 96021 10417)
(E 93667 23046 26371)))
(T 90146 6250))
(T 92042 16667))
theorem k144 : Valid (split (split (split (split (split (split (split (split (split (split (split (root ![0,1,4,2,3] 0) 0 5) 5 1) 1 4) 2 4) 0 3) 3 4) 5 4) 0 4) 4 1) 3 1) 1 2) := sound (split (split (split (split (split (split (split (split (split (split (split (root ![0,1,4,2,3] 0) 0 5) 5 1) 1 4) 2 4) 0 3) 3 4) 5 4) 0 4) 4 1) 3 1) 1 2) w143 (by decide +kernel)
def w145 : Proof := (.fork 0 1
(.fork 1 5
(.fork 2 5
(.fork 3 5
(.fork 4 5
(G (-14132) 98959 (-2719) 100 100 100 100 (-100) (-100) (-100) (-100) 100 100 100 100)
(.fork 2 4
(.fork 1 4
(T 91854 1042)
(G (-15445) 98770 (-2454) 100 100 100 100 (-100) (-100) (-100) (-100) 100 100 100 100))
(G (-15101) 98806 (-3043) 100 100 100 100 (-100) (-100) (-100) (-100) 100 100 100 100)))
(.fork 1 3
(T 92896 2083)
(.fork 2 4
(.fork 1 4
(T 92896 1042)
(G (-14763) 98863 (-2846) 100 100 100 100 (-100) (-100) (-100) (-100) 100 100 100 100))
(G (-14418) 98895 (-3446) 100 100 100 100 (-100) (-100) (-100) (-100) 100 100 100 100))))
(.fork 2 4
(.fork 1 3
(T 94979 4167)
(.fork 4 5
(G (-14681) 98857 (-3426) 100 100 100 100 (-100) (-100) (-100) (-100) 100 100 100 100)
(.fork 1 4
(T 94979 3125)
(G (-15037) 98823 (-2819) 100 100 100 100 (-100) (-100) (-100) (-100) 100 100 100 100))))
(G (-15061) 98736 (-4929) 100 100 100 100 (-100) (-100) (-100) (-100) 100 100 100 100)))
(.fork 1 4
(.fork 2 4
(.fork 3 4
(.fork 4 5
(G (-45163) 84591 28366 100 (-100) (-100) (-100) (-100) 100 (-100) (-100) 100 (-100) 100 (-100))
(.fork 0 4
(.fork 1 4
(T 98010 2083)
(G (-45903) 84022 28867 100 (-100) (-100) (-100) (-100) 100 (-100) (-100) 100 (-100) 100 (-100)))
(G (-45371) 84449 28459 100 (-100) (-100) (-100) (-100) 100 (-100) (-100) 100 (-100) 100 (-100))))
(G (-44646) 85168 27444 100 (-100) (-100) (-100) (-100) 100 (-100) (-100) 100 (-100) 100 (-100)))
(G (-45547) 84909 26757 100 (-100) (-100) (-100) (-100) 100 (-100) (-100) 100 (-100) 100 (-100)))
(G (-45355) 85332 25717 100 (-100) (-100) (-100) (-100) 100 (-100) (-100) 100 (-100) 100 (-100))))
(.fork 0 2
(.fork 2 5
(T 89958 4167)
(.fork 2 4
(T 94125 6250)
(E 93797 21353 27316)))
(T 88250 2083)))
theorem k146 : Valid (split (split (split (split (split (split (split (split (split (split (split (root ![0,1,4,2,3] 0) 0 5) 5 1) 1 4) 2 4) 0 3) 3 4) 5 4) 0 4) 4 1) 3 1) 2 1) := sound (split (split (split (split (split (split (split (split (split (split (split (root ![0,1,4,2,3] 0) 0 5) 5 1) 1 4) 2 4) 0 3) 3 4) 5 4) 0 4) 4 1) 3 1) 2 1) w145 (by decide +kernel)
theorem k147 : Valid (split (split (split (split (split (split (split (split (split (split (root ![0,1,4,2,3] 0) 0 5) 5 1) 1 4) 2 4) 0 3) 3 4) 5 4) 0 4) 4 1) 3 1) := glue (split (split (split (split (split (split (split (split (split (split (root ![0,1,4,2,3] 0) 0 5) 5 1) 1 4) 2 4) 0 3) 3 4) 5 4) 0 4) 4 1) 3 1) 1 2 k144 k146 (by decide +kernel)
theorem k148 : Valid (split (split (split (split (split (split (split (split (split (root ![0,1,4,2,3] 0) 0 5) 5 1) 1 4) 2 4) 0 3) 3 4) 5 4) 0 4) 4 1) := glue (split (split (split (split (split (split (split (split (split (root ![0,1,4,2,3] 0) 0 5) 5 1) 1 4) 2 4) 0 3) 3 4) 5 4) 0 4) 4 1) 1 3 k142 k147 (by decide +kernel)
theorem k149 : Valid (split (split (split (split (split (split (split (split (root ![0,1,4,2,3] 0) 0 5) 5 1) 1 4) 2 4) 0 3) 3 4) 5 4) 0 4) := glue (split (split (split (split (split (split (split (split (root ![0,1,4,2,3] 0) 0 5) 5 1) 1 4) 2 4) 0 3) 3 4) 5 4) 0 4) 1 4 k140 k148 (by decide +kernel)
def w150 : Proof := (G (-22034) 94283 25003 (-100) (-100) 100 100 100 100 (-100) 100 (-100) 100 (-100) (-100))
theorem k151 : Valid (split (split (split (split (split (split (split (split (root ![0,1,4,2,3] 0) 0 5) 5 1) 1 4) 2 4) 0 3) 3 4) 5 4) 4 0) := sound (split (split (split (split (split (split (split (split (root ![0,1,4,2,3] 0) 0 5) 5 1) 1 4) 2 4) 0 3) 3 4) 5 4) 4 0) w150 (by decide +kernel)
theorem k152 : Valid (split (split (split (split (split (split (split (root ![0,1,4,2,3] 0) 0 5) 5 1) 1 4) 2 4) 0 3) 3 4) 5 4) := glue (split (split (split (split (split (split (split (root ![0,1,4,2,3] 0) 0 5) 5 1) 1 4) 2 4) 0 3) 3 4) 5 4) 0 4 k149 k151 (by decide +kernel)
theorem k153 : Valid (split (split (split (split (split (split (root ![0,1,4,2,3] 0) 0 5) 5 1) 1 4) 2 4) 0 3) 3 4) := glue (split (split (split (split (split (split (root ![0,1,4,2,3] 0) 0 5) 5 1) 1 4) 2 4) 0 3) 3 4) 4 5 k138 k152 (by decide +kernel)
def w154 : Proof := (G (-20888) 95437 21342 (-100) (-100) 100 100 100 100 (-100) 100 (-100) 100 (-100) (-100))
theorem k155 : Valid (split (split (split (split (split (split (root ![0,1,4,2,3] 0) 0 5) 5 1) 1 4) 2 4) 0 3) 4 3) := sound (split (split (split (split (split (split (root ![0,1,4,2,3] 0) 0 5) 5 1) 1 4) 2 4) 0 3) 4 3) w154 (by decide +kernel)
theorem k156 : Valid (split (split (split (split (split (root ![0,1,4,2,3] 0) 0 5) 5 1) 1 4) 2 4) 0 3) := glue (split (split (split (split (split (root ![0,1,4,2,3] 0) 0 5) 5 1) 1 4) 2 4) 0 3) 3 4 k153 k155 (by decide +kernel)
def w157 : Proof := (G (-22042) 93294 28467 (-100) (-100) 100 60 60 100 (-100) 100 (-100) 60 (-60) (-100))
theorem k158 : Valid (split (split (split (split (split (split (split (root ![0,1,4,2,3] 0) 0 5) 5 1) 1 4) 2 4) 3 0) 0 4) 4 5) := sound (split (split (split (split (split (split (split (root ![0,1,4,2,3] 0) 0 5) 5 1) 1 4) 2 4) 3 0) 0 4) 4 5) w157 (by decide +kernel)
def w159 : Proof := (.fork 2 4
(.fork 0 4
(T 88250 4167)
(.fork 0 2
(T 84458 6250)
(.fork 0 1
(T 80667 2083)
(G (-32940) 93592 12470 100 100 100 100 (-100) (-100) 100 (-100) (-100) (-100) 100 (-100)))))
(.fork 0 2
(T 88250 16667)
(.fork 0 4
(T 84458 10417)
(.fork 0 1
(T 80667 6250)
(G (-33193) 93539 12196 100 100 100 100 (-100) (-100) 100 (-100) (-100) (-100) 100 (-100))))))
theorem k160 : Valid (split (split (split (split (split (split (split (split (split (root ![0,1,4,2,3] 0) 0 5) 5 1) 1 4) 2 4) 3 0) 0 4) 5 4) 3 4) 1 4) := sound (split (split (split (split (split (split (split (split (split (root ![0,1,4,2,3] 0) 0 5) 5 1) 1 4) 2 4) 3 0) 0 4) 5 4) 3 4) 1 4) w159 (by decide +kernel)
def w161 : Proof := (.fork 0 2
(T 88250 16667)
(.fork 0 1
(.fork 1 3
(T 82562 8333)
(.fork 1 5
(T 84271 10417)
(.fork 2 4
(.fork 1 4
(T 90333 10417)
(G (-17837) 98175 (-6602) 100 100 100 100 (-100) (-100) (-100) (-100) 100 100 100 100))
(T 86542 16667))))
(.fork 0 4
(T 80667 6250)
(G (-32696) 93742 11973 100 100 100 100 (-100) (-100) 100 (-100) (-100) (-100) 100 (-100)))))
theorem k162 : Valid (split (split (split (split (split (split (split (split (split (split (root ![0,1,4,2,3] 0) 0 5) 5 1) 1 4) 2 4) 3 0) 0 4) 5 4) 3 4) 4 1) 1 2) := sound (split (split (split (split (split (split (split (split (split (split (root ![0,1,4,2,3] 0) 0 5) 5 1) 1 4) 2 4) 3 0) 0 4) 5 4) 3 4) 4 1) 1 2) w161 (by decide +kernel)
def w163 : Proof := (.fork 0 2
(.fork 2 3
(T 84458 4167)
(.fork 2 5
(T 86167 6250)
(.fork 2 4
(T 90333 8333)
(G (-16478) 98437 (-6218) 100 100 100 100 (-100) (-100) (-100) (-100) 100 100 100 100))))
(.fork 0 4
(T 82562 2083)
(G (-31064) 94349 11547 100 100 100 100 (-100) (-100) 100 (-100) (-100) (-100) 100 (-100))))
theorem k164 : Valid (split (split (split (split (split (split (split (split (split (split (split (root ![0,1,4,2,3] 0) 0 5) 5 1) 1 4) 2 4) 3 0) 0 4) 5 4) 3 4) 4 1) 2 1) 1 3) := sound (split (split (split (split (split (split (split (split (split (split (split (root ![0,1,4,2,3] 0) 0 5) 5 1) 1 4) 2 4) 3 0) 0 4) 5 4) 3 4) 4 1) 2 1) 1 3) w163 (by decide +kernel)
def w165 : Proof := (.fork 1 5
(.fork 2 5
(.fork 4 5
(G (-21012) 90506 36975 100 (-100) (-100) 100 (-100) (-100) (-100) (-100) 100 (-100) 100 (-100))
(.fork 0 4
(.fork 2 4
(.fork 1 4
(T 92042 1042)
(G (-22555) 91212 34230 100 (-100) (-100) 100 (-100) (-100) (-100) (-100) 100 (-100) 100 (-100)))
(G (-22308) 90892 35227 100 (-100) (-100) 100 (-100) (-100) (-100) (-100) 100 (-100) 100 (-100)))
(G (-21593) 90744 36046 100 (-100) (-100) 100 (-100) (-100) (-100) (-100) 100 (-100) 100 (-100))))
(.fork 2 4
(.fork 0 4
(.fork 4 5
(G (-22631) 90823 35200 100 (-100) (-100) 100 (-100) (-100) (-100) (-100) 100 (-100) 100 (-100))
(.fork 1 4
(T 94125 3125)
(G (-22871) 91143 34205 100 (-100) (-100) 100 (-100) (-100) (-100) (-100) 100 (-100) 100 (-100))))
(G (-21935) 90675 36011 100 (-100) (-100) 100 (-100) (-100) (-100) (-100) 100 (-100) 100 (-100)))
(G (-22054) 90301 36870 100 (-100) (-100) 100 (-100) (-100) (-100) (-100) 100 (-100) 100 (-100))))
(.fork 1 4
(.fork 2 4
(.fork 0 4
(.fork 4 5
(G (-22736) 91287 33909 100 (-100) (-100) 100 (-100) (-100) (-100) (-100) 100 (-100) 100 (-100))
(.fork 3 4
(.fork 1 4
(T 96115 2083)
(G (-23796) 91557 32420 100 (-100) (-100) 100 (-100) (-100) (-100) (-100) 100 (-100) 100 (-100)))
(G (-23530) 91445 32926 100 (-100) (-100) 100 (-100) (-100) (-100) (-100) 100 (-100) 100 (-100))))
(G (-22191) 91070 34839 100 (-100) (-100) 100 (-100) (-100) (-100) (-100) 100 (-100) 100 (-100)))
(G (-22295) 90719 35680 100 (-100) (-100) 100 (-100) (-100) (-100) (-100) 100 (-100) 100 (-100)))
(G (-21504) 90835 35869 100 (-100) (-100) 100 (-100) (-100) (-100) (-100) 100 (-100) 100 (-100))))
theorem k166 : Valid (split (split (split (split (split (split (split (split (split (split (split (split (root ![0,1,4,2,3] 0) 0 5) 5 1) 1 4) 2 4) 3 0) 0 4) 5 4) 3 4) 4 1) 2 1) 3 1) 0 1) := sound (split (split (split (split (split (split (split (split (split (split (split (split (root ![0,1,4,2,3] 0) 0 5) 5 1) 1 4) 2 4) 3 0) 0 4) 5 4) 3 4) 4 1) 2 1) 3 1) 0 1) w165 (by decide +kernel)
def w167 : Proof := (.fork 0 2
(.fork 2 5
(.fork 0 4
(.fork 4 5
(G (-21253) 91963 33033 100 100 100 (-100) (-100) 100 100 (-100) (-100) (-100) 100 (-100))
(.fork 1 4
(T 90146 3125)
(G (-22251) 91729 33026 100 100 100 (-100) (-100) 100 100 (-100) (-100) (-100) 100 (-100))))
(G (-21024) 91905 33340 100 100 100 (-100) (-100) 100 100 (-100) (-100) (-100) 100 (-100)))
(.fork 2 4
(.fork 0 4
(.fork 1 4
(T 92229 5208)
(G (-22276) 91725 33020 100 100 100 (-100) (-100) 100 100 (-100) (-100) (-100) 100 (-100)))
(G (-21898) 91669 33424 100 100 100 (-100) (-100) 100 100 (-100) (-100) (-100) 100 (-100)))
(G (-20788) 92038 33118 100 100 100 (-100) (-100) 100 100 (-100) (-100) (-100) 100 (-100))))
(.fork 0 4
(.fork 2 4
(.fork 4 5
(G (-22676) 91444 33522 100 100 100 (-100) (-100) 100 100 (-100) (-100) (-100) 100 (-100))
(.fork 1 4
(T 88438 1042)
(G (-23699) 91195 33495 100 100 100 (-100) (-100) 100 100 (-100) (-100) (-100) 100 (-100))))
(G (-22441) 91385 33840 100 100 100 (-100) (-100) 100 100 (-100) (-100) (-100) 100 (-100)))
(G (-22462) 91174 34393 100 100 100 (-100) (-100) 100 100 (-100) (-100) (-100) 100 (-100))))
theorem k168 : Valid (split (split (split (split (split (split (split (split (split (split (split (split (root ![0,1,4,2,3] 0) 0 5) 5 1) 1 4) 2 4) 3 0) 0 4) 5 4) 3 4) 4 1) 2 1) 3 1) 1 0) := sound (split (split (split (split (split (split (split (split (split (split (split (split (root ![0,1,4,2,3] 0) 0 5) 5 1) 1 4) 2 4) 3 0) 0 4) 5 4) 3 4) 4 1) 2 1) 3 1) 1 0) w167 (by decide +kernel)
theorem k169 : Valid (split (split (split (split (split (split (split (split (split (split (split (root ![0,1,4,2,3] 0) 0 5) 5 1) 1 4) 2 4) 3 0) 0 4) 5 4) 3 4) 4 1) 2 1) 3 1) := glue (split (split (split (split (split (split (split (split (split (split (split (root ![0,1,4,2,3] 0) 0 5) 5 1) 1 4) 2 4) 3 0) 0 4) 5 4) 3 4) 4 1) 2 1) 3 1) 0 1 k166 k168 (by decide +kernel)
theorem k170 : Valid (split (split (split (split (split (split (split (split (split (split (root ![0,1,4,2,3] 0) 0 5) 5 1) 1 4) 2 4) 3 0) 0 4) 5 4) 3 4) 4 1) 2 1) := glue (split (split (split (split (split (split (split (split (split (split (root ![0,1,4,2,3] 0) 0 5) 5 1) 1 4) 2 4) 3 0) 0 4) 5 4) 3 4) 4 1) 2 1) 1 3 k164 k169 (by decide +kernel)
theorem k171 : Valid (split (split (split (split (split (split (split (split (split (root ![0,1,4,2,3] 0) 0 5) 5 1) 1 4) 2 4) 3 0) 0 4) 5 4) 3 4) 4 1) := glue (split (split (split (split (split (split (split (split (split (root ![0,1,4,2,3] 0) 0 5) 5 1) 1 4) 2 4) 3 0) 0 4) 5 4) 3 4) 4 1) 1 2 k162 k170 (by decide +kernel)
theorem k172 : Valid (split (split (split (split (split (split (split (split (root ![0,1,4,2,3] 0) 0 5) 5 1) 1 4) 2 4) 3 0) 0 4) 5 4) 3 4) := glue (split (split (split (split (split (split (split (split (root ![0,1,4,2,3] 0) 0 5) 5 1) 1 4) 2 4) 3 0) 0 4) 5 4) 3 4) 1 4 k160 k171 (by decide +kernel)
def w173 : Proof := (G (-21613) 94016 26342 (-100) (-100) 100 100 100 100 (-100) 100 (-100) 100 (-100) (-100))
theorem k174 : Valid (split (split (split (split (split (split (split (split (root ![0,1,4,2,3] 0) 0 5) 5 1) 1 4) 2 4) 3 0) 0 4) 5 4) 4 3) := sound (split (split (split (split (split (split (split (split (root ![0,1,4,2,3] 0) 0 5) 5 1) 1 4) 2 4) 3 0) 0 4) 5 4) 4 3) w173 (by decide +kernel)
theorem k175 : Valid (split (split (split (split (split (split (split (root ![0,1,4,2,3] 0) 0 5) 5 1) 1 4) 2 4) 3 0) 0 4) 5 4) := glue (split (split (split (split (split (split (split (root ![0,1,4,2,3] 0) 0 5) 5 1) 1 4) 2 4) 3 0) 0 4) 5 4) 3 4 k172 k174 (by decide +kernel)
theorem k176 : Valid (split (split (split (split (split (split (root ![0,1,4,2,3] 0) 0 5) 5 1) 1 4) 2 4) 3 0) 0 4) := glue (split (split (split (split (split (split (root ![0,1,4,2,3] 0) 0 5) 5 1) 1 4) 2 4) 3 0) 0 4) 4 5 k158 k175 (by decide +kernel)
def w177 : Proof := (G (-19525) 94849 24950 (-100) (-100) 100 100 100 100 (-100) 100 (-100) 100 (-100) (-100))
theorem k178 : Valid (split (split (split (split (split (split (root ![0,1,4,2,3] 0) 0 5) 5 1) 1 4) 2 4) 3 0) 4 0) := sound (split (split (split (split (split (split (root ![0,1,4,2,3] 0) 0 5) 5 1) 1 4) 2 4) 3 0) 4 0) w177 (by decide +kernel)
theorem k179 : Valid (split (split (split (split (split (root ![0,1,4,2,3] 0) 0 5) 5 1) 1 4) 2 4) 3 0) := glue (split (split (split (split (split (root ![0,1,4,2,3] 0) 0 5) 5 1) 1 4) 2 4) 3 0) 0 4 k176 k178 (by decide +kernel)
theorem k180 : Valid (split (split (split (split (root ![0,1,4,2,3] 0) 0 5) 5 1) 1 4) 2 4) := glue (split (split (split (split (root ![0,1,4,2,3] 0) 0 5) 5 1) 1 4) 2 4) 0 3 k156 k179 (by decide +kernel)
def w181 : Proof := (G (-25237) 93792 23796 (-100) (-100) 100 100 100 100 (-100) 100 (-100) 100 (-100) (-100))
theorem k182 : Valid (split (split (split (split (root ![0,1,4,2,3] 0) 0 5) 5 1) 1 4) 4 2) := sound (split (split (split (split (root ![0,1,4,2,3] 0) 0 5) 5 1) 1 4) 4 2) w181 (by decide +kernel)
theorem k183 : Valid (split (split (split (root ![0,1,4,2,3] 0) 0 5) 5 1) 1 4) := glue (split (split (split (root ![0,1,4,2,3] 0) 0 5) 5 1) 1 4) 2 4 k180 k182 (by decide +kernel)
def w184 : Proof := (.fork 1 3
(G (-23552) 95258 19267 (-100) (-100) 100 100 100 100 (-100) 100 (-100) 100 (-100) (-100))
(.fork 1 2
(G (-43483) 88187 18227 100 (-100) (-100) (-100) (-100) 100 (-100) (-100) 100 (-100) 100 (-100))
(.fork 0 1
(G (-10817) 96433 24158 (-40) 40 (-100) 100 100 100 (-40) (-40) 100 100 (-100) (-100))
(G (-39973) 89817 18303 100 (-100) (-100) (-100) (-100) 100 (-100) (-100) 100 (-100) 100 (-100)))))
theorem k185 : Valid (split (split (split (root ![0,1,4,2,3] 0) 0 5) 5 1) 4 1) := sound (split (split (split (root ![0,1,4,2,3] 0) 0 5) 5 1) 4 1) w184 (by decide +kernel)
theorem k186 : Valid (split (split (root ![0,1,4,2,3] 0) 0 5) 5 1) := glue (split (split (root ![0,1,4,2,3] 0) 0 5) 5 1) 1 4 k183 k185 (by decide +kernel)
theorem k187 : Valid (split (root ![0,1,4,2,3] 0) 0 5) := glue (split (root ![0,1,4,2,3] 0) 0 5) 1 5 k136 k186 (by decide +kernel)
def w188 : Proof := (G (-20240) 94319 26348 (-100) (-100) 100 100 100 100 (-100) 100 (-100) 100 (-100) (-100))
theorem k189 : Valid (split (split (split (split (split (split (split (root ![0,1,4,2,3] 0) 5 0) 0 3) 1 4) 2 4) 3 5) 0 4) 4 5) := sound (split (split (split (split (split (split (split (root ![0,1,4,2,3] 0) 5 0) 0 3) 1 4) 2 4) 3 5) 0 4) 4 5) w188 (by decide +kernel)
def w190 : Proof := (.fork 0 4
(.fork 4 5
(.fork 2 5
(.fork 1 5
(E 85868 39203 (-33014))
(T 83125 2083))
(T 86917 6250))
(T 90708 4167))
(.fork 2 5
(.fork 1 5
(G (-11577) 82423 55429 100 100 100 100 100 100 100 (-100) (-100) (-100) 100 (-100))
(.fork 1 3
(G (-12466) 82866 54569 100 100 100 100 100 100 100 (-100) (-100) (-100) 100 (-100))
(.fork 0 1
(T 87104 2083)
(G (-13039) 82862 54441 100 100 100 100 100 100 100 (-100) (-100) (-100) 100 (-100)))))
(.fork 0 2
(T 89000 8333)
(.fork 1 3
(E 90982 36130 (-20420))
(.fork 0 1
(T 89187 4167)
(E 90668 36738 (-20728)))))))
theorem k191 : Valid (split (split (split (split (split (split (split (split (split (split (root ![0,1,4,2,3] 0) 5 0) 0 3) 1 4) 2 4) 3 5) 0 4) 5 4) 3 4) 1 4) 2 4) := sound (split (split (split (split (split (split (split (split (split (split (root ![0,1,4,2,3] 0) 5 0) 0 3) 1 4) 2 4) 3 5) 0 4) 5 4) 3 4) 1 4) 2 4) w190 (by decide +kernel)
def w192 : Proof := (.fork 2 5
(.fork 4 5
(.fork 1 5
(G (-12130) 81491 56675 100 100 100 100 100 100 100 (-100) (-100) (-100) 100 (-100))
(.fork 1 2
(G (-13649) 81457 56378 100 100 100 100 100 100 100 (-100) (-100) (-100) 100 (-100))
(.fork 1 3
(G (-12788) 82477 55082 100 100 100 100 100 100 100 (-100) (-100) (-100) 100 (-100))
(.fork 0 1
(T 86917 4167)
(G (-13374) 82469 54954 100 100 100 100 100 100 100 (-100) (-100) (-100) 100 (-100))))))
(.fork 1 2
(E 93162 35214 (-8989))
(.fork 0 4
(T 88813 10417)
(.fork 1 3
(E 92730 34755 (-13898))
(.fork 0 1
(T 89000 6250)
(E 92701 35137 (-13110)))))))
(.fork 1 2
(E 94137 33627 2726)
(.fork 1 5
(E 94010 33975 (-2794))
(.fork 0 4
(T 92604 12500)
(.fork 1 3
(E 93930 33555 (-7156))
(.fork 0 1
(T 92792 8333)
(E 94033 33626 (-5194))))))))
theorem k193 : Valid (split (split (split (split (split (split (split (split (split (split (root ![0,1,4,2,3] 0) 5 0) 0 3) 1 4) 2 4) 3 5) 0 4) 5 4) 3 4) 1 4) 4 2) := sound (split (split (split (split (split (split (split (split (split (split (root ![0,1,4,2,3] 0) 5 0) 0 3) 1 4) 2 4) 3 5) 0 4) 5 4) 3 4) 1 4) 4 2) w192 (by decide +kernel)
theorem k194 : Valid (split (split (split (split (split (split (split (split (split (root ![0,1,4,2,3] 0) 5 0) 0 3) 1 4) 2 4) 3 5) 0 4) 5 4) 3 4) 1 4) := glue (split (split (split (split (split (split (split (split (split (root ![0,1,4,2,3] 0) 5 0) 0 3) 1 4) 2 4) 3 5) 0 4) 5 4) 3 4) 1 4) 2 4 k191 k193 (by decide +kernel)
def w195 : Proof := (.fork 2 5
(.fork 1 5
(.fork 4 5
(G (-12016) 81583 56567 100 100 100 100 100 100 100 (-100) (-100) (-100) 100 (-100))
(.fork 2 4
(.fork 3 4
(.fork 0 4
(T 86917 4167)
(G (-13241) 82568 54837 100 100 100 100 100 100 100 (-100) (-100) (-100) 100 (-100)))
(G (-12654) 82579 54960 100 100 100 100 100 100 100 (-100) (-100) (-100) 100 (-100)))
(G (-13543) 81541 56282 100 100 100 100 100 100 100 (-100) (-100) (-100) 100 (-100))))
(.fork 1 3
(.fork 2 4
(.fork 3 4
(.fork 0 4
(T 88813 6250)
(G (-13976) 82438 54852 100 100 100 100 100 100 100 (-100) (-100) (-100) 100 (-100)))
(G (-13376) 82458 54971 100 100 100 100 100 100 100 (-100) (-100) (-100) 100 (-100)))
(G (-14274) 81397 56309 100 100 100 100 100 100 100 (-100) (-100) (-100) 100 (-100)))
(.fork 2 4
(.fork 1 4
(.fork 0 4
(T 90708 8333)
(G (-24370) 90966 33634 100 100 100 (-100) (-100) 100 100 (-100) (-100) (-100) 100 (-100)))
(G (-23142) 91188 33900 100 100 100 (-100) (-100) 100 100 (-100) (-100) (-100) 100 (-100)))
(G (-23143) 90841 34818 100 100 100 (-100) (-100) 100 100 (-100) (-100) (-100) 100 (-100)))))
(.fork 2 4
(.fork 1 3
(.fork 4 5
(E 94838 31710 477)
(.fork 3 4
(.fork 0 4
(T 92604 8333)
(E 94857 31658 (-101)))
(E 94762 31818 (-2793))))
(.fork 4 5
(G (-23616) 90638 35029 100 100 100 (-100) (-100) 100 100 (-100) (-100) (-100) 100 (-100))
(.fork 1 4
(.fork 0 4
(T 94500 10417)
(E 95099 30000 7503))
(G (-23631) 90975 34133 100 100 100 (-100) (-100) 100 100 (-100) (-100) (-100) 100 (-100)))))
(E 94646 30615 10237)))
theorem k196 : Valid (split (split (split (split (split (split (split (split (split (split (root ![0,1,4,2,3] 0) 5 0) 0 3) 1 4) 2 4) 3 5) 0 4) 5 4) 3 4) 4 1) 1 2) := sound (split (split (split (split (split (split (split (split (split (split (root ![0,1,4,2,3] 0) 5 0) 0 3) 1 4) 2 4) 3 5) 0 4) 5 4) 3 4) 4 1) 1 2) w195 (by decide +kernel)
def w197 : Proof := (.fork 2 5
(.fork 4 5
(G (-32825) 93821 10961 100 100 100 100 (-100) (-100) 100 (-100) (-100) (-100) 100 (-100))
(.fork 3 4
(.fork 0 4
(T 86917 2083)
(G (-32617) 93897 10932 100 100 100 100 (-100) (-100) 100 (-100) (-100) (-100) 100 (-100)))
(G (-32185) 94066 10758 100 100 100 100 (-100) (-100) 100 (-100) (-100) (-100) 100 (-100))))
(.fork 2 3
(.fork 3 4
(.fork 0 4
(T 88813 4167)
(G (-32388) 94018 10569 100 100 100 100 (-100) (-100) 100 (-100) (-100) (-100) 100 (-100)))
(G (-31966) 94182 10388 100 100 100 100 (-100) (-100) 100 (-100) (-100) (-100) 100 (-100)))
(.fork 2 4
(.fork 0 4
(T 90708 6250)
(G (-23355) 91687 32374 100 100 100 (-100) (-100) 100 100 (-100) (-100) (-100) 100 (-100)))
(G (-22080) 91924 32595 100 100 100 (-100) (-100) 100 100 (-100) (-100) (-100) 100 (-100)))))
theorem k198 : Valid (split (split (split (split (split (split (split (split (split (split (split (root ![0,1,4,2,3] 0) 5 0) 0 3) 1 4) 2 4) 3 5) 0 4) 5 4) 3 4) 4 1) 2 1) 1 3) := sound (split (split (split (split (split (split (split (split (split (split (split (root ![0,1,4,2,3] 0) 5 0) 0 3) 1 4) 2 4) 3 5) 0 4) 5 4) 3 4) 4 1) 2 1) 1 3) w197 (by decide +kernel)
def w199 : Proof := (.fork 1 5
(.fork 2 5
(.fork 4 5
(G (-23549) 91141 33746 100 100 100 (-100) (-100) 100 100 (-100) (-100) (-100) 100 (-100))
(.fork 0 4
(.fork 2 4
(.fork 1 4
(T 88813 1042)
(G (-24252) 91161 33188 100 100 100 (-100) (-100) 100 100 (-100) (-100) (-100) 100 (-100)))
(G (-23837) 91121 33596 100 100 100 (-100) (-100) 100 100 (-100) (-100) (-100) 100 (-100)))
(G (-23795) 91449 32725 100 100 100 (-100) (-100) 100 100 (-100) (-100) (-100) 100 (-100))))
(.fork 2 4
(.fork 0 4
(.fork 4 5
(G (-23280) 91405 33215 100 100 100 (-100) (-100) 100 100 (-100) (-100) (-100) 100 (-100))
(.fork 1 4
(T 92604 3125)
(G (-23683) 91444 32819 100 100 100 (-100) (-100) 100 100 (-100) (-100) (-100) 100 (-100))))
(G (-23257) 91717 32359 100 100 100 (-100) (-100) 100 100 (-100) (-100) (-100) 100 (-100)))
(G (-21914) 91973 32568 100 100 100 (-100) (-100) 100 100 (-100) (-100) (-100) 100 (-100))))
(.fork 0 1
(.fork 1 4
(.fork 2 4
(.fork 0 4
(.fork 4 5
(G (-22995) 91250 33832 100 (-100) (-100) 100 (-100) (-100) (-100) (-100) 100 (-100) 100 (-100))
(.fork 3 4
(.fork 1 4
(T 96302 2083)
(G (-24062) 91599 32104 100 (-100) (-100) 100 (-100) (-100) (-100) (-100) 100 (-100) 100 (-100)))
(G (-23798) 91490 32608 100 (-100) (-100) 100 (-100) (-100) (-100) (-100) 100 (-100) 100 (-100))))
(G (-22999) 91267 33783 100 (-100) (-100) 100 (-100) (-100) (-100) (-100) 100 (-100) 100 (-100)))
(G (-22807) 90831 35065 100 (-100) (-100) 100 (-100) (-100) (-100) (-100) 100 (-100) 100 (-100)))
(G (-22014) 90943 35282 100 (-100) (-100) 100 (-100) (-100) (-100) (-100) 100 (-100) 100 (-100)))
(.fork 2 4
(.fork 0 4
(.fork 1 4
(.fork 4 5
(G (-23526) 91700 32212 100 100 100 (-100) (-100) 100 100 (-100) (-100) (-100) 100 (-100))
(T 93646 2083))
(G (-22810) 92170 31376 100 100 100 (-100) (-100) 100 100 (-100) (-100) (-100) 100 (-100)))
(G (-22983) 92206 31141 100 100 100 (-100) (-100) 100 100 (-100) (-100) (-100) 100 (-100)))
(G (-21595) 92482 31318 100 100 100 (-100) (-100) 100 100 (-100) (-100) (-100) 100 (-100)))))
theorem k200 : Valid (split (split (split (split (split (split (split (split (split (split (split (root ![0,1,4,2,3] 0) 5 0) 0 3) 1 4) 2 4) 3 5) 0 4) 5 4) 3 4) 4 1) 2 1) 3 1) := sound (split (split (split (split (split (split (split (split (split (split (split (root ![0,1,4,2,3] 0) 5 0) 0 3) 1 4) 2 4) 3 5) 0 4) 5 4) 3 4) 4 1) 2 1) 3 1) w199 (by decide +kernel)
theorem k201 : Valid (split (split (split (split (split (split (split (split (split (split (root ![0,1,4,2,3] 0) 5 0) 0 3) 1 4) 2 4) 3 5) 0 4) 5 4) 3 4) 4 1) 2 1) := glue (split (split (split (split (split (split (split (split (split (split (root ![0,1,4,2,3] 0) 5 0) 0 3) 1 4) 2 4) 3 5) 0 4) 5 4) 3 4) 4 1) 2 1) 1 3 k198 k200 (by decide +kernel)
theorem k202 : Valid (split (split (split (split (split (split (split (split (split (root ![0,1,4,2,3] 0) 5 0) 0 3) 1 4) 2 4) 3 5) 0 4) 5 4) 3 4) 4 1) := glue (split (split (split (split (split (split (split (split (split (root ![0,1,4,2,3] 0) 5 0) 0 3) 1 4) 2 4) 3 5) 0 4) 5 4) 3 4) 4 1) 1 2 k196 k201 (by decide +kernel)
theorem k203 : Valid (split (split (split (split (split (split (split (split (root ![0,1,4,2,3] 0) 5 0) 0 3) 1 4) 2 4) 3 5) 0 4) 5 4) 3 4) := glue (split (split (split (split (split (split (split (split (root ![0,1,4,2,3] 0) 5 0) 0 3) 1 4) 2 4) 3 5) 0 4) 5 4) 3 4) 1 4 k194 k202 (by decide +kernel)
def w204 : Proof := (G (-22707) 86562 44624 (-66) (-100) 66 (-100) (-66) 66 (-100) 100 (-100) 100 (-100) (-100))
theorem k205 : Valid (split (split (split (split (split (split (split (split (root ![0,1,4,2,3] 0) 5 0) 0 3) 1 4) 2 4) 3 5) 0 4) 5 4) 4 3) := sound (split (split (split (split (split (split (split (split (root ![0,1,4,2,3] 0) 5 0) 0 3) 1 4) 2 4) 3 5) 0 4) 5 4) 4 3) w204 (by decide +kernel)
theorem k206 : Valid (split (split (split (split (split (split (split (root ![0,1,4,2,3] 0) 5 0) 0 3) 1 4) 2 4) 3 5) 0 4) 5 4) := glue (split (split (split (split (split (split (split (root ![0,1,4,2,3] 0) 5 0) 0 3) 1 4) 2 4) 3 5) 0 4) 5 4) 3 4 k203 k205 (by decide +kernel)
theorem k207 : Valid (split (split (split (split (split (split (root ![0,1,4,2,3] 0) 5 0) 0 3) 1 4) 2 4) 3 5) 0 4) := glue (split (split (split (split (split (split (root ![0,1,4,2,3] 0) 5 0) 0 3) 1 4) 2 4) 3 5) 0 4) 4 5 k189 k206 (by decide +kernel)
def w208 : Proof := (G (-21019) 94912 23450 (-100) (-100) 100 100 100 100 (-100) 100 (-100) 100 (-100) (-100))
theorem k209 : Valid (split (split (split (split (split (split (root ![0,1,4,2,3] 0) 5 0) 0 3) 1 4) 2 4) 3 5) 4 0) := sound (split (split (split (split (split (split (root ![0,1,4,2,3] 0) 5 0) 0 3) 1 4) 2 4) 3 5) 4 0) w208 (by decide +kernel)
theorem k210 : Valid (split (split (split (split (split (root ![0,1,4,2,3] 0) 5 0) 0 3) 1 4) 2 4) 3 5) := glue (split (split (split (split (split (root ![0,1,4,2,3] 0) 5 0) 0 3) 1 4) 2 4) 3 5) 0 4 k207 k209 (by decide +kernel)
def w211 : Proof := (G (-22215) 94289 24822 (-100) (-100) 100 100 100 100 (-100) 100 (-100) 100 (-100) (-100))
theorem k212 : Valid (split (split (split (split (split (split (split (split (root ![0,1,4,2,3] 0) 5 0) 0 3) 1 4) 2 4) 5 3) 0 4) 3 4) 4 5) := sound (split (split (split (split (split (split (split (split (root ![0,1,4,2,3] 0) 5 0) 0 3) 1 4) 2 4) 5 3) 0 4) 3 4) 4 5) w211 (by decide +kernel)
def w213 : Proof := (.fork 2 4
(.fork 0 4
(T 94500 4167)
(.fork 1 3
(E 92467 34519 (-16072))
(.fork 0 2
(T 92792 6250)
(.fork 1 5
(E 91783 34920 (-18879))
(.fork 0 1
(T 92979 2083)
(E 91588 35435 (-18867)))))))
(.fork 2 3
(.fork 1 3
(E 94044 32974 (-8279))
(.fork 1 2
(E 94092 33361 (-5808))
(.fork 0 4
(T 94500 8333)
(.fork 1 5
(E 93589 33302 (-11494))
(.fork 0 1
(T 94688 4167)
(E 93635 33564 (-10297)))))))
(.fork 1 2
(E 94206 33405 3059)
(.fork 1 3
(E 94239 33414 (-1564))
(.fork 0 4
(T 94500 12500)
(.fork 1 5
(E 94068 33305 (-6475))
(.fork 0 1
(T 94688 8333)
(E 94160 33372 (-4503)))))))))
theorem k214 : Valid (split (split (split (split (split (split (split (split (split (root ![0,1,4,2,3] 0) 5 0) 0 3) 1 4) 2 4) 5 3) 0 4) 3 4) 5 4) 1 4) := sound (split (split (split (split (split (split (split (split (split (root ![0,1,4,2,3] 0) 5 0) 0 3) 1 4) 2 4) 5 3) 0 4) 3 4) 5 4) 1 4) w213 (by decide +kernel)
def w215 : Proof := (.fork 2 3
(.fork 3 4
(.fork 2 4
(.fork 4 5
(E 94788 31092 (-6968))
(.fork 0 4
(T 96396 2083)
(E 94900 31139 (-4940))))
(E 95098 30808 (-2685)))
(E 95011 30654 (-5772)))
(.fork 2 4
(.fork 3 4
(.fork 4 5
(E 95095 30892 (-1606))
(.fork 0 4
(T 96396 6250)
(E 95163 30698 1244)))
(E 95138 30748 1796))
(E 94935 30818 6124)))
theorem k216 : Valid (split (split (split (split (split (split (split (split (split (split (root ![0,1,4,2,3] 0) 5 0) 0 3) 1 4) 2 4) 5 3) 0 4) 3 4) 5 4) 4 1) 1 3) := sound (split (split (split (split (split (split (split (split (split (split (root ![0,1,4,2,3] 0) 5 0) 0 3) 1 4) 2 4) 5 3) 0 4) 3 4) 5 4) 4 1) 1 3) w215 (by decide +kernel)
def w217 : Proof := (.fork 1 2
(.fork 2 4
(.fork 1 5
(.fork 4 5
(E 95328 30205 (-384))
(.fork 0 4
(T 94500 6250)
(E 95369 29966 2595)))
(.fork 1 4
(.fork 0 4
(T 96396 8333)
(E 95361 28456 9823))
(G (-22468) 91924 32331 100 100 100 (-100) (-100) 100 100 (-100) (-100) (-100) 100 (-100))))
(G (-22599) 91587 33184 100 100 100 (-100) (-100) 100 100 (-100) (-100) (-100) 100 (-100)))
(.fork 1 5
(.fork 2 5
(.fork 4 5
(G (-30804) 94620 9911 100 100 100 100 (-100) (-100) 100 (-100) (-100) (-100) 100 (-100))
(.fork 0 4
(T 92604 2083)
(G (-31200) 94470 10094 100 100 100 100 (-100) (-100) 100 (-100) (-100) (-100) 100 (-100))))
(.fork 2 4
(.fork 0 4
(T 94500 4167)
(E 95795 27047 9583))
(G (-21560) 92605 30976 100 100 100 (-100) (-100) 100 100 (-100) (-100) (-100) 100 (-100))))
(.fork 0 1
(.fork 1 4
(.fork 2 4
(.fork 0 4
(.fork 3 4
(.fork 4 5
(G (-45553) 84511 27978 100 (-100) (-100) (-100) (-100) 100 (-100) (-100) 100 (-100) 100 (-100))
(.fork 1 4
(T 98198 2083)
(G (-46077) 84090 28385 100 (-100) (-100) (-100) (-100) 100 (-100) (-100) 100 (-100) 100 (-100))))
(G (-45071) 85012 27230 100 (-100) (-100) (-100) (-100) 100 (-100) (-100) 100 (-100) 100 (-100)))
(G (-45337) 85143 26366 100 (-100) (-100) (-100) (-100) 100 (-100) (-100) 100 (-100) 100 (-100)))
(G (-45900) 85005 25833 100 (-100) (-100) (-100) (-100) 100 (-100) (-100) 100 (-100) 100 (-100)))
(G (-45711) 85406 24826 100 (-100) (-100) (-100) (-100) 100 (-100) (-100) 100 (-100) 100 (-100)))
(.fork 2 4
(.fork 0 4
(.fork 1 4
(T 95542 2083)
(G (-22525) 92576 30371 100 100 100 (-100) (-100) 100 100 (-100) (-100) (-100) 100 (-100)))
(G (-22722) 92603 30140 100 100 100 (-100) (-100) 100 100 (-100) (-100) (-100) 100 (-100)))
(G (-21385) 92868 30301 100 100 100 (-100) (-100) 100 100 (-100) (-100) (-100) 100 (-100))))))
theorem k218 : Valid (split (split (split (split (split (split (split (split (split (split (root ![0,1,4,2,3] 0) 5 0) 0 3) 1 4) 2 4) 5 3) 0 4) 3 4) 5 4) 4 1) 3 1) := sound (split (split (split (split (split (split (split (split (split (split (root ![0,1,4,2,3] 0) 5 0) 0 3) 1 4) 2 4) 5 3) 0 4) 3 4) 5 4) 4 1) 3 1) w217 (by decide +kernel)
theorem k219 : Valid (split (split (split (split (split (split (split (split (split (root ![0,1,4,2,3] 0) 5 0) 0 3) 1 4) 2 4) 5 3) 0 4) 3 4) 5 4) 4 1) := glue (split (split (split (split (split (split (split (split (split (root ![0,1,4,2,3] 0) 5 0) 0 3) 1 4) 2 4) 5 3) 0 4) 3 4) 5 4) 4 1) 1 3 k216 k218 (by decide +kernel)
theorem k220 : Valid (split (split (split (split (split (split (split (split (root ![0,1,4,2,3] 0) 5 0) 0 3) 1 4) 2 4) 5 3) 0 4) 3 4) 5 4) := glue (split (split (split (split (split (split (split (split (root ![0,1,4,2,3] 0) 5 0) 0 3) 1 4) 2 4) 5 3) 0 4) 3 4) 5 4) 1 4 k214 k219 (by decide +kernel)
theorem k221 : Valid (split (split (split (split (split (split (split (root ![0,1,4,2,3] 0) 5 0) 0 3) 1 4) 2 4) 5 3) 0 4) 3 4) := glue (split (split (split (split (split (split (split (root ![0,1,4,2,3] 0) 5 0) 0 3) 1 4) 2 4) 5 3) 0 4) 3 4) 4 5 k212 k220 (by decide +kernel)
def w222 : Proof := (G (-21557) 95007 22560 (-100) (-100) 100 100 100 100 (-100) 100 (-100) 100 (-100) (-100))
theorem k223 : Valid (split (split (split (split (split (split (split (root ![0,1,4,2,3] 0) 5 0) 0 3) 1 4) 2 4) 5 3) 0 4) 4 3) := sound (split (split (split (split (split (split (split (root ![0,1,4,2,3] 0) 5 0) 0 3) 1 4) 2 4) 5 3) 0 4) 4 3) w222 (by decide +kernel)
theorem k224 : Valid (split (split (split (split (split (split (root ![0,1,4,2,3] 0) 5 0) 0 3) 1 4) 2 4) 5 3) 0 4) := glue (split (split (split (split (split (split (root ![0,1,4,2,3] 0) 5 0) 0 3) 1 4) 2 4) 5 3) 0 4) 3 4 k221 k223 (by decide +kernel)
def w225 : Proof := (G (-21664) 95285 21246 (-100) (-100) 100 100 100 100 (-100) 100 (-100) 100 (-100) (-100))
theorem k226 : Valid (split (split (split (split (split (split (root ![0,1,4,2,3] 0) 5 0) 0 3) 1 4) 2 4) 5 3) 4 0) := sound (split (split (split (split (split (split (root ![0,1,4,2,3] 0) 5 0) 0 3) 1 4) 2 4) 5 3) 4 0) w225 (by decide +kernel)
theorem k227 : Valid (split (split (split (split (split (root ![0,1,4,2,3] 0) 5 0) 0 3) 1 4) 2 4) 5 3) := glue (split (split (split (split (split (root ![0,1,4,2,3] 0) 5 0) 0 3) 1 4) 2 4) 5 3) 0 4 k224 k226 (by decide +kernel)
theorem k228 : Valid (split (split (split (split (root ![0,1,4,2,3] 0) 5 0) 0 3) 1 4) 2 4) := glue (split (split (split (split (root ![0,1,4,2,3] 0) 5 0) 0 3) 1 4) 2 4) 3 5 k210 k227 (by decide +kernel)
def w229 : Proof := (G (-25503) 93811 23434 (-100) (-100) 100 100 100 100 (-100) 100 (-100) 100 (-100) (-100))
theorem k230 : Valid (split (split (split (split (root ![0,1,4,2,3] 0) 5 0) 0 3) 1 4) 4 2) := sound (split (split (split (split (root ![0,1,4,2,3] 0) 5 0) 0 3) 1 4) 4 2) w229 (by decide +kernel)
theorem k231 : Valid (split (split (split (root ![0,1,4,2,3] 0) 5 0) 0 3) 1 4) := glue (split (split (split (root ![0,1,4,2,3] 0) 5 0) 0 3) 1 4) 2 4 k228 k230 (by decide +kernel)
def w232 : Proof := (.fork 1 3
(G (-23806) 95251 18985 (-100) (-100) 100 100 100 100 (-100) 100 (-100) 100 (-100) (-100))
(.fork 1 2
(G (-45148) 87898 15349 100 (-100) (-100) (-100) (-100) 100 (-100) (-100) 100 (-100) 100 (-100))
(.fork 1 5
(G (-42158) 89333 15565 100 (-100) (-100) (-100) (-100) 100 (-100) (-100) 100 (-100) 100 (-100))
(G (-26203) 94612 19025 (-30) (-30) 100 100 100 100 (-80) 80 (-100) 100 (-100) (-100)))))
theorem k233 : Valid (split (split (split (root ![0,1,4,2,3] 0) 5 0) 0 3) 4 1) := sound (split (split (split (root ![0,1,4,2,3] 0) 5 0) 0 3) 4 1) w232 (by decide +kernel)
theorem k234 : Valid (split (split (root ![0,1,4,2,3] 0) 5 0) 0 3) := glue (split (split (root ![0,1,4,2,3] 0) 5 0) 0 3) 1 4 k231 k233 (by decide +kernel)
def w235 : Proof := (.fork 2 5
(.fork 1 5
(.fork 3 5
(G (-17200) 80665 56545 (-100) 100 (-100) (-100) 100 (-100) 100 100 100 100 (-100) (-100))
(G (-18261) 82135 54041 (-100) (-100) 100 (-100) (-100) 100 100 (-100) (-100) (-100) 100 (-100)))
(G (-20021) 82820 52345 (-100) (-100) 100 (-100) (-100) 100 100 (-100) (-100) (-100) 100 (-100)))
(G (-23623) 81991 52148 (-100) (-100) 100 (-100) (-100) 100 100 (-100) (-100) (-100) 100 (-100)))
theorem k236 : Valid (split (split (split (split (split (split (split (root ![0,1,4,2,3] 0) 5 0) 3 0) 0 4) 1 4) 2 4) 3 4) 4 5) := sound (split (split (split (split (split (split (split (root ![0,1,4,2,3] 0) 5 0) 3 0) 0 4) 1 4) 2 4) 3 4) 4 5) w235 (by decide +kernel)
def w237 : Proof := (.fork 4 5
(.fork 2 5
(.fork 1 5
(G (-12116) 81819 56204 100 100 100 100 100 100 100 (-100) (-100) (-100) 100 (-100))
(.fork 1 2
(G (-13434) 81933 55736 100 100 100 100 100 100 100 (-100) (-100) (-100) 100 (-100))
(.fork 1 4
(G (-13239) 82388 55108 100 100 100 100 100 100 100 (-100) (-100) (-100) 100 (-100))
(.fork 0 1
(T 89000 1042)
(G (-13699) 82522 54794 100 100 100 100 100 100 100 (-100) (-100) (-100) 100 (-100))))))
(.fork 0 2
(T 89000 8333)
(.fork 1 4
(E 78512 43641 (-43948))
(.fork 1 5
(G (-14898) 81713 55687 100 100 100 100 100 100 100 (-100) (-100) (-100) 100 (-100))
(.fork 0 1
(T 91083 3125)
(E 77295 43517 (-46170)))))))
(.fork 0 4
(T 92792 4167)
(.fork 0 2
(T 91083 6250)
(.fork 1 5
(E 72952 44500 (-51940))
(.fork 1 4
(E 72225 44451 (-52987))
(.fork 0 1
(T 92125 2083)
(E 73716 44005 (-51279))))))))
theorem k238 : Valid (split (split (split (split (split (split (split (split (split (split (split (root ![0,1,4,2,3] 0) 5 0) 3 0) 0 4) 1 4) 2 4) 3 4) 5 4) 0 4) 1 4) 2 4) 3 4) := sound (split (split (split (split (split (split (split (split (split (split (split (root ![0,1,4,2,3] 0) 5 0) 3 0) 0 4) 1 4) 2 4) 3 4) 5 4) 0 4) 1 4) 2 4) 3 4) w237 (by decide +kernel)
def w239 : Proof := (.fork 1 5
(G (-12161) 82140 55724 100 100 100 100 100 100 100 (-100) (-100) (-100) 100 (-100))
(.fork 1 3
(G (-13257) 82573 54826 100 100 100 100 100 100 100 (-100) (-100) (-100) 100 (-100))
(.fork 1 2
(G (-13740) 82228 55225 100 100 100 100 100 100 100 (-100) (-100) (-100) 100 (-100))
(.fork 0 1
(T 89187 1042)
(G (-13718) 82681 54550 100 100 100 100 100 100 100 (-100) (-100) (-100) 100 (-100))))))
theorem k240 : Valid (split (split (split (split (split (split (split (split (split (split (split (split (root ![0,1,4,2,3] 0) 5 0) 3 0) 0 4) 1 4) 2 4) 3 4) 5 4) 0 4) 1 4) 2 4) 4 3) 2 5) := sound (split (split (split (split (split (split (split (split (split (split (split (split (root ![0,1,4,2,3] 0) 5 0) 3 0) 0 4) 1 4) 2 4) 3 4) 5 4) 0 4) 1 4) 2 4) 4 3) 2 5) w239 (by decide +kernel)
def w241 : Proof := (.fork 2 3
(.fork 1 3
(G (-14269) 82381 54861 100 100 100 100 100 100 100 (-100) (-100) (-100) 100 (-100))
(.fork 1 5
(G (-14759) 82025 55264 100 100 100 100 100 100 100 (-100) (-100) (-100) 100 (-100))
(.fork 0 2
(.fork 1 2
(E 89053 38690 (-23932))
(.fork 1 4
(E 86785 39595 (-30009))
(.fork 0 1
(T 93406 2604)
(E 88168 39045 (-26492)))))
(.fork 0 1
(.fork 1 4
(G (-14630) 82745 54214 100 100 100 100 100 100 100 (-100) (-100) (-100) 100 (-100))
(.fork 1 2
(G (-14811) 82642 54323 100 100 100 100 100 100 100 (-100) (-100) (-100) 100 (-100))
(T 92552 1563)))
(G (-14482) 82535 54573 100 100 100 100 100 100 100 (-100) (-100) (-100) 100 (-100))))))
(.fork 0 2
(T 91083 10417)
(.fork 1 5
(G (-15494) 81462 55892 100 100 100 100 100 100 100 (-100) (-100) (-100) 100 (-100))
(.fork 0 3
(.fork 1 3
(E 87699 40235 (-26270))
(.fork 1 4
(E 85229 41110 (-32341))
(.fork 0 1
(T 93406 4688)
(E 86406 40746 (-29558)))))
(.fork 0 1
(.fork 1 4
(G (-15394) 82189 54845 100 100 100 100 100 100 100 (-100) (-100) (-100) 100 (-100))
(.fork 1 3
(G (-15594) 82074 54961 100 100 100 100 100 100 100 (-100) (-100) (-100) 100 (-100))
(T 92552 3646)))
(E 79358 43278 (-42771)))))))
theorem k242 : Valid (split (split (split (split (split (split (split (split (split (split (split (split (root ![0,1,4,2,3] 0) 5 0) 3 0) 0 4) 1 4) 2 4) 3 4) 5 4) 0 4) 1 4) 2 4) 4 3) 5 2) := sound (split (split (split (split (split (split (split (split (split (split (split (split (root ![0,1,4,2,3] 0) 5 0) 3 0) 0 4) 1 4) 2 4) 3 4) 5 4) 0 4) 1 4) 2 4) 4 3) 5 2) w241 (by decide +kernel)
theorem k243 : Valid (split (split (split (split (split (split (split (split (split (split (split (root ![0,1,4,2,3] 0) 5 0) 3 0) 0 4) 1 4) 2 4) 3 4) 5 4) 0 4) 1 4) 2 4) 4 3) := glue (split (split (split (split (split (split (split (split (split (split (split (root ![0,1,4,2,3] 0) 5 0) 3 0) 0 4) 1 4) 2 4) 3 4) 5 4) 0 4) 1 4) 2 4) 4 3) 2 5 k240 k242 (by decide +kernel)
theorem k244 : Valid (split (split (split (split (split (split (split (split (split (split (root ![0,1,4,2,3] 0) 5 0) 3 0) 0 4) 1 4) 2 4) 3 4) 5 4) 0 4) 1 4) 2 4) := glue (split (split (split (split (split (split (split (split (split (split (root ![0,1,4,2,3] 0) 5 0) 3 0) 0 4) 1 4) 2 4) 3 4) 5 4) 0 4) 1 4) 2 4) 3 4 k238 k243 (by decide +kernel)
def w245 : Proof := (.fork 4 5
(.fork 1 5
(G (-12715) 81210 56950 100 100 100 100 100 100 100 (-100) (-100) (-100) 100 (-100))
(.fork 1 2
(G (-14285) 81158 56651 100 100 100 100 100 100 100 (-100) (-100) (-100) 100 (-100))
(.fork 1 3
(G (-13595) 82176 55338 100 100 100 100 100 100 100 (-100) (-100) (-100) 100 (-100))
(.fork 1 4
(G (-14108) 81814 55745 100 100 100 100 100 100 100 (-100) (-100) (-100) 100 (-100))
(.fork 0 1
(T 89000 3125)
(G (-14070) 82288 55052 100 100 100 100 100 100 100 (-100) (-100) (-100) 100 (-100)))))))
(.fork 1 2
(G (-16155) 80479 57115 100 100 100 100 100 100 100 (-100) (-100) (-100) 100 (-100))
(.fork 3 4
(.fork 0 4
(T 90896 12500)
(.fork 1 5
(G (-15887) 81013 56432 100 100 100 100 100 100 100 (-100) (-100) (-100) 100 (-100))
(.fork 0 3
(.fork 1 3
(E 90501 38634 (-17803))
(.fork 0 1
(T 92365 6771)
(E 89298 39424 (-21716))))
(.fork 0 1
(.fork 1 3
(G (-15882) 81636 55527 100 100 100 100 100 100 100 (-100) (-100) (-100) 100 (-100))
(T 91510 5729))
(G (-15607) 81564 55711 100 100 100 100 100 100 100 (-100) (-100) (-100) 100 (-100))))))
(.fork 1 3
(G (-14613) 81971 55383 100 100 100 100 100 100 100 (-100) (-100) (-100) 100 (-100))
(.fork 1 5
(G (-15132) 81597 55793 100 100 100 100 100 100 100 (-100) (-100) (-100) 100 (-100))
(.fork 0 4
(.fork 1 4
(E 91791 36836 (-14745))
(.fork 0 1
(T 92365 4688)
(E 90914 37503 (-18114))))
(.fork 0 1
(.fork 1 4
(G (-15095) 82219 54884 100 100 100 100 100 100 100 (-100) (-100) (-100) 100 (-100))
(T 91510 3646))
(G (-14835) 82137 55076 100 100 100 100 100 100 100 (-100) (-100) (-100) 100 (-100)))))))))
theorem k246 : Valid (split (split (split (split (split (split (split (split (split (split (split (root ![0,1,4,2,3] 0) 5 0) 3 0) 0 4) 1 4) 2 4) 3 4) 5 4) 0 4) 1 4) 4 2) 2 5) := sound (split (split (split (split (split (split (split (split (split (split (split (root ![0,1,4,2,3] 0) 5 0) 3 0) 0 4) 1 4) 2 4) 3 4) 5 4) 0 4) 1 4) 4 2) 2 5) w245 (by decide +kernel)
def w247 : Proof := (.fork 0 2
(.fork 1 2
(E 93750 34213 6357)
(.fork 1 5
(E 93842 34521 1388)
(.fork 3 4
(T 94688 16667)
(.fork 1 3
(E 93960 34170 (-1984))
(T 92979 12500)))))
(.fork 1 5
(G (-17230) 80162 57247 100 100 100 100 100 100 100 (-100) (-100) (-100) 100 (-100))
(.fork 3 4
(.fork 0 4
(T 92979 14583)
(.fork 1 2
(G (-17524) 80538 56626 100 100 100 100 100 100 100 (-100) (-100) (-100) 100 (-100))
(.fork 0 3
(.fork 1 3
(E 91142 38305 (-15030))
(.fork 0 1
(T 93406 7813)
(E 90234 38987 (-18381))))
(.fork 0 1
(.fork 1 3
(G (-16437) 81478 55598 100 100 100 100 100 100 100 (-100) (-100) (-100) 100 (-100))
(T 92552 6771))
(G (-16158) 81412 55777 100 100 100 100 100 100 100 (-100) (-100) (-100) 100 (-100))))))
(.fork 1 3
(G (-15680) 81681 55519 100 100 100 100 100 100 100 (-100) (-100) (-100) 100 (-100))
(.fork 1 2
(G (-16770) 81130 56007 100 100 100 100 100 100 100 (-100) (-100) (-100) 100 (-100))
(.fork 0 4
(.fork 1 4
(E 92342 36488 (-11896))
(.fork 0 1
(T 93406 5729)
(E 91738 37018 (-14626))))
(.fork 0 1
(.fork 1 4
(G (-15651) 82063 54961 100 100 100 100 100 100 100 (-100) (-100) (-100) 100 (-100))
(T 92552 4688))
(G (-15387) 81987 55148 100 100 100 100 100 100 100 (-100) (-100) (-100) 100 (-100)))))))))
theorem k248 : Valid (split (split (split (split (split (split (split (split (split (split (split (root ![0,1,4,2,3] 0) 5 0) 3 0) 0 4) 1 4) 2 4) 3 4) 5 4) 0 4) 1 4) 4 2) 5 2) := sound (split (split (split (split (split (split (split (split (split (split (split (root ![0,1,4,2,3] 0) 5 0) 3 0) 0 4) 1 4) 2 4) 3 4) 5 4) 0 4) 1 4) 4 2) 5 2) w247 (by decide +kernel)
theorem k249 : Valid (split (split (split (split (split (split (split (split (split (split (root ![0,1,4,2,3] 0) 5 0) 3 0) 0 4) 1 4) 2 4) 3 4) 5 4) 0 4) 1 4) 4 2) := glue (split (split (split (split (split (split (split (split (split (split (root ![0,1,4,2,3] 0) 5 0) 3 0) 0 4) 1 4) 2 4) 3 4) 5 4) 0 4) 1 4) 4 2) 2 5 k246 k248 (by decide +kernel)
theorem k250 : Valid (split (split (split (split (split (split (split (split (split (root ![0,1,4,2,3] 0) 5 0) 3 0) 0 4) 1 4) 2 4) 3 4) 5 4) 0 4) 1 4) := glue (split (split (split (split (split (split (split (split (split (root ![0,1,4,2,3] 0) 5 0) 3 0) 0 4) 1 4) 2 4) 3 4) 5 4) 0 4) 1 4) 2 4 k244 k249 (by decide +kernel)
def w251 : Proof := (.fork 1 5
(.fork 4 5
(G (-12611) 81293 56854 100 100 100 100 100 100 100 (-100) (-100) (-100) 100 (-100))
(.fork 2 4
(.fork 3 4
(.fork 1 4
(.fork 0 4
(T 89000 3125)
(G (-14007) 82333 55000 100 100 100 100 100 100 100 (-100) (-100) (-100) 100 (-100)))
(G (-13935) 81942 55600 100 100 100 100 100 100 100 (-100) (-100) (-100) 100 (-100)))
(G (-13472) 82267 55232 100 100 100 100 100 100 100 (-100) (-100) (-100) 100 (-100)))
(G (-14190) 81233 56568 100 100 100 100 100 100 100 (-100) (-100) (-100) 100 (-100))))
(.fork 0 1
(.fork 2 4
(.fork 1 4
(.fork 3 4
(T 90896 8333)
(G (-25355) 90471 34237 100 100 100 (-100) (-100) 100 100 (-100) (-100) (-100) 100 (-100)))
(G (-24117) 90697 34532 100 100 100 (-100) (-100) 100 100 (-100) (-100) (-100) 100 (-100)))
(G (-24092) 90344 35461 100 100 100 (-100) (-100) 100 100 (-100) (-100) (-100) 100 (-100)))
(.fork 2 4
(.fork 3 4
(.fork 4 5
(G (-15050) 81624 55776 100 100 100 100 100 100 100 (-100) (-100) (-100) 100 (-100))
(.fork 0 4
(T 91083 5208)
(G (-15124) 82025 55164 100 100 100 100 100 100 100 (-100) (-100) (-100) 100 (-100))))
(G (-14557) 81974 55393 100 100 100 100 100 100 100 (-100) (-100) (-100) 100 (-100)))
(G (-15276) 80924 56728 100 100 100 100 100 100 100 (-100) (-100) (-100) 100 (-100)))))
theorem k252 : Valid (split (split (split (split (split (split (split (split (split (split (split (root ![0,1,4,2,3] 0) 5 0) 3 0) 0 4) 1 4) 2 4) 3 4) 5 4) 0 4) 4 1) 1 2) 2 5) := sound (split (split (split (split (split (split (split (split (split (split (split (root ![0,1,4,2,3] 0) 5 0) 3 0) 0 4) 1 4) 2 4) 3 4) 5 4) 0 4) 4 1) 1 2) 2 5) w251 (by decide +kernel)
def w253 : Proof := (.fork 0 2
(.fork 2 4
(.fork 4 5
(E 94516 30753 11003)
(.fork 1 4
(.fork 3 4
(T 94688 12500)
(E 94657 31763 5575))
(G (-24799) 90219 35291 100 100 100 (-100) (-100) 100 100 (-100) (-100) (-100) 100 (-100))))
(G (-24107) 89782 36852 100 100 100 (-100) (-100) 100 100 (-100) (-100) (-100) 100 (-100)))
(.fork 0 1
(.fork 4 5
(G (-25054) 89856 36029 100 100 100 (-100) (-100) 100 100 (-100) (-100) (-100) 100 (-100))
(.fork 1 4
(.fork 3 4
(T 92979 10417)
(G (-26307) 89990 34782 100 100 100 (-100) (-100) 100 100 (-100) (-100) (-100) 100 (-100)))
(G (-25117) 90202 35109 100 100 100 (-100) (-100) 100 100 (-100) (-100) (-100) 100 (-100))))
(.fork 4 5
(G (-16443) 80544 56941 100 100 100 100 100 100 100 (-100) (-100) (-100) 100 (-100))
(.fork 3 4
(.fork 2 4
(.fork 0 4
(T 92125 6250)
(G (-15740) 81827 55286 100 100 100 100 100 100 100 (-100) (-100) (-100) 100 (-100)))
(G (-16872) 81025 56127 100 100 100 100 100 100 100 (-100) (-100) (-100) 100 (-100)))
(G (-15755) 81590 55631 100 100 100 100 100 100 100 (-100) (-100) (-100) 100 (-100))))))
theorem k254 : Valid (split (split (split (split (split (split (split (split (split (split (split (root ![0,1,4,2,3] 0) 5 0) 3 0) 0 4) 1 4) 2 4) 3 4) 5 4) 0 4) 4 1) 1 2) 5 2) := sound (split (split (split (split (split (split (split (split (split (split (split (root ![0,1,4,2,3] 0) 5 0) 3 0) 0 4) 1 4) 2 4) 3 4) 5 4) 0 4) 4 1) 1 2) 5 2) w253 (by decide +kernel)
theorem k255 : Valid (split (split (split (split (split (split (split (split (split (split (root ![0,1,4,2,3] 0) 5 0) 3 0) 0 4) 1 4) 2 4) 3 4) 5 4) 0 4) 4 1) 1 2) := glue (split (split (split (split (split (split (split (split (split (split (root ![0,1,4,2,3] 0) 5 0) 3 0) 0 4) 1 4) 2 4) 3 4) 5 4) 0 4) 4 1) 1 2) 2 5 k252 k254 (by decide +kernel)
def w256 : Proof := (.fork 2 5
(.fork 4 5
(G (-26190) 89786 35391 100 100 100 (-100) (-100) 100 100 (-100) (-100) (-100) 100 (-100))
(.fork 3 4
(.fork 2 4
(.fork 0 1
(.fork 1 4
(.fork 0 4
(T 88906 1042)
(G (-27036) 89828 34641 100 100 100 (-100) (-100) 100 100 (-100) (-100) (-100) 100 (-100)))
(G (-25768) 90335 34285 100 100 100 (-100) (-100) 100 100 (-100) (-100) (-100) 100 (-100)))
(.fork 0 4
(.fork 1 4
(T 89094 1042)
(G (-13198) 82810 54482 100 100 100 100 100 100 100 (-100) (-100) (-100) 100 (-100)))
(G (-13259) 82628 54743 100 100 100 100 100 100 100 (-100) (-100) (-100) 100 (-100))))
(G (-9887) 98520 (-13999) 100 100 100 100 (-100) (-100) (-66) 66 (-100) (-66) 100 (-66)))
(G (-26405) 90147 34297 100 100 100 (-100) (-100) 100 100 (-100) (-100) (-100) 100 (-100))))
(.fork 0 2
(.fork 2 4
(.fork 3 4
(.fork 4 5
(G (-24605) 90605 34428 100 100 100 (-100) (-100) 100 100 (-100) (-100) (-100) 100 (-100))
(.fork 1 4
(T 92792 5208)
(G (-25030) 90647 34008 100 100 100 (-100) (-100) 100 100 (-100) (-100) (-100) 100 (-100))))
(G (-24518) 90957 33551 100 100 100 (-100) (-100) 100 100 (-100) (-100) (-100) 100 (-100)))
(G (-23210) 91203 33812 100 100 100 (-100) (-100) 100 100 (-100) (-100) (-100) 100 (-100)))
(.fork 3 4
(.fork 4 5
(G (-10316) 98339 (-14934) 100 100 100 100 (-100) (-100) (-66) 66 (-100) (-66) 100 (-66))
(.fork 0 1
(.fork 1 4
(.fork 0 4
(T 90990 3125)
(G (-27061) 89823 34635 100 100 100 (-100) (-100) 100 100 (-100) (-100) (-100) 100 (-100)))
(G (-25794) 90330 34280 100 100 100 (-100) (-100) 100 100 (-100) (-100) (-100) 100 (-100)))
(.fork 0 4
(.fork 1 4
(T 91177 3125)
(G (-14325) 82503 54663 100 100 100 100 100 100 100 (-100) (-100) (-100) 100 (-100)))
(G (-14371) 82334 54905 100 100 100 100 100 100 100 (-100) (-100) (-100) 100 (-100)))))
(G (-26429) 90143 34290 100 100 100 (-100) (-100) 100 100 (-100) (-100) (-100) 100 (-100)))))
theorem k257 : Valid (split (split (split (split (split (split (split (split (split (split (split (root ![0,1,4,2,3] 0) 5 0) 3 0) 0 4) 1 4) 2 4) 3 4) 5 4) 0 4) 4 1) 2 1) 1 5) := sound (split (split (split (split (split (split (split (split (split (split (split (root ![0,1,4,2,3] 0) 5 0) 3 0) 0 4) 1 4) 2 4) 3 4) 5 4) 0 4) 4 1) 2 1) 1 5) w256 (by decide +kernel)
def w258 : Proof := (.fork 1 3
(.fork 2 4
(.fork 3 4
(.fork 1 4
(.fork 4 5
(G (-27900) 92609 25400 (-100) (-100) 100 100 100 100 (-100) 100 (-100) 100 (-100) (-100))
(.fork 0 4
(T 94688 2083)
(G (-28636) 92372 25444 (-100) (-100) 100 100 100 100 (-100) 100 (-100) 100 (-100) (-100))))
(G (-28045) 92709 24872 (-100) (-100) 100 100 100 100 (-100) 100 (-100) 100 (-100) (-100)))
(G (-26671) 93049 25111 (-100) (-100) 100 100 100 100 (-100) 100 (-100) 100 (-100) (-100)))
(G (-28458) 92536 25043 (-100) (-100) 100 100 100 100 (-100) 100 (-100) 100 (-100) (-100)))
(.fork 1 4
(.fork 2 4
(.fork 3 4
(.fork 4 5
(G (-23002) 91256 33811 100 (-100) (-100) 100 (-100) (-100) (-100) (-100) 100 (-100) 100 (-100))
(.fork 0 4
(.fork 1 4
(T 96396 2083)
(G (-24065) 91601 32096 100 (-100) (-100) 100 (-100) (-100) (-100) (-100) 100 (-100) 100 (-100)))
(G (-23808) 91497 32581 100 (-100) (-100) 100 (-100) (-100) (-100) (-100) 100 (-100) 100 (-100))))
(G (-23006) 91273 33763 100 (-100) (-100) 100 (-100) (-100) (-100) (-100) 100 (-100) 100 (-100)))
(G (-22816) 90838 35042 100 (-100) (-100) 100 (-100) (-100) (-100) (-100) 100 (-100) 100 (-100)))
(G (-22022) 90950 35259 100 (-100) (-100) 100 (-100) (-100) (-100) (-100) 100 (-100) 100 (-100))))
theorem k259 : Valid (split (split (split (split (split (split (split (split (split (split (split (split (root ![0,1,4,2,3] 0) 5 0) 3 0) 0 4) 1 4) 2 4) 3 4) 5 4) 0 4) 4 1) 2 1) 5 1) 0 1) := sound (split (split (split (split (split (split (split (split (split (split (split (split (root ![0,1,4,2,3] 0) 5 0) 3 0) 0 4) 1 4) 2 4) 3 4) 5 4) 0 4) 4 1) 2 1) 5 1) 0 1) w258 (by decide +kernel)
def w260 : Proof := (.fork 0 2
(.fork 2 4
(.fork 3 4
(.fork 4 5
(G (-28159) 92363 26005 (-100) (-100) 100 100 100 100 (-100) 100 (-100) 100 (-100) (-100))
(.fork 0 4
(.fork 1 4
(T 94688 3125)
(G (-28803) 92199 25881 (-100) (-100) 100 100 100 100 (-100) 100 (-100) 100 (-100) (-100)))
(G (-28860) 92063 26296 (-100) (-100) 100 100 100 100 (-100) 100 (-100) 100 (-100) (-100))))
(G (-27009) 92694 26044 (-100) (-100) 100 100 100 100 (-100) 100 (-100) 100 (-100) (-100)))
(G (-28799) 92175 25969 (-100) (-100) 100 100 100 100 (-100) 100 (-100) 100 (-100) (-100)))
(.fork 3 4
(.fork 0 5
(.fork 4 5
(G (-26802) 83136 48683 (-100) (-100) 100 (-100) (-100) 100 100 (-100) (-100) (-100) 100 (-100))
(.fork 0 4
(.fork 2 4
(.fork 1 4
(T 92885 1042)
(G (-28829) 83137 47510 (-100) (-100) 100 (-100) (-100) 100 100 (-100) (-100) (-100) 100 (-100)))
(G (-28810) 82909 47917 (-100) (-100) 100 (-100) (-100) 100 100 (-100) (-100) (-100) 100 (-100)))
(G (-28121) 82963 48232 (-100) (-100) 100 (-100) (-100) 100 100 (-100) (-100) (-100) 100 (-100))))
(.fork 0 1
(.fork 4 5
(G (-39665) 89724 19397 100 (-100) (-100) (-52) 52 (-100) (-84) 84 (-100) (-100) (-100) 100)
(.fork 2 4
(.fork 1 4
(.fork 0 4
(T 93500 1042)
(G (-27476) 94968 15037 (-100) 100 (-100) 20 (-20) (-100) (-20) (-20) 100 100 100 100))
(G (-27480) 94199 19274 (-100) 100 (-100) 0 0 (-100) 0 0 100 100 100 100))
(G (-27648) 94133 19354 (-100) 100 (-100) 0 0 (-100) 0 0 100 100 100 100)))
(.fork 0 4
(.fork 4 5
(G (-14197) 82609 54537 100 100 100 100 100 100 100 (-100) (-100) (-100) 100 (-100))
(.fork 2 4
(.fork 1 4
(T 92646 1042)
(G (-14414) 82907 54024 100 100 100 100 100 100 100 (-100) (-100) (-100) 100 (-100)))
(G (-14941) 82525 54465 100 100 100 100 100 100 100 (-100) (-100) (-100) 100 (-100))))
(G (-14243) 82440 54780 100 100 100 100 100 100 100 (-100) (-100) (-100) 100 (-100)))))
(G (-38885) 90220 18661 100 (-100) (-100) (-52) 52 (-100) (-84) 84 (-100) (-100) (-100) 100)))
theorem k261 : Valid (split (split (split (split (split (split (split (split (split (split (split (split (root ![0,1,4,2,3] 0) 5 0) 3 0) 0 4) 1 4) 2 4) 3 4) 5 4) 0 4) 4 1) 2 1) 5 1) 1 0) := sound (split (split (split (split (split (split (split (split (split (split (split (split (root ![0,1,4,2,3] 0) 5 0) 3 0) 0 4) 1 4) 2 4) 3 4) 5 4) 0 4) 4 1) 2 1) 5 1) 1 0) w260 (by decide +kernel)
theorem k262 : Valid (split (split (split (split (split (split (split (split (split (split (split (root ![0,1,4,2,3] 0) 5 0) 3 0) 0 4) 1 4) 2 4) 3 4) 5 4) 0 4) 4 1) 2 1) 5 1) := glue (split (split (split (split (split (split (split (split (split (split (split (root ![0,1,4,2,3] 0) 5 0) 3 0) 0 4) 1 4) 2 4) 3 4) 5 4) 0 4) 4 1) 2 1) 5 1) 0 1 k259 k261 (by decide +kernel)
theorem k263 : Valid (split (split (split (split (split (split (split (split (split (split (root ![0,1,4,2,3] 0) 5 0) 3 0) 0 4) 1 4) 2 4) 3 4) 5 4) 0 4) 4 1) 2 1) := glue (split (split (split (split (split (split (split (split (split (split (root ![0,1,4,2,3] 0) 5 0) 3 0) 0 4) 1 4) 2 4) 3 4) 5 4) 0 4) 4 1) 2 1) 1 5 k257 k262 (by decide +kernel)
theorem k264 : Valid (split (split (split (split (split (split (split (split (split (root ![0,1,4,2,3] 0) 5 0) 3 0) 0 4) 1 4) 2 4) 3 4) 5 4) 0 4) 4 1) := glue (split (split (split (split (split (split (split (split (split (root ![0,1,4,2,3] 0) 5 0) 3 0) 0 4) 1 4) 2 4) 3 4) 5 4) 0 4) 4 1) 1 2 k255 k263 (by decide +kernel)
theorem k265 : Valid (split (split (split (split (split (split (split (split (root ![0,1,4,2,3] 0) 5 0) 3 0) 0 4) 1 4) 2 4) 3 4) 5 4) 0 4) := glue (split (split (split (split (split (split (split (split (root ![0,1,4,2,3] 0) 5 0) 3 0) 0 4) 1 4) 2 4) 3 4) 5 4) 0 4) 1 4 k250 k264 (by decide +kernel)
def w266 : Proof := (.fork 0 2
(.fork 1 2
(G (-25472) 89459 36720 100 100 100 (-100) (-100) 100 100 (-100) (-100) (-100) 100 (-100))
(.fork 1 5
(G (-25435) 90010 35374 100 100 100 (-100) (-100) 100 100 (-100) (-100) (-100) 100 (-100))
(.fork 1 4
(G (-40684) 89189 19750 100 (-100) (-100) (-52) 52 (-100) (-84) 84 (-100) (-100) (-100) 100)
(G (-29551) 92164 25149 (-100) (-100) 100 100 100 100 (-100) 100 (-100) 100 (-100) (-100)))))
(.fork 1 5
(G (-40897) 89958 15329 100 (-100) (-100) (-66) 66 (-100) (-100) 66 (-66) (-100) (-100) 100)
(.fork 1 4
(G (-41012) 89118 19390 100 (-100) (-100) (-52) 52 (-100) (-84) 84 (-100) (-100) (-100) 100)
(G (-24428) 83341 49574 (-100) (-100) 100 (-100) (-100) 100 100 (-100) (-100) (-100) 100 (-100)))))
theorem k267 : Valid (split (split (split (split (split (split (split (split (root ![0,1,4,2,3] 0) 5 0) 3 0) 0 4) 1 4) 2 4) 3 4) 5 4) 4 0) := sound (split (split (split (split (split (split (split (split (root ![0,1,4,2,3] 0) 5 0) 3 0) 0 4) 1 4) 2 4) 3 4) 5 4) 4 0) w266 (by decide +kernel)
theorem k268 : Valid (split (split (split (split (split (split (split (root ![0,1,4,2,3] 0) 5 0) 3 0) 0 4) 1 4) 2 4) 3 4) 5 4) := glue (split (split (split (split (split (split (split (root ![0,1,4,2,3] 0) 5 0) 3 0) 0 4) 1 4) 2 4) 3 4) 5 4) 0 4 k265 k267 (by decide +kernel)
theorem k269 : Valid (split (split (split (split (split (split (root ![0,1,4,2,3] 0) 5 0) 3 0) 0 4) 1 4) 2 4) 3 4) := glue (split (split (split (split (split (split (root ![0,1,4,2,3] 0) 5 0) 3 0) 0 4) 1 4) 2 4) 3 4) 4 5 k236 k268 (by decide +kernel)
def w270 : Proof := (.fork 2 5
(.fork 1 5
(.fork 4 5
(G (-15369) 79892 58147 (-100) (-100) 100 (-100) (-100) 100 100 100 100 100 (-100) (-100))
(G (-7109) 94264 (-32616) 100 100 100 100 (-100) (-100) (-80) 80 (-100) (-80) 100 (-80)))
(.fork 1 3
(G (-5883) 94450 (-32319) 100 100 100 100 (-100) (-100) (-80) 80 (-100) (-80) 100 (-80))
(G (-19990) 83816 50746 (-100) (-100) 100 (-100) (-100) 100 100 (-100) (-100) (-100) 100 (-100))))
(.fork 2 3
(.fork 1 3
(G (-18264) 94256 27969 100 100 100 (-100) (-100) 100 100 (-100) (-100) (-100) 100 (-100))
(G (-21987) 83864 49834 (-100) (-100) 100 (-100) (-100) 100 100 (-100) (-100) (-100) 100 (-100)))
(G (-24137) 82364 51319 (-100) (-100) 100 (-100) (-100) 100 100 (-100) (-100) (-100) 100 (-100))))
theorem k271 : Valid (split (split (split (split (split (split (root ![0,1,4,2,3] 0) 5 0) 3 0) 0 4) 1 4) 2 4) 4 3) := sound (split (split (split (split (split (split (root ![0,1,4,2,3] 0) 5 0) 3 0) 0 4) 1 4) 2 4) 4 3) w270 (by decide +kernel)
theorem k272 : Valid (split (split (split (split (split (root ![0,1,4,2,3] 0) 5 0) 3 0) 0 4) 1 4) 2 4) := glue (split (split (split (split (split (root ![0,1,4,2,3] 0) 5 0) 3 0) 0 4) 1 4) 2 4) 3 4 k269 k271 (by decide +kernel)
def w273 : Proof := (G (-48677) 85077 19809 100 (-100) (-100) (-100) (-100) 100 (-100) (-100) 100 (-100) 100 (-100))
theorem k274 : Valid (split (split (split (split (split (root ![0,1,4,2,3] 0) 5 0) 3 0) 0 4) 1 4) 4 2) := sound (split (split (split (split (split (root ![0,1,4,2,3] 0) 5 0) 3 0) 0 4) 1 4) 4 2) w273 (by decide +kernel)
theorem k275 : Valid (split (split (split (split (root ![0,1,4,2,3] 0) 5 0) 3 0) 0 4) 1 4) := glue (split (split (split (split (root ![0,1,4,2,3] 0) 5 0) 3 0) 0 4) 1 4) 2 4 k272 k274 (by decide +kernel)
def w276 : Proof := (.fork 1 2
(G (-48321) 85870 17072 100 (-100) (-100) (-100) (-100) 100 (-100) (-100) 100 (-100) 100 (-100))
(.fork 1 5
(G (-45603) 87302 17283 100 (-100) (-100) (-100) (-100) 100 (-100) (-100) 100 (-100) 100 (-100))
(.fork 0 1
(G (-26887) 94039 20825 (-30) (-30) 100 100 100 100 (-80) 80 (-100) 100 (-100) (-100))
(G (-47194) 86778 15565 100 (-100) (-100) (-100) (-100) 100 (-100) (-100) 100 (-100) 100 (-100)))))
theorem k277 : Valid (split (split (split (split (root ![0,1,4,2,3] 0) 5 0) 3 0) 0 4) 4 1) := sound (split (split (split (split (root ![0,1,4,2,3] 0) 5 0) 3 0) 0 4) 4 1) w276 (by decide +kernel)
theorem k278 : Valid (split (split (split (root ![0,1,4,2,3] 0) 5 0) 3 0) 0 4) := glue (split (split (split (root ![0,1,4,2,3] 0) 5 0) 3 0) 0 4) 1 4 k275 k277 (by decide +kernel)
def w279 : Proof := (.fork 0 2
(.fork 1 2
(G (-50135) 85257 14758 100 (-100) (-100) (-100) (-100) 100 (-100) (-100) 100 (-100) 100 (-100))
(.fork 1 5
(G (-47639) 86661 14846 100 (-100) (-100) (-100) (-100) 100 (-100) (-100) 100 (-100) 100 (-100))
(.fork 1 4
(G (-49022) 86119 13431 100 (-100) (-100) (-100) (-100) 100 (-100) (-100) 100 (-100) 100 (-100))
(.fork 1 3
(G (-46787) 87605 11676 100 (-100) (-100) (-100) (-100) 100 (-100) (-100) 100 (-100) 100 (-100))
(G (-13902) 96217 23430 (-40) 40 (-100) 100 100 100 (-40) (-40) 100 100 (-100) (-100))))))
(.fork 1 5
(.fork 0 5
(G (-47560) 86660 15107 100 (-100) (-100) (-100) (-100) 100 (-100) (-100) 100 (-100) 100 (-100))
(.fork 0 3
(G (-49616) 86025 11745 100 (-100) (-100) (-100) (-100) 100 (-100) (-100) 100 (-100) 100 (-100))
(.fork 0 4
(G (-53345) 83317 14577 100 100 100 (-100) (-100) 100 (-100) (-100) 100 100 (-100) (-100))
(.fork 0 1
(G (-53142) 83722 12908 100 100 100 (-100) (-100) 100 (-100) (-100) 100 100 (-100) (-100))
(G (-64225) 8914 76129 (-100) (-100) 100 100 (-100) (-100) (-100) 100 (-100) 100 (-100) (-100))))))
(.fork 1 4
(.fork 0 3
(G (-49278) 86161 12168 100 (-100) (-100) (-100) (-100) 100 (-100) (-100) 100 (-100) 100 (-100))
(.fork 0 4
(G (-52289) 83965 14688 100 100 100 (-100) (-100) 100 (-100) (-100) 100 100 (-100) (-100))
(G (-64155) 10924 75926 (-100) (-100) 100 100 (-100) (-100) 100 100 100 100 (-100) (-100))))
(.fork 0 1
(.fork 1 3
(.fork 0 3
(G (-46251) 87994 10856 100 (-100) (-100) (-100) (-100) 100 (-100) (-100) 100 (-100) 100 (-100))
(.fork 2 4
(G 9547 98457 (-14663) (-80) 80 (-100) 100 (-100) (-100) (-30) (-30) 100 100 100 100)
(.fork 0 2
(G (-49305) 85918 13680 100 100 100 (-100) (-100) 100 (-100) (-100) 100 100 (-100) (-100))
(G 10084 97869 (-17889) (-30) (-30) 100 100 (-100) (-100) (-80) 80 (-100) 100 100 100))))
(G (-20849) 94363 25708 (-80) 80 (-100) 100 100 100 (-30) (-30) 100 100 (-100) (-100)))
(.fork 0 3
(.fork 1 3
(G (-47747) 87263 10267 100 (-100) (-100) (-100) (-100) 100 (-100) (-100) 100 (-100) 100 (-100))
(G (-63570) 10228 76513 (-100) (-100) 100 100 (-100) (-100) 100 100 100 100 (-100) (-100)))
(G (-65206) 7991 75394 (-100) (-100) 100 100 (-100) (-100) 100 100 100 100 (-100) (-100)))))))
theorem k280 : Valid (split (split (split (root ![0,1,4,2,3] 0) 5 0) 3 0) 4 0) := sound (split (split (split (root ![0,1,4,2,3] 0) 5 0) 3 0) 4 0) w279 (by decide +kernel)
theorem k281 : Valid (split (split (root ![0,1,4,2,3] 0) 5 0) 3 0) := glue (split (split (root ![0,1,4,2,3] 0) 5 0) 3 0) 0 4 k278 k280 (by decide +kernel)
theorem k282 : Valid (split (root ![0,1,4,2,3] 0) 5 0) := glue (split (root ![0,1,4,2,3] 0) 5 0) 0 3 k234 k281 (by decide +kernel)
theorem k283 : Valid (root ![0,1,4,2,3] 0) := glue (root ![0,1,4,2,3] 0) 0 5 k187 k282 (by decide +kernel)
def w284 : Proof := (.fork 0 5
(.fork 1 5
(.fork 2 5
(G (-14771) 82031 55252 (-66) 100 (-66) (-66) 66 (-100) 100 (-100) (-100) 100 100 100)
(G (-38649) 91204 13715 100 (-100) (-100) (-100) 100 (-100) (-100) 100 (-100) (-100) (-100) 100))
(G (-42257) 90064 10144 100 (-100) (-100) (-100) 100 (-100) (-100) 100 (-100) (-100) (-100) 100))
(.fork 0 3
(G (-41522) 90734 6579 100 (-100) (-100) (-100) 100 (-100) (-100) 100 (-100) (-100) (-100) 100)
(.fork 0 4
(.fork 1 4
(.fork 2 4
(G (-22519) 82684 51539 (-84) 84 (-100) (-52) 52 (-100) 100 (-100) (-100) 100 100 100)
(G (-50037) 84361 19480 100 (-100) (-100) (-100) (-100) 100 (-100) (-100) 100 (-100) 100 (-100)))
(G (-51932) 84120 15059 100 (-100) (-100) (-100) (-100) 100 (-100) (-100) 100 (-100) 100 (-100)))
(.fork 0 2
(G (-52324) 84198 13145 100 (-100) (-100) (-100) (-100) 100 (-100) (-100) 100 (-100) 100 (-100))
(.fork 0 5
(G (-51761) 84651 12447 100 (-100) (-100) (-100) (-100) 100 (-100) (-100) 100 (-100) 100 (-100))
(.fork 0 3
(G (-53474) 83995 9235 100 (-100) (-100) (-100) (-100) 100 (-100) (-100) 100 (-100) 100 (-100))
(.fork 0 4
(G (-56504) 81622 12046 100 100 100 (-100) (-100) 100 (-100) (-100) 100 100 (-100) (-100))
(G (-63999) 8520 76364 (-100) (-100) 100 100 (-100) (-100) (-100) 100 (-100) 100 (-100) (-100)))))))))
theorem k285 : Valid (root ![0,1,4,2,3] 1) := sound (root ![0,1,4,2,3] 1) w284 (by decide +kernel)
def w286 : Proof := (.fork 0 5
(.fork 1 5
(G (-11494) 83786 53365 (-66) 100 (-66) (-66) 66 (-100) 100 (-100) (-100) 100 100 100)
(.fork 1 3
(G (-13812) 86631 48002 (-60) 100 (-60) (-60) 60 (-100) 100 (-100) (-100) 100 100 100)
(.fork 1 4
(.fork 2 4
(G (-42255) 90052 10256 100 (-100) (-100) (-100) 100 (-100) (-100) 100 (-100) (-100) (-100) 100)
(G (-10740) 92812 (-35646) 100 100 100 100 (-100) (-100) (-60) 60 (-100) (-60) 100 (-60)))
(G (-50318) 85348 13558 100 (-100) (-100) (-100) (-100) 100 (-100) (-100) 100 (-100) 100 (-100)))))
(.fork 0 3
(.fork 1 3
(.fork 2 4
(G (-35042) 93548 4568 100 (-100) (-100) (-100) 100 (-100) (-100) 100 (-100) (-100) (-100) 100)
(G (-11448) 92452 (-36353) 100 100 100 100 (-100) (-100) (-60) 60 (-100) (-60) 100 (-60)))
(.fork 1 4
(.fork 2 4
(G (-41383) 90792 6653 100 (-100) (-100) (-100) 100 (-100) (-100) 100 (-100) (-100) (-100) 100)
(G (-11213) 92685 (-35828) 100 100 100 100 (-100) (-100) (-60) 60 (-100) (-60) 100 (-60)))
(G (-50473) 85702 10378 100 (-100) (-100) (-100) (-100) 100 (-100) (-100) 100 (-100) 100 (-100))))
(.fork 0 4
(.fork 1 4
(.fork 2 4
(G (-20034) 83679 50955 (-84) 84 (-100) (-52) 52 (-100) 100 (-100) (-100) 100 100 100)
(.fork 2 4
(G (-18858) 83318 51986 (-84) 84 (-100) (-52) 52 (-100) 100 (-100) (-100) 100 100 100)
(G (-50888) 84933 14027 100 (-100) (-100) (-100) (-100) 100 (-100) (-100) 100 (-100) 100 (-100))))
(G (-52509) 84206 12333 100 (-100) (-100) (-100) (-100) 100 (-100) (-100) 100 (-100) 100 (-100)))
(.fork 0 5
(G (-51733) 84859 11073 100 (-100) (-100) (-100) (-100) 100 (-100) (-100) 100 (-100) 100 (-100))
(.fork 0 3
(G (-53111) 84108 10248 100 100 100 (-100) 100 (-100) (-100) 100 (-100) 100 (-100) (-100))
(.fork 0 4
(G (-55993) 82166 10652 100 100 100 (-100) 100 (-100) (-100) 100 (-100) 100 (-100) (-100))
(G (-65118) 7633 75507 (-100) (-100) 100 100 (-100) (-100) (-100) 100 (-100) 100 (-100) (-100))))))))
theorem k287 : Valid (root ![0,1,4,2,3] 2) := sound (root ![0,1,4,2,3] 2) w286 (by decide +kernel)
def w288 : Proof := (.fork 0 5
(.fork 1 5
(G (-8926) 81896 56687 (-66) 100 (-66) (-66) 66 (-100) 100 (-100) (-100) 100 100 100)
(.fork 1 4
(G (-11928) 83299 54028 (-66) 100 (-66) (-66) 66 (-100) 100 (-100) (-100) 100 100 100)
(.fork 1 5
(G (-52151) 83894 15559 100 (-100) (-100) (-100) (-100) 100 (-100) (-100) 100 (-100) 100 (-100))
(.fork 0 1
(.fork 1 4
(G (-57835) 80904 10471 100 (-100) (-100) (-100) (-100) 100 (-100) (-100) 100 (-100) 100 (-100))
(G (-62778) 11835 76934 100 (-100) (-100) (-100) (-100) 100 (-100) 100 (-100) (-100) (-100) 100))
(G (-54473) 82846 13009 100 (-100) (-100) (-100) (-100) 100 (-100) (-100) 100 (-100) 100 (-100))))))
(.fork 0 4
(.fork 1 4
(G (-13380) 84431 51889 (-66) 100 (-66) (-66) 66 (-100) 100 (-100) (-100) 100 100 100)
(.fork 1 5
(G (-54489) 82646 14162 100 (-100) (-100) (-100) (-100) 100 (-100) (-100) 100 (-100) 100 (-100))
(G (-58557) 80439 10030 100 (-100) (-100) (-100) (-100) 100 (-100) (-100) 100 (-100) 100 (-100))))
(.fork 0 5
(.fork 1 5
(G (-53920) 83237 12816 100 (-100) (-100) (-100) (-100) 100 (-100) (-100) 100 (-100) 100 (-100))
(G (-59094) 80070 9832 100 100 100 (-100) (-100) 100 (-100) (-100) 100 100 (-100) (-100)))
(.fork 0 4
(G (-59480) 79880 9017 100 100 100 (-100) (-100) 100 (-100) (-100) 100 100 (-100) (-100))
(.fork 0 5
(G (-59881) 79667 8215 100 100 100 (-100) 100 (-100) (-100) 100 (-100) 100 (-100) (-100))
(.fork 0 4
(G (-60742) 79114 7168 100 100 100 (-100) 100 (-100) (-100) 100 (-100) 100 (-100) (-100))
(G (-67855) 5592 73243 100 (-100) (-100) (-100) (-100) 100 (-100) 100 (-100) (-100) (-100) 100)))))))
theorem k289 : Valid (root ![0,1,4,2,3] 3) := sound (root ![0,1,4,2,3] 3) w288 (by decide +kernel)
def w290 : Proof := (.fork 0 5
(.fork 1 5
(G (-3643) 80198 59624 (-66) 100 (-66) (-66) 66 (-100) 100 (-100) (-100) 100 100 100)
(.fork 1 5
(G (-5064) 80916 58540 (-66) 100 (-66) (-66) 66 (-100) 100 (-100) (-100) 100 100 100)
(.fork 0 1
(.fork 1 5
(.fork 2 5
(G (-5301) 72507 68663 (-100) 100 (-100) (-100) 100 (-100) 100 100 100 100 (-100) (-100))
(G (-60448) 79309 7495 100 100 100 (-100) (-100) 100 (-100) (-100) 100 100 (-100) (-100)))
(G (-61600) 78462 7013 100 100 100 (-100) (-100) 100 (-100) (-100) 100 100 (-100) (-100)))
(G (-5248) 81357 57909 (-66) 100 (-66) (-66) 66 (-100) 100 (-100) (-100) 100 100 100))))
(.fork 0 5
(.fork 1 5
(.fork 2 5
(G (-3591) 73526 67683 (-100) 100 (-100) (-100) 100 (-100) 100 100 100 100 (-100) (-100))
(.fork 2 5
(G (-3869) 74039 67106 (-100) 100 (-100) (-100) 100 (-100) 100 100 100 100 (-100) (-100))
(G (-59383) 80086 7734 100 100 100 (-100) (-100) 100 (-100) (-100) 100 100 (-100) (-100))))
(G (-60803) 79031 7560 100 100 100 (-100) (-100) 100 (-100) (-100) 100 100 (-100) (-100)))
(.fork 0 5
(G (-61006) 78916 7112 100 100 100 (-100) 100 (-100) (-100) 100 (-100) 100 (-100) (-100))
(.fork 0 4
(G (-62413) 77934 5559 100 100 100 (-100) 100 (-100) (-100) 100 (-100) 100 (-100) (-100))
(G (-67275) 4655 73840 100 (-100) (-100) (-100) (-100) 100 (-100) 100 (-100) (-100) (-100) 100)))))
theorem k291 : Valid (root ![0,1,4,2,3] 4) := sound (root ![0,1,4,2,3] 4) w290 (by decide +kernel)
def w292 : Proof := (G (-20361) 60351 77092 (-66) (-66) 100 (-66) (-100) 66 100 100 100 100 (-100) (-100))
theorem k293 : Valid (split (split (split (split (root ![0,1,3,4,2] 0) 1 4) 0 5) 2 5) 3 5) := sound (split (split (split (split (root ![0,1,3,4,2] 0) 1 4) 0 5) 2 5) 3 5) w292 (by decide +kernel)
def w294 : Proof := (.fork 3 4
(G (-35415) 24046 90374 100 (-100) (-100) (-100) (-100) 100 100 (-100) (-100) 100 100 100)
(.fork 2 3
(.fork 0 3
(.fork 1 3
(.fork 3 5
(G (-30268) 76615 56692 (-100) 100 (-100) 100 100 100 (-100) (-100) 100 100 (-100) (-100))
(.fork 3 4
(G (-39959) 71869 56905 (-100) (-100) 100 100 100 100 100 100 100 100 (-100) (-100))
(.fork 2 3
(.fork 0 3
(.fork 1 3
(.fork 3 5
(G (-41291) 73512 53768 (-100) 100 (-100) 100 100 100 (-100) (-100) 100 100 (-100) (-100))
(.fork 3 4
(G (-45507) 71267 53386 (-100) (-100) 100 100 100 100 100 100 100 100 (-100) (-100))
(.fork 2 3
(.fork 0 3
(.fork 1 3
(T 91760 94792)
(G (-45093) 71991 52763 (-100) 100 (-100) 100 100 100 (-100) (-100) 100 100 (-100) (-100)))
(G (-46911) 71409 51963 (-100) (-100) 100 100 100 100 100 100 100 100 (-100) (-100)))
(G (-46172) 71880 51974 (-100) (-100) 100 100 100 100 100 100 100 100 (-100) (-100)))))
(G (-39316) 73526 55210 (-100) 100 (-100) 100 100 100 (-100) (-100) 100 100 (-100) (-100)))
(G (-43124) 72336 53924 (-100) (-100) 100 100 100 100 100 100 100 100 (-100) (-100)))
(G (-41480) 73305 53906 (-100) (-100) 100 100 100 100 100 100 100 100 (-100) (-100)))))
(G (-25869) 76795 58594 (-100) 100 (-100) 100 100 100 (-100) (-100) 100 100 (-100) (-100)))
(G (-33563) 74230 57995 (-100) (-100) 100 100 100 100 100 100 100 100 (-100) (-100)))
(G (-38214) 27515 88219 100 (-100) (-100) (-100) (-100) 100 100 (-100) (-100) 100 100 100)))
theorem k295 : Valid (split (split (split (split (split (root ![0,1,3,4,2] 0) 1 4) 0 5) 2 5) 5 3) 0 4) := sound (split (split (split (split (split (root ![0,1,3,4,2] 0) 1 4) 0 5) 2 5) 5 3) 0 4) w294 (by decide +kernel)
def w296 : Proof := (.fork 0 3
(.fork 2 3
(.fork 3 4
(G (-20300) 79183 57602 (-100) 100 (-100) 100 100 100 (-100) (-100) 100 100 (-100) (-100))
(.fork 1 3
(.fork 3 5
(G (-29891) 78140 54778 (-100) 100 (-100) 100 100 100 (-100) (-100) 100 100 (-100) (-100))
(.fork 0 3
(.fork 2 3
(.fork 3 4
(G (-37469) 74599 55055 (-100) 100 (-100) 100 100 100 (-100) (-100) 100 100 (-100) (-100))
(.fork 1 3
(.fork 3 5
(G (-41144) 74180 52957 (-100) 100 (-100) 100 100 100 (-100) (-100) 100 100 (-100) (-100))
(.fork 0 3
(.fork 2 3
(.fork 3 4
(G (-44409) 72482 52671 (-100) 100 (-100) 100 100 100 (-100) (-100) 100 100 (-100) (-100))
(.fork 1 3
(T 91948 92708)
(G (-45023) 72306 52391 (-100) 100 (-100) 100 100 100 (-100) (-100) 100 100 (-100) (-100))))
(G (-43684) 73149 52355 (-100) 100 (-100) 100 100 100 (-100) (-100) 100 100 (-100) (-100)))
(G (-42891) 73391 52670 (-100) 100 (-100) 100 100 100 (-100) (-100) 100 100 (-100) (-100))))
(G (-39132) 74207 54424 (-100) 100 (-100) 100 100 100 (-100) (-100) 100 100 (-100) (-100))))
(G (-36171) 75992 54008 (-100) 100 (-100) 100 100 100 (-100) (-100) 100 100 (-100) (-100)))
(G (-33881) 76595 54637 (-100) 100 (-100) 100 100 100 (-100) (-100) 100 100 (-100) (-100))))
(G (-25320) 78373 56715 (-100) 100 (-100) 100 100 100 (-100) (-100) 100 100 (-100) (-100))))
(G (-22452) 47001 85363 (-100) 100 (-100) 100 100 100 100 (-100) (-100) (-100) (-100) 100))
(G (-12089) 83924 53015 (-100) 100 (-100) 100 100 100 (-100) (-100) 100 100 (-100) (-100)))
theorem k297 : Valid (split (split (split (split (split (root ![0,1,3,4,2] 0) 1 4) 0 5) 2 5) 5 3) 4 0) := sound (split (split (split (split (split (root ![0,1,3,4,2] 0) 1 4) 0 5) 2 5) 5 3) 4 0) w296 (by decide +kernel)
theorem k298 : Valid (split (split (split (split (root ![0,1,3,4,2] 0) 1 4) 0 5) 2 5) 5 3) := glue (split (split (split (split (root ![0,1,3,4,2] 0) 1 4) 0 5) 2 5) 5 3) 0 4 k295 k297 (by decide +kernel)
theorem k299 : Valid (split (split (split (root ![0,1,3,4,2] 0) 1 4) 0 5) 2 5) := glue (split (split (split (root ![0,1,3,4,2] 0) 1 4) 0 5) 2 5) 3 5 k293 k298 (by decide +kernel)
def w300 : Proof := (.fork 3 4
(G (-35753) 19081 91420 100 (-100) (-100) (-100) (-100) 100 100 (-100) (-100) 100 100 100)
(.fork 3 5
(G (-38104) 22087 89779 100 (-100) (-100) (-100) (-100) 100 100 (-100) (-100) 100 100 100)
(.fork 0 3
(.fork 1 3
(.fork 2 3
(.fork 3 4
(G (-54335) 21226 81223 (-100) (-100) 100 100 (-100) (-100) 100 100 100 100 (-100) (-100))
(.fork 3 5
(G (-55523) 22436 80086 (-100) (-100) 100 100 (-100) (-100) 100 100 100 100 (-100) (-100))
(.fork 0 3
(.fork 1 3
(.fork 2 3
(.fork 3 4
(G (-61590) 23647 75150 (-100) (-100) 100 100 (-100) (-100) 100 100 100 100 (-100) (-100))
(.fork 3 5
(G (-62223) 24270 74427 (-100) (-100) 100 100 (-100) (-100) 100 100 100 100 (-100) (-100))
(.fork 0 3
(.fork 1 3
(T 91760 96875)
(G (-45388) 71711 52891 (-100) 100 (-100) 100 100 100 (-100) (-100) 100 100 (-100) (-100)))
(G (-63246) 24104 73613 (-100) (-100) 100 100 (-100) (-100) 100 100 100 100 (-100) (-100)))))
(G (-42381) 72667 54067 (-100) 100 (-100) 100 100 100 (-100) (-100) 100 100 (-100) (-100)))
(G (-40153) 72957 55362 (-100) 100 (-100) 100 100 100 (-100) (-100) 100 100 (-100) (-100)))
(G (-57809) 22137 78537 (-100) (-100) 100 100 (-100) (-100) 100 100 100 100 (-100) (-100)))))
(G (-50670) 19576 83961 (-100) (-100) 100 100 (-100) (-100) 100 100 100 100 (-100) (-100)))
(G (-28470) 75789 58698 (-100) 100 (-100) 100 100 100 (-100) (-100) 100 100 (-100) (-100)))
(G (-46988) 18118 86394 (-100) (-100) 100 100 (-100) (-100) 100 100 100 100 (-100) (-100)))))
theorem k301 : Valid (split (split (split (split (split (root ![0,1,3,4,2] 0) 1 4) 0 5) 5 2) 2 4) 0 4) := sound (split (split (split (split (split (root ![0,1,3,4,2] 0) 1 4) 0 5) 5 2) 2 4) 0 4) w300 (by decide +kernel)
def w302 : Proof := (.fork 0 3
(.fork 3 5
(G (-21468) 81551 53746 (-100) 100 (-100) 100 100 100 (-100) (-100) 100 100 (-100) (-100))
(.fork 3 4
(G (-23217) 78324 57675 (-100) 100 (-100) 100 100 100 (-100) (-100) 100 100 (-100) (-100))
(.fork 1 3
(.fork 2 3
(.fork 0 3
(.fork 3 5
(G (-37054) 75438 54186 (-100) 100 (-100) 100 100 100 (-100) (-100) 100 100 (-100) (-100))
(.fork 3 4
(G (-38385) 74027 55197 (-100) 100 (-100) 100 100 100 (-100) (-100) 100 100 (-100) (-100))
(.fork 1 3
(.fork 2 3
(.fork 0 3
(.fork 3 5
(G (-43993) 72868 52487 (-100) 100 (-100) 100 100 100 (-100) (-100) 100 100 (-100) (-100))
(.fork 3 4
(G (-44717) 72198 52799 (-100) 100 (-100) 100 100 100 (-100) (-100) 100 100 (-100) (-100))
(.fork 1 3
(T 91948 94792)
(G (-45315) 72025 52527 (-100) 100 (-100) 100 100 100 (-100) (-100) 100 100 (-100) (-100)))))
(G (-43224) 73105 52795 (-100) 100 (-100) 100 100 100 (-100) (-100) 100 100 (-100) (-100)))
(G (-42209) 73331 53300 (-100) 100 (-100) 100 100 100 (-100) (-100) 100 100 (-100) (-100)))
(G (-39953) 73636 54603 (-100) 100 (-100) 100 100 100 (-100) (-100) 100 100 (-100) (-100)))))
(G (-34891) 76039 54779 (-100) 100 (-100) 100 100 100 (-100) (-100) 100 100 (-100) (-100)))
(G (-33081) 76569 55161 (-100) 100 (-100) 100 100 100 (-100) (-100) 100 100 (-100) (-100)))
(G (-27828) 77378 56906 (-100) 100 (-100) 100 100 100 (-100) (-100) 100 100 (-100) (-100)))))
(G (-14877) 83369 53182 (-100) 100 (-100) 100 100 100 (-100) (-100) 100 100 (-100) (-100)))
theorem k303 : Valid (split (split (split (split (split (root ![0,1,3,4,2] 0) 1 4) 0 5) 5 2) 2 4) 4 0) := sound (split (split (split (split (split (root ![0,1,3,4,2] 0) 1 4) 0 5) 5 2) 2 4) 4 0) w302 (by decide +kernel)
theorem k304 : Valid (split (split (split (split (root ![0,1,3,4,2] 0) 1 4) 0 5) 5 2) 2 4) := glue (split (split (split (split (root ![0,1,3,4,2] 0) 1 4) 0 5) 5 2) 2 4) 0 4 k301 k303 (by decide +kernel)
def w305 : Proof := (.fork 0 3
(.fork 2 3
(.fork 3 5
(G (-31317) 44136 84091 (-100) 100 (-100) 100 100 100 100 (-100) (-100) (-100) (-100) 100)
(.fork 1 3
(.fork 3 4
(G (-35937) 77047 52653 (-100) 100 (-100) 100 100 100 (-100) (-100) 100 100 (-100) (-100))
(.fork 0 3
(.fork 2 3
(.fork 3 5
(G (-41008) 48947 76958 (-100) 100 (-100) 100 100 100 100 (-100) (-100) (-100) (-100) 100)
(.fork 1 3
(.fork 3 4
(G (-43181) 73560 52194 (-100) 100 (-100) 100 100 100 (-100) (-100) 100 100 (-100) (-100))
(.fork 0 3
(.fork 2 3
(.fork 3 5
(G (-45085) 72820 51619 (-100) 100 (-100) 100 100 100 (-100) (-100) 100 100 (-100) (-100))
(.fork 1 3
(T 93938 95833)
(G (-45719) 72140 52015 (-100) 100 (-100) 100 100 100 (-100) (-100) 100 100 (-100) (-100))))
(G (-45279) 72955 51257 (-100) 100 (-100) 100 100 100 (-100) (-100) 100 100 (-100) (-100)))
(G (-44163) 73334 51690 (-100) 100 (-100) 100 100 100 (-100) (-100) 100 100 (-100) (-100))))
(G (-42604) 49374 75810 (-100) 100 (-100) 100 100 100 100 (-100) (-100) (-100) (-100) 100)))
(G (-41515) 48056 77247 (-100) 100 (-100) 100 100 100 100 (-100) (-100) (-100) (-100) 100))
(G (-38997) 48775 78104 (-100) 100 (-100) 100 100 100 100 (-100) (-100) (-100) (-100) 100)))
(G (-34354) 46421 81639 (-100) 100 (-100) 100 100 100 100 (-100) (-100) (-100) (-100) 100)))
(G (-30806) 81908 48396 (-100) 100 (-100) 100 100 100 (-100) (-100) 100 100 (-100) (-100)))
(G (-23733) 84610 47728 (-100) 100 (-100) 100 100 100 (-100) (-100) 100 100 (-100) (-100)))
theorem k306 : Valid (split (split (split (split (root ![0,1,3,4,2] 0) 1 4) 0 5) 5 2) 4 2) := sound (split (split (split (split (root ![0,1,3,4,2] 0) 1 4) 0 5) 5 2) 4 2) w305 (by decide +kernel)
theorem k307 : Valid (split (split (split (root ![0,1,3,4,2] 0) 1 4) 0 5) 5 2) := glue (split (split (split (root ![0,1,3,4,2] 0) 1 4) 0 5) 5 2) 2 4 k304 k306 (by decide +kernel)
theorem k308 : Valid (split (split (root ![0,1,3,4,2] 0) 1 4) 0 5) := glue (split (split (root ![0,1,3,4,2] 0) 1 4) 0 5) 2 5 k299 k307 (by decide +kernel)
def w309 : Proof := (.fork 3 5
(G (-48833) 13342 86240 100 100 100 100 (-100) (-100) (-100) (-100) 100 100 (-100) (-100))
(.fork 3 4
(G (-50172) 14702 85244 100 100 100 100 (-100) (-100) (-100) (-100) 100 100 (-100) (-100))
(.fork 0 3
(.fork 1 3
(.fork 2 3
(.fork 3 5
(G (-59224) 20866 77827 100 100 100 100 (-100) (-100) (-100) (-100) 100 100 (-100) (-100))
(.fork 3 4
(G (-59579) 21043 77508 100 100 100 100 (-100) (-100) (-100) (-100) 100 100 (-100) (-100))
(.fork 0 3
(.fork 1 3
(.fork 2 3
(.fork 3 5
(G (-64038) 23693 73060 100 100 100 100 (-100) (-100) (-100) (-100) 100 100 (-100) (-100))
(.fork 3 4
(G (-64133) 23690 72978 100 100 100 100 (-100) (-100) (-100) (-100) 100 100 (-100) (-100))
(.fork 0 3
(.fork 1 3
(T 91094 94792)
(G (-65160) 24158 71907 100 100 100 100 (-100) (-100) (-100) (-100) 100 100 (-100) (-100)))
(G (-64808) 23816 72338 100 100 100 100 (-100) (-100) (-100) (-100) 100 100 (-100) (-100)))))
(G (-61810) 22726 75253 100 100 100 100 (-100) (-100) (-100) (-100) 100 100 (-100) (-100)))
(G (-61877) 22119 75379 100 100 100 100 (-100) (-100) (-100) (-100) 100 100 (-100) (-100)))
(G (-61080) 21377 76239 100 100 100 100 (-100) (-100) (-100) (-100) 100 100 (-100) (-100)))))
(G (-54601) 18709 81662 100 100 100 100 (-100) (-100) (-100) (-100) 100 100 (-100) (-100)))
(G (-55235) 17318 81542 100 100 100 100 (-100) (-100) (-100) (-100) 100 100 (-100) (-100)))
(G (-53444) 15645 83060 100 100 100 100 (-100) (-100) (-100) (-100) 100 100 (-100) (-100)))))
theorem k310 : Valid (split (split (split (split (split (root ![0,1,3,4,2] 0) 1 4) 5 0) 0 4) 2 4) 4 5) := sound (split (split (split (split (split (root ![0,1,3,4,2] 0) 1 4) 5 0) 0 4) 2 4) 4 5) w309 (by decide +kernel)
def w311 : Proof := (.fork 3 4
(G (-46064) 13591 87712 100 100 100 100 (-100) (-100) (-100) (-100) 100 100 (-100) (-100))
(.fork 3 5
(G (-49133) 14645 85857 100 100 100 100 (-100) (-100) (-100) (-100) 100 100 (-100) (-100))
(.fork 0 3
(.fork 1 3
(.fork 2 3
(.fork 3 4
(G (-56959) 19929 79740 100 100 100 100 (-100) (-100) (-100) (-100) 100 100 (-100) (-100))
(.fork 3 5
(G (-58810) 20709 78183 100 100 100 100 (-100) (-100) (-100) (-100) 100 100 (-100) (-100))
(.fork 0 3
(.fork 1 3
(.fork 2 3
(.fork 3 4
(G (-62791) 23047 74338 100 100 100 100 (-100) (-100) (-100) (-100) 100 100 (-100) (-100))
(.fork 3 5
(G (-63717) 23471 73412 100 100 100 100 (-100) (-100) (-100) (-100) 100 100 (-100) (-100))
(.fork 0 3
(.fork 1 3
(T 90906 96875)
(G (-64748) 23932 72353 100 100 100 100 (-100) (-100) (-100) (-100) 100 100 (-100) (-100)))
(G (-64394) 23596 72778 100 100 100 100 (-100) (-100) (-100) (-100) 100 100 (-100) (-100)))))
(G (-61002) 22330 76027 100 100 100 100 (-100) (-100) (-100) (-100) 100 100 (-100) (-100)))
(G (-61099) 21741 76120 100 100 100 100 (-100) (-100) (-100) (-100) 100 100 (-100) (-100)))
(G (-60303) 21028 76951 100 100 100 100 (-100) (-100) (-100) (-100) 100 100 (-100) (-100)))))
(G (-53290) 18277 82620 100 100 100 100 (-100) (-100) (-100) (-100) 100 100 (-100) (-100)))
(G (-54005) 16985 82431 100 100 100 100 (-100) (-100) (-100) (-100) 100 100 (-100) (-100)))
(G (-52281) 15472 83829 100 100 100 100 (-100) (-100) (-100) (-100) 100 100 (-100) (-100)))))
theorem k312 : Valid (split (split (split (split (split (root ![0,1,3,4,2] 0) 1 4) 5 0) 0 4) 2 4) 5 4) := sound (split (split (split (split (split (root ![0,1,3,4,2] 0) 1 4) 5 0) 0 4) 2 4) 5 4) w311 (by decide +kernel)
theorem k313 : Valid (split (split (split (split (root ![0,1,3,4,2] 0) 1 4) 5 0) 0 4) 2 4) := glue (split (split (split (split (root ![0,1,3,4,2] 0) 1 4) 5 0) 0 4) 2 4) 4 5 k310 k312 (by decide +kernel)
def w314 : Proof := (.fork 3 5
(G (-23371) 81657 52782 (-100) 100 (-100) 100 100 100 (-100) (-100) 100 100 (-100) (-100))
(.fork 2 3
(.fork 0 3
(.fork 1 3
(.fork 3 4
(G (-36527) 75512 54441 (-100) 100 (-100) 100 100 100 (-100) (-100) 100 100 (-100) (-100))
(.fork 3 5
(G (-38395) 74985 53881 (-100) 100 (-100) 100 100 100 (-100) (-100) 100 100 (-100) (-100))
(.fork 2 3
(.fork 0 3
(.fork 1 3
(.fork 3 4
(G (-43654) 72809 52850 (-100) 100 (-100) 100 100 100 (-100) (-100) 100 100 (-100) (-100))
(.fork 3 5
(G (-44663) 72582 52318 (-100) 100 (-100) 100 100 100 (-100) (-100) 100 100 (-100) (-100))
(.fork 2 3
(.fork 0 3
(.fork 1 3
(T 93083 95833)
(G (-45986) 71767 52295 (-100) 100 (-100) 100 100 100 (-100) (-100) 100 100 (-100) (-100)))
(G (-45875) 71697 52488 (-100) 100 (-100) 100 100 100 (-100) (-100) 100 100 (-100) (-100)))
(G (-45797) 72212 51847 (-100) 100 (-100) 100 100 100 (-100) (-100) 100 100 (-100) (-100)))))
(G (-41510) 73109 54147 (-100) 100 (-100) 100 100 100 (-100) (-100) 100 100 (-100) (-100)))
(G (-41038) 73008 54641 (-100) 100 (-100) 100 100 100 (-100) (-100) 100 100 (-100) (-100)))
(G (-41269) 74097 52976 (-100) 100 (-100) 100 100 100 (-100) (-100) 100 100 (-100) (-100)))))
(G (-31652) 76330 56320 (-100) 100 (-100) 100 100 100 (-100) (-100) 100 100 (-100) (-100)))
(G (-29503) 76387 57399 (-100) 100 (-100) 100 100 100 (-100) (-100) 100 100 (-100) (-100)))
(G (-31569) 78938 52651 (-100) 100 (-100) 100 100 100 (-100) (-100) 100 100 (-100) (-100))))
theorem k315 : Valid (split (split (split (split (root ![0,1,3,4,2] 0) 1 4) 5 0) 0 4) 4 2) := sound (split (split (split (split (root ![0,1,3,4,2] 0) 1 4) 5 0) 0 4) 4 2) w314 (by decide +kernel)
theorem k316 : Valid (split (split (split (root ![0,1,3,4,2] 0) 1 4) 5 0) 0 4) := glue (split (split (split (root ![0,1,3,4,2] 0) 1 4) 5 0) 0 4) 2 4 k313 k315 (by decide +kernel)
def w317 : Proof := (.fork 0 3
(.fork 3 5
(G (-24508) 81113 53105 (-100) 100 (-100) 100 100 100 (-100) (-100) 100 100 (-100) (-100))
(.fork 2 3
(.fork 3 4
(G (-31150) 75592 57581 (-100) 100 (-100) 100 100 100 (-100) (-100) 100 100 (-100) (-100))
(.fork 1 3
(.fork 0 3
(.fork 3 5
(G (-39502) 74630 53573 (-100) 100 (-100) 100 100 100 (-100) (-100) 100 100 (-100) (-100))
(.fork 2 3
(.fork 3 4
(G (-42240) 72614 54250 (-100) 100 (-100) 100 100 100 (-100) (-100) 100 100 (-100) (-100))
(.fork 1 3
(.fork 0 3
(.fork 3 5
(G (-45293) 72389 52042 (-100) 100 (-100) 100 100 100 (-100) (-100) 100 100 (-100) (-100))
(.fork 2 3
(.fork 3 4
(G (-46523) 71496 52192 (-100) 100 (-100) 100 100 100 (-100) (-100) 100 100 (-100) (-100))
(.fork 1 3
(.fork 0 3
(T 94313 94792)
(G (-47951) 71330 51115 (-100) 100 (-100) 100 100 100 (-100) (-100) 100 100 (-100) (-100)))
(G (-46620) 71570 52003 (-100) 100 (-100) 100 100 100 (-100) (-100) 100 100 (-100) (-100))))
(G (-46416) 72019 51564 (-100) 100 (-100) 100 100 100 (-100) (-100) 100 100 (-100) (-100))))
(G (-45518) 72227 52070 (-100) 100 (-100) 100 100 100 (-100) (-100) 100 100 (-100) (-100)))
(G (-42672) 72731 53752 (-100) 100 (-100) 100 100 100 (-100) (-100) 100 100 (-100) (-100))))
(G (-42386) 73733 52602 (-100) 100 (-100) 100 100 100 (-100) (-100) 100 100 (-100) (-100))))
(G (-39745) 74409 53699 (-100) 100 (-100) 100 100 100 (-100) (-100) 100 100 (-100) (-100)))
(G (-33338) 75609 56319 (-100) 100 (-100) 100 100 100 (-100) (-100) 100 100 (-100) (-100))))
(G (-33218) 78305 52582 (-100) 100 (-100) 100 100 100 (-100) (-100) 100 100 (-100) (-100))))
(.fork 0 2
(G (-26205) 82198 50564 (-100) 100 (-100) 100 100 100 (-100) (-100) 100 100 (-100) (-100))
(G (-59169) 10239 79964 100 100 100 100 (-100) (-100) (-100) (-100) 100 100 (-100) (-100))))
theorem k318 : Valid (split (split (split (root ![0,1,3,4,2] 0) 1 4) 5 0) 4 0) := sound (split (split (split (root ![0,1,3,4,2] 0) 1 4) 5 0) 4 0) w317 (by decide +kernel)
theorem k319 : Valid (split (split (root ![0,1,3,4,2] 0) 1 4) 5 0) := glue (split (split (root ![0,1,3,4,2] 0) 1 4) 5 0) 0 4 k316 k318 (by decide +kernel)
theorem k320 : Valid (split (root ![0,1,3,4,2] 0) 1 4) := glue (split (root ![0,1,3,4,2] 0) 1 4) 0 5 k308 k319 (by decide +kernel)
def w321 : Proof := (.fork 3 5
(G (-18402) 64903 73817 (-66) (-66) 100 (-66) (-100) 66 100 100 100 100 (-100) (-100))
(.fork 0 3
(.fork 1 3
(.fork 2 3
(.fork 3 4
(G (-27099) 54128 79598 (-100) 100 (-100) 100 100 100 100 (-100) (-100) (-100) (-100) 100)
(.fork 3 5
(G (-29971) 54151 78545 (-100) 100 (-100) 100 100 100 100 (-100) (-100) (-100) (-100) 100)
(.fork 0 3
(.fork 1 3
(.fork 2 3
(.fork 3 4
(G (-38524) 74730 54142 (-100) 100 (-100) 100 100 100 (-100) (-100) 100 100 (-100) (-100))
(.fork 3 5
(G (-40511) 74693 52724 (-100) 100 (-100) 100 100 100 (-100) (-100) 100 100 (-100) (-100))
(.fork 0 3
(.fork 1 3
(.fork 2 3
(.fork 3 4
(G (-44686) 72562 52325 (-100) 100 (-100) 100 100 100 (-100) (-100) 100 100 (-100) (-100))
(T 92896 91667))
(G (-44045) 73241 51921 (-100) 100 (-100) 100 100 100 (-100) (-100) 100 100 (-100) (-100)))
(G (-42704) 73666 52437 (-100) 100 (-100) 100 100 100 (-100) (-100) 100 100 (-100) (-100)))
(G (-42232) 73911 52475 (-100) 100 (-100) 100 100 100 (-100) (-100) 100 100 (-100) (-100)))))
(G (-38123) 52339 76205 (-100) 100 (-100) 100 100 100 100 (-100) (-100) (-100) (-100) 100))
(G (-34280) 77057 53732 (-100) 100 (-100) 100 100 100 (-100) (-100) 100 100 (-100) (-100)))
(G (-32822) 77680 53745 (-100) 100 (-100) 100 100 100 (-100) (-100) 100 100 (-100) (-100)))))
(G (-24589) 51514 82108 (-100) 100 (-100) 100 100 100 100 (-100) (-100) (-100) (-100) 100))
(G (-16191) 84619 50769 (-100) 100 (-100) 100 100 100 (-100) (-100) 100 100 (-100) (-100)))
(G (-11774) 86352 49038 (-100) 100 (-100) 100 100 100 (-100) (-100) 100 100 (-100) (-100))))
theorem k322 : Valid (split (split (split (split (root ![0,1,3,4,2] 0) 4 1) 0 5) 1 5) 2 5) := sound (split (split (split (split (root ![0,1,3,4,2] 0) 4 1) 0 5) 1 5) 2 5) w321 (by decide +kernel)
def w323 : Proof := (.fork 0 3
(.fork 1 3
(.fork 2 3
(.fork 3 5
(G (-28066) 81589 50552 (-100) 100 (-100) 100 100 100 (-100) (-100) 100 100 (-100) (-100))
(.fork 3 4
(G (-30334) 78466 54064 (-100) 100 (-100) 100 100 100 (-100) (-100) 100 100 (-100) (-100))
(.fork 0 3
(.fork 1 3
(.fork 2 3
(.fork 3 5
(G (-40304) 51461 75679 (-100) 100 (-100) 100 100 100 100 (-100) (-100) (-100) (-100) 100)
(.fork 3 4
(G (-40740) 74165 53289 (-100) 100 (-100) 100 100 100 (-100) (-100) 100 100 (-100) (-100))
(.fork 0 3
(.fork 1 3
(.fork 2 3
(.fork 3 5
(G (-44956) 72964 51529 (-100) 100 (-100) 100 100 100 (-100) (-100) 100 100 (-100) (-100))
(.fork 3 4
(G (-45591) 72285 51927 (-100) 100 (-100) 100 100 100 (-100) (-100) 100 100 (-100) (-100))
(T 94979 93750)))
(G (-45156) 73099 51162 (-100) 100 (-100) 100 100 100 (-100) (-100) 100 100 (-100) (-100)))
(G (-43455) 73664 51820 (-100) 100 (-100) 100 100 100 (-100) (-100) 100 100 (-100) (-100)))
(G (-43022) 73910 51831 (-100) 100 (-100) 100 100 100 (-100) (-100) 100 100 (-100) (-100)))))
(G (-40938) 50493 75990 (-100) 100 (-100) 100 100 100 100 (-100) (-100) (-100) (-100) 100))
(G (-36430) 77126 52196 (-100) 100 (-100) 100 100 100 (-100) (-100) 100 100 (-100) (-100)))
(G (-35186) 77778 52081 (-100) 100 (-100) 100 100 100 (-100) (-100) 100 100 (-100) (-100)))))
(G (-30060) 82457 47930 (-100) 100 (-100) 100 100 100 (-100) (-100) 100 100 (-100) (-100)))
(G (-21932) 85390 47196 (-100) 100 (-100) 100 100 100 (-100) (-100) 100 100 (-100) (-100)))
(G (-18191) 87446 44969 (-100) 100 (-100) 100 100 100 (-100) (-100) 100 100 (-100) (-100)))
theorem k324 : Valid (split (split (split (split (root ![0,1,3,4,2] 0) 4 1) 0 5) 1 5) 5 2) := sound (split (split (split (split (root ![0,1,3,4,2] 0) 4 1) 0 5) 1 5) 5 2) w323 (by decide +kernel)
theorem k325 : Valid (split (split (split (root ![0,1,3,4,2] 0) 4 1) 0 5) 1 5) := glue (split (split (split (root ![0,1,3,4,2] 0) 4 1) 0 5) 1 5) 2 5 k322 k324 (by decide +kernel)
def w326 : Proof := (.fork 1 3
(.fork 0 3
(.fork 2 3
(.fork 3 5
(G (-24075) 81442 52797 (-100) 100 (-100) 100 100 100 (-100) (-100) 100 100 (-100) (-100))
(.fork 3 4
(G (-29770) 78032 54997 (-100) 100 (-100) 100 100 100 (-100) (-100) 100 100 (-100) (-100))
(.fork 1 3
(.fork 0 3
(.fork 2 3
(.fork 3 5
(G (-37803) 75376 53753 (-100) 100 (-100) 100 100 100 (-100) (-100) 100 100 (-100) (-100))
(.fork 3 4
(G (-40454) 73905 53866 (-100) 100 (-100) 100 100 100 (-100) (-100) 100 100 (-100) (-100))
(.fork 1 3
(.fork 0 3
(.fork 2 3
(.fork 3 5
(G (-44203) 72844 52343 (-100) 100 (-100) 100 100 100 (-100) (-100) 100 100 (-100) (-100))
(.fork 3 4
(G (-45443) 72153 52238 (-100) 100 (-100) 100 100 100 (-100) (-100) 100 100 (-100) (-100))
(.fork 1 3
(T 96021 93750)
(G (-46444) 72019 51539 (-100) 100 (-100) 100 100 100 (-100) (-100) 100 100 (-100) (-100)))))
(G (-44723) 72974 51717 (-100) 100 (-100) 100 100 100 (-100) (-100) 100 100 (-100) (-100)))
(G (-43561) 73355 52168 (-100) 100 (-100) 100 100 100 (-100) (-100) 100 100 (-100) (-100)))
(G (-42609) 73605 52600 (-100) 100 (-100) 100 100 100 (-100) (-100) 100 100 (-100) (-100)))))
(G (-39228) 75668 52302 (-100) 100 (-100) 100 100 100 (-100) (-100) 100 100 (-100) (-100)))
(G (-36303) 76596 53057 (-100) 100 (-100) 100 100 100 (-100) (-100) 100 100 (-100) (-100)))
(G (-34585) 77194 53338 (-100) 100 (-100) 100 100 100 (-100) (-100) 100 100 (-100) (-100)))))
(G (-27990) 82248 49516 (-100) 100 (-100) 100 100 100 (-100) (-100) 100 100 (-100) (-100)))
(G (-20191) 84991 48672 (-100) 100 (-100) 100 100 100 (-100) (-100) 100 100 (-100) (-100)))
(.fork 1 2
(G (-20584) 86459 45839 (-100) 100 (-100) 100 100 100 (-100) (-100) 100 100 (-100) (-100))
(.fork 0 1
(.fork 1 4
(G (-18310) 80284 56738 100 100 100 100 100 100 (-100) (-100) 100 100 (-100) (-100))
(G (-18028) 90972 37403 (-80) 80 (-100) 100 100 100 (-30) (-30) 100 100 (-100) (-100)))
(G (-59645) 13409 79137 100 100 100 100 (-100) (-100) (-100) (-100) 100 100 (-100) (-100)))))
theorem k327 : Valid (split (split (split (root ![0,1,3,4,2] 0) 4 1) 0 5) 5 1) := sound (split (split (split (root ![0,1,3,4,2] 0) 4 1) 0 5) 5 1) w326 (by decide +kernel)
theorem k328 : Valid (split (split (root ![0,1,3,4,2] 0) 4 1) 0 5) := glue (split (split (root ![0,1,3,4,2] 0) 4 1) 0 5) 1 5 k325 k327 (by decide +kernel)
def w329 : Proof := (.fork 1 3
(.fork 3 5
(G (-27235) 81527 51104 (-100) 100 (-100) 100 100 100 (-100) (-100) 100 100 (-100) (-100))
(.fork 2 3
(.fork 3 4
(G (-32316) 76772 55334 (-100) 100 (-100) 100 100 100 (-100) (-100) 100 100 (-100) (-100))
(.fork 0 3
(.fork 1 3
(.fork 3 5
(G (-39904) 75003 52747 (-100) 100 (-100) 100 100 100 (-100) (-100) 100 100 (-100) (-100))
(.fork 2 3
(.fork 3 4
(G (-41908) 73240 53662 (-100) 100 (-100) 100 100 100 (-100) (-100) 100 100 (-100) (-100))
(.fork 0 3
(.fork 1 3
(.fork 3 5
(G (-45306) 72594 51744 (-100) 100 (-100) 100 100 100 (-100) (-100) 100 100 (-100) (-100))
(.fork 2 3
(.fork 3 4
(G (-46191) 71815 52048 (-100) 100 (-100) 100 100 100 (-100) (-100) 100 100 (-100) (-100))
(.fork 0 3
(.fork 1 3
(T 96208 94792)
(G (-47288) 71646 51290 (-100) 100 (-100) 100 100 100 (-100) (-100) 100 100 (-100) (-100)))
(G (-47502) 71577 51188 (-100) 100 (-100) 100 100 100 (-100) (-100) 100 100 (-100) (-100))))
(G (-46390) 72226 51297 (-100) 100 (-100) 100 100 100 (-100) (-100) 100 100 (-100) (-100))))
(G (-44325) 72845 52239 (-100) 100 (-100) 100 100 100 (-100) (-100) 100 100 (-100) (-100)))
(G (-44662) 72740 52098 (-100) 100 (-100) 100 100 100 (-100) (-100) 100 100 (-100) (-100))))
(G (-42562) 74118 51913 (-100) 100 (-100) 100 100 100 (-100) (-100) 100 100 (-100) (-100))))
(G (-38053) 75580 53288 (-100) 100 (-100) 100 100 100 (-100) (-100) 100 100 (-100) (-100)))
(G (-38281) 75545 53175 (-100) 100 (-100) 100 100 100 (-100) (-100) 100 100 (-100) (-100))))
(G (-34527) 78846 50904 (-100) 100 (-100) 100 100 100 (-100) (-100) 100 100 (-100) (-100))))
(.fork 1 2
(G (-27169) 82988 48732 (-100) 100 (-100) 100 100 100 (-100) (-100) 100 100 (-100) (-100))
(.fork 1 5
(G (-61976) 13981 77223 100 100 100 100 (-100) (-100) (-100) (-100) 100 100 (-100) (-100))
(.fork 0 1
(.fork 1 4
(G (-20505) 79479 57119 100 100 100 100 100 100 (-100) (-100) 100 100 (-100) (-100))
(G (-34028) 90495 25549 (-30) (-30) 100 100 100 100 (-80) 80 (-100) 100 (-100) (-100)))
(G (-22515) 78243 58061 100 100 100 100 100 100 (-100) (-100) 100 100 (-100) (-100))))))
theorem k330 : Valid (split (split (split (root ![0,1,3,4,2] 0) 4 1) 5 0) 0 3) := sound (split (split (split (root ![0,1,3,4,2] 0) 4 1) 5 0) 0 3) w329 (by decide +kernel)
def w331 : Proof := (.fork 0 2
(.fork 1 2
(G (-27850) 84339 45949 (-100) 100 (-100) 100 100 100 (-100) (-100) 100 100 (-100) (-100))
(.fork 1 5
(G (-59211) 11706 79731 100 100 100 100 (-100) (-100) (-100) (-100) 100 100 (-100) (-100))
(.fork 1 3
(G (-62614) 11609 77102 100 100 100 100 (-100) (-100) (-100) (-100) 100 100 (-100) (-100))
(.fork 1 4
(G (-62108) 9432 77805 100 100 100 100 (-100) (-100) (-100) (-100) 100 100 (-100) (-100))
(G (-22985) 91067 34328 (-80) 80 (-100) 100 100 100 (-30) (-30) 100 100 (-100) (-100))))))
(.fork 1 5
(G (-61142) 10392 78445 100 100 100 100 (-100) (-100) (-100) (-100) 100 100 (-100) (-100))
(.fork 0 4
(.fork 1 3
(G (-63367) 10806 76602 100 100 100 100 (-100) (-100) (-100) (-100) 100 100 (-100) (-100))
(.fork 1 4
(G (-62848) 8635 77302 100 100 100 100 (-100) (-100) (-100) (-100) 100 100 (-100) (-100))
(.fork 1 2
(G (-64186) 8034 76260 100 100 100 100 (-100) (-100) (-100) (-100) 100 100 (-100) (-100))
(.fork 0 1
(G (-29022) 94983 11661 (-60) (-60) 100 100 100 100 (-60) 60 (-100) 100 (-100) (-100))
(G (-14776) 81303 56315 100 100 100 100 100 100 (-100) (-100) 100 100 (-100) (-100))))))
(.fork 1 3
(G (-65734) 9563 74750 100 100 100 100 (-100) (-100) (-100) (-100) 100 100 (-100) (-100))
(.fork 0 1
(.fork 1 2
(G (-65244) 7245 75437 100 100 100 100 (-100) (-100) (-100) (-100) 100 100 (-100) (-100))
(.fork 1 4
(G (-67044) 6149 73941 100 100 100 100 (-100) (-100) (-100) (-100) 100 100 (-100) (-100))
(G 22363 96464 (-13947) (-80) 80 (-100) 100 (-100) (-100) (-30) (-30) 100 100 100 100)))
(G (-66113) 6260 74765 100 100 100 100 (-100) (-100) (-100) (-100) 100 100 (-100) (-100)))))))
theorem k332 : Valid (split (split (split (root ![0,1,3,4,2] 0) 4 1) 5 0) 3 0) := sound (split (split (split (root ![0,1,3,4,2] 0) 4 1) 5 0) 3 0) w331 (by decide +kernel)
theorem k333 : Valid (split (split (root ![0,1,3,4,2] 0) 4 1) 5 0) := glue (split (split (root ![0,1,3,4,2] 0) 4 1) 5 0) 0 3 k330 k332 (by decide +kernel)
theorem k334 : Valid (split (root ![0,1,3,4,2] 0) 4 1) := glue (split (root ![0,1,3,4,2] 0) 4 1) 0 5 k328 k333 (by decide +kernel)
theorem k335 : Valid (root ![0,1,3,4,2] 0) := glue (root ![0,1,3,4,2] 0) 1 4 k320 k334 (by decide +kernel)
end Tetra.Far.Fast
