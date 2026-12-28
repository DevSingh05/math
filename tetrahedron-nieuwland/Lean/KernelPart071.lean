import KernelTree
namespace Tetra.Far.Fast
set_option maxHeartbeats 2000000
set_option maxRecDepth 8192
-- 464 terminal cells.
def w9727 : Proof := (.fork 3 5
(G 1045 70369 71043 (-100) 100 (-100) 100 66 66 100 (-100) (-100) 66 100 66)
(.fork 1 3
(.fork 2 3
(G (-33410) 86963 36348 100 (-100) (-100) (-100) 100 (-100) 66 100 66 100 66 66)
(G 1036 74915 66231 (-100) 100 (-100) 100 66 66 100 (-100) (-100) 66 100 66))
(G (-17962) 93105 31761 (-100) 100 (-100) 100 (-100) (-100) 100 (-100) (-100) (-100) (-100) 100)))
theorem k9728 : Valid (split (split (split (split (split (split (split (split (split (root ![1,3,4,2,0] 0) 1 5) 2 5) 0 5) 3 5) 0 4) 1 4) 4 5) 1 5) 2 5) := sound (split (split (split (split (split (split (split (split (split (root ![1,3,4,2,0] 0) 1 5) 2 5) 0 5) 3 5) 0 4) 1 4) 4 5) 1 5) 2 5) w9727 (by decide +kernel)
def w9729 : Proof := (.fork 1 3
(.fork 3 5
(.fork 0 5
(T 39583 (-8333))
(.fork 0 3
(T 42708 (-10417))
(.fork 0 4
(T 44792 (-6250))
(.fork 0 1
(T 43750 (-8333))
(.fork 0 2
(T 45833 (-4167))
(G (-4096) 80465 59234 100 100 100 100 100 100 100 (-100) (-100) (-100) 100 (-100)))))))
(G 15964 68602 70985 (-60) (-60) 100 100 (-100) (-100) 100 100 100 (-60) (-100) 60))
(.fork 0 5
(T 37500 (-4167))
(.fork 0 4
(T 41667 (-4167))
(.fork 0 1
(T 39583 (-4167))
(.fork 0 3
(T 42708 (-6250))
(.fork 0 2
(T 44792 (-2083))
(G (-4700) 79786 60101 100 100 100 100 100 100 100 (-100) (-100) (-100) 100 (-100))))))))
theorem k9730 : Valid (split (split (split (split (split (split (split (split (split (split (root ![1,3,4,2,0] 0) 1 5) 2 5) 0 5) 3 5) 0 4) 1 4) 4 5) 1 5) 5 2) 2 4) := sound (split (split (split (split (split (split (split (split (split (split (root ![1,3,4,2,0] 0) 1 5) 2 5) 0 5) 3 5) 0 4) 1 4) 4 5) 1 5) 5 2) 2 4) w9729 (by decide +kernel)
def w9731 : Proof := (.fork 3 5
(.fork 0 5
(G (-10359) 77334 62548 (-100) (-100) 100 (-100) (-100) 100 100 100 100 100 (-100) (-100))
(.fork 0 2
(G (-11759) 77903 61586 (-100) (-100) 100 (-100) (-100) 100 100 100 100 100 (-100) (-100))
(.fork 0 3
(.fork 2 3
(T 41667 (-8333))
(.fork 0 1
(G (-12794) 77768 61550 (-100) (-100) 100 (-100) (-100) 100 100 100 100 100 (-100) (-100))
(.fork 2 5
(T 43229 (-5208))
(G (-15494) 83786 52344 100 100 100 100 100 100 (-100) 100 (-100) 100 (-100) (-100)))))
(.fork 0 1
(.fork 1 3
(.fork 2 5
(T 43229 (-3125))
(G (-15755) 83455 52792 100 100 100 100 100 100 (-100) 100 (-100) 100 (-100) (-100)))
(.fork 2 5
(T 42188 (-1042))
(G (-3601) 81216 58233 100 100 100 100 100 100 100 (-100) (-100) (-100) (-100) 100)))
(.fork 0 4
(.fork 2 5
(T 44792 (-2083))
(G (-16498) 83538 52433 100 100 100 100 100 100 (-100) 100 (-100) 100 (-100) (-100)))
(.fork 0 5
(.fork 2 5
(T 43750 (-2083))
(G (-49467) 76456 41323 100 (-100) (-100) (-100) 100 (-100) (-100) 100 (-100) 100 100 100))
(G (-4832) 83998 54046 100 (-100) (-100) 100 (-100) (-100) 100 100 100 (-100) 100 (-100))))))))
(G (-11327) 86691 48541 66 (-66) (-100) 100 (-66) (-66) (-100) 100 (-100) 100 100 100))
theorem k9732 : Valid (split (split (split (split (split (split (split (split (split (split (split (root ![1,3,4,2,0] 0) 1 5) 2 5) 0 5) 3 5) 0 4) 1 4) 4 5) 1 5) 5 2) 4 2) 1 2) := sound (split (split (split (split (split (split (split (split (split (split (split (root ![1,3,4,2,0] 0) 1 5) 2 5) 0 5) 3 5) 0 4) 1 4) 4 5) 1 5) 5 2) 4 2) 1 2) w9731 (by decide +kernel)
def w9733 : Proof := (.fork 1 3
(.fork 3 5
(.fork 0 5
(T 37500 (-8333))
(.fork 0 3
(T 40625 (-10417))
(.fork 0 1
(T 41667 (-8333))
(.fork 0 2
(T 42708 (-4167))
(.fork 0 4
(T 44792 (-4167))
(G (-3884) 80328 59433 100 100 100 100 100 100 100 (-100) (-100) (-100) 100 (-100)))))))
(G (-10771) 87096 47940 66 (-66) (-100) 100 (-66) (-66) (-100) 100 (-100) 100 100 100))
(.fork 0 5
(T 35417 (-4167))
(.fork 0 1
(T 37500 (-4167))
(.fork 0 3
(T 40625 (-6250))
(.fork 0 2
(T 41667 (-2083))
(.fork 0 4
(T 43750 (-2083))
(G (-4508) 79635 60316 100 100 100 100 100 100 100 (-100) (-100) (-100) 100 (-100))))))))
theorem k9734 : Valid (split (split (split (split (split (split (split (split (split (split (split (root ![1,3,4,2,0] 0) 1 5) 2 5) 0 5) 3 5) 0 4) 1 4) 4 5) 1 5) 5 2) 4 2) 2 1) := sound (split (split (split (split (split (split (split (split (split (split (split (root ![1,3,4,2,0] 0) 1 5) 2 5) 0 5) 3 5) 0 4) 1 4) 4 5) 1 5) 5 2) 4 2) 2 1) w9733 (by decide +kernel)
theorem k9735 : Valid (split (split (split (split (split (split (split (split (split (split (root ![1,3,4,2,0] 0) 1 5) 2 5) 0 5) 3 5) 0 4) 1 4) 4 5) 1 5) 5 2) 4 2) := glue (split (split (split (split (split (split (split (split (split (split (root ![1,3,4,2,0] 0) 1 5) 2 5) 0 5) 3 5) 0 4) 1 4) 4 5) 1 5) 5 2) 4 2) 1 2 k9732 k9734 (by decide +kernel)
theorem k9736 : Valid (split (split (split (split (split (split (split (split (split (root ![1,3,4,2,0] 0) 1 5) 2 5) 0 5) 3 5) 0 4) 1 4) 4 5) 1 5) 5 2) := glue (split (split (split (split (split (split (split (split (split (root ![1,3,4,2,0] 0) 1 5) 2 5) 0 5) 3 5) 0 4) 1 4) 4 5) 1 5) 5 2) 2 4 k9730 k9735 (by decide +kernel)
theorem k9737 : Valid (split (split (split (split (split (split (split (split (root ![1,3,4,2,0] 0) 1 5) 2 5) 0 5) 3 5) 0 4) 1 4) 4 5) 1 5) := glue (split (split (split (split (split (split (split (split (root ![1,3,4,2,0] 0) 1 5) 2 5) 0 5) 3 5) 0 4) 1 4) 4 5) 1 5) 2 5 k9728 k9736 (by decide +kernel)
def w9738 : Proof := (.fork 2 4
(G (-38310) 85581 34760 100 (-100) (-100) (-100) 100 (-100) 66 100 66 100 66 66)
(.fork 2 5
(.fork 3 5
(.fork 1 5
(.fork 0 5
(T 37500 (-4167))
(G (-47537) 73573 48242 100 (-100) (-100) 100 52 52 (-100) 100 (-100) 100 84 84))
(G (-15168) 83099 53521 100 100 100 100 100 100 (-100) 100 (-100) 100 (-100) (-100)))
(G (-14988) 84669 51054 100 100 100 100 100 100 (-100) 100 (-100) 100 (-100) (-100)))
(G (-16136) 84214 51455 100 100 100 100 100 100 (-100) 100 (-100) 100 (-100) (-100))))
theorem k9739 : Valid (split (split (split (split (split (split (split (split (root ![1,3,4,2,0] 0) 1 5) 2 5) 0 5) 3 5) 0 4) 1 4) 4 5) 5 1) := sound (split (split (split (split (split (split (split (split (root ![1,3,4,2,0] 0) 1 5) 2 5) 0 5) 3 5) 0 4) 1 4) 4 5) 5 1) w9738 (by decide +kernel)
theorem k9740 : Valid (split (split (split (split (split (split (split (root ![1,3,4,2,0] 0) 1 5) 2 5) 0 5) 3 5) 0 4) 1 4) 4 5) := glue (split (split (split (split (split (split (split (root ![1,3,4,2,0] 0) 1 5) 2 5) 0 5) 3 5) 0 4) 1 4) 4 5) 1 5 k9737 k9739 (by decide +kernel)
def w9741 : Proof := (.fork 2 4
(G (-6388) 87931 47194 100 (-100) (-100) 100 (-100) (-100) 100 100 100 (-100) 100 (-100))
(.fork 2 5
(G (-35307) 85281 38479 100 (-100) (-100) (-66) 66 (-100) 100 100 100 (-66) 100 (-66))
(G (-18605) 84884 49483 100 100 100 100 100 100 (-100) 100 (-100) 100 (-100) (-100))))
theorem k9742 : Valid (split (split (split (split (split (split (split (root ![1,3,4,2,0] 0) 1 5) 2 5) 0 5) 3 5) 0 4) 1 4) 5 4) := sound (split (split (split (split (split (split (split (root ![1,3,4,2,0] 0) 1 5) 2 5) 0 5) 3 5) 0 4) 1 4) 5 4) w9741 (by decide +kernel)
theorem k9743 : Valid (split (split (split (split (split (split (root ![1,3,4,2,0] 0) 1 5) 2 5) 0 5) 3 5) 0 4) 1 4) := glue (split (split (split (split (split (split (root ![1,3,4,2,0] 0) 1 5) 2 5) 0 5) 3 5) 0 4) 1 4) 4 5 k9740 k9742 (by decide +kernel)
def w9744 : Proof := (.fork 4 5
(.fork 3 5
(.fork 0 5
(T 16667 (-4167))
(.fork 0 3
(T 22917 (-6250))
(.fork 0 1
(T 22917 (-2083))
(G (-22307) 91967 32318 (-100) 100 (-100) 100 (-100) (-100) 100 (-100) (-100) (-100) (-100) 100))))
(.fork 1 3
(.fork 2 3
(G (-31923) 86277 39206 100 (-100) (-100) (-100) 100 (-100) 66 100 66 100 66 66)
(.fork 0 5
(T 29167 (-14583))
(.fork 0 2
(T 31250 (-10417))
(G (-14790) 88346 44456 (-100) 100 (-100) (-50) (-100) 50 100 (-100) (-100) (-100) (-50) 50))))
(.fork 0 5
(T 22917 (-10417))
(.fork 0 1
(T 22917 (-6250))
(G 3633 71316 70006 (-40) (-100) 40 (-100) 100 (-100) 100 (-100) (-100) (-100) (-40) 40)))))
(.fork 1 3
(.fork 2 3
(G (-18710) 90098 39145 100 (-100) (-100) (-100) (-100) 100 (-100) 100 (-100) (-100) (-100) 100)
(.fork 2 4
(G (-23377) 87584 42220 100 (-100) (-100) (-100) (-100) 100 (-100) 100 (-100) (-100) (-100) 100)
(.fork 0 2
(T 31250 (-8333))
(.fork 0 3
(T 34375 (-10417))
(G (-1829) 79808 60228 100 100 100 100 100 100 100 (-100) (-100) (-100) 100 (-100))))))
(.fork 2 4
(.fork 0 1
(.fork 1 4
(G (-2265) 78093 62421 100 100 100 100 100 100 100 (-100) (-100) (-100) 100 (-100))
(T 22917 (-4167)))
(G (-2883) 78770 61538 100 100 100 100 100 100 100 (-100) (-100) (-100) 100 (-100)))
(.fork 0 1
(T 22917 (-4167))
(.fork 0 2
(T 29167 (-4167))
(G (-2218) 78751 61591 100 100 100 100 100 100 100 (-100) (-100) (-100) 100 (-100)))))))
theorem k9745 : Valid (split (split (split (split (split (split (split (split (root ![1,3,4,2,0] 0) 1 5) 2 5) 0 5) 3 5) 0 4) 4 1) 1 5) 2 5) := sound (split (split (split (split (split (split (split (split (root ![1,3,4,2,0] 0) 1 5) 2 5) 0 5) 3 5) 0 4) 4 1) 1 5) 2 5) w9744 (by decide +kernel)
def w9746 : Proof := (.fork 2 5
(.fork 1 2
(.fork 3 5
(.fork 4 5
(G (-8106) 82133 56466 (-100) (-100) 100 (-100) 100 (-100) (-100) 100 (-100) 100 (-100) (-100))
(.fork 0 2
(G (-9334) 82622 55557 100 100 100 100 100 100 (-100) 100 (-100) (-100) (-100) 100)
(T 34375 (-4167))))
(.fork 0 3
(G (-7562) 83283 54834 100 100 100 100 100 100 (-100) (-100) 100 100 (-100) (-100))
(.fork 0 2
(G (-8162) 82368 56114 100 100 100 100 100 100 (-100) (-100) 100 100 (-100) (-100))
(T 35417 (-6250)))))
(T 32292 (-10417)))
(.fork 1 2
(.fork 0 2
(G (-1751) 81408 58049 100 100 100 100 100 100 100 (-100) (-100) (-100) (-100) 100)
(.fork 2 3
(.fork 0 3
(G (-8003) 83627 54245 100 100 100 100 100 100 (-100) (-100) 100 100 (-100) (-100))
(.fork 0 5
(G (-8639) 82733 55503 100 100 100 100 100 100 (-100) (-100) 100 100 (-100) (-100))
(.fork 0 1
(G (-8812) 83217 54747 100 100 100 100 100 100 (-100) (-100) 100 100 (-100) (-100))
(T 38021 (-5208)))))
(.fork 0 5
(G (-2111) 80737 58966 100 100 100 100 100 100 100 (-100) (-100) (-100) (-100) 100)
(.fork 0 1
(G (-1866) 81186 58356 100 100 100 100 100 100 100 (-100) (-100) (-100) (-100) 100)
(.fork 0 2
(G (-2446) 80805 58860 100 100 100 100 100 100 100 (-100) (-100) (-100) (-100) 100)
(T 38542 (-3125)))))))
(.fork 1 5
(.fork 0 3
(G (-7642) 83265 54850 100 100 100 100 100 100 (-100) (-100) 100 100 (-100) (-100))
(.fork 0 5
(G (-9641) 83645 53950 100 100 100 100 100 100 (-100) 100 (-100) (-100) (-100) 100)
(.fork 0 2
(G (-9443) 83905 53580 100 100 100 100 100 100 (-100) 100 (-100) (-100) (-100) 100)
(T 36458 (-5208)))))
(.fork 0 3
(E 42872 (-45656) 77959)
(.fork 0 2
(E 40078 (-46925) 78688)
(T 34375 (-9375)))))))
theorem k9747 : Valid (split (split (split (split (split (split (split (split (split (split (split (split (root ![1,3,4,2,0] 0) 1 5) 2 5) 0 5) 3 5) 0 4) 4 1) 1 5) 5 2) 1 3) 3 5) 4 5) 0 5) := sound (split (split (split (split (split (split (split (split (split (split (split (split (root ![1,3,4,2,0] 0) 1 5) 2 5) 0 5) 3 5) 0 4) 4 1) 1 5) 5 2) 1 3) 3 5) 4 5) 0 5) w9746 (by decide +kernel)
def w9748 : Proof := (.fork 1 2
(.fork 2 5
(.fork 0 3
(.fork 2 3
(.fork 3 5
(.fork 1 5
(T 39063 (-7292))
(E 43779 (-43996) 78408))
(E 45978 (-42906) 77750))
(.fork 1 5
(.fork 2 5
(T 39583 (-5208))
(G (-2008) 81647 57704 100 100 100 100 100 100 100 (-100) (-100) (-100) (-100) 100))
(E 43287 (-44212) 78559)))
(.fork 1 5
(.fork 0 5
(.fork 2 5
(T 40104 (-3125))
(G (-2692) 81184 58326 100 100 100 100 100 100 100 (-100) (-100) (-100) (-100) 100))
(G (-2945) 81419 57985 100 100 100 100 100 100 100 (-100) (-100) (-100) (-100) 100))
(G (-2282) 81660 57676 100 100 100 100 100 100 100 (-100) (-100) (-100) (-100) 100)))
(G (-2091) 81876 57375 100 100 100 100 100 100 100 (-100) (-100) (-100) (-100) 100))
(.fork 0 3
(.fork 3 5
(.fork 2 5
(T 36458 (-9375))
(E 36687 (-46802) 80396))
(E 39489 (-45557) 79782))
(.fork 0 1
(.fork 2 5
(T 36458 (-9375))
(E 30951 (-48261) 81932))
(.fork 2 5
(.fork 0 5
(T 39583 (-5208))
(G (-2294) 81946 57267 100 100 100 100 100 100 100 (-100) (-100) (-100) (-100) 100))
(G (-1647) 82170 56969 100 100 100 100 100 100 100 (-100) (-100) (-100) (-100) 100)))))
theorem k9749 : Valid (split (split (split (split (split (split (split (split (split (split (split (split (split (root ![1,3,4,2,0] 0) 1 5) 2 5) 0 5) 3 5) 0 4) 4 1) 1 5) 5 2) 1 3) 3 5) 4 5) 5 0) 0 2) := sound (split (split (split (split (split (split (split (split (split (split (split (split (split (root ![1,3,4,2,0] 0) 1 5) 2 5) 0 5) 3 5) 0 4) 4 1) 1 5) 5 2) 1 3) 3 5) 4 5) 5 0) 0 2) w9748 (by decide +kernel)
def w9750 : Proof := (.fork 0 3
(.fork 2 3
(T 37500 (-12500))
(.fork 1 2
(.fork 2 5
(T 40625 (-6250))
(G (-14372) 83416 53247 100 100 100 100 100 100 (-100) 100 (-100) 100 (-100) (-100)))
(T 37500 (-10417))))
(.fork 0 1
(.fork 1 2
(.fork 2 5
(T 39583 (-6250))
(G (-14008) 83236 53625 100 100 100 100 100 100 (-100) 100 (-100) 100 (-100) (-100)))
(T 36458 (-10417)))
(.fork 0 4
(.fork 2 5
(T 40625 (-4167))
(G (-14676) 83093 53668 100 100 100 100 100 100 (-100) 100 (-100) 100 (-100) (-100)))
(.fork 0 5
(.fork 2 5
(T 41667 (-4167))
(G (-48889) 77180 40658 100 (-100) (-100) (-100) 100 (-100) (-100) 100 (-100) 100 100 100))
(G (-4319) 83933 54191 100 (-100) (-100) 100 (-100) (-100) 100 100 100 (-100) 100 (-100))))))
theorem k9751 : Valid (split (split (split (split (split (split (split (split (split (split (split (split (split (root ![1,3,4,2,0] 0) 1 5) 2 5) 0 5) 3 5) 0 4) 4 1) 1 5) 5 2) 1 3) 3 5) 4 5) 5 0) 2 0) := sound (split (split (split (split (split (split (split (split (split (split (split (split (split (root ![1,3,4,2,0] 0) 1 5) 2 5) 0 5) 3 5) 0 4) 4 1) 1 5) 5 2) 1 3) 3 5) 4 5) 5 0) 2 0) w9750 (by decide +kernel)
theorem k9752 : Valid (split (split (split (split (split (split (split (split (split (split (split (split (root ![1,3,4,2,0] 0) 1 5) 2 5) 0 5) 3 5) 0 4) 4 1) 1 5) 5 2) 1 3) 3 5) 4 5) 5 0) := glue (split (split (split (split (split (split (split (split (split (split (split (split (root ![1,3,4,2,0] 0) 1 5) 2 5) 0 5) 3 5) 0 4) 4 1) 1 5) 5 2) 1 3) 3 5) 4 5) 5 0) 0 2 k9749 k9751 (by decide +kernel)
theorem k9753 : Valid (split (split (split (split (split (split (split (split (split (split (split (root ![1,3,4,2,0] 0) 1 5) 2 5) 0 5) 3 5) 0 4) 4 1) 1 5) 5 2) 1 3) 3 5) 4 5) := glue (split (split (split (split (split (split (split (split (split (split (split (root ![1,3,4,2,0] 0) 1 5) 2 5) 0 5) 3 5) 0 4) 4 1) 1 5) 5 2) 1 3) 3 5) 4 5) 0 5 k9747 k9752 (by decide +kernel)
def w9754 : Proof := (G (-11357) 84117 52872 66 (-66) (-100) 100 (-66) (-66) (-100) 100 (-100) 100 100 100)
theorem k9755 : Valid (split (split (split (split (split (split (split (split (split (split (split (root ![1,3,4,2,0] 0) 1 5) 2 5) 0 5) 3 5) 0 4) 4 1) 1 5) 5 2) 1 3) 3 5) 5 4) := sound (split (split (split (split (split (split (split (split (split (split (split (root ![1,3,4,2,0] 0) 1 5) 2 5) 0 5) 3 5) 0 4) 4 1) 1 5) 5 2) 1 3) 3 5) 5 4) w9754 (by decide +kernel)
theorem k9756 : Valid (split (split (split (split (split (split (split (split (split (split (root ![1,3,4,2,0] 0) 1 5) 2 5) 0 5) 3 5) 0 4) 4 1) 1 5) 5 2) 1 3) 3 5) := glue (split (split (split (split (split (split (split (split (split (split (root ![1,3,4,2,0] 0) 1 5) 2 5) 0 5) 3 5) 0 4) 4 1) 1 5) 5 2) 1 3) 3 5) 4 5 k9753 k9755 (by decide +kernel)
def w9757 : Proof := (G (-50640) 71442 48287 100 (-100) (-100) (-66) 100 (-66) (-66) 66 (-100) 100 100 100)
theorem k9758 : Valid (split (split (split (split (split (split (split (split (split (split (root ![1,3,4,2,0] 0) 1 5) 2 5) 0 5) 3 5) 0 4) 4 1) 1 5) 5 2) 1 3) 5 3) := sound (split (split (split (split (split (split (split (split (split (split (root ![1,3,4,2,0] 0) 1 5) 2 5) 0 5) 3 5) 0 4) 4 1) 1 5) 5 2) 1 3) 5 3) w9757 (by decide +kernel)
theorem k9759 : Valid (split (split (split (split (split (split (split (split (split (root ![1,3,4,2,0] 0) 1 5) 2 5) 0 5) 3 5) 0 4) 4 1) 1 5) 5 2) 1 3) := glue (split (split (split (split (split (split (split (split (split (root ![1,3,4,2,0] 0) 1 5) 2 5) 0 5) 3 5) 0 4) 4 1) 1 5) 5 2) 1 3) 3 5 k9756 k9758 (by decide +kernel)
def w9760 : Proof := (G (-7688) 80933 58231 100 100 100 100 100 100 (-100) (-100) 100 100 (-100) (-100))
theorem k9761 : Valid (split (split (split (split (split (split (split (split (split (split (split (split (split (root ![1,3,4,2,0] 0) 1 5) 2 5) 0 5) 3 5) 0 4) 4 1) 1 5) 5 2) 3 1) 4 5) 0 1) 1 2) 0 2) := sound (split (split (split (split (split (split (split (split (split (split (split (split (split (root ![1,3,4,2,0] 0) 1 5) 2 5) 0 5) 3 5) 0 4) 4 1) 1 5) 5 2) 3 1) 4 5) 0 1) 1 2) 0 2) w9760 (by decide +kernel)
def w9762 : Proof := (.fork 2 5
(.fork 4 5
(E 70632 (-37903) 59786)
(.fork 1 3
(T 29167 (-6250))
(.fork 1 4
(T 30208 (-2083))
(G 20780 96623 15237 100 100 100 100 (-100) (-100) (-100) (-100) 100 100 100 100))))
(.fork 1 3
(.fork 2 3
(T 29167 (-8333))
(.fork 0 2
(G (-1588) 79581 60533 100 100 100 100 100 100 100 (-100) (-100) (-100) (-100) 100)
(T 30208 (-4167))))
(.fork 0 2
(G (-2092) 78603 61784 100 100 100 100 100 100 100 (-100) (-100) (-100) (-100) 100)
(.fork 1 4
(T 30208 (-2083))
(G 21712 96404 15323 100 100 100 100 (-100) (-100) (-100) (-100) 100 100 100 100)))))
theorem k9763 : Valid (split (split (split (split (split (split (split (split (split (split (split (split (split (split (root ![1,3,4,2,0] 0) 1 5) 2 5) 0 5) 3 5) 0 4) 4 1) 1 5) 5 2) 3 1) 4 5) 0 1) 1 2) 2 0) 0 5) := sound (split (split (split (split (split (split (split (split (split (split (split (split (split (split (root ![1,3,4,2,0] 0) 1 5) 2 5) 0 5) 3 5) 0 4) 4 1) 1 5) 5 2) 3 1) 4 5) 0 1) 1 2) 2 0) 0 5) w9762 (by decide +kernel)
def w9764 : Proof := (.fork 0 3
(.fork 1 3
(.fork 2 3
(T 28125 (-10417))
(.fork 2 5
(T 29167 (-6250))
(G (-10016) 81211 57485 100 100 100 100 100 100 (-100) 100 (-100) 100 (-100) (-100))))
(.fork 0 1
(.fork 1 4
(.fork 2 5
(T 29167 (-3125))
(G (-1854) 78997 61287 100 100 100 100 100 100 100 (-100) (-100) (-100) (-100) 100))
(G 22700 96119 15681 100 100 100 100 (-100) (-100) (-100) (-100) 100 100 100 100))
(.fork 2 5
(T 28125 (-5208))
(G (-9739) 80800 58108 100 100 100 100 100 100 (-100) 100 (-100) 100 (-100) (-100)))))
(.fork 0 1
(.fork 1 3
(.fork 2 5
(T 28125 (-3125))
(G (-9959) 80422 58592 100 100 100 100 100 100 (-100) 100 (-100) 100 (-100) (-100)))
(.fork 1 4
(.fork 2 5
(T 29167 (-1042))
(G (-2473) 78359 62079 100 100 100 100 100 100 100 (-100) (-100) (-100) (-100) 100))
(G (-57250) 34849 74216 100 (-100) (-100) 100 100 100 (-100) (-100) 100 100 100 100)))
(.fork 0 2
(.fork 2 5
(T 29167 (-2083))
(G (-10461) 80465 58445 100 100 100 100 100 100 (-100) 100 (-100) 100 (-100) (-100)))
(T 28125 (-2083)))))
theorem k9765 : Valid (split (split (split (split (split (split (split (split (split (split (split (split (split (split (root ![1,3,4,2,0] 0) 1 5) 2 5) 0 5) 3 5) 0 4) 4 1) 1 5) 5 2) 3 1) 4 5) 0 1) 1 2) 2 0) 5 0) := sound (split (split (split (split (split (split (split (split (split (split (split (split (split (split (root ![1,3,4,2,0] 0) 1 5) 2 5) 0 5) 3 5) 0 4) 4 1) 1 5) 5 2) 3 1) 4 5) 0 1) 1 2) 2 0) 5 0) w9764 (by decide +kernel)
theorem k9766 : Valid (split (split (split (split (split (split (split (split (split (split (split (split (split (root ![1,3,4,2,0] 0) 1 5) 2 5) 0 5) 3 5) 0 4) 4 1) 1 5) 5 2) 3 1) 4 5) 0 1) 1 2) 2 0) := glue (split (split (split (split (split (split (split (split (split (split (split (split (split (root ![1,3,4,2,0] 0) 1 5) 2 5) 0 5) 3 5) 0 4) 4 1) 1 5) 5 2) 3 1) 4 5) 0 1) 1 2) 2 0) 0 5 k9763 k9765 (by decide +kernel)
theorem k9767 : Valid (split (split (split (split (split (split (split (split (split (split (split (split (root ![1,3,4,2,0] 0) 1 5) 2 5) 0 5) 3 5) 0 4) 4 1) 1 5) 5 2) 3 1) 4 5) 0 1) 1 2) := glue (split (split (split (split (split (split (split (split (split (split (split (split (root ![1,3,4,2,0] 0) 1 5) 2 5) 0 5) 3 5) 0 4) 4 1) 1 5) 5 2) 3 1) 4 5) 0 1) 1 2) 0 2 k9761 k9766 (by decide +kernel)
def w9768 : Proof := (.fork 0 5
(.fork 4 5
(E 70046 (-39443) 59480)
(.fork 2 3
(T 26042 (-8333))
(.fork 1 4
(.fork 2 4
(T 29167 (-3125))
(.fork 0 2
(E 44821 (-50541) 73734)
(T 27083 (-3125))))
(.fork 1 2
(.fork 0 2
(E 47251 (-50400) 72299)
(T 25000 (-4167)))
(T 22917 (-6250))))))
(.fork 0 3
(.fork 2 3
(T 25000 (-10417))
(.fork 0 2
(.fork 1 4
(.fork 2 4
(T 28125 (-4167))
(.fork 2 5
(T 26042 (-4167))
(E 39706 (-52440) 75323)))
(.fork 1 2
(.fork 2 5
(T 23958 (-5208))
(E 42070 (-52401) 74056))
(T 21875 (-7292))))
(T 25000 (-7292))))
(.fork 0 2
(.fork 2 3
(T 25000 (-5208))
(.fork 1 4
(.fork 2 4
(T 28125 (-2083))
(.fork 2 5
(T 26042 (-2083))
(G (-1650) 77544 63120 100 100 100 100 100 100 100 (-100) (-100) (-100) (-100) 100)))
(.fork 1 2
(.fork 2 5
(T 23958 (-3125))
(G (-1152) 77448 63250 100 100 100 100 100 100 100 (-100) (-100) (-100) (-100) 100))
(T 21875 (-5208)))))
(T 25000 (-4167)))))
theorem k9769 : Valid (split (split (split (split (split (split (split (split (split (split (split (split (split (root ![1,3,4,2,0] 0) 1 5) 2 5) 0 5) 3 5) 0 4) 4 1) 1 5) 5 2) 3 1) 4 5) 0 1) 2 1) 1 3) := sound (split (split (split (split (split (split (split (split (split (split (split (split (split (root ![1,3,4,2,0] 0) 1 5) 2 5) 0 5) 3 5) 0 4) 4 1) 1 5) 5 2) 3 1) 4 5) 0 1) 2 1) 1 3) w9768 (by decide +kernel)
def w9770 : Proof := (.fork 0 5
(.fork 4 5
(.fork 2 5
(T 22917 (-2083))
(.fork 2 3
(T 21875 (-3125))
(.fork 0 2
(G 16684 71400 67998 (-100) 100 (-100) 100 100 100 100 (-100) (-100) (-100) (-100) 100)
(T 23958 (-1042)))))
(.fork 2 4
(T 26042 (-2083))
(.fork 2 3
(T 22917 (-3125))
(.fork 0 2
(G (-21451) 71844 66169 100 100 100 (-66) 100 (-66) (-66) 66 (-100) 100 (-100) (-100))
(T 25000 (-1042))))))
(.fork 0 2
(.fork 2 4
(T 25000 (-2083))
(.fork 2 3
(T 21875 (-3125))
(.fork 2 5
(T 23958 (-1042))
(G (-1757) 76722 64114 100 100 100 100 100 100 100 (-100) (-100) (-100) (-100) 100))))
(T 23958 (-2083))))
theorem k9771 : Valid (split (split (split (split (split (split (split (split (split (split (split (split (split (split (root ![1,3,4,2,0] 0) 1 5) 2 5) 0 5) 3 5) 0 4) 4 1) 1 5) 5 2) 3 1) 4 5) 0 1) 2 1) 3 1) 1 4) := sound (split (split (split (split (split (split (split (split (split (split (split (split (split (split (root ![1,3,4,2,0] 0) 1 5) 2 5) 0 5) 3 5) 0 4) 4 1) 1 5) 5 2) 3 1) 4 5) 0 1) 2 1) 3 1) 1 4) w9770 (by decide +kernel)
def w9772 : Proof := (.fork 0 5
(.fork 1 2
(.fork 2 5
(T 19792 (-2083))
(.fork 2 3
(T 18750 (-3125))
(.fork 0 2
(G (-1413) 76006 64970 100 100 100 100 100 100 100 (-100) (-100) (-100) (-100) 100)
(T 20833 (-1042)))))
(T 15625 (-2083)))
(.fork 0 1
(.fork 1 2
(.fork 0 2
(.fork 2 3
(T 17708 (-3125))
(.fork 2 5
(T 19792 (-1042))
(G (-1371) 75786 65228 100 100 100 100 100 100 100 (-100) (-100) (-100) (-100) 100)))
(T 16667 (-2083)))
(T 13542 (-2083)))
(.fork 0 2
(.fork 1 2
(.fork 2 3
(T 19792 (-3125))
(.fork 2 5
(T 21875 (-1042))
(G (-1568) 76284 64640 100 100 100 100 100 100 100 (-100) (-100) (-100) (-100) 100)))
(T 18750 (-2083)))
(T 19792 (-2083)))))
theorem k9773 : Valid (split (split (split (split (split (split (split (split (split (split (split (split (split (split (root ![1,3,4,2,0] 0) 1 5) 2 5) 0 5) 3 5) 0 4) 4 1) 1 5) 5 2) 3 1) 4 5) 0 1) 2 1) 3 1) 4 1) := sound (split (split (split (split (split (split (split (split (split (split (split (split (split (split (root ![1,3,4,2,0] 0) 1 5) 2 5) 0 5) 3 5) 0 4) 4 1) 1 5) 5 2) 3 1) 4 5) 0 1) 2 1) 3 1) 4 1) w9772 (by decide +kernel)
theorem k9774 : Valid (split (split (split (split (split (split (split (split (split (split (split (split (split (root ![1,3,4,2,0] 0) 1 5) 2 5) 0 5) 3 5) 0 4) 4 1) 1 5) 5 2) 3 1) 4 5) 0 1) 2 1) 3 1) := glue (split (split (split (split (split (split (split (split (split (split (split (split (split (root ![1,3,4,2,0] 0) 1 5) 2 5) 0 5) 3 5) 0 4) 4 1) 1 5) 5 2) 3 1) 4 5) 0 1) 2 1) 3 1) 1 4 k9771 k9773 (by decide +kernel)
theorem k9775 : Valid (split (split (split (split (split (split (split (split (split (split (split (split (root ![1,3,4,2,0] 0) 1 5) 2 5) 0 5) 3 5) 0 4) 4 1) 1 5) 5 2) 3 1) 4 5) 0 1) 2 1) := glue (split (split (split (split (split (split (split (split (split (split (split (split (root ![1,3,4,2,0] 0) 1 5) 2 5) 0 5) 3 5) 0 4) 4 1) 1 5) 5 2) 3 1) 4 5) 0 1) 2 1) 1 3 k9769 k9774 (by decide +kernel)
theorem k9776 : Valid (split (split (split (split (split (split (split (split (split (split (split (root ![1,3,4,2,0] 0) 1 5) 2 5) 0 5) 3 5) 0 4) 4 1) 1 5) 5 2) 3 1) 4 5) 0 1) := glue (split (split (split (split (split (split (split (split (split (split (split (root ![1,3,4,2,0] 0) 1 5) 2 5) 0 5) 3 5) 0 4) 4 1) 1 5) 5 2) 3 1) 4 5) 0 1) 1 2 k9767 k9775 (by decide +kernel)
def w9777 : Proof := (.fork 1 5
(.fork 2 3
(T 31250 (-6250))
(.fork 4 5
(G (-9291) 81624 57019 (-100) (-100) 100 (-100) 100 (-100) (-100) 100 (-100) 100 (-100) (-100))
(.fork 0 2
(G (-9777) 82069 56295 100 100 100 100 100 100 (-100) 100 (-100) (-100) (-100) 100)
(T 34375 (-2083)))))
(.fork 2 3
(.fork 1 3
(T 32292 (-8333))
(.fork 0 2
(E 45611 (-46497) 75879)
(.fork 0 1
(G (-2090) 79888 60113 100 100 100 100 100 100 100 (-100) (-100) (-100) (-100) 100)
(T 34896 (-3125)))))
(.fork 0 2
(G (-2332) 79453 60677 100 100 100 100 100 100 100 (-100) (-100) (-100) (-100) 100)
(.fork 0 3
(G (-1995) 79843 60176 100 100 100 100 100 100 100 (-100) (-100) (-100) (-100) 100)
(.fork 0 1
(G (-2720) 79448 60669 100 100 100 100 100 100 100 (-100) (-100) (-100) (-100) 100)
(T 35938 (-1042)))))))
theorem k9778 : Valid (split (split (split (split (split (split (split (split (split (split (split (split (split (split (root ![1,3,4,2,0] 0) 1 5) 2 5) 0 5) 3 5) 0 4) 4 1) 1 5) 5 2) 3 1) 4 5) 1 0) 0 5) 1 2) 2 5) := sound (split (split (split (split (split (split (split (split (split (split (split (split (split (split (root ![1,3,4,2,0] 0) 1 5) 2 5) 0 5) 3 5) 0 4) 4 1) 1 5) 5 2) 3 1) 4 5) 1 0) 0 5) 1 2) 2 5) w9777 (by decide +kernel)
def w9779 : Proof := (.fork 2 3
(.fork 3 5
(.fork 0 5
(G (-1918) 80213 59684 100 100 100 100 100 100 100 (-100) (-100) (-100) (-100) 100)
(.fork 0 2
(E 44373 (-45880) 76981)
(.fork 0 3
(G (-1845) 80406 59426 100 100 100 100 100 100 100 (-100) (-100) (-100) (-100) 100)
(.fork 0 1
(G (-2563) 80023 59915 100 100 100 100 100 100 100 (-100) (-100) (-100) (-100) 100)
(T 36979 (-2083))))))
(.fork 1 3
(.fork 0 2
(E 35785 (-48647) 79705)
(T 33333 (-9375)))
(.fork 0 2
(E 38591 (-47817) 78894)
(.fork 0 5
(E 39910 (-47623) 78354)
(.fork 0 1
(G (-1944) 80452 59360 100 100 100 100 100 100 100 (-100) (-100) (-100) (-100) 100)
(T 35938 (-4167)))))))
(.fork 0 2
(E 45807 (-44671) 76852)
(.fork 0 5
(G (-2746) 79935 60023 100 100 100 100 100 100 100 (-100) (-100) (-100) (-100) 100)
(.fork 0 3
(E 44207 (-45289) 77425)
(.fork 0 2
(G (-3090) 79983 59944 100 100 100 100 100 100 100 (-100) (-100) (-100) (-100) 100)
(.fork 0 1
(G (-2982) 79879 60087 100 100 100 100 100 100 100 (-100) (-100) (-100) (-100) 100)
(T 38021 (-1042))))))))
theorem k9780 : Valid (split (split (split (split (split (split (split (split (split (split (split (split (split (split (root ![1,3,4,2,0] 0) 1 5) 2 5) 0 5) 3 5) 0 4) 4 1) 1 5) 5 2) 3 1) 4 5) 1 0) 0 5) 1 2) 5 2) := sound (split (split (split (split (split (split (split (split (split (split (split (split (split (split (root ![1,3,4,2,0] 0) 1 5) 2 5) 0 5) 3 5) 0 4) 4 1) 1 5) 5 2) 3 1) 4 5) 1 0) 0 5) 1 2) 5 2) w9779 (by decide +kernel)
theorem k9781 : Valid (split (split (split (split (split (split (split (split (split (split (split (split (split (root ![1,3,4,2,0] 0) 1 5) 2 5) 0 5) 3 5) 0 4) 4 1) 1 5) 5 2) 3 1) 4 5) 1 0) 0 5) 1 2) := glue (split (split (split (split (split (split (split (split (split (split (split (split (split (root ![1,3,4,2,0] 0) 1 5) 2 5) 0 5) 3 5) 0 4) 4 1) 1 5) 5 2) 3 1) 4 5) 1 0) 0 5) 1 2) 2 5 k9778 k9780 (by decide +kernel)
def w9782 : Proof := (.fork 1 5
(.fork 2 5
(T 30208 (-4167))
(.fork 2 3
(T 31250 (-6250))
(.fork 1 2
(.fork 0 2
(G (-2367) 79406 60738 100 100 100 100 100 100 100 (-100) (-100) (-100) (-100) 100)
(T 34375 (-2083)))
(T 32292 (-2083)))))
(.fork 1 3
(.fork 2 3
(T 30208 (-8333))
(.fork 2 5
(T 31250 (-4167))
(.fork 1 2
(.fork 0 2
(G (-2154) 79764 60275 100 100 100 100 100 100 100 (-100) (-100) (-100) (-100) 100)
(T 34375 (-3125)))
(T 32292 (-5208)))))
(.fork 1 2
(.fork 2 5
(T 31250 (-2083))
(.fork 2 3
(T 32292 (-3125))
(.fork 0 2
(G (-2773) 79134 61075 100 100 100 100 100 100 100 (-100) (-100) (-100) (-100) 100)
(T 34375 (-1042)))))
(T 30208 (-2083)))))
theorem k9783 : Valid (split (split (split (split (split (split (split (split (split (split (split (split (split (root ![1,3,4,2,0] 0) 1 5) 2 5) 0 5) 3 5) 0 4) 4 1) 1 5) 5 2) 3 1) 4 5) 1 0) 0 5) 2 1) := sound (split (split (split (split (split (split (split (split (split (split (split (split (split (root ![1,3,4,2,0] 0) 1 5) 2 5) 0 5) 3 5) 0 4) 4 1) 1 5) 5 2) 3 1) 4 5) 1 0) 0 5) 2 1) w9782 (by decide +kernel)
theorem k9784 : Valid (split (split (split (split (split (split (split (split (split (split (split (split (root ![1,3,4,2,0] 0) 1 5) 2 5) 0 5) 3 5) 0 4) 4 1) 1 5) 5 2) 3 1) 4 5) 1 0) 0 5) := glue (split (split (split (split (split (split (split (split (split (split (split (split (root ![1,3,4,2,0] 0) 1 5) 2 5) 0 5) 3 5) 0 4) 4 1) 1 5) 5 2) 3 1) 4 5) 1 0) 0 5) 1 2 k9781 k9783 (by decide +kernel)
def w9785 : Proof := (.fork 2 3
(.fork 0 3
(.fork 1 3
(.fork 2 5
(T 34375 (-9375))
(E 28726 (-49700) 81883))
(.fork 2 5
(.fork 1 5
(T 36458 (-5208))
(G (-1777) 80837 58841 100 100 100 100 100 100 100 (-100) (-100) (-100) (-100) 100))
(E 33085 (-48706) 80828)))
(.fork 2 5
(.fork 0 5
(.fork 1 5
(T 38542 (-3125))
(G (-2550) 80674 59035 100 100 100 100 100 100 100 (-100) (-100) (-100) (-100) 100))
(G (-2830) 81021 58546 100 100 100 100 100 100 100 (-100) (-100) (-100) (-100) 100))
(G (-2164) 81268 58231 100 100 100 100 100 100 100 (-100) (-100) (-100) (-100) 100)))
(.fork 2 5
(.fork 3 5
(.fork 0 5
(.fork 2 5
(.fork 1 5
(T 39063 (-1042))
(G (-3143) 80138 59733 100 100 100 100 100 100 100 (-100) (-100) (-100) (-100) 100))
(G (-3253) 80237 59593 100 100 100 100 100 100 100 (-100) (-100) (-100) (-100) 100))
(G (-3503) 80485 59245 100 100 100 100 100 100 100 (-100) (-100) (-100) (-100) 100))
(G (-2821) 80750 58920 100 100 100 100 100 100 100 (-100) (-100) (-100) (-100) 100))
(G (-3407) 80527 59193 100 100 100 100 100 100 100 (-100) (-100) (-100) (-100) 100)))
theorem k9786 : Valid (split (split (split (split (split (split (split (split (split (split (split (split (split (split (root ![1,3,4,2,0] 0) 1 5) 2 5) 0 5) 3 5) 0 4) 4 1) 1 5) 5 2) 3 1) 4 5) 1 0) 5 0) 0 2) 1 2) := sound (split (split (split (split (split (split (split (split (split (split (split (split (split (split (root ![1,3,4,2,0] 0) 1 5) 2 5) 0 5) 3 5) 0 4) 4 1) 1 5) 5 2) 3 1) 4 5) 1 0) 5 0) 0 2) 1 2) w9785 (by decide +kernel)
def w9787 : Proof := (.fork 0 3
(.fork 1 3
(.fork 2 3
(T 32292 (-10417))
(.fork 1 2
(.fork 2 5
(T 35417 (-5208))
(G (-1715) 80630 59126 100 100 100 100 100 100 100 (-100) (-100) (-100) (-100) 100))
(T 33333 (-7292))))
(.fork 1 2
(.fork 2 3
(T 33333 (-5208))
(.fork 2 5
(T 35417 (-3125))
(G (-2315) 80023 59925 100 100 100 100 100 100 100 (-100) (-100) (-100) (-100) 100)))
(T 32292 (-4167))))
(.fork 0 1
(.fork 1 2
(.fork 2 5
(T 36458 (-2083))
(G (-2735) 79949 60005 100 100 100 100 100 100 100 (-100) (-100) (-100) (-100) 100))
(.fork 1 3
(T 35417 (-3125))
(T 33333 (-1042))))
(.fork 0 5
(.fork 2 5
(T 38542 (-2083))
(G (-2910) 80394 59399 100 100 100 100 100 100 100 (-100) (-100) (-100) (-100) 100))
(G (-3194) 80747 58904 100 100 100 100 100 100 100 (-100) (-100) (-100) (-100) 100))))
theorem k9788 : Valid (split (split (split (split (split (split (split (split (split (split (split (split (split (split (root ![1,3,4,2,0] 0) 1 5) 2 5) 0 5) 3 5) 0 4) 4 1) 1 5) 5 2) 3 1) 4 5) 1 0) 5 0) 0 2) 2 1) := sound (split (split (split (split (split (split (split (split (split (split (split (split (split (split (root ![1,3,4,2,0] 0) 1 5) 2 5) 0 5) 3 5) 0 4) 4 1) 1 5) 5 2) 3 1) 4 5) 1 0) 5 0) 0 2) 2 1) w9787 (by decide +kernel)
theorem k9789 : Valid (split (split (split (split (split (split (split (split (split (split (split (split (split (root ![1,3,4,2,0] 0) 1 5) 2 5) 0 5) 3 5) 0 4) 4 1) 1 5) 5 2) 3 1) 4 5) 1 0) 5 0) 0 2) := glue (split (split (split (split (split (split (split (split (split (split (split (split (split (root ![1,3,4,2,0] 0) 1 5) 2 5) 0 5) 3 5) 0 4) 4 1) 1 5) 5 2) 3 1) 4 5) 1 0) 5 0) 0 2) 1 2 k9786 k9788 (by decide +kernel)
def w9790 : Proof := (.fork 0 3
(.fork 2 3
(T 33333 (-8333))
(.fork 1 2
(.fork 2 5
(T 38542 (-4167))
(G (-13822) 82667 54545 100 100 100 100 100 100 (-100) 100 (-100) 100 (-100) (-100)))
(.fork 1 3
(T 36458 (-5208))
(G (-2686) 78595 61770 100 100 100 100 100 100 100 (-100) (-100) (-100) 100 (-100)))))
(.fork 0 4
(.fork 1 2
(.fork 2 5
(T 39583 (-2083))
(G (-14490) 82524 54587 100 100 100 100 100 100 (-100) 100 (-100) 100 (-100) (-100)))
(G (-3374) 78577 61760 100 100 100 100 100 100 100 (-100) (-100) (-100) 100 (-100)))
(.fork 0 1
(.fork 1 2
(.fork 0 2
(.fork 2 5
(T 40625 (-2083))
(G (-14882) 82711 54198 100 100 100 100 100 100 (-100) 100 (-100) 100 (-100) (-100)))
(G (-3941) 79037 61136 100 100 100 100 100 100 100 (-100) (-100) (-100) 100 (-100)))
(G (-3544) 78605 61714 100 100 100 100 100 100 100 (-100) (-100) (-100) 100 (-100)))
(.fork 0 5
(.fork 1 2
(.fork 2 5
(T 41667 (-2083))
(G (-49756) 76768 40387 100 (-100) (-100) (-100) 100 (-100) (-100) 100 (-100) 100 100 100))
(G (-4131) 79206 60905 100 100 100 100 100 100 100 (-100) (-100) (-100) 100 (-100)))
(G (-4758) 83126 55385 100 (-100) (-100) 100 (-100) (-100) 100 100 100 (-100) 100 (-100))))))
theorem k9791 : Valid (split (split (split (split (split (split (split (split (split (split (split (split (split (root ![1,3,4,2,0] 0) 1 5) 2 5) 0 5) 3 5) 0 4) 4 1) 1 5) 5 2) 3 1) 4 5) 1 0) 5 0) 2 0) := sound (split (split (split (split (split (split (split (split (split (split (split (split (split (root ![1,3,4,2,0] 0) 1 5) 2 5) 0 5) 3 5) 0 4) 4 1) 1 5) 5 2) 3 1) 4 5) 1 0) 5 0) 2 0) w9790 (by decide +kernel)
theorem k9792 : Valid (split (split (split (split (split (split (split (split (split (split (split (split (root ![1,3,4,2,0] 0) 1 5) 2 5) 0 5) 3 5) 0 4) 4 1) 1 5) 5 2) 3 1) 4 5) 1 0) 5 0) := glue (split (split (split (split (split (split (split (split (split (split (split (split (root ![1,3,4,2,0] 0) 1 5) 2 5) 0 5) 3 5) 0 4) 4 1) 1 5) 5 2) 3 1) 4 5) 1 0) 5 0) 0 2 k9789 k9791 (by decide +kernel)
theorem k9793 : Valid (split (split (split (split (split (split (split (split (split (split (split (root ![1,3,4,2,0] 0) 1 5) 2 5) 0 5) 3 5) 0 4) 4 1) 1 5) 5 2) 3 1) 4 5) 1 0) := glue (split (split (split (split (split (split (split (split (split (split (split (root ![1,3,4,2,0] 0) 1 5) 2 5) 0 5) 3 5) 0 4) 4 1) 1 5) 5 2) 3 1) 4 5) 1 0) 0 5 k9784 k9792 (by decide +kernel)
theorem k9794 : Valid (split (split (split (split (split (split (split (split (split (split (root ![1,3,4,2,0] 0) 1 5) 2 5) 0 5) 3 5) 0 4) 4 1) 1 5) 5 2) 3 1) 4 5) := glue (split (split (split (split (split (split (split (split (split (split (root ![1,3,4,2,0] 0) 1 5) 2 5) 0 5) 3 5) 0 4) 4 1) 1 5) 5 2) 3 1) 4 5) 0 1 k9776 k9793 (by decide +kernel)
def w9795 : Proof := (.fork 0 1
(.fork 1 2
(G (-11788) 81418 56851 100 100 100 100 100 100 (-100) 100 (-100) 100 (-100) (-100))
(.fork 1 4
(G (-10300) 80560 58344 100 100 100 100 100 100 (-100) 100 (-100) 100 (-100) (-100))
(.fork 1 3
(G (-7785) 79715 59874 100 100 100 100 100 100 (-100) 100 (-100) 100 (-100) (-100))
(.fork 1 5
(G (-7806) 78642 61273 100 100 100 100 100 100 (-100) 100 (-100) 100 (-100) (-100))
(.fork 0 1
(.fork 1 2
(G (-5557) 76961 63609 100 100 100 100 100 100 (-100) 100 (-100) 100 (-100) (-100))
(.fork 1 4
(G (-4861) 76352 64395 100 100 100 100 100 100 (-100) 100 (-100) 100 (-100) (-100))
(T 11458 (-2083))))
(G (-6311) 77563 62802 100 100 100 100 100 100 (-100) 100 (-100) 100 (-100) (-100)))))))
(G (-13453) 82245 55271 100 100 100 100 100 100 (-100) 100 (-100) 100 (-100) (-100)))
theorem k9796 : Valid (split (split (split (split (split (split (split (split (split (split (root ![1,3,4,2,0] 0) 1 5) 2 5) 0 5) 3 5) 0 4) 4 1) 1 5) 5 2) 3 1) 5 4) := sound (split (split (split (split (split (split (split (split (split (split (root ![1,3,4,2,0] 0) 1 5) 2 5) 0 5) 3 5) 0 4) 4 1) 1 5) 5 2) 3 1) 5 4) w9795 (by decide +kernel)
theorem k9797 : Valid (split (split (split (split (split (split (split (split (split (root ![1,3,4,2,0] 0) 1 5) 2 5) 0 5) 3 5) 0 4) 4 1) 1 5) 5 2) 3 1) := glue (split (split (split (split (split (split (split (split (split (root ![1,3,4,2,0] 0) 1 5) 2 5) 0 5) 3 5) 0 4) 4 1) 1 5) 5 2) 3 1) 4 5 k9794 k9796 (by decide +kernel)
theorem k9798 : Valid (split (split (split (split (split (split (split (split (root ![1,3,4,2,0] 0) 1 5) 2 5) 0 5) 3 5) 0 4) 4 1) 1 5) 5 2) := glue (split (split (split (split (split (split (split (split (root ![1,3,4,2,0] 0) 1 5) 2 5) 0 5) 3 5) 0 4) 4 1) 1 5) 5 2) 1 3 k9759 k9797 (by decide +kernel)
theorem k9799 : Valid (split (split (split (split (split (split (split (root ![1,3,4,2,0] 0) 1 5) 2 5) 0 5) 3 5) 0 4) 4 1) 1 5) := glue (split (split (split (split (split (split (split (root ![1,3,4,2,0] 0) 1 5) 2 5) 0 5) 3 5) 0 4) 4 1) 1 5) 2 5 k9745 k9798 (by decide +kernel)
def w9800 : Proof := (.fork 3 5
(.fork 0 5
(.fork 2 5
(.fork 4 5
(.fork 1 5
(.fork 3 5
(.fork 0 5
(.fork 2 5
(.fork 4 5
(T 10417 (-4167))
(G (-4298) 76446 64324 100 100 100 100 100 100 (-100) 100 (-100) 100 (-100) (-100)))
(G (-4981) 77053 63546 100 100 100 100 100 100 (-100) 100 (-100) 100 (-100) (-100)))
(G (-5728) 77648 62754 100 100 100 100 100 100 (-100) 100 (-100) 100 (-100) (-100)))
(G (-6063) 79031 60970 100 100 100 100 100 100 (-100) 100 (-100) 100 (-100) (-100)))
(G (-6516) 79772 59949 100 100 100 100 100 100 (-100) 100 (-100) 100 (-100) (-100)))
(G (-9023) 80686 58381 100 100 100 100 100 100 (-100) 100 (-100) 100 (-100) (-100)))
(G (-10470) 81552 56917 100 100 100 100 100 100 (-100) 100 (-100) 100 (-100) (-100)))
(G (-12125) 82371 55389 100 100 100 100 100 100 (-100) 100 (-100) 100 (-100) (-100)))
(G (-12691) 84278 52308 100 100 100 100 100 100 (-100) 100 (-100) 100 (-100) (-100)))
theorem k9801 : Valid (split (split (split (split (split (split (split (split (root ![1,3,4,2,0] 0) 1 5) 2 5) 0 5) 3 5) 0 4) 4 1) 5 1) 1 3) := sound (split (split (split (split (split (split (split (split (root ![1,3,4,2,0] 0) 1 5) 2 5) 0 5) 3 5) 0 4) 4 1) 5 1) 1 3) w9800 (by decide +kernel)
def w9802 : Proof := (.fork 2 5
(.fork 4 5
(.fork 1 5
(.fork 3 5
(.fork 0 5
(.fork 2 5
(.fork 4 5
(.fork 1 5
(.fork 3 5
(.fork 0 5
(T 7292 (-1042))
(G (-534) 73417 67894 100 100 100 100 100 100 100 (-100) (-100) (-100) (-100) 100))
(G (-41) 74370 66851 100 100 100 100 100 100 100 (-100) (-100) (-100) (-100) 100))
(G (-459) 74212 67025 100 100 100 100 100 100 100 (-100) (-100) (-100) (-100) 100))
(G (-777) 74969 66174 100 100 100 100 100 100 100 (-100) (-100) (-100) (-100) 100))
(G (-973) 75376 65707 100 100 100 100 100 100 100 (-100) (-100) (-100) (-100) 100))
(G (-1299) 75857 65146 100 100 100 100 100 100 100 (-100) (-100) (-100) (-100) 100))
(G (-407) 77571 63108 100 100 100 100 100 100 100 (-100) (-100) (-100) (-100) 100))
(G (-1284) 77197 63553 100 100 100 100 100 100 100 (-100) (-100) (-100) (-100) 100))
(G (-2071) 78566 61831 100 100 100 100 100 100 100 (-100) (-100) (-100) (-100) 100))
(G (-2513) 79141 61077 100 100 100 100 100 100 100 (-100) (-100) (-100) (-100) 100))
theorem k9803 : Valid (split (split (split (split (split (split (split (split (split (split (root ![1,3,4,2,0] 0) 1 5) 2 5) 0 5) 3 5) 0 4) 4 1) 5 1) 3 1) 0 1) 1 2) := sound (split (split (split (split (split (split (split (split (split (split (root ![1,3,4,2,0] 0) 1 5) 2 5) 0 5) 3 5) 0 4) 4 1) 5 1) 3 1) 0 1) 1 2) w9802 (by decide +kernel)
def w9804 : Proof := (.fork 1 4
(.fork 4 5
(.fork 1 5
(.fork 2 5
(.fork 3 5
(.fork 0 5
(.fork 4 5
(.fork 1 5
(.fork 2 5
(.fork 3 5
(.fork 0 5
(T 6250 (-1042))
(G (-491) 73031 68310 100 100 100 100 100 100 100 (-100) (-100) (-100) 100 (-100)))
(G 38 73930 67338 100 100 100 100 100 100 100 (-100) (-100) (-100) 100 (-100)))
(G (-378) 73976 67286 100 100 100 100 100 100 100 (-100) (-100) (-100) (-100) 100))
(G (-509) 74218 67018 100 100 100 100 100 100 100 (-100) (-100) (-100) (-100) 100))
(G (-833) 74962 66182 100 100 100 100 100 100 100 (-100) (-100) (-100) (-100) 100))
(G (-1139) 75420 65654 100 100 100 100 100 100 100 (-100) (-100) (-100) (-100) 100))
(G (-253) 77158 63613 100 100 100 100 100 100 100 (-100) (-100) (-100) (-100) 100))
(G (-1126) 76799 64037 100 100 100 100 100 100 100 (-100) (-100) (-100) (-100) 100))
(G (-1492) 77225 63515 100 100 100 100 100 100 100 (-100) (-100) (-100) (-100) 100))
(G (-2302) 78550 61843 100 100 100 100 100 100 100 (-100) (-100) (-100) (-100) 100))
(.fork 1 5
(.fork 2 5
(.fork 4 5
(.fork 3 5
(.fork 0 5
(.fork 1 5
(.fork 2 5
(.fork 4 5
(.fork 3 5
(.fork 0 5
(T 4167 (-1042))
(G (-284) 72562 68809 100 100 100 100 100 100 100 (-100) (-100) (-100) 100 (-100)))
(G 247 73480 67828 100 100 100 100 100 100 100 (-100) (-100) (-100) 100 (-100)))
(G (-214) 73328 67992 100 100 100 100 100 100 100 (-100) (-100) (-100) 100 (-100)))
(G (-311) 73687 67602 100 100 100 100 100 100 100 (-100) (-100) (-100) (-100) 100))
(G (-243) 73414 67899 100 100 100 100 100 100 100 (-100) (-100) (-100) (-100) 100))
(G (-728) 74394 66820 100 100 100 100 100 100 100 (-100) (-100) (-100) (-100) 100))
(G 164 76147 64820 100 100 100 100 100 100 100 (-100) (-100) (-100) (-100) 100))
(G (-736) 75892 65114 100 100 100 100 100 100 100 (-100) (-100) (-100) (-100) 100))
(G (-1019) 76216 64731 100 100 100 100 100 100 100 (-100) (-100) (-100) (-100) 100))
(G (-907) 75687 65351 100 100 100 100 100 100 100 (-100) (-100) (-100) (-100) 100)))
theorem k9805 : Valid (split (split (split (split (split (split (split (split (split (split (root ![1,3,4,2,0] 0) 1 5) 2 5) 0 5) 3 5) 0 4) 4 1) 5 1) 3 1) 0 1) 2 1) := sound (split (split (split (split (split (split (split (split (split (split (root ![1,3,4,2,0] 0) 1 5) 2 5) 0 5) 3 5) 0 4) 4 1) 5 1) 3 1) 0 1) 2 1) w9804 (by decide +kernel)
theorem k9806 : Valid (split (split (split (split (split (split (split (split (split (root ![1,3,4,2,0] 0) 1 5) 2 5) 0 5) 3 5) 0 4) 4 1) 5 1) 3 1) 0 1) := glue (split (split (split (split (split (split (split (split (split (root ![1,3,4,2,0] 0) 1 5) 2 5) 0 5) 3 5) 0 4) 4 1) 5 1) 3 1) 0 1) 1 2 k9803 k9805 (by decide +kernel)
def w9807 : Proof := (.fork 0 5
(.fork 2 5
(.fork 4 5
(.fork 3 5
(.fork 1 5
(.fork 0 5
(.fork 2 5
(.fork 4 5
(.fork 3 5
(.fork 1 5
(T 8333 (-1042))
(G (-3172) 74494 66638 100 100 100 100 100 100 (-100) 100 (-100) 100 (-100) (-100)))
(G (-3321) 75267 65756 100 100 100 100 100 100 (-100) 100 (-100) 100 (-100) (-100)))
(G (-4471) 75941 64907 100 100 100 100 100 100 (-100) 100 (-100) 100 (-100) (-100)))
(G (-5161) 76549 64137 100 100 100 100 100 100 (-100) 100 (-100) 100 (-100) (-100)))
(G (-5908) 77150 63348 100 100 100 100 100 100 (-100) 100 (-100) 100 (-100) (-100)))
(G (-6615) 77575 62756 100 100 100 100 100 100 (-100) 100 (-100) 100 (-100) (-100)))
(G (-6897) 78833 61137 100 100 100 100 100 100 (-100) 100 (-100) 100 (-100) (-100)))
(G (-9446) 79792 59531 100 100 100 100 100 100 (-100) 100 (-100) 100 (-100) (-100)))
(G (-10938) 80669 58077 100 100 100 100 100 100 (-100) 100 (-100) 100 (-100) (-100)))
(G (-12602) 81515 56538 100 100 100 100 100 100 (-100) 100 (-100) 100 (-100) (-100)))
theorem k9808 : Valid (split (split (split (split (split (split (split (split (split (root ![1,3,4,2,0] 0) 1 5) 2 5) 0 5) 3 5) 0 4) 4 1) 5 1) 3 1) 1 0) := sound (split (split (split (split (split (split (split (split (split (root ![1,3,4,2,0] 0) 1 5) 2 5) 0 5) 3 5) 0 4) 4 1) 5 1) 3 1) 1 0) w9807 (by decide +kernel)
theorem k9809 : Valid (split (split (split (split (split (split (split (split (root ![1,3,4,2,0] 0) 1 5) 2 5) 0 5) 3 5) 0 4) 4 1) 5 1) 3 1) := glue (split (split (split (split (split (split (split (split (root ![1,3,4,2,0] 0) 1 5) 2 5) 0 5) 3 5) 0 4) 4 1) 5 1) 3 1) 0 1 k9806 k9808 (by decide +kernel)
theorem k9810 : Valid (split (split (split (split (split (split (split (root ![1,3,4,2,0] 0) 1 5) 2 5) 0 5) 3 5) 0 4) 4 1) 5 1) := glue (split (split (split (split (split (split (split (root ![1,3,4,2,0] 0) 1 5) 2 5) 0 5) 3 5) 0 4) 4 1) 5 1) 1 3 k9801 k9809 (by decide +kernel)
theorem k9811 : Valid (split (split (split (split (split (split (root ![1,3,4,2,0] 0) 1 5) 2 5) 0 5) 3 5) 0 4) 4 1) := glue (split (split (split (split (split (split (root ![1,3,4,2,0] 0) 1 5) 2 5) 0 5) 3 5) 0 4) 4 1) 1 5 k9799 k9810 (by decide +kernel)
theorem k9812 : Valid (split (split (split (split (split (root ![1,3,4,2,0] 0) 1 5) 2 5) 0 5) 3 5) 0 4) := glue (split (split (split (split (split (root ![1,3,4,2,0] 0) 1 5) 2 5) 0 5) 3 5) 0 4) 1 4 k9743 k9811 (by decide +kernel)
def w9813 : Proof := (.fork 3 5
(.fork 4 5
(T 12500 (-4167))
(.fork 3 4
(.fork 1 4
(G (-3882) 69080 72200 (-100) 100 (-100) 100 66 66 100 (-100) (-100) 66 100 66)
(T 18750 (-2083)))
(T 18750 (-6250))))
(.fork 0 3
(.fork 1 3
(G (-3235) 83408 55070 100 60 60 (-100) 100 (-100) 100 (-100) (-100) 60 100 60)
(.fork 4 5
(T 22917 (-14583))
(.fork 1 4
(.fork 2 4
(G (-16784) 87007 46348 100 100 100 (-66) 66 (-100) 100 (-100) (-100) (-66) 100 (-66))
(T 29167 (-10417)))
(T 22917 (-10417)))))
(.fork 4 5
(T 18750 (-10417))
(.fork 1 4
(G (-2238) 70197 71186 (-100) 100 (-100) 100 66 66 100 (-100) (-100) 66 100 66)
(T 18750 (-6250))))))
theorem k9814 : Valid (split (split (split (split (split (split (split (split (root ![1,3,4,2,0] 0) 1 5) 2 5) 0 5) 3 5) 4 0) 1 5) 2 5) 0 5) := sound (split (split (split (split (split (split (split (split (root ![1,3,4,2,0] 0) 1 5) 2 5) 0 5) 3 5) 4 0) 1 5) 2 5) 0 5) w9813 (by decide +kernel)
def w9815 : Proof := (.fork 1 4
(.fork 4 5
(.fork 0 5
(T 18750 (-6250))
(.fork 0 2
(T 22917 (-8333))
(G (-2928) 80100 59795 (-100) 100 (-100) (-100) 100 (-100) 100 100 100 (-100) (-100) 100)))
(.fork 2 4
(G (-9519) 78376 61373 (-100) 100 (-100) (-100) 100 (-100) 100 100 100 100 (-100) (-100))
(.fork 0 2
(T 27083 (-6250))
(G (-4992) 80527 59080 (-100) 100 (-100) (-100) 100 (-100) 100 100 100 (-100) (-100) 100))))
(.fork 0 1
(.fork 1 3
(T 16667 (-8333))
(.fork 2 4
(.fork 4 5
(T 10417 (-4167))
(.fork 1 4
(T 16667 (-4167))
(T 12500 (-4167))))
(T 12500 (-4167))))
(.fork 0 5
(T 16667 (-8333))
(.fork 0 2
(T 20833 (-10417))
(G (-1417) 79876 60148 (-100) 100 (-100) (-100) 100 (-100) 100 100 100 (-100) (-100) 100)))))
theorem k9816 : Valid (split (split (split (split (split (split (split (split (split (split (root ![1,3,4,2,0] 0) 1 5) 2 5) 0 5) 3 5) 4 0) 1 5) 2 5) 5 0) 0 3) 3 5) := sound (split (split (split (split (split (split (split (split (split (split (root ![1,3,4,2,0] 0) 1 5) 2 5) 0 5) 3 5) 4 0) 1 5) 2 5) 5 0) 0 3) 3 5) w9815 (by decide +kernel)
def w9817 : Proof := (.fork 1 3
(.fork 2 3
(.fork 3 4
(.fork 2 4
(.fork 1 4
(G (-10720) 80841 57877 (-100) 100 (-100) (-100) 100 (-100) 100 100 100 100 (-100) (-100))
(.fork 0 3
(T 36458 (-20833))
(T 32292 (-20833))))
(.fork 0 2
(T 35417 (-22917))
(T 33333 (-22917))))
(.fork 0 3
(T 37500 (-31250))
(T 33333 (-27083))))
(.fork 2 4
(.fork 3 4
(.fork 1 4
(G (-10783) 79860 59212 (-100) 100 (-100) (-100) 100 (-100) 100 100 100 100 (-100) (-100))
(T 32292 (-16667)))
(T 32292 (-18750)))
(T 29167 (-16667))))
(.fork 1 4
(.fork 2 4
(.fork 3 4
(G (-9942) 79010 60487 (-100) 100 (-100) (-100) 100 (-100) 100 100 100 100 (-100) (-100))
(.fork 0 1
(T 29167 (-12500))
(T 29167 (-16667))))
(.fork 0 2
(T 27083 (-10417))
(.fork 0 1
(T 27083 (-12500))
(T 27083 (-16667)))))
(.fork 0 1
(T 18750 (-10417))
(.fork 0 2
(T 22917 (-12500))
(T 22917 (-16667))))))
theorem k9818 : Valid (split (split (split (split (split (split (split (split (split (split (root ![1,3,4,2,0] 0) 1 5) 2 5) 0 5) 3 5) 4 0) 1 5) 2 5) 5 0) 0 3) 5 3) := sound (split (split (split (split (split (split (split (split (split (split (root ![1,3,4,2,0] 0) 1 5) 2 5) 0 5) 3 5) 4 0) 1 5) 2 5) 5 0) 0 3) 5 3) w9817 (by decide +kernel)
theorem k9819 : Valid (split (split (split (split (split (split (split (split (split (root ![1,3,4,2,0] 0) 1 5) 2 5) 0 5) 3 5) 4 0) 1 5) 2 5) 5 0) 0 3) := glue (split (split (split (split (split (split (split (split (split (root ![1,3,4,2,0] 0) 1 5) 2 5) 0 5) 3 5) 4 0) 1 5) 2 5) 5 0) 0 3) 3 5 k9816 k9818 (by decide +kernel)
def w9820 : Proof := (.fork 4 5
(.fork 3 5
(G (-15962) 89924 40729 (-100) 100 (-100) 100 (-100) (-100) 100 (-100) (-100) (-100) (-100) 100)
(.fork 2 3
(G (-3471) 78680 61623 (-100) 100 (-100) (-100) 100 (-100) 100 100 100 (-100) (-100) 100)
(G (-16112) 91157 37827 (-100) 100 (-100) 100 (-100) (-100) 100 (-100) (-100) (-100) (-100) 100)))
(.fork 2 4
(G (-9637) 77352 62641 (-100) 100 (-100) (-100) 100 (-100) 100 100 100 100 (-100) (-100))
(.fork 2 3
(G (-5510) 79125 60900 (-100) 100 (-100) (-100) 100 (-100) 100 100 100 (-100) (-100) 100)
(G (-18151) 91409 36263 (-100) 100 (-100) 100 (-100) (-100) 100 (-100) (-100) (-100) (-100) 100))))
theorem k9821 : Valid (split (split (split (split (split (split (split (split (split (split (split (root ![1,3,4,2,0] 0) 1 5) 2 5) 0 5) 3 5) 4 0) 1 5) 2 5) 5 0) 3 0) 0 2) 1 4) := sound (split (split (split (split (split (split (split (split (split (split (split (root ![1,3,4,2,0] 0) 1 5) 2 5) 0 5) 3 5) 4 0) 1 5) 2 5) 5 0) 3 0) 0 2) 1 4) w9820 (by decide +kernel)
def w9822 : Proof := (.fork 1 3
(.fork 3 5
(G (-2525) 73138 68150 (-66) 100 (-66) (-100) 66 (-66) 100 100 100 (-100) (-100) 100)
(.fork 2 3
(G (-2037) 78486 61934 (-100) 100 (-100) (-100) 100 (-100) 100 100 100 (-100) (-100) 100)
(G (-3236) 74573 66546 (-66) 100 (-66) (-100) 66 (-66) 100 100 100 (-100) (-100) 100)))
(.fork 2 4
(.fork 4 5
(.fork 2 5
(.fork 3 5
(.fork 0 1
(T 6250 (-1042))
(G 6333 86502 49773 100 100 100 (-100) (-100) 100 (-100) 100 (-100) 100 100 100))
(.fork 0 1
(T 8333 (-3125))
(G (-2657) 73313 67957 (-100) 100 (-100) (-100) 100 (-100) 100 100 100 100 (-100) (-100))))
(.fork 0 1
(T 11458 (-2083))
(G (-4187) 73700 67460 (-100) 100 (-100) (-100) 100 (-100) 100 100 100 100 (-100) (-100))))
(.fork 1 4
(G (-21183) 87233 44064 100 (-100) (-100) (-100) 100 (-100) 100 100 100 (-100) (-100) 100)
(.fork 0 1
(T 11458 (-2083))
(G (-4203) 73690 67469 (-100) 100 (-100) (-100) 100 (-100) 100 100 100 100 (-100) (-100)))))
(.fork 2 5
(.fork 4 5
(.fork 3 5
(.fork 0 1
(T 6250 (-1042))
(G 6073 58516 80864 100 100 100 (-100) (-100) 100 100 100 100 (-100) 100 (-100)))
(.fork 0 1
(T 8333 (-3125))
(G 14728 88171 44821 (-100) 100 (-100) 100 (-100) (-100) (-100) (-100) 100 100 100 100)))
(.fork 0 1
(T 11458 (-2083))
(G 14604 88622 43965 (-100) 100 (-100) 100 (-100) (-100) (-100) (-100) 100 100 100 100)))
(.fork 0 2
(T 15625 (-2083))
(.fork 0 1
(T 12500 (-2083))
(G 15517 88394 44110 (-100) 100 (-100) 100 (-100) (-100) (-100) (-100) 100 100 100 100))))))
theorem k9823 : Valid (split (split (split (split (split (split (split (split (split (split (split (root ![1,3,4,2,0] 0) 1 5) 2 5) 0 5) 3 5) 4 0) 1 5) 2 5) 5 0) 3 0) 0 2) 4 1) := sound (split (split (split (split (split (split (split (split (split (split (split (root ![1,3,4,2,0] 0) 1 5) 2 5) 0 5) 3 5) 4 0) 1 5) 2 5) 5 0) 3 0) 0 2) 4 1) w9822 (by decide +kernel)
theorem k9824 : Valid (split (split (split (split (split (split (split (split (split (split (root ![1,3,4,2,0] 0) 1 5) 2 5) 0 5) 3 5) 4 0) 1 5) 2 5) 5 0) 3 0) 0 2) := glue (split (split (split (split (split (split (split (split (split (split (root ![1,3,4,2,0] 0) 1 5) 2 5) 0 5) 3 5) 4 0) 1 5) 2 5) 5 0) 3 0) 0 2) 1 4 k9821 k9823 (by decide +kernel)
def w9825 : Proof := (.fork 1 4
(G (-7046) 76211 64361 (-100) 100 (-100) (-100) 100 (-100) 100 100 100 100 (-100) (-100))
(.fork 0 1
(.fork 1 3
(G (-3279) 74742 66354 (-100) 100 (-100) (-100) 100 (-100) 100 100 100 100 (-100) (-100))
(.fork 4 5
(.fork 3 5
(.fork 1 2
(G (-2524) 72552 68773 (-100) 100 (-100) (-100) 100 (-100) 100 100 100 100 (-100) (-100))
(.fork 0 5
(T 5208 (-1042))
(.fork 0 1
(T 6250 (-1042))
(G (-2542) 72541 68785 (-100) 100 (-100) (-100) 100 (-100) 100 100 100 100 (-100) (-100)))))
(.fork 1 2
(G (-2656) 73327 67942 (-100) 100 (-100) (-100) 100 (-100) 100 100 100 100 (-100) (-100))
(.fork 0 1
(T 7292 (-3125))
(G (-2295) 73106 68193 (-100) 100 (-100) (-100) 100 (-100) 100 100 100 100 (-100) (-100)))))
(.fork 1 4
(G (-20564) 87034 44746 100 (-100) (-100) (-100) 100 (-100) 100 100 100 (-100) (-100) 100)
(.fork 1 2
(G (-3385) 73324 67913 (-100) 100 (-100) (-100) 100 (-100) 100 100 100 100 (-100) (-100))
(.fork 0 1
(T 8333 (-2083))
(G (-3018) 73107 68164 (-100) 100 (-100) (-100) 100 (-100) 100 100 100 100 (-100) (-100)))))))
(G (-4640) 74882 66115 (-100) 100 (-100) (-100) 100 (-100) 100 100 100 100 (-100) (-100))))
theorem k9826 : Valid (split (split (split (split (split (split (split (split (split (split (split (root ![1,3,4,2,0] 0) 1 5) 2 5) 0 5) 3 5) 4 0) 1 5) 2 5) 5 0) 3 0) 2 0) 0 4) := sound (split (split (split (split (split (split (split (split (split (split (split (root ![1,3,4,2,0] 0) 1 5) 2 5) 0 5) 3 5) 4 0) 1 5) 2 5) 5 0) 3 0) 2 0) 0 4) w9825 (by decide +kernel)
def w9827 : Proof := (.fork 0 1
(.fork 1 4
(G (-3050) 74054 67132 (-100) 100 (-100) (-100) 100 (-100) 100 100 100 100 (-100) (-100))
(.fork 1 3
(G (-1660) 73947 67299 (-100) 100 (-100) (-100) 100 (-100) 100 100 100 100 (-100) (-100))
(.fork 3 5
(.fork 1 2
(G (-1783) 72143 69226 (-100) 100 (-100) (-100) 100 (-100) 100 100 100 100 (-100) (-100))
(.fork 0 1
(.fork 4 5
(T 3125 (-1042))
(.fork 1 4
(G (-1811) 72120 69249 (-100) 100 (-100) (-100) 100 (-100) 100 100 100 100 (-100) (-100))
(T 4167 (-1042))))
(G (-1067) 71726 69673 (-100) 100 (-100) (-100) 100 (-100) 100 100 100 100 (-100) (-100))))
(.fork 1 2
(G (-1881) 72926 68398 (-100) 100 (-100) (-100) 100 (-100) 100 100 100 100 (-100) (-100))
(.fork 0 1
(.fork 1 4
(G (-1535) 72689 68658 (-100) 100 (-100) (-100) 100 (-100) 100 100 100 100 (-100) (-100))
(T 5208 (-3125)))
(G (-1144) 72508 68857 (-100) 100 (-100) (-100) 100 (-100) 100 100 100 100 (-100) (-100)))))))
(G (-2248) 73696 67556 (-100) 100 (-100) (-100) 100 (-100) 100 100 100 100 (-100) (-100)))
theorem k9828 : Valid (split (split (split (split (split (split (split (split (split (split (split (root ![1,3,4,2,0] 0) 1 5) 2 5) 0 5) 3 5) 4 0) 1 5) 2 5) 5 0) 3 0) 2 0) 4 0) := sound (split (split (split (split (split (split (split (split (split (split (split (root ![1,3,4,2,0] 0) 1 5) 2 5) 0 5) 3 5) 4 0) 1 5) 2 5) 5 0) 3 0) 2 0) 4 0) w9827 (by decide +kernel)
theorem k9829 : Valid (split (split (split (split (split (split (split (split (split (split (root ![1,3,4,2,0] 0) 1 5) 2 5) 0 5) 3 5) 4 0) 1 5) 2 5) 5 0) 3 0) 2 0) := glue (split (split (split (split (split (split (split (split (split (split (root ![1,3,4,2,0] 0) 1 5) 2 5) 0 5) 3 5) 4 0) 1 5) 2 5) 5 0) 3 0) 2 0) 0 4 k9826 k9828 (by decide +kernel)
theorem k9830 : Valid (split (split (split (split (split (split (split (split (split (root ![1,3,4,2,0] 0) 1 5) 2 5) 0 5) 3 5) 4 0) 1 5) 2 5) 5 0) 3 0) := glue (split (split (split (split (split (split (split (split (split (root ![1,3,4,2,0] 0) 1 5) 2 5) 0 5) 3 5) 4 0) 1 5) 2 5) 5 0) 3 0) 0 2 k9824 k9829 (by decide +kernel)
theorem k9831 : Valid (split (split (split (split (split (split (split (split (root ![1,3,4,2,0] 0) 1 5) 2 5) 0 5) 3 5) 4 0) 1 5) 2 5) 5 0) := glue (split (split (split (split (split (split (split (split (root ![1,3,4,2,0] 0) 1 5) 2 5) 0 5) 3 5) 4 0) 1 5) 2 5) 5 0) 0 3 k9819 k9830 (by decide +kernel)
theorem k9832 : Valid (split (split (split (split (split (split (split (root ![1,3,4,2,0] 0) 1 5) 2 5) 0 5) 3 5) 4 0) 1 5) 2 5) := glue (split (split (split (split (split (split (split (root ![1,3,4,2,0] 0) 1 5) 2 5) 0 5) 3 5) 4 0) 1 5) 2 5) 0 5 k9814 k9831 (by decide +kernel)
end Tetra.Far.Fast
