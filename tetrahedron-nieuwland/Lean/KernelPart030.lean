import KernelTree
namespace Tetra.Far.Fast
set_option maxHeartbeats 2000000
set_option maxRecDepth 8192
-- 483 terminal cells.
def w4307 : Proof := (.fork 1 3
(.fork 3 4
(.fork 0 2
(G (-10052) 88256 45933 (-100) 100 (-100) 100 100 100 (-100) (-100) 100 100 (-100) (-100))
(.fork 0 5
(G (-42606) 83397 35067 100 (-100) (-100) (-100) (-100) 100 (-100) (-100) 100 (-100) 100 (-100))
(G (-20935) 81055 54698 (-100) (-100) 100 (-100) (-100) 100 (-100) 100 (-100) 100 (-100) (-100))))
(.fork 3 5
(.fork 0 2
(G (-15448) 82859 53812 100 100 100 100 100 100 (-100) (-100) 100 100 (-100) (-100))
(.fork 0 5
(G (-44216) 82779 34532 100 (-100) (-100) (-100) (-100) 100 (-100) (-100) 100 (-100) 100 (-100))
(G (-20165) 80082 56393 (-100) (-100) 100 (-100) (-100) 100 (-100) 100 (-100) 100 (-100) (-100))))
(.fork 0 2
(G (-18155) 81151 55542 100 100 100 100 100 100 (-100) (-100) 100 100 (-100) (-100))
(G (-23066) 78463 57546 (-100) (-100) 100 (-100) (-100) 100 (-100) 100 (-100) 100 (-100) (-100)))))
(.fork 1 2
(.fork 0 2
(G (-8075) 88253 46327 (-100) 100 (-100) 100 100 100 (-100) (-100) 100 100 (-100) (-100))
(.fork 0 5
(G (-41713) 84218 34166 100 (-100) (-100) (-100) (-100) 100 (-100) (-100) 100 (-100) 100 (-100))
(G (-20163) 81954 53638 (-100) (-100) 100 (-100) (-100) 100 (-100) 100 (-100) 100 (-100) (-100))))
(G (-25256) 91362 31861 (-100) (-100) 100 52 52 100 (-100) 100 (-100) 84 (-84) (-100))))
theorem k4308 : Valid (split (split (split (split (split (split (split (root ![0,2,4,3,1] 0) 2 5) 0 5) 5 1) 1 4) 3 0) 0 4) 4 5) := sound (split (split (split (split (split (split (split (root ![0,2,4,3,1] 0) 2 5) 0 5) 5 1) 1 4) 3 0) 0 4) 4 5) w4307 (by decide +kernel)
def w4309 : Proof := (.fork 0 4
(T 84083 4167)
(.fork 0 1
(T 80292 4167)
(.fork 0 2
(T 74417 4167)
(G (-34501) 92819 13941 100 100 100 100 (-100) (-100) 100 (-100) (-100) (-100) 100 (-100)))))
theorem k4310 : Valid (split (split (split (split (split (split (split (split (split (split (root ![0,2,4,3,1] 0) 2 5) 0 5) 5 1) 1 4) 3 0) 0 4) 5 4) 3 4) 2 4) 1 4) := sound (split (split (split (split (split (split (split (split (split (split (root ![0,2,4,3,1] 0) 2 5) 0 5) 5 1) 1 4) 3 0) 0 4) 5 4) 3 4) 2 4) 1 4) w4309 (by decide +kernel)
def w4311 : Proof := (.fork 2 4
(.fork 4 5
(.fork 3 5
(.fork 1 5
(T 81719 1042)
(.fork 0 1
(.fork 1 3
(T 84182 1563)
(G (-21207) 90773 36201 100 (-100) (-100) 100 (-100) (-100) (-100) (-100) 100 (-100) 100 (-100)))
(T 82948 1042)))
(.fork 1 3
(T 85125 4167)
(.fork 0 1
(.fork 1 5
(T 85318 2604)
(G (-21649) 90785 35907 100 (-100) (-100) 100 (-100) (-100) (-100) (-100) 100 (-100) 100 (-100)))
(T 84083 2083))))
(.fork 1 4
(T 89104 2083)
(.fork 1 3
(T 87115 3125)
(.fork 0 1
(G (-21998) 90986 35180 100 (-100) (-100) 100 (-100) (-100) (-100) (-100) 100 (-100) 100 (-100))
(T 86073 1042)))))
(.fork 1 2
(T 80771 2083)
(.fork 3 5
(.fork 1 5
(T 80677 1042)
(.fork 0 1
(.fork 1 3
(T 83141 1563)
(G (-21478) 90095 37705 100 100 100 100 100 100 (-100) (-100) 100 100 (-100) (-100)))
(T 81906 1042)))
(.fork 1 3
(T 84083 4167)
(.fork 0 1
(.fork 1 5
(T 84276 2604)
(G (-22104) 89991 37590 100 100 100 100 100 100 (-100) (-100) 100 100 (-100) (-100)))
(T 83042 2083))))))
theorem k4312 : Valid (split (split (split (split (split (split (split (split (split (split (split (split (split (root ![0,2,4,3,1] 0) 2 5) 0 5) 5 1) 1 4) 3 0) 0 4) 5 4) 3 4) 2 4) 4 1) 1 2) 0 4) 3 4) := sound (split (split (split (split (split (split (split (split (split (split (split (split (split (root ![0,2,4,3,1] 0) 2 5) 0 5) 5 1) 1 4) 3 0) 0 4) 5 4) 3 4) 2 4) 4 1) 1 2) 0 4) 3 4) w4311 (by decide +kernel)
def w4313 : Proof := (.fork 1 3
(T 79250 8333)
(.fork 1 2
(T 79917 4167)
(.fork 4 5
(.fork 1 5
(T 79823 3125)
(.fork 0 1
(G (-19996) 90701 37062 (-100) 100 (-100) 100 100 100 (-100) (-100) 100 100 (-100) (-100))
(T 81052 3125)))
(.fork 1 4
(T 83229 6250)
(.fork 0 1
(G (-20984) 90491 37026 (-100) 100 (-100) 100 100 100 (-100) (-100) 100 100 (-100) (-100))
(T 82188 4167))))))
theorem k4314 : Valid (split (split (split (split (split (split (split (split (split (split (split (split (split (root ![0,2,4,3,1] 0) 2 5) 0 5) 5 1) 1 4) 3 0) 0 4) 5 4) 3 4) 2 4) 4 1) 1 2) 0 4) 4 3) := sound (split (split (split (split (split (split (split (split (split (split (split (split (split (root ![0,2,4,3,1] 0) 2 5) 0 5) 5 1) 1 4) 3 0) 0 4) 5 4) 3 4) 2 4) 4 1) 1 2) 0 4) 4 3) w4313 (by decide +kernel)
theorem k4315 : Valid (split (split (split (split (split (split (split (split (split (split (split (split (root ![0,2,4,3,1] 0) 2 5) 0 5) 5 1) 1 4) 3 0) 0 4) 5 4) 3 4) 2 4) 4 1) 1 2) 0 4) := glue (split (split (split (split (split (split (split (split (split (split (split (split (root ![0,2,4,3,1] 0) 2 5) 0 5) 5 1) 1 4) 3 0) 0 4) 5 4) 3 4) 2 4) 4 1) 1 2) 0 4) 3 4 k4312 k4314 (by decide +kernel)
def w4316 : Proof := (.fork 0 1
(.fork 1 3
(T 76312 6250)
(.fork 1 2
(T 76979 2083)
(.fork 1 5
(T 78021 2083)
(.fork 1 4
(T 79250 2083)
(G (-45449) 81620 35672 100 (-100) (-100) (-100) (-100) 100 (-100) (-100) 100 (-100) 100 (-100))))))
(.fork 0 2
(T 73375 4167)
(G (-26597) 88003 39345 100 100 100 (-100) (-100) 100 100 (-100) (-100) (-100) 100 (-100))))
theorem k4317 : Valid (split (split (split (split (split (split (split (split (split (split (split (split (root ![0,2,4,3,1] 0) 2 5) 0 5) 5 1) 1 4) 3 0) 0 4) 5 4) 3 4) 2 4) 4 1) 1 2) 4 0) := sound (split (split (split (split (split (split (split (split (split (split (split (split (root ![0,2,4,3,1] 0) 2 5) 0 5) 5 1) 1 4) 3 0) 0 4) 5 4) 3 4) 2 4) 4 1) 1 2) 4 0) w4316 (by decide +kernel)
theorem k4318 : Valid (split (split (split (split (split (split (split (split (split (split (split (root ![0,2,4,3,1] 0) 2 5) 0 5) 5 1) 1 4) 3 0) 0 4) 5 4) 3 4) 2 4) 4 1) 1 2) := glue (split (split (split (split (split (split (split (split (split (split (split (root ![0,2,4,3,1] 0) 2 5) 0 5) 5 1) 1 4) 3 0) 0 4) 5 4) 3 4) 2 4) 4 1) 1 2) 0 4 k4315 k4317 (by decide +kernel)
def w4319 : Proof := (.fork 0 4
(.fork 3 4
(.fork 4 5
(.fork 1 5
(.fork 3 5
(G (-23699) 93136 27643 (-100) (-100) 100 100 100 100 (-100) 100 (-100) 100 (-100) (-100))
(G (-26583) 81978 50724 (-100) (-100) 100 (-100) (-100) 100 100 (-100) (-100) (-100) 100 (-100)))
(G (-26654) 81855 50886 (-100) (-100) 100 (-100) (-100) 100 100 (-100) (-100) (-100) 100 (-100)))
(.fork 1 4
(.fork 2 4
(T 90240 3125)
(G (-27762) 82125 49848 (-100) (-100) 100 (-100) (-100) 100 100 (-100) (-100) (-100) 100 (-100)))
(G (-27562) 81805 50481 (-100) (-100) 100 (-100) (-100) 100 100 (-100) (-100) (-100) 100 (-100))))
(.fork 2 3
(G (-32189) 83536 44560 (-100) 100 (-100) (-100) 100 (-100) 100 100 100 100 (-100) (-100))
(G (-27830) 84044 46498 (-100) (-100) 100 (-60) (-100) 60 100 (-100) (-100) (-86) 86 (-100))))
(.fork 0 2
(.fork 2 3
(G (-35619) 93231 6272 (-86) 86 (-100) 100 (-100) (-100) (-60) (-100) 60 (-100) (-100) 100)
(G (-25285) 92499 28365 (-100) (-100) 100 100 100 100 (-100) 100 (-100) 100 (-100) (-100)))
(G (-42886) 89024 15345 100 (-100) (-100) (-100) 100 (-100) (-100) 100 (-100) (-100) (-100) 100)))
theorem k4320 : Valid (split (split (split (split (split (split (split (split (split (split (split (split (root ![0,2,4,3,1] 0) 2 5) 0 5) 5 1) 1 4) 3 0) 0 4) 5 4) 3 4) 2 4) 4 1) 2 1) 1 3) := sound (split (split (split (split (split (split (split (split (split (split (split (split (root ![0,2,4,3,1] 0) 2 5) 0 5) 5 1) 1 4) 3 0) 0 4) 5 4) 3 4) 2 4) 4 1) 2 1) 1 3) w4319 (by decide +kernel)
def w4321 : Proof := (.fork 0 1
(.fork 1 5
(.fork 4 5
(G (-44484) 83564 32221 100 (-100) (-100) (-100) (-100) 100 (-100) (-100) 100 (-100) 100 (-100))
(.fork 0 4
(.fork 1 4
(.fork 3 4
(.fork 2 4
(T 92990 1042)
(G (-22569) 91245 34133 100 (-100) (-100) 100 (-100) (-100) (-100) (-100) 100 (-100) 100 (-100)))
(G (-22334) 90938 35092 100 (-100) (-100) 100 (-100) (-100) (-100) (-100) 100 (-100) 100 (-100)))
(G (-21648) 90890 35642 100 (-100) (-100) 100 (-100) (-100) (-100) (-100) 100 (-100) 100 (-100)))
(G (-21081) 90640 36606 100 (-100) (-100) 100 (-100) (-100) (-100) (-100) 100 (-100) 100 (-100))))
(.fork 1 4
(.fork 0 4
(.fork 4 5
(G (-46240) 82997 31200 100 100 100 (-100) (-100) 100 (-100) (-100) 100 100 (-100) (-100))
(.fork 3 4
(.fork 2 4
(.fork 1 4
(T 95073 1042)
(G (-46403) 83062 30782 100 100 100 (-100) (-100) 100 (-100) (-100) 100 100 (-100) (-100)))
(G (-46351) 82863 31391 100 100 100 (-100) (-100) 100 (-100) (-100) 100 100 (-100) (-100)))
(G (-46568) 82654 31619 100 100 100 (-100) (-100) 100 (-100) (-100) 100 100 (-100) (-100))))
(G (-46330) 82986 31095 100 100 100 (-100) (-100) 100 (-100) (-100) 100 100 (-100) (-100)))
(G (-46551) 83474 29412 100 100 100 (-100) (-100) 100 (-100) (-100) 100 100 (-100) (-100))))
(.fork 0 4
(.fork 4 5
(G (-25070) 92973 26971 (-100) (-100) 100 100 100 100 (-100) 100 (-100) 100 (-100) (-100))
(.fork 1 4
(.fork 3 4
(.fork 2 4
(T 90240 1042)
(G (-26917) 92553 26634 (-100) (-100) 100 100 100 100 (-100) 100 (-100) 100 (-100) (-100)))
(G (-27488) 92295 26946 (-100) (-100) 100 100 100 100 (-100) 100 (-100) 100 (-100) (-100)))
(G (-26501) 92655 26697 (-100) (-100) 100 100 100 100 (-100) 100 (-100) 100 (-100) (-100))))
(G (-23374) 82482 51482 (-100) (-100) 100 (-100) (-100) 100 100 (-100) (-100) (-100) 100 (-100))))
theorem k4322 : Valid (split (split (split (split (split (split (split (split (split (split (split (split (root ![0,2,4,3,1] 0) 2 5) 0 5) 5 1) 1 4) 3 0) 0 4) 5 4) 3 4) 2 4) 4 1) 2 1) 3 1) := sound (split (split (split (split (split (split (split (split (split (split (split (split (root ![0,2,4,3,1] 0) 2 5) 0 5) 5 1) 1 4) 3 0) 0 4) 5 4) 3 4) 2 4) 4 1) 2 1) 3 1) w4321 (by decide +kernel)
theorem k4323 : Valid (split (split (split (split (split (split (split (split (split (split (split (root ![0,2,4,3,1] 0) 2 5) 0 5) 5 1) 1 4) 3 0) 0 4) 5 4) 3 4) 2 4) 4 1) 2 1) := glue (split (split (split (split (split (split (split (split (split (split (split (root ![0,2,4,3,1] 0) 2 5) 0 5) 5 1) 1 4) 3 0) 0 4) 5 4) 3 4) 2 4) 4 1) 2 1) 1 3 k4320 k4322 (by decide +kernel)
theorem k4324 : Valid (split (split (split (split (split (split (split (split (split (split (root ![0,2,4,3,1] 0) 2 5) 0 5) 5 1) 1 4) 3 0) 0 4) 5 4) 3 4) 2 4) 4 1) := glue (split (split (split (split (split (split (split (split (split (split (root ![0,2,4,3,1] 0) 2 5) 0 5) 5 1) 1 4) 3 0) 0 4) 5 4) 3 4) 2 4) 4 1) 1 2 k4318 k4323 (by decide +kernel)
theorem k4325 : Valid (split (split (split (split (split (split (split (split (split (root ![0,2,4,3,1] 0) 2 5) 0 5) 5 1) 1 4) 3 0) 0 4) 5 4) 3 4) 2 4) := glue (split (split (split (split (split (split (split (split (split (root ![0,2,4,3,1] 0) 2 5) 0 5) 5 1) 1 4) 3 0) 0 4) 5 4) 3 4) 2 4) 1 4 k4310 k4324 (by decide +kernel)
def w4326 : Proof := (.fork 3 5
(.fork 4 5
(.fork 1 5
(T 72625 4167)
(.fork 0 1
(G (-24967) 79265 55621 (-100) (-100) 100 (-100) (-100) 100 100 (-100) (-100) 100 100 100)
(T 71865 5208)))
(.fork 1 4
(T 72625 4167)
(.fork 0 1
(G (-25190) 79118 55730 (-100) (-100) 100 (-100) (-100) 100 100 (-100) (-100) 100 100 100)
(T 71865 5208))))
(.fork 3 4
(.fork 1 4
(T 72813 6250)
(.fork 0 1
(.fork 1 3
(T 73948 9375)
(G (-25651) 78648 56183 (-100) (-100) 100 (-100) (-100) 100 100 (-100) (-100) 100 100 100))
(T 72052 7292)))
(.fork 2 3
(.fork 0 3
(.fork 1 3
(T 75078 16146)
(.fork 1 4
(T 74891 14063)
(.fork 0 1
(G (-27614) 77644 56647 (-100) (-100) 100 (-100) (-100) 100 100 (-100) (-100) 100 100 100)
(T 74464 14063))))
(.fork 0 1
(.fork 1 4
(T 73849 11979)
(.fork 1 3
(T 73422 11979)
(G (-26804) 78079 56437 (-100) (-100) 100 (-100) (-100) 100 100 (-100) (-100) 100 100 100)))
(T 71953 9896)))
(.fork 0 1
(.fork 1 4
(T 73568 10938)
(G (-26088) 78290 56481 (-100) (-100) 100 (-100) (-100) 100 100 (-100) (-100) 100 100 100))
(T 71672 8854)))))
theorem k4327 : Valid (split (split (split (split (split (split (split (split (split (split (split (split (split (split (root ![0,2,4,3,1] 0) 2 5) 0 5) 5 1) 1 4) 3 0) 0 4) 5 4) 3 4) 4 2) 1 2) 2 3) 1 3) 2 5) 0 4) := sound (split (split (split (split (split (split (split (split (split (split (split (split (split (split (root ![0,2,4,3,1] 0) 2 5) 0 5) 5 1) 1 4) 3 0) 0 4) 5 4) 3 4) 4 2) 1 2) 2 3) 1 3) 2 5) 0 4) w4326 (by decide +kernel)
def w4328 : Proof := (.fork 3 5
(.fork 0 1
(.fork 1 5
(T 71010 5208)
(.fork 1 4
(T 70250 6250)
(G (-24767) 78995 56092 (-100) (-100) 100 (-100) (-100) 100 100 (-100) (-100) 100 100 100)))
(.fork 0 5
(T 69208 4167)
(.fork 0 2
(T 67026 4688)
(G (-9562) 80639 58360 100 100 100 100 100 100 100 (-100) (-100) (-100) 100 (-100)))))
(.fork 0 1
(.fork 2 3
(.fork 3 4
(.fork 1 4
(T 70151 8854)
(.fork 1 3
(T 71620 10938)
(G (-26139) 78290 56457 (-100) (-100) 100 (-100) (-100) 100 100 (-100) (-100) 100 100 100)))
(.fork 1 3
(T 73276 15104)
(.fork 1 4
(T 72661 13021)
(G (-26952) 77862 56666 (-100) (-100) 100 (-100) (-100) 100 100 (-100) (-100) 100 100 100))))
(.fork 1 4
(T 69870 7813)
(G (-25422) 78495 56500 (-100) (-100) 100 (-100) (-100) 100 100 (-100) (-100) 100 100 100)))
(.fork 0 3
(.fork 2 3
(G (-13764) 78610 60258 100 100 100 100 100 100 100 (-100) (-100) (-100) 100 (-100))
(.fork 0 2
(T 69396 8333)
(G (-12422) 79239 59723 100 100 100 100 100 100 100 (-100) (-100) (-100) 100 (-100))))
(.fork 0 2
(.fork 2 3
(G (-11321) 79713 59310 100 100 100 100 100 100 100 (-100) (-100) (-100) 100 (-100))
(T 67500 6250))
(G (-10500) 80006 59066 100 100 100 100 100 100 100 (-100) (-100) (-100) 100 (-100))))))
theorem k4329 : Valid (split (split (split (split (split (split (split (split (split (split (split (split (split (split (root ![0,2,4,3,1] 0) 2 5) 0 5) 5 1) 1 4) 3 0) 0 4) 5 4) 3 4) 4 2) 1 2) 2 3) 1 3) 2 5) 4 0) := sound (split (split (split (split (split (split (split (split (split (split (split (split (split (split (root ![0,2,4,3,1] 0) 2 5) 0 5) 5 1) 1 4) 3 0) 0 4) 5 4) 3 4) 4 2) 1 2) 2 3) 1 3) 2 5) 4 0) w4328 (by decide +kernel)
theorem k4330 : Valid (split (split (split (split (split (split (split (split (split (split (split (split (split (root ![0,2,4,3,1] 0) 2 5) 0 5) 5 1) 1 4) 3 0) 0 4) 5 4) 3 4) 4 2) 1 2) 2 3) 1 3) 2 5) := glue (split (split (split (split (split (split (split (split (split (split (split (split (split (root ![0,2,4,3,1] 0) 2 5) 0 5) 5 1) 1 4) 3 0) 0 4) 5 4) 3 4) 4 2) 1 2) 2 3) 1 3) 2 5) 0 4 k4327 k4329 (by decide +kernel)
def w4331 : Proof := (.fork 0 2
(.fork 2 3
(.fork 3 4
(G (-9699) 82856 55144 100 100 100 100 100 100 100 (-100) (-100) (-100) (-100) 100)
(.fork 3 5
(.fork 1 4
(T 70724 11979)
(G (-47840) 77470 41350 100 (-100) (-100) (-100) (-100) 100 (-100) (-100) 100 (-100) 100 (-100)))
(G 30400 91638 26046 (-100) 100 (-100) 100 (-100) (-100) 100 100 100 (-100) 100 (-100))))
(G (-9524) 82344 55935 100 100 100 100 100 100 100 (-100) (-100) (-100) (-100) 100))
(.fork 0 4
(.fork 3 4
(G (-8565) 83842 53825 100 100 100 100 100 100 100 (-100) (-100) (-100) (-100) 100)
(.fork 3 5
(.fork 0 1
(.fork 1 4
(T 70724 9896)
(G (-47065) 78258 40751 100 (-100) (-100) (-100) (-100) 100 (-100) (-100) 100 (-100) 100 (-100)))
(T 68828 7813))
(G 30229 91749 25853 (-100) 100 (-100) 100 (-100) (-100) 100 100 100 (-100) 100 (-100))))
(.fork 0 1
(.fork 3 5
(.fork 1 4
(T 67026 6771)
(G (-46423) 78866 40313 100 (-100) (-100) (-100) (-100) 100 (-100) (-100) 100 (-100) 100 (-100)))
(G 30667 91846 24976 (-100) 100 (-100) 100 (-100) (-100) 100 100 100 (-100) 100 (-100)))
(.fork 0 3
(.fork 3 5
(.fork 0 5
(T 66552 7292)
(G (-11643) 79217 59910 100 100 100 100 100 100 100 (-100) (-100) (-100) 100 (-100)))
(G (-12982) 78591 60456 100 100 100 100 100 100 100 (-100) (-100) (-100) 100 (-100)))
(.fork 0 5
(.fork 3 5
(T 64656 5208)
(G (-10549) 79682 59494 100 100 100 100 100 100 100 (-100) (-100) (-100) 100 (-100)))
(G (-9738) 79960 59258 100 100 100 100 100 100 100 (-100) (-100) (-100) 100 (-100)))))))
theorem k4332 : Valid (split (split (split (split (split (split (split (split (split (split (split (split (split (root ![0,2,4,3,1] 0) 2 5) 0 5) 5 1) 1 4) 3 0) 0 4) 5 4) 3 4) 4 2) 1 2) 2 3) 1 3) 5 2) := sound (split (split (split (split (split (split (split (split (split (split (split (split (split (root ![0,2,4,3,1] 0) 2 5) 0 5) 5 1) 1 4) 3 0) 0 4) 5 4) 3 4) 4 2) 1 2) 2 3) 1 3) 5 2) w4331 (by decide +kernel)
theorem k4333 : Valid (split (split (split (split (split (split (split (split (split (split (split (split (root ![0,2,4,3,1] 0) 2 5) 0 5) 5 1) 1 4) 3 0) 0 4) 5 4) 3 4) 4 2) 1 2) 2 3) 1 3) := glue (split (split (split (split (split (split (split (split (split (split (split (split (root ![0,2,4,3,1] 0) 2 5) 0 5) 5 1) 1 4) 3 0) 0 4) 5 4) 3 4) 4 2) 1 2) 2 3) 1 3) 2 5 k4330 k4332 (by decide +kernel)
def w4334 : Proof := (G (-16887) 88256 43882 100 (-100) (-100) 100 (-100) (-100) (-100) (-100) 100 (-100) 100 (-100))
theorem k4335 : Valid (split (split (split (split (split (split (split (split (split (split (split (split (split (root ![0,2,4,3,1] 0) 2 5) 0 5) 5 1) 1 4) 3 0) 0 4) 5 4) 3 4) 4 2) 1 2) 2 3) 3 1) 0 1) := sound (split (split (split (split (split (split (split (split (split (split (split (split (split (root ![0,2,4,3,1] 0) 2 5) 0 5) 5 1) 1 4) 3 0) 0 4) 5 4) 3 4) 4 2) 1 2) 2 3) 3 1) 0 1) w4334 (by decide +kernel)
def w4336 : Proof := (.fork 0 4
(.fork 1 4
(.fork 4 5
(.fork 3 5
(T 71583 2083)
(.fork 0 3
(G (-20240) 87906 43161 100 100 100 100 100 100 (-100) (-100) 100 100 (-100) (-100))
(T 70823 3125)))
(G (-7625) 85081 51991 100 100 100 100 100 100 100 (-100) (-100) (-100) (-100) 100))
(.fork 3 5
(.fork 1 5
(T 70729 2083)
(.fork 0 1
(G (-43749) 79798 41452 100 100 100 (-100) (-100) 100 (-100) (-100) 100 100 (-100) (-100))
(T 69021 2083)))
(.fork 0 3
(G (-19649) 87604 44039 100 100 100 100 100 100 (-100) (-100) 100 100 (-100) (-100))
(.fork 0 1
(G (-26371) 85876 43930 100 100 100 (-100) 100 (-100) (-100) (-100) 100 100 (-100) (-100))
(T 69115 3125)))))
(.fork 0 3
(.fork 3 5
(.fork 1 5
(T 69969 3125)
(.fork 1 4
(T 68260 3125)
(G (-43555) 81445 38336 100 (-100) (-100) (-100) (-100) 100 (-100) (-100) 100 (-100) 100 (-100))))
(.fork 3 4
(.fork 1 4
(T 68354 4167)
(G (-44421) 80701 38912 100 (-100) (-100) (-100) (-100) 100 (-100) (-100) 100 (-100) 100 (-100)))
(G (-45588) 80227 38540 100 (-100) (-100) (-100) (-100) 100 (-100) (-100) 100 (-100) 100 (-100))))
(.fork 0 5
(.fork 1 5
(T 68167 2083)
(.fork 1 4
(T 66458 2083)
(G (-26081) 96336 6262 (-100) 100 (-100) 100 (-100) (-100) (-100) (-100) 100 (-100) (-100) 100)))
(.fork 0 2
(.fork 1 4
(T 65130 2604)
(G (-20287) 81111 54858 (-100) (-100) 100 (-100) (-100) 100 100 (-100) (-100) (-100) 100 (-100)))
(G (-24208) 82497 51071 (-100) 100 (-100) (-100) 100 (-100) 100 100 100 100 (-100) (-100))))))
theorem k4337 : Valid (split (split (split (split (split (split (split (split (split (split (split (split (split (split (root ![0,2,4,3,1] 0) 2 5) 0 5) 5 1) 1 4) 3 0) 0 4) 5 4) 3 4) 4 2) 1 2) 2 3) 3 1) 1 0) 2 5) := sound (split (split (split (split (split (split (split (split (split (split (split (split (split (split (root ![0,2,4,3,1] 0) 2 5) 0 5) 5 1) 1 4) 3 0) 0 4) 5 4) 3 4) 4 2) 1 2) 2 3) 3 1) 1 0) 2 5) w4336 (by decide +kernel)
def w4338 : Proof := (.fork 0 2
(G (-8380) 83335 54635 100 100 100 100 100 100 100 (-100) (-100) (-100) (-100) 100)
(.fork 0 4
(G (-7707) 84299 53238 100 100 100 100 100 100 100 (-100) (-100) (-100) (-100) 100)
(.fork 0 3
(.fork 3 4
(.fork 1 4
(T 65604 4167)
(G (-44504) 80246 39749 100 (-100) (-100) (-100) (-100) 100 (-100) (-100) 100 (-100) 100 (-100)))
(G (-45705) 79764 39355 100 (-100) (-100) (-100) (-100) 100 (-100) (-100) 100 (-100) 100 (-100)))
(.fork 0 5
(.fork 1 4
(T 64182 3646)
(G (-22447) 79636 56162 (-100) (-100) 100 (-100) (-100) 100 100 100 100 100 (-100) (-100)))
(G 32501 90688 26821 (-100) 100 (-100) 100 (-100) (-100) 100 100 100 (-100) 100 (-100))))))
theorem k4339 : Valid (split (split (split (split (split (split (split (split (split (split (split (split (split (split (root ![0,2,4,3,1] 0) 2 5) 0 5) 5 1) 1 4) 3 0) 0 4) 5 4) 3 4) 4 2) 1 2) 2 3) 3 1) 1 0) 5 2) := sound (split (split (split (split (split (split (split (split (split (split (split (split (split (split (root ![0,2,4,3,1] 0) 2 5) 0 5) 5 1) 1 4) 3 0) 0 4) 5 4) 3 4) 4 2) 1 2) 2 3) 3 1) 1 0) 5 2) w4338 (by decide +kernel)
theorem k4340 : Valid (split (split (split (split (split (split (split (split (split (split (split (split (split (root ![0,2,4,3,1] 0) 2 5) 0 5) 5 1) 1 4) 3 0) 0 4) 5 4) 3 4) 4 2) 1 2) 2 3) 3 1) 1 0) := glue (split (split (split (split (split (split (split (split (split (split (split (split (split (root ![0,2,4,3,1] 0) 2 5) 0 5) 5 1) 1 4) 3 0) 0 4) 5 4) 3 4) 4 2) 1 2) 2 3) 3 1) 1 0) 2 5 k4337 k4339 (by decide +kernel)
theorem k4341 : Valid (split (split (split (split (split (split (split (split (split (split (split (split (root ![0,2,4,3,1] 0) 2 5) 0 5) 5 1) 1 4) 3 0) 0 4) 5 4) 3 4) 4 2) 1 2) 2 3) 3 1) := glue (split (split (split (split (split (split (split (split (split (split (split (split (root ![0,2,4,3,1] 0) 2 5) 0 5) 5 1) 1 4) 3 0) 0 4) 5 4) 3 4) 4 2) 1 2) 2 3) 3 1) 0 1 k4335 k4340 (by decide +kernel)
theorem k4342 : Valid (split (split (split (split (split (split (split (split (split (split (split (root ![0,2,4,3,1] 0) 2 5) 0 5) 5 1) 1 4) 3 0) 0 4) 5 4) 3 4) 4 2) 1 2) 2 3) := glue (split (split (split (split (split (split (split (split (split (split (split (root ![0,2,4,3,1] 0) 2 5) 0 5) 5 1) 1 4) 3 0) 0 4) 5 4) 3 4) 4 2) 1 2) 2 3) 1 3 k4333 k4341 (by decide +kernel)
def w4343 : Proof := (G (-20584) 87940 42930 (-100) (-100) 100 (-100) 20 (-20) 100 20 20 100 (-100) (-100))
theorem k4344 : Valid (split (split (split (split (split (split (split (split (split (split (split (split (root ![0,2,4,3,1] 0) 2 5) 0 5) 5 1) 1 4) 3 0) 0 4) 5 4) 3 4) 4 2) 1 2) 3 2) 0 2) := sound (split (split (split (split (split (split (split (split (split (split (split (split (root ![0,2,4,3,1] 0) 2 5) 0 5) 5 1) 1 4) 3 0) 0 4) 5 4) 3 4) 4 2) 1 2) 3 2) 0 2) w4343 (by decide +kernel)
def w4345 : Proof := (G (-15826) 87985 44812 100 (-100) (-100) 100 (-100) (-100) (-100) (-100) 100 (-100) 100 (-100))
theorem k4346 : Valid (split (split (split (split (split (split (split (split (split (split (split (split (split (root ![0,2,4,3,1] 0) 2 5) 0 5) 5 1) 1 4) 3 0) 0 4) 5 4) 3 4) 4 2) 1 2) 3 2) 2 0) 0 1) := sound (split (split (split (split (split (split (split (split (split (split (split (split (split (root ![0,2,4,3,1] 0) 2 5) 0 5) 5 1) 1 4) 3 0) 0 4) 5 4) 3 4) 4 2) 1 2) 3 2) 2 0) 0 1) w4345 (by decide +kernel)
def w4347 : Proof := (.fork 0 4
(.fork 2 5
(.fork 1 4
(T 69594 1042)
(.fork 1 5
(T 68740 1042)
(.fork 0 1
(G (-43490) 79708 41895 100 100 100 (-100) (-100) 100 (-100) (-100) 100 100 (-100) (-100))
(T 67031 1042))))
(.fork 1 4
(.fork 2 4
(T 67698 1042)
(.fork 0 2
(G (-16905) 86889 46525 100 100 100 100 100 100 (-100) (-100) 100 100 (-100) (-100))
(T 64948 1042)))
(.fork 0 2
(G (-16883) 87068 46196 100 100 100 100 100 100 (-100) (-100) 100 100 (-100) (-100))
(.fork 0 1
(G (-26097) 85433 44947 100 100 100 (-100) 100 (-100) (-100) (-100) 100 100 (-100) (-100))
(T 65135 1042)))))
(.fork 2 5
(.fork 0 5
(.fork 1 5
(T 67885 1042)
(.fork 1 4
(T 66177 1042)
(G (-24342) 96692 7629 (-100) 100 (-100) 100 (-100) (-100) (-100) (-100) 100 (-100) (-100) 100)))
(.fork 0 3
(.fork 1 4
(T 64849 1563)
(G (-25053) 96457 8273 (-100) 100 (-100) 100 (-100) (-100) (-100) (-100) 100 (-100) (-100) 100))
(G (-23981) 82504 51167 (-100) 100 (-100) (-100) 100 (-100) 100 100 100 100 (-100) (-100))))
(.fork 0 2
(.fork 2 4
(.fork 1 4
(T 62385 1042)
(G (-20464) 79808 56674 (-100) (-100) 100 (-100) (-100) 100 100 100 100 100 (-100) (-100)))
(G (-19510) 79541 57381 (-100) (-100) 100 (-100) (-100) 100 100 100 100 100 (-100) (-100)))
(.fork 0 3
(.fork 1 4
(T 62953 1563)
(G (-23007) 96840 9628 (-100) 100 (-100) 100 (-100) (-100) (-100) (-100) 100 (-100) (-100) 100))
(G (-23337) 82140 52042 (-100) 100 (-100) (-100) 100 (-100) 100 100 100 100 (-100) (-100))))))
theorem k4348 : Valid (split (split (split (split (split (split (split (split (split (split (split (split (split (split (root ![0,2,4,3,1] 0) 2 5) 0 5) 5 1) 1 4) 3 0) 0 4) 5 4) 3 4) 4 2) 1 2) 3 2) 2 0) 1 0) 3 5) := sound (split (split (split (split (split (split (split (split (split (split (split (split (split (split (root ![0,2,4,3,1] 0) 2 5) 0 5) 5 1) 1 4) 3 0) 0 4) 5 4) 3 4) 4 2) 1 2) 3 2) 2 0) 1 0) 3 5) w4347 (by decide +kernel)
def w4349 : Proof := (.fork 0 3
(G (-7345) 83263 54894 100 100 100 100 100 100 100 (-100) (-100) (-100) (-100) 100)
(.fork 0 4
(G (-6694) 84216 53506 100 100 100 100 100 100 100 (-100) (-100) (-100) (-100) 100)
(.fork 0 2
(G 21914 70054 67914 100 52 52 100 (-100) (-100) 100 84 84 (-100) (-100) 100)
(.fork 0 5
(.fork 1 4
(T 62193 2604)
(G (-21452) 79586 56620 (-100) (-100) 100 (-100) (-100) 100 100 100 100 100 (-100) (-100)))
(G 33277 89775 28863 (-100) 100 (-100) 100 (-100) (-100) 100 100 100 (-100) 100 (-100))))))
theorem k4350 : Valid (split (split (split (split (split (split (split (split (split (split (split (split (split (split (root ![0,2,4,3,1] 0) 2 5) 0 5) 5 1) 1 4) 3 0) 0 4) 5 4) 3 4) 4 2) 1 2) 3 2) 2 0) 1 0) 5 3) := sound (split (split (split (split (split (split (split (split (split (split (split (split (split (split (root ![0,2,4,3,1] 0) 2 5) 0 5) 5 1) 1 4) 3 0) 0 4) 5 4) 3 4) 4 2) 1 2) 3 2) 2 0) 1 0) 5 3) w4349 (by decide +kernel)
theorem k4351 : Valid (split (split (split (split (split (split (split (split (split (split (split (split (split (root ![0,2,4,3,1] 0) 2 5) 0 5) 5 1) 1 4) 3 0) 0 4) 5 4) 3 4) 4 2) 1 2) 3 2) 2 0) 1 0) := glue (split (split (split (split (split (split (split (split (split (split (split (split (split (root ![0,2,4,3,1] 0) 2 5) 0 5) 5 1) 1 4) 3 0) 0 4) 5 4) 3 4) 4 2) 1 2) 3 2) 2 0) 1 0) 3 5 k4348 k4350 (by decide +kernel)
theorem k4352 : Valid (split (split (split (split (split (split (split (split (split (split (split (split (root ![0,2,4,3,1] 0) 2 5) 0 5) 5 1) 1 4) 3 0) 0 4) 5 4) 3 4) 4 2) 1 2) 3 2) 2 0) := glue (split (split (split (split (split (split (split (split (split (split (split (split (root ![0,2,4,3,1] 0) 2 5) 0 5) 5 1) 1 4) 3 0) 0 4) 5 4) 3 4) 4 2) 1 2) 3 2) 2 0) 0 1 k4346 k4351 (by decide +kernel)
theorem k4353 : Valid (split (split (split (split (split (split (split (split (split (split (split (root ![0,2,4,3,1] 0) 2 5) 0 5) 5 1) 1 4) 3 0) 0 4) 5 4) 3 4) 4 2) 1 2) 3 2) := glue (split (split (split (split (split (split (split (split (split (split (split (root ![0,2,4,3,1] 0) 2 5) 0 5) 5 1) 1 4) 3 0) 0 4) 5 4) 3 4) 4 2) 1 2) 3 2) 0 2 k4344 k4352 (by decide +kernel)
theorem k4354 : Valid (split (split (split (split (split (split (split (split (split (split (root ![0,2,4,3,1] 0) 2 5) 0 5) 5 1) 1 4) 3 0) 0 4) 5 4) 3 4) 4 2) 1 2) := glue (split (split (split (split (split (split (split (split (split (split (root ![0,2,4,3,1] 0) 2 5) 0 5) 5 1) 1 4) 3 0) 0 4) 5 4) 3 4) 4 2) 1 2) 2 3 k4342 k4353 (by decide +kernel)
def w4355 : Proof := (.fork 4 5
(G (-25661) 79832 54483 (-100) (-100) 100 (-100) (-100) 100 100 (-100) (-100) 100 100 100)
(.fork 0 4
(.fork 2 4
(T 76177 5208)
(.fork 2 5
(T 76271 6250)
(.fork 2 3
(T 76458 8333)
(G (-21967) 87721 42691 100 100 100 100 100 100 (-100) (-100) 100 100 (-100) (-100)))))
(.fork 2 5
(T 75510 5208)
(.fork 2 3
(T 75698 7292)
(G (-46726) 79666 38342 100 (-100) (-100) (-100) (-100) 100 (-100) (-100) 100 (-100) 100 (-100))))))
theorem k4356 : Valid (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (root ![0,2,4,3,1] 0) 2 5) 0 5) 5 1) 1 4) 3 0) 0 4) 5 4) 3 4) 4 2) 2 1) 1 4) 2 3) 0 1) 1 3) 3 5) := sound (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (root ![0,2,4,3,1] 0) 2 5) 0 5) 5 1) 1 4) 3 0) 0 4) 5 4) 3 4) 4 2) 2 1) 1 4) 2 3) 0 1) 1 3) 3 5) w4355 (by decide +kernel)
def w4357 : Proof := (.fork 3 4
(.fork 0 4
(.fork 2 4
(T 76365 7292)
(.fork 2 3
(T 76552 9375)
(.fork 2 5
(T 76552 9375)
(G (-22339) 87531 42887 100 100 100 100 100 100 (-100) (-100) 100 100 (-100) (-100)))))
(.fork 0 3
(.fork 2 3
(T 76219 9375)
(.fork 2 5
(T 76219 9375)
(G (-32147) 85287 41143 100 100 100 (-100) 40 (-40) (-100) (-100) 100 100 (-40) (-40))))
(.fork 2 5
(T 75365 7292)
(.fork 0 2
(G (-31739) 85575 40859 100 100 100 (-100) 40 (-40) (-100) (-100) 100 100 (-40) (-40))
(T 74938 6250)))))
(.fork 0 3
(.fork 2 3
(T 77115 15625)
(.fork 2 4
(T 76927 13542)
(G (-40685) 91245 4371 100 86 86 100 (-100) (-100) (-60) (-100) 60 (-100) (-100) 100)))
(.fork 0 4
(.fork 2 4
(T 76406 11458)
(.fork 2 5
(T 76406 11458)
(.fork 2 3
(T 76240 11458)
(G (-32580) 84893 41614 100 100 100 (-100) 40 (-40) (-100) (-100) 100 100 (-40) (-40)))))
(.fork 2 5
(T 75552 9375)
(.fork 0 2
(.fork 2 3
(T 75813 10417)
(G (-32175) 85181 41340 100 100 100 (-100) 40 (-40) (-100) (-100) 100 100 (-40) (-40)))
(T 75125 8333))))))
theorem k4358 : Valid (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (root ![0,2,4,3,1] 0) 2 5) 0 5) 5 1) 1 4) 3 0) 0 4) 5 4) 3 4) 4 2) 2 1) 1 4) 2 3) 0 1) 1 3) 5 3) := sound (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (root ![0,2,4,3,1] 0) 2 5) 0 5) 5 1) 1 4) 3 0) 0 4) 5 4) 3 4) 4 2) 2 1) 1 4) 2 3) 0 1) 1 3) 5 3) w4357 (by decide +kernel)
theorem k4359 : Valid (split (split (split (split (split (split (split (split (split (split (split (split (split (split (root ![0,2,4,3,1] 0) 2 5) 0 5) 5 1) 1 4) 3 0) 0 4) 5 4) 3 4) 4 2) 2 1) 1 4) 2 3) 0 1) 1 3) := glue (split (split (split (split (split (split (split (split (split (split (split (split (split (split (root ![0,2,4,3,1] 0) 2 5) 0 5) 5 1) 1 4) 3 0) 0 4) 5 4) 3 4) 4 2) 2 1) 1 4) 2 3) 0 1) 1 3) 3 5 k4356 k4358 (by decide +kernel)
def w4360 : Proof := (.fork 1 4
(.fork 4 5
(G (-44786) 80801 38281 100 (-100) (-100) (-100) (-100) 100 (-100) (-100) 100 (-100) 100 (-100))
(.fork 0 4
(G (-8575) 85531 51097 100 100 100 100 100 100 100 (-100) (-100) (-100) (-100) 100)
(G (-45641) 80032 38881 100 (-100) (-100) (-100) (-100) 100 (-100) (-100) 100 (-100) 100 (-100))))
(G (-45603) 81094 36662 100 (-100) (-100) (-100) (-100) 100 (-100) (-100) 100 (-100) 100 (-100)))
theorem k4361 : Valid (split (split (split (split (split (split (split (split (split (split (split (split (split (split (root ![0,2,4,3,1] 0) 2 5) 0 5) 5 1) 1 4) 3 0) 0 4) 5 4) 3 4) 4 2) 2 1) 1 4) 2 3) 0 1) 3 1) := sound (split (split (split (split (split (split (split (split (split (split (split (split (split (split (root ![0,2,4,3,1] 0) 2 5) 0 5) 5 1) 1 4) 3 0) 0 4) 5 4) 3 4) 4 2) 2 1) 1 4) 2 3) 0 1) 3 1) w4360 (by decide +kernel)
theorem k4362 : Valid (split (split (split (split (split (split (split (split (split (split (split (split (split (root ![0,2,4,3,1] 0) 2 5) 0 5) 5 1) 1 4) 3 0) 0 4) 5 4) 3 4) 4 2) 2 1) 1 4) 2 3) 0 1) := glue (split (split (split (split (split (split (split (split (split (split (split (split (split (root ![0,2,4,3,1] 0) 2 5) 0 5) 5 1) 1 4) 3 0) 0 4) 5 4) 3 4) 4 2) 2 1) 1 4) 2 3) 0 1) 1 3 k4359 k4361 (by decide +kernel)
def w4363 : Proof := (.fork 4 5
(.fork 2 5
(T 72906 3125)
(.fork 0 2
(G (-25056) 79619 55072 (-100) (-100) 100 (-100) (-100) 100 100 (-100) (-100) 100 100 100)
(T 72146 4167)))
(.fork 1 4
(.fork 2 4
(T 73240 3125)
(.fork 0 2
(.fork 2 5
(T 74281 5208)
(.fork 2 3
(T 74469 7292)
(G (-21279) 87626 43231 100 100 100 100 100 100 (-100) (-100) 100 100 (-100) (-100))))
(T 72479 4167)))
(.fork 0 2
(.fork 2 5
(T 73521 4167)
(.fork 2 3
(T 73708 6250)
(G (-46184) 79722 38877 100 (-100) (-100) (-100) (-100) 100 (-100) (-100) 100 (-100) 100 (-100))))
(T 71719 3125))))
theorem k4364 : Valid (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (root ![0,2,4,3,1] 0) 2 5) 0 5) 5 1) 1 4) 3 0) 0 4) 5 4) 3 4) 4 2) 2 1) 1 4) 2 3) 1 0) 0 4) 3 5) := sound (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (root ![0,2,4,3,1] 0) 2 5) 0 5) 5 1) 1 4) 3 0) 0 4) 5 4) 3 4) 4 2) 2 1) 1 4) 2 3) 1 0) 0 4) 3 5) w4363 (by decide +kernel)
def w4365 : Proof := (.fork 1 4
(.fork 2 4
(T 73427 5208)
(.fork 0 2
(.fork 2 3
(T 74562 8333)
(.fork 2 5
(T 74562 8333)
(G (-21646) 87436 43434 100 100 100 100 100 100 (-100) (-100) 100 100 (-100) (-100))))
(T 72667 6250)))
(.fork 1 3
(.fork 0 2
(.fork 2 3
(T 74229 8333)
(.fork 2 5
(T 74229 8333)
(G (-31910) 85218 41469 100 100 100 (-100) 40 (-40) (-100) (-100) 100 100 (-40) (-40))))
(T 72333 6250))
(.fork 0 2
(.fork 2 5
(T 73375 6250)
(.fork 1 2
(G (-31498) 85509 41184 100 100 100 (-100) 40 (-40) (-100) (-100) 100 100 (-40) (-40))
(T 72948 5208)))
(T 71479 4167))))
theorem k4366 : Valid (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (root ![0,2,4,3,1] 0) 2 5) 0 5) 5 1) 1 4) 3 0) 0 4) 5 4) 3 4) 4 2) 2 1) 1 4) 2 3) 1 0) 0 4) 5 3) 3 4) := sound (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (root ![0,2,4,3,1] 0) 2 5) 0 5) 5 1) 1 4) 3 0) 0 4) 5 4) 3 4) 4 2) 2 1) 1 4) 2 3) 1 0) 0 4) 5 3) 3 4) w4365 (by decide +kernel)
def w4367 : Proof := (.fork 1 3
(.fork 0 3
(.fork 2 3
(T 75219 15625)
(.fork 2 4
(T 75031 13542)
(.fork 0 2
(G (-40696) 91228 4610 100 86 86 100 (-100) (-100) (-60) (-100) 60 (-100) (-100) 100)
(T 74604 13542))))
(.fork 0 2
(.fork 2 4
(T 73990 11458)
(.fork 2 3
(T 73563 11458)
(.fork 2 5
(T 74417 11458)
(.fork 1 2
(G (-22455) 87035 43826 100 100 100 100 100 100 (-100) (-100) 100 100 (-100) (-100))
(T 74250 11458)))))
(T 72094 9375)))
(.fork 1 4
(.fork 0 2
(.fork 2 4
(T 74417 10417)
(.fork 2 5
(T 74417 10417)
(.fork 2 3
(T 74250 10417)
(G (-32347) 84818 41948 100 100 100 (-100) 40 (-40) (-100) (-100) 100 100 (-40) (-40)))))
(T 72521 8333))
(.fork 0 2
(.fork 2 5
(T 73563 8333)
(.fork 1 2
(.fork 2 3
(T 73823 9375)
(G (-31939) 85109 41671 100 100 100 (-100) 40 (-40) (-100) (-100) 100 100 (-40) (-40)))
(T 73135 7292)))
(T 71667 6250))))
theorem k4368 : Valid (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (root ![0,2,4,3,1] 0) 2 5) 0 5) 5 1) 1 4) 3 0) 0 4) 5 4) 3 4) 4 2) 2 1) 1 4) 2 3) 1 0) 0 4) 5 3) 4 3) := sound (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (root ![0,2,4,3,1] 0) 2 5) 0 5) 5 1) 1 4) 3 0) 0 4) 5 4) 3 4) 4 2) 2 1) 1 4) 2 3) 1 0) 0 4) 5 3) 4 3) w4367 (by decide +kernel)
theorem k4369 : Valid (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (root ![0,2,4,3,1] 0) 2 5) 0 5) 5 1) 1 4) 3 0) 0 4) 5 4) 3 4) 4 2) 2 1) 1 4) 2 3) 1 0) 0 4) 5 3) := glue (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (root ![0,2,4,3,1] 0) 2 5) 0 5) 5 1) 1 4) 3 0) 0 4) 5 4) 3 4) 4 2) 2 1) 1 4) 2 3) 1 0) 0 4) 5 3) 3 4 k4366 k4368 (by decide +kernel)
theorem k4370 : Valid (split (split (split (split (split (split (split (split (split (split (split (split (split (split (root ![0,2,4,3,1] 0) 2 5) 0 5) 5 1) 1 4) 3 0) 0 4) 5 4) 3 4) 4 2) 2 1) 1 4) 2 3) 1 0) 0 4) := glue (split (split (split (split (split (split (split (split (split (split (split (split (split (split (root ![0,2,4,3,1] 0) 2 5) 0 5) 5 1) 1 4) 3 0) 0 4) 5 4) 3 4) 4 2) 2 1) 1 4) 2 3) 1 0) 0 4) 3 5 k4364 k4369 (by decide +kernel)
def w4371 : Proof := (.fork 3 5
(.fork 0 2
(.fork 2 5
(T 71292 4167)
(.fork 2 4
(T 70531 5208)
(G (-24849) 79356 55544 (-100) (-100) 100 (-100) (-100) 100 100 (-100) (-100) 100 100 100)))
(G (-25046) 88680 38840 100 100 100 (-100) (-100) 100 100 (-100) (-100) (-100) 100 (-100)))
(.fork 0 2
(.fork 1 3
(.fork 3 4
(.fork 2 4
(T 70292 8333)
(.fork 2 3
(T 71760 10417)
(G (-39483) 91800 3725 100 86 86 100 (-100) (-100) (-60) (-100) 60 (-100) (-100) 100)))
(.fork 2 3
(T 73417 14583)
(.fork 2 4
(T 72802 12500)
(G (-25768) 78847 55849 (-100) (-100) 100 (-100) (-100) 100 100 (-100) (-100) (-100) 100 (-100)))))
(.fork 2 4
(T 70292 6250)
(.fork 2 5
(T 72187 8333)
(.fork 1 2
(.fork 2 3
(T 72448 9375)
(G (-47490) 79251 38262 100 (-100) (-100) (-100) (-100) 100 (-100) (-100) 100 (-100) 100 (-100)))
(T 71760 7292)))))
(G (-11698) 79826 59084 100 100 100 100 100 100 100 (-100) (-100) (-100) 100 (-100))))
theorem k4372 : Valid (split (split (split (split (split (split (split (split (split (split (split (split (split (split (root ![0,2,4,3,1] 0) 2 5) 0 5) 5 1) 1 4) 3 0) 0 4) 5 4) 3 4) 4 2) 2 1) 1 4) 2 3) 1 0) 4 0) := sound (split (split (split (split (split (split (split (split (split (split (split (split (split (split (root ![0,2,4,3,1] 0) 2 5) 0 5) 5 1) 1 4) 3 0) 0 4) 5 4) 3 4) 4 2) 2 1) 1 4) 2 3) 1 0) 4 0) w4371 (by decide +kernel)
theorem k4373 : Valid (split (split (split (split (split (split (split (split (split (split (split (split (split (root ![0,2,4,3,1] 0) 2 5) 0 5) 5 1) 1 4) 3 0) 0 4) 5 4) 3 4) 4 2) 2 1) 1 4) 2 3) 1 0) := glue (split (split (split (split (split (split (split (split (split (split (split (split (split (root ![0,2,4,3,1] 0) 2 5) 0 5) 5 1) 1 4) 3 0) 0 4) 5 4) 3 4) 4 2) 2 1) 1 4) 2 3) 1 0) 0 4 k4370 k4372 (by decide +kernel)
theorem k4374 : Valid (split (split (split (split (split (split (split (split (split (split (split (split (root ![0,2,4,3,1] 0) 2 5) 0 5) 5 1) 1 4) 3 0) 0 4) 5 4) 3 4) 4 2) 2 1) 1 4) 2 3) := glue (split (split (split (split (split (split (split (split (split (split (split (split (root ![0,2,4,3,1] 0) 2 5) 0 5) 5 1) 1 4) 3 0) 0 4) 5 4) 3 4) 4 2) 2 1) 1 4) 2 3) 0 1 k4362 k4373 (by decide +kernel)
def w4375 : Proof := (.fork 0 2
(G (-17702) 89175 41646 100 (-100) (-100) 100 (-100) (-100) (-100) (-100) 100 (-100) 100 (-100))
(.fork 0 1
(.fork 1 4
(.fork 2 4
(.fork 4 5
(G (-43839) 80966 39020 100 (-100) (-100) (-100) (-100) 100 (-100) (-100) 100 (-100) 100 (-100))
(.fork 0 4
(G (-7751) 85739 50879 100 100 100 100 100 100 100 (-100) (-100) (-100) (-100) 100)
(G (-44715) 80189 39628 100 (-100) (-100) (-100) (-100) 100 (-100) (-100) 100 (-100) 100 (-100))))
(G (-44239) 81233 38001 100 (-100) (-100) (-100) (-100) 100 (-100) (-100) 100 (-100) 100 (-100)))
(G (-44650) 81698 36493 100 (-100) (-100) (-100) (-100) 100 (-100) (-100) 100 (-100) 100 (-100)))
(.fork 0 4
(.fork 2 4
(.fork 4 5
(.fork 3 5
(T 71865 1042)
(.fork 0 3
(G (-44914) 80321 39130 100 (-100) (-100) (-100) (-100) 100 (-100) (-100) 100 (-100) 100 (-100))
(T 71104 2083)))
(.fork 1 4
(G (-7479) 85461 51386 100 100 100 100 100 100 100 (-100) (-100) (-100) (-100) 100)
(.fork 0 3
(G (-44844) 80046 39771 100 (-100) (-100) (-100) (-100) 100 (-100) (-100) 100 (-100) 100 (-100))
(T 70677 1042))))
(.fork 3 5
(.fork 2 5
(T 71010 1042)
(.fork 0 2
(G (-43314) 81765 37926 100 (-100) (-100) (-100) (-100) 100 (-100) (-100) 100 (-100) 100 (-100))
(T 69302 1042)))
(.fork 0 3
(G (-45336) 80575 38109 100 (-100) (-100) (-100) (-100) 100 (-100) (-100) 100 (-100) 100 (-100))
(.fork 0 2
(G (-44175) 81039 38487 100 (-100) (-100) (-100) (-100) 100 (-100) (-100) 100 (-100) 100 (-100))
(T 69396 2083)))))
(.fork 0 3
(.fork 3 5
(G (-26939) 83084 48697 (-100) 100 (-100) (-100) 100 (-100) 100 100 100 100 (-100) (-100))
(.fork 3 4
(G (-26949) 82749 49258 (-100) 100 (-100) (-100) 100 (-100) 100 100 100 100 (-100) (-100))
(G (-45554) 80700 37582 100 (-100) (-100) (-100) (-100) 100 (-100) (-100) 100 (-100) 100 (-100))))
(G (-25337) 82974 49732 (-100) 100 (-100) (-100) 100 (-100) 100 100 100 100 (-100) (-100))))))
theorem k4376 : Valid (split (split (split (split (split (split (split (split (split (split (split (split (root ![0,2,4,3,1] 0) 2 5) 0 5) 5 1) 1 4) 3 0) 0 4) 5 4) 3 4) 4 2) 2 1) 1 4) 3 2) := sound (split (split (split (split (split (split (split (split (split (split (split (split (root ![0,2,4,3,1] 0) 2 5) 0 5) 5 1) 1 4) 3 0) 0 4) 5 4) 3 4) 4 2) 2 1) 1 4) 3 2) w4375 (by decide +kernel)
theorem k4377 : Valid (split (split (split (split (split (split (split (split (split (split (split (root ![0,2,4,3,1] 0) 2 5) 0 5) 5 1) 1 4) 3 0) 0 4) 5 4) 3 4) 4 2) 2 1) 1 4) := glue (split (split (split (split (split (split (split (split (split (split (split (root ![0,2,4,3,1] 0) 2 5) 0 5) 5 1) 1 4) 3 0) 0 4) 5 4) 3 4) 4 2) 2 1) 1 4) 2 3 k4374 k4376 (by decide +kernel)
def w4378 : Proof := (.fork 1 3
(.fork 2 3
(.fork 0 4
(.fork 3 4
(G (-46436) 81302 35124 100 (-100) (-100) (-100) (-100) 100 (-100) (-100) 100 (-100) 100 (-100))
(.fork 3 5
(G (-25577) 91924 29929 (-100) (-100) 100 100 100 100 (-100) 100 (-100) 100 (-100) (-100))
(.fork 1 3
(.fork 0 3
(G (-28065) 78359 55428 (-100) (-100) 100 (-100) (-100) 100 100 (-100) (-100) (-100) 100 (-100))
(G (-26327) 79512 54633 (-100) (-100) 100 (-100) (-100) 100 100 (-100) (-100) (-100) 100 (-100)))
(G (-27610) 91044 30799 (-100) (-100) 100 100 100 100 (-100) 100 (-100) 100 (-100) (-100)))))
(.fork 0 1
(.fork 3 5
(G (-24528) 92266 29756 (-100) (-100) 100 100 100 100 (-100) 100 (-100) 100 (-100) (-100))
(.fork 1 3
(.fork 3 4
(G (-25530) 79858 54506 (-100) (-100) 100 (-100) (-100) 100 100 (-100) (-100) (-100) 100 (-100))
(.fork 0 3
(G (-27985) 78235 55643 (-100) (-100) 100 (-100) (-100) 100 100 (-100) (-100) (-100) 100 (-100))
(G (-26502) 79211 54984 (-100) (-100) 100 (-100) (-100) 100 100 (-100) (-100) (-100) 100 (-100))))
(G (-26551) 91406 30660 (-100) (-100) 100 100 100 100 (-100) 100 (-100) 100 (-100) (-100))))
(.fork 3 5
(G (-20901) 92812 30807 (-100) (-100) 100 100 100 100 (-100) 100 (-100) 100 (-100) (-100))
(.fork 0 2
(.fork 3 4
(G (-24238) 80189 54610 (-100) (-100) 100 (-100) (-100) 100 100 (-100) (-100) (-100) 100 (-100))
(.fork 1 3
(.fork 2 3
(T 73984 15104)
(G (-26057) 78849 55712 (-100) (-100) 100 (-100) (-100) 100 100 (-100) (-100) (-100) 100 (-100)))
(G (-25221) 79547 55102 (-100) (-100) 100 (-100) (-100) 100 100 (-100) (-100) (-100) 100 (-100))))
(G (-12247) 79750 59075 100 100 100 100 100 100 100 (-100) (-100) (-100) 100 (-100))))))
(G (-24707) 82313 51128 (-100) (-100) 100 (-100) (-100) 100 (-100) 100 (-100) 100 (-100) (-100)))
(G (-23699) 83166 50217 (-100) (-100) 100 (-100) (-100) 100 (-100) 100 (-100) 100 (-100) (-100)))
theorem k4379 : Valid (split (split (split (split (split (split (split (split (split (split (split (root ![0,2,4,3,1] 0) 2 5) 0 5) 5 1) 1 4) 3 0) 0 4) 5 4) 3 4) 4 2) 2 1) 4 1) := sound (split (split (split (split (split (split (split (split (split (split (split (root ![0,2,4,3,1] 0) 2 5) 0 5) 5 1) 1 4) 3 0) 0 4) 5 4) 3 4) 4 2) 2 1) 4 1) w4378 (by decide +kernel)
theorem k4380 : Valid (split (split (split (split (split (split (split (split (split (split (root ![0,2,4,3,1] 0) 2 5) 0 5) 5 1) 1 4) 3 0) 0 4) 5 4) 3 4) 4 2) 2 1) := glue (split (split (split (split (split (split (split (split (split (split (root ![0,2,4,3,1] 0) 2 5) 0 5) 5 1) 1 4) 3 0) 0 4) 5 4) 3 4) 4 2) 2 1) 1 4 k4377 k4379 (by decide +kernel)
theorem k4381 : Valid (split (split (split (split (split (split (split (split (split (root ![0,2,4,3,1] 0) 2 5) 0 5) 5 1) 1 4) 3 0) 0 4) 5 4) 3 4) 4 2) := glue (split (split (split (split (split (split (split (split (split (root ![0,2,4,3,1] 0) 2 5) 0 5) 5 1) 1 4) 3 0) 0 4) 5 4) 3 4) 4 2) 1 2 k4354 k4380 (by decide +kernel)
theorem k4382 : Valid (split (split (split (split (split (split (split (split (root ![0,2,4,3,1] 0) 2 5) 0 5) 5 1) 1 4) 3 0) 0 4) 5 4) 3 4) := glue (split (split (split (split (split (split (split (split (root ![0,2,4,3,1] 0) 2 5) 0 5) 5 1) 1 4) 3 0) 0 4) 5 4) 3 4) 2 4 k4325 k4381 (by decide +kernel)
def w4383 : Proof := (.fork 0 1
(.fork 1 5
(.fork 2 5
(G (-22089) 94391 24544 (-100) 100 (-100) 40 (-40) (-100) (-100) (-100) 100 40 40 100)
(.fork 2 4
(.fork 1 4
(.fork 0 4
(T 71667 18750)
(G (-48926) 78132 38750 100 (-100) (-100) (-100) (-100) 100 (-100) (-100) 100 (-100) 100 (-100)))
(G (-48392) 78865 37928 100 (-100) (-100) (-100) (-100) 100 (-100) (-100) 100 (-100) 100 (-100)))
(G (-48383) 78187 39318 100 (-100) (-100) (-100) (-100) 100 (-100) (-100) 100 (-100) 100 (-100))))
(.fork 1 4
(.fork 2 4
(G (-30783) 80921 50042 (-100) 100 (-100) (-100) 100 (-100) 100 100 100 100 (-100) (-100))
(G (-50008) 77659 38317 100 (-100) (-100) (-100) (-100) 100 (-100) (-100) 100 (-100) 100 (-100)))
(G (-50660) 78401 35873 100 (-100) (-100) (-100) (-100) 100 (-100) (-100) 100 (-100) 100 (-100))))
(.fork 2 5
(G (-22903) 94208 24499 (-100) 100 (-100) 40 (-40) (-100) (-100) (-100) 100 40 40 100)
(.fork 0 2
(.fork 2 4
(.fork 1 4
(T 68729 16667)
(G (-48186) 78177 39577 100 (-100) (-100) (-100) (-100) 100 (-100) (-100) 100 (-100) 100 (-100)))
(G (-48072) 77545 40937 100 (-100) (-100) (-100) (-100) 100 (-100) (-100) 100 (-100) 100 (-100)))
(.fork 0 3
(.fork 1 4
(.fork 3 4
(.fork 4 5
(G (-47424) 78216 40413 100 (-100) (-100) (-100) (-100) 100 (-100) (-100) 100 (-100) 100 (-100))
(G (-15312) 76953 61998 100 100 100 100 100 100 100 (-100) (-100) (-100) 100 (-100)))
(G (-47861) 78251 39827 100 (-100) (-100) (-100) (-100) 100 (-100) (-100) 100 (-100) 100 (-100)))
(G (-47317) 79145 38692 100 (-100) (-100) (-100) (-100) 100 (-100) (-100) 100 (-100) 100 (-100)))
(.fork 0 4
(.fork 1 4
(.fork 4 5
(G (-23609) 78704 56993 (-100) (-100) 100 (-100) (-100) 100 100 (-100) (-100) (-100) 100 (-100))
(G (-14443) 77535 61480 100 100 100 100 100 100 100 (-100) (-100) (-100) 100 (-100)))
(G (-22697) 78976 56987 (-100) (-100) 100 (-100) (-100) 100 100 (-100) (-100) (-100) 100 (-100)))
(G (-21429) 79620 56582 (-100) (-100) 100 (-100) (-100) 100 100 (-100) (-100) (-100) 100 (-100)))))))
theorem k4384 : Valid (split (split (split (split (split (split (split (split (split (split (split (root ![0,2,4,3,1] 0) 2 5) 0 5) 5 1) 1 4) 3 0) 0 4) 5 4) 4 3) 1 3) 3 5) 2 4) := sound (split (split (split (split (split (split (split (split (split (split (split (root ![0,2,4,3,1] 0) 2 5) 0 5) 5 1) 1 4) 3 0) 0 4) 5 4) 4 3) 1 3) 3 5) 2 4) w4383 (by decide +kernel)
def w4385 : Proof := (.fork 0 2
(G (-12134) 87053 47691 (-100) 100 (-100) 100 100 100 (-100) (-100) 100 100 (-100) (-100))
(.fork 0 1
(G (-47622) 79357 37876 100 (-100) (-100) (-100) (-100) 100 (-100) (-100) 100 (-100) 100 (-100))
(.fork 4 5
(G (-22524) 81011 54129 (-100) (-100) 100 (-100) (-100) 100 (-100) 100 (-100) 100 (-100) (-100))
(.fork 0 4
(G (-46786) 78310 40971 100 (-100) (-100) (-100) (-100) 100 (-100) (-100) 100 (-100) 100 (-100))
(.fork 0 2
(G (-22441) 78569 57648 (-100) (-100) 100 (-100) (-100) 100 100 100 100 100 (-100) (-100))
(G (-20270) 79471 57215 (-100) (-100) 100 (-100) (-100) 100 100 (-100) (-100) (-100) 100 (-100)))))))
theorem k4386 : Valid (split (split (split (split (split (split (split (split (split (split (split (root ![0,2,4,3,1] 0) 2 5) 0 5) 5 1) 1 4) 3 0) 0 4) 5 4) 4 3) 1 3) 3 5) 4 2) := sound (split (split (split (split (split (split (split (split (split (split (split (root ![0,2,4,3,1] 0) 2 5) 0 5) 5 1) 1 4) 3 0) 0 4) 5 4) 4 3) 1 3) 3 5) 4 2) w4385 (by decide +kernel)
theorem k4387 : Valid (split (split (split (split (split (split (split (split (split (split (root ![0,2,4,3,1] 0) 2 5) 0 5) 5 1) 1 4) 3 0) 0 4) 5 4) 4 3) 1 3) 3 5) := glue (split (split (split (split (split (split (split (split (split (split (root ![0,2,4,3,1] 0) 2 5) 0 5) 5 1) 1 4) 3 0) 0 4) 5 4) 4 3) 1 3) 3 5) 2 4 k4384 k4386 (by decide +kernel)
def w4388 : Proof := (.fork 2 4
(.fork 0 3
(.fork 3 4
(.fork 1 4
(.fork 2 4
(G (-30686) 79401 52477 (-100) 100 (-100) (-100) 100 (-100) 100 100 100 100 (-100) (-100))
(G (-52377) 74815 40735 100 (-100) (-100) (-100) (-100) 100 (-100) (-100) 100 (-100) 100 (-100)))
(G (-53096) 75625 38232 100 (-100) (-100) (-100) (-100) 100 (-100) (-100) 100 (-100) 100 (-100)))
(G (-54752) 73906 39245 100 (-100) (-100) (-100) (-100) 100 (-100) (-100) 100 (-100) 100 (-100)))
(.fork 0 1
(.fork 1 4
(.fork 2 4
(G (-29889) 80147 51799 (-100) 100 (-100) (-100) 100 (-100) 100 100 100 100 (-100) (-100))
(G (-50858) 76557 39402 100 (-100) (-100) (-100) (-100) 100 (-100) (-100) 100 (-100) 100 (-100)))
(G (-51560) 77335 36890 100 (-100) (-100) (-100) (-100) 100 (-100) (-100) 100 (-100) 100 (-100)))
(.fork 0 2
(.fork 2 4
(G (-28417) 80102 52689 (-100) 100 (-100) (-100) 100 (-100) 100 100 100 100 (-100) (-100))
(G (-49429) 76873 40588 100 (-100) (-100) (-100) (-100) 100 (-100) (-100) 100 (-100) 100 (-100)))
(G (-48888) 84471 21783 100 (-100) (-100) (-100) 100 (-100) (-100) 100 (-100) (-100) (-100) 100))))
(.fork 0 2
(G (-18515) 81850 54386 100 100 100 100 100 100 (-100) (-100) 100 100 (-100) (-100))
(.fork 0 3
(G (-52690) 75192 39622 100 (-100) (-100) (-100) (-100) 100 (-100) (-100) 100 (-100) 100 (-100))
(.fork 0 1
(G (-50007) 77670 38298 100 (-100) (-100) (-100) (-100) 100 (-100) (-100) 100 (-100) 100 (-100))
(.fork 0 4
(G (-48204) 77624 40632 100 (-100) (-100) (-100) (-100) 100 (-100) (-100) 100 (-100) 100 (-100))
(.fork 0 2
(G (-22976) 77919 58316 (-100) (-100) 100 (-100) (-100) 100 100 100 100 100 (-100) (-100))
(G (-46604) 85744 21818 100 (-100) (-100) (-100) 100 (-100) (-100) 100 (-100) (-100) (-100) 100)))))))
theorem k4389 : Valid (split (split (split (split (split (split (split (split (split (split (root ![0,2,4,3,1] 0) 2 5) 0 5) 5 1) 1 4) 3 0) 0 4) 5 4) 4 3) 1 3) 5 3) := sound (split (split (split (split (split (split (split (split (split (split (root ![0,2,4,3,1] 0) 2 5) 0 5) 5 1) 1 4) 3 0) 0 4) 5 4) 4 3) 1 3) 5 3) w4388 (by decide +kernel)
theorem k4390 : Valid (split (split (split (split (split (split (split (split (split (root ![0,2,4,3,1] 0) 2 5) 0 5) 5 1) 1 4) 3 0) 0 4) 5 4) 4 3) 1 3) := glue (split (split (split (split (split (split (split (split (split (root ![0,2,4,3,1] 0) 2 5) 0 5) 5 1) 1 4) 3 0) 0 4) 5 4) 4 3) 1 3) 3 5 k4387 k4389 (by decide +kernel)
def w4391 : Proof := (.fork 3 5
(.fork 2 5
(.fork 4 5
(G (-24047) 92157 30476 (-100) (-100) 100 100 100 100 (-100) 100 (-100) 100 (-100) (-100))
(.fork 3 4
(.fork 0 4
(.fork 2 4
(.fork 1 4
(T 75266 18229)
(G (-28049) 77272 56941 (-100) (-100) 100 (-100) (-100) 100 100 (-100) (-100) 100 100 100))
(G (-25246) 90887 33198 (-100) (-100) 100 100 100 100 (-100) 100 (-100) 100 (-100) (-100)))
(G (-25240) 91070 32697 (-100) (-100) 100 100 100 100 (-100) 100 (-100) 100 (-100) (-100)))
(G (-25572) 91380 31555 (-100) (-100) 100 100 100 100 (-100) 100 (-100) 100 (-100) (-100))))
(.fork 2 4
(.fork 3 4
(.fork 0 4
(.fork 4 5
(G (-48768) 77611 39977 100 (-100) (-100) (-100) (-100) 100 (-100) (-100) 100 (-100) 100 (-100))
(.fork 1 4
(T 74318 19271)
(G (-49863) 77064 39683 100 (-100) (-100) (-100) (-100) 100 (-100) (-100) 100 (-100) 100 (-100))))
(G (-48802) 78273 38622 100 (-100) (-100) (-100) (-100) 100 (-100) (-100) 100 (-100) 100 (-100)))
(G (-48270) 78995 37812 100 (-100) (-100) (-100) (-100) 100 (-100) (-100) 100 (-100) 100 (-100)))
(G (-48254) 78335 39181 100 (-100) (-100) (-100) (-100) 100 (-100) (-100) 100 (-100) 100 (-100))))
(.fork 3 4
(.fork 2 4
(.fork 4 5
(G (-49841) 78490 36812 100 (-100) (-100) (-100) (-100) 100 (-100) (-100) 100 (-100) 100 (-100))
(.fork 0 4
(.fork 1 4
(T 74979 20833)
(G (-50762) 77019 38618 100 (-100) (-100) (-100) (-100) 100 (-100) (-100) 100 (-100) 100 (-100)))
(G (-50359) 77791 37584 100 (-100) (-100) (-100) (-100) 100 (-100) (-100) 100 (-100) 100 (-100))))
(G (-49871) 77811 38189 100 (-100) (-100) (-100) (-100) 100 (-100) (-100) 100 (-100) 100 (-100)))
(G (-50517) 78538 35774 100 (-100) (-100) (-100) (-100) 100 (-100) (-100) 100 (-100) 100 (-100))))
theorem k4392 : Valid (split (split (split (split (split (split (split (split (split (split (split (split (split (root ![0,2,4,3,1] 0) 2 5) 0 5) 5 1) 1 4) 3 0) 0 4) 5 4) 4 3) 3 1) 1 2) 2 4) 1 4) 0 3) := sound (split (split (split (split (split (split (split (split (split (split (split (split (split (root ![0,2,4,3,1] 0) 2 5) 0 5) 5 1) 1 4) 3 0) 0 4) 5 4) 4 3) 3 1) 1 2) 2 4) 1 4) 0 3) w4391 (by decide +kernel)
def w4393 : Proof := (.fork 2 5
(.fork 4 5
(G (-21324) 92523 31380 (-100) (-100) 100 100 100 100 (-100) 100 (-100) 100 (-100) (-100))
(.fork 0 1
(.fork 3 4
(.fork 2 4
(.fork 1 4
(T 73370 16146)
(G (-27187) 77641 56857 (-100) (-100) 100 (-100) (-100) 100 100 (-100) (-100) 100 100 100))
(G (-24001) 91258 33104 (-100) (-100) 100 100 100 100 (-100) 100 (-100) 100 (-100) (-100)))
(G (-23989) 91448 32584 (-100) (-100) 100 100 100 100 (-100) 100 (-100) 100 (-100) (-100)))
(G (-32651) 94426 4194 (-100) 100 (-100) 100 (-100) (-100) (-66) (-100) 66 (-100) (-66) 66)))
(.fork 0 2
(.fork 2 4
(.fork 3 4
(.fork 4 5
(G (-48031) 77635 40815 100 (-100) (-100) (-100) (-100) 100 (-100) (-100) 100 (-100) 100 (-100))
(G 30224 92140 24430 (-100) 100 (-100) 100 (-100) (-100) 100 100 100 (-100) 100 (-100)))
(G (-48064) 78322 39439 100 (-100) (-100) (-100) (-100) 100 (-100) (-100) 100 (-100) 100 (-100)))
(G (-47944) 77708 40778 100 (-100) (-100) (-100) (-100) 100 (-100) (-100) 100 (-100) 100 (-100)))
(.fork 0 1
(.fork 3 4
(.fork 4 5
(G (-47123) 78666 39889 100 (-100) (-100) (-100) (-100) 100 (-100) (-100) 100 (-100) 100 (-100))
(G 29928 92646 22827 (-100) 100 (-100) 100 (-100) (-100) 100 100 100 (-100) 100 (-100)))
(G (-47144) 79338 38508 100 (-100) (-100) (-100) (-100) 100 (-100) (-100) 100 (-100) 100 (-100)))
(.fork 0 4
(.fork 3 4
(G (-34685) 93600 5997 (-100) 100 (-100) 100 (-100) (-100) (-100) (-100) 100 (-100) (-100) 100)
(G (-22888) 79199 56600 (-100) (-100) 100 (-100) (-100) 100 100 (-100) (-100) (-100) 100 (-100)))
(G (-21619) 79845 56191 (-100) (-100) 100 (-100) (-100) 100 100 (-100) (-100) (-100) 100 (-100))))))
theorem k4394 : Valid (split (split (split (split (split (split (split (split (split (split (split (split (split (root ![0,2,4,3,1] 0) 2 5) 0 5) 5 1) 1 4) 3 0) 0 4) 5 4) 4 3) 3 1) 1 2) 2 4) 1 4) 3 0) := sound (split (split (split (split (split (split (split (split (split (split (split (split (split (root ![0,2,4,3,1] 0) 2 5) 0 5) 5 1) 1 4) 3 0) 0 4) 5 4) 4 3) 3 1) 1 2) 2 4) 1 4) 3 0) w4393 (by decide +kernel)
theorem k4395 : Valid (split (split (split (split (split (split (split (split (split (split (split (split (root ![0,2,4,3,1] 0) 2 5) 0 5) 5 1) 1 4) 3 0) 0 4) 5 4) 4 3) 3 1) 1 2) 2 4) 1 4) := glue (split (split (split (split (split (split (split (split (split (split (split (split (root ![0,2,4,3,1] 0) 2 5) 0 5) 5 1) 1 4) 3 0) 0 4) 5 4) 4 3) 3 1) 1 2) 2 4) 1 4) 0 3 k4392 k4394 (by decide +kernel)
def w4396 : Proof := (.fork 0 1
(G (-16727) 87452 45524 100 (-100) (-100) 100 (-100) (-100) (-100) (-100) 100 (-100) 100 (-100))
(.fork 0 3
(G (-47544) 80062 36463 100 (-100) (-100) (-100) (-100) 100 (-100) (-100) 100 (-100) 100 (-100))
(.fork 2 5
(G (-20878) 92842 30733 (-100) (-100) 100 100 100 100 (-100) 100 (-100) 100 (-100) (-100))
(.fork 0 2
(G (-46745) 79116 39439 100 (-100) (-100) (-100) (-100) 100 (-100) (-100) 100 (-100) 100 (-100))
(G (-20784) 80153 56067 (-100) (-100) 100 (-100) (-100) 100 100 (-100) (-100) (-100) 100 (-100))))))
theorem k4397 : Valid (split (split (split (split (split (split (split (split (split (split (split (split (root ![0,2,4,3,1] 0) 2 5) 0 5) 5 1) 1 4) 3 0) 0 4) 5 4) 4 3) 3 1) 1 2) 2 4) 4 1) := sound (split (split (split (split (split (split (split (split (split (split (split (split (root ![0,2,4,3,1] 0) 2 5) 0 5) 5 1) 1 4) 3 0) 0 4) 5 4) 4 3) 3 1) 1 2) 2 4) 4 1) w4396 (by decide +kernel)
theorem k4398 : Valid (split (split (split (split (split (split (split (split (split (split (split (root ![0,2,4,3,1] 0) 2 5) 0 5) 5 1) 1 4) 3 0) 0 4) 5 4) 4 3) 3 1) 1 2) 2 4) := glue (split (split (split (split (split (split (split (split (split (split (split (root ![0,2,4,3,1] 0) 2 5) 0 5) 5 1) 1 4) 3 0) 0 4) 5 4) 4 3) 3 1) 1 2) 2 4) 1 4 k4395 k4397 (by decide +kernel)
def w4399 : Proof := (.fork 0 2
(G (-29143) 85862 42172 (-100) (-100) 100 (-100) 100 (-100) 100 100 100 100 (-100) (-100))
(.fork 0 1
(G (-15696) 87158 46445 100 (-100) (-100) 100 (-100) (-100) (-100) (-100) 100 (-100) 100 (-100))
(.fork 0 3
(G (-46450) 80245 37460 100 (-100) (-100) (-100) (-100) 100 (-100) (-100) 100 (-100) 100 (-100))
(.fork 4 5
(G (-21582) 81696 53479 (-100) (-100) 100 (-100) (-100) 100 (-100) 100 (-100) 100 (-100) (-100))
(.fork 0 4
(G (-45559) 79246 40552 100 (-100) (-100) (-100) (-100) 100 (-100) (-100) 100 (-100) 100 (-100))
(.fork 0 2
(G (-20929) 79237 57302 (-100) (-100) 100 (-100) (-100) 100 100 100 100 100 (-100) (-100))
(G (-19503) 80407 56163 (-100) (-100) 100 (-100) (-100) 100 100 (-100) (-100) (-100) 100 (-100))))))))
theorem k4400 : Valid (split (split (split (split (split (split (split (split (split (split (split (root ![0,2,4,3,1] 0) 2 5) 0 5) 5 1) 1 4) 3 0) 0 4) 5 4) 4 3) 3 1) 1 2) 4 2) := sound (split (split (split (split (split (split (split (split (split (split (split (root ![0,2,4,3,1] 0) 2 5) 0 5) 5 1) 1 4) 3 0) 0 4) 5 4) 4 3) 3 1) 1 2) 4 2) w4399 (by decide +kernel)
theorem k4401 : Valid (split (split (split (split (split (split (split (split (split (split (root ![0,2,4,3,1] 0) 2 5) 0 5) 5 1) 1 4) 3 0) 0 4) 5 4) 4 3) 3 1) 1 2) := glue (split (split (split (split (split (split (split (split (split (split (root ![0,2,4,3,1] 0) 2 5) 0 5) 5 1) 1 4) 3 0) 0 4) 5 4) 4 3) 3 1) 1 2) 2 4 k4398 k4400 (by decide +kernel)
def w4402 : Proof := (.fork 1 4
(.fork 2 4
(.fork 0 3
(.fork 3 5
(.fork 4 5
(G (-25929) 91854 29842 (-100) (-100) 100 100 100 100 (-100) 100 (-100) 100 (-100) (-100))
(.fork 3 4
(.fork 1 4
(.fork 0 4
(.fork 2 4
(T 76875 18750)
(G (-28469) 77360 56612 (-100) (-100) 100 (-100) (-100) 100 100 (-100) (-100) 100 100 100))
(G (-26700) 90578 32904 (-100) (-100) 100 100 100 100 (-100) 100 (-100) 100 (-100) (-100)))
(G (-27945) 90680 31564 (-100) (-100) 100 100 100 100 (-100) 100 (-100) 100 (-100) (-100)))
(G (-27482) 91058 30875 (-100) (-100) 100 100 100 100 (-100) 100 (-100) 100 (-100) (-100))))
(.fork 3 4
(.fork 4 5
(G (-49676) 79595 34597 100 (-100) (-100) (-100) (-100) 100 (-100) (-100) 100 (-100) 100 (-100))
(.fork 1 4
(.fork 0 4
(G (-27963) 77423 56778 (-100) (-100) 100 (-100) (-100) 100 100 (-100) (-100) (-100) 100 (-100))
(G (-50391) 78389 36275 100 (-100) (-100) (-100) (-100) 100 (-100) (-100) 100 (-100) 100 (-100)))
(G (-50346) 78973 35051 100 (-100) (-100) (-100) (-100) 100 (-100) (-100) 100 (-100) 100 (-100))))
(G (-50475) 79644 33303 100 (-100) (-100) (-100) (-100) 100 (-100) (-100) 100 (-100) 100 (-100))))
(.fork 0 1
(.fork 4 5
(G (-25103) 91979 30162 (-100) (-100) 100 100 100 100 (-100) 100 (-100) 100 (-100) (-100))
(.fork 1 4
(.fork 3 4
(.fork 0 4
(G (-27911) 78015 55987 (-100) (-100) 100 (-100) (-100) 100 100 (-100) (-100) (-100) 100 (-100))
(G (-25952) 90819 32838 (-100) (-100) 100 100 100 100 (-100) 100 (-100) 100 (-100) (-100)))
(G (-25869) 90993 32421 (-100) (-100) 100 100 100 100 (-100) 100 (-100) 100 (-100) (-100)))
(G (-27120) 91094 31087 (-100) (-100) 100 100 100 100 (-100) 100 (-100) 100 (-100) (-100))))
(.fork 4 5
(G (-21486) 92537 31230 (-100) (-100) 100 100 100 100 (-100) 100 (-100) 100 (-100) (-100))
(.fork 0 2
(.fork 3 4
(.fork 1 4
(.fork 2 4
(T 73557 16146)
(G (-25997) 78624 56057 (-100) (-100) 100 (-100) (-100) 100 100 (-100) (-100) (-100) 100 (-100)))
(G (-24243) 91279 32869 (-100) (-100) 100 100 100 100 (-100) 100 (-100) 100 (-100) (-100)))
(G (-24149) 91462 32428 (-100) (-100) 100 100 100 100 (-100) 100 (-100) 100 (-100) (-100)))
(G (-27453) 86615 41763 100 100 100 (-100) (-100) 100 100 (-100) (-100) (-100) 100 (-100))))))
(G (-24739) 81688 52106 (-100) (-100) 100 (-100) (-100) 100 (-100) 100 (-100) 100 (-100) (-100)))
(G (-23802) 82553 51171 (-100) (-100) 100 (-100) (-100) 100 (-100) 100 (-100) 100 (-100) (-100)))
theorem k4403 : Valid (split (split (split (split (split (split (split (split (split (split (root ![0,2,4,3,1] 0) 2 5) 0 5) 5 1) 1 4) 3 0) 0 4) 5 4) 4 3) 3 1) 2 1) := sound (split (split (split (split (split (split (split (split (split (split (root ![0,2,4,3,1] 0) 2 5) 0 5) 5 1) 1 4) 3 0) 0 4) 5 4) 4 3) 3 1) 2 1) w4402 (by decide +kernel)
theorem k4404 : Valid (split (split (split (split (split (split (split (split (split (root ![0,2,4,3,1] 0) 2 5) 0 5) 5 1) 1 4) 3 0) 0 4) 5 4) 4 3) 3 1) := glue (split (split (split (split (split (split (split (split (split (root ![0,2,4,3,1] 0) 2 5) 0 5) 5 1) 1 4) 3 0) 0 4) 5 4) 4 3) 3 1) 1 2 k4401 k4403 (by decide +kernel)
theorem k4405 : Valid (split (split (split (split (split (split (split (split (root ![0,2,4,3,1] 0) 2 5) 0 5) 5 1) 1 4) 3 0) 0 4) 5 4) 4 3) := glue (split (split (split (split (split (split (split (split (root ![0,2,4,3,1] 0) 2 5) 0 5) 5 1) 1 4) 3 0) 0 4) 5 4) 4 3) 1 3 k4390 k4404 (by decide +kernel)
theorem k4406 : Valid (split (split (split (split (split (split (split (root ![0,2,4,3,1] 0) 2 5) 0 5) 5 1) 1 4) 3 0) 0 4) 5 4) := glue (split (split (split (split (split (split (split (root ![0,2,4,3,1] 0) 2 5) 0 5) 5 1) 1 4) 3 0) 0 4) 5 4) 3 4 k4382 k4405 (by decide +kernel)
theorem k4407 : Valid (split (split (split (split (split (split (root ![0,2,4,3,1] 0) 2 5) 0 5) 5 1) 1 4) 3 0) 0 4) := glue (split (split (split (split (split (split (root ![0,2,4,3,1] 0) 2 5) 0 5) 5 1) 1 4) 3 0) 0 4) 4 5 k4308 k4406 (by decide +kernel)
def w4408 : Proof := (.fork 0 1
(.fork 1 3
(.fork 3 5
(.fork 2 4
(.fork 4 5
(G (-42391) 84653 32201 100 (-100) (-100) (-100) (-100) 100 (-100) (-100) 100 (-100) 100 (-100))
(G (-17916) 80841 56069 (-100) (-100) 100 (-100) (-100) 100 (-100) 100 (-100) 100 (-100) (-100)))
(G (-62868) 29315 72029 100 100 100 100 (-100) (-100) (-100) (-100) 100 100 (-100) (-100)))
(.fork 2 4
(G (-20869) 79149 57446 (-100) (-100) 100 (-100) (-100) 100 (-100) 100 (-100) 100 (-100) (-100))
(G (-64025) 28966 71146 100 100 100 100 (-100) (-100) (-100) (-100) 100 100 (-100) (-100))))
(.fork 1 2
(.fork 2 4
(.fork 4 5
(G (-42208) 84767 32141 100 (-100) (-100) (-100) (-100) 100 (-100) (-100) 100 (-100) 100 (-100))
(G (-18553) 81835 54395 (-100) (-100) 100 (-100) (-100) 100 (-100) 100 (-100) 100 (-100) (-100)))
(G (-44873) 80780 38223 100 100 100 (-100) (-100) 100 (-100) (-100) 100 100 (-100) (-100)))
(G (-25327) 91365 31796 (-100) (-100) 100 52 52 100 (-100) 100 (-100) 84 (-84) (-100))))
(.fork 0 2
(.fork 3 5
(.fork 2 4
(.fork 4 5
(G (-5081) 89677 43956 (-100) 100 (-100) 100 100 100 (-100) (-100) 100 100 (-100) (-100))
(G (-14849) 80720 57130 (-100) (-100) 100 (-100) (-100) 100 (-100) 100 (-100) 100 (-100) (-100)))
(G (-43254) 79748 42064 100 100 100 (-100) (-100) 100 (-100) (-100) 100 100 (-100) (-100)))
(.fork 2 4
(G (-17837) 78956 58718 (-100) (-100) 100 (-100) (-100) 100 (-100) 100 (-100) 100 (-100) (-100))
(G (-44892) 77694 44141 100 100 100 (-100) (-100) 100 (-100) (-100) 100 100 (-100) (-100))))
(G (-15632) 93726 31161 (-100) (-100) 100 100 100 100 (-100) 100 (-100) 100 (-100) (-100))))
theorem k4409 : Valid (split (split (split (split (split (split (root ![0,2,4,3,1] 0) 2 5) 0 5) 5 1) 1 4) 3 0) 4 0) := sound (split (split (split (split (split (split (root ![0,2,4,3,1] 0) 2 5) 0 5) 5 1) 1 4) 3 0) 4 0) w4408 (by decide +kernel)
theorem k4410 : Valid (split (split (split (split (split (root ![0,2,4,3,1] 0) 2 5) 0 5) 5 1) 1 4) 3 0) := glue (split (split (split (split (split (root ![0,2,4,3,1] 0) 2 5) 0 5) 5 1) 1 4) 3 0) 0 4 k4407 k4409 (by decide +kernel)
def w4412 : Proof := (.fork 1 3
(.fork 0 3
(.fork 3 5
(G (-20250) 81783 53865 100 100 100 100 100 100 (-100) (-100) 100 100 (-100) (-100))
(.fork 3 4
(G (-24783) 81112 52978 100 100 100 100 100 100 (-100) (-100) 100 100 (-100) (-100))
(.fork 2 3
(.fork 1 3
(.fork 0 3
(.fork 3 5
(G (-34879) 76023 54809 100 100 100 100 100 100 (-100) (-100) 100 100 (-100) (-100))
(.fork 3 4
(G (-37406) 75667 53621 100 100 100 100 100 100 (-100) (-100) 100 100 (-100) (-100))
(.fork 2 3
(.fork 1 3
(.fork 0 3
(.fork 3 5
(G (-42622) 73306 53005 100 100 100 100 100 100 (-100) (-100) 100 100 (-100) (-100))
(.fork 3 4
(G (-43873) 73090 52279 100 100 100 100 100 100 (-100) (-100) 100 100 (-100) (-100))
(.fork 2 3
(.fork 1 3
(T 96021 90625)
(G (-45630) 72163 52061 100 100 100 100 100 100 (-100) (-100) 100 100 (-100) (-100)))
(G (-44335) 72533 52664 100 100 100 100 100 100 (-100) (-100) 100 100 (-100) (-100)))))
(G (-41651) 73485 53527 100 100 100 100 100 100 (-100) (-100) 100 100 (-100) (-100)))
(G (-40982) 73788 53627 100 100 100 100 100 100 (-100) (-100) 100 100 (-100) (-100)))
(G (-38285) 74477 54658 100 100 100 100 100 100 (-100) (-100) 100 100 (-100) (-100)))))
(G (-32790) 76282 55730 100 100 100 100 100 100 (-100) (-100) 100 100 (-100) (-100)))
(G (-31616) 77094 55289 100 100 100 100 100 100 (-100) (-100) 100 100 (-100) (-100)))
(G (-26264) 78336 56336 100 100 100 100 100 100 (-100) (-100) 100 100 (-100) (-100)))))
(G (-11821) 86504 48758 (-100) 100 (-100) 100 100 100 (-100) (-100) 100 100 (-100) (-100)))
(.fork 1 2
(G (-8120) 87662 47429 (-100) 100 (-100) 100 100 100 (-100) (-100) 100 100 (-100) (-100))
(.fork 0 1
(G (-8156) 94742 30944 (-40) 40 (-100) 100 100 100 (-40) (-40) 100 100 (-100) (-100))
(G (-9664) 89256 44045 (-100) 100 (-100) 100 100 100 (-100) (-100) 100 100 (-100) (-100)))))
theorem k4413 : Valid (split (split (split (split (root ![0,2,4,3,1] 0) 2 5) 0 5) 5 1) 4 1) := sound (split (split (split (split (root ![0,2,4,3,1] 0) 2 5) 0 5) 5 1) 4 1) w4412 (by decide +kernel)
end Tetra.Far.Fast
