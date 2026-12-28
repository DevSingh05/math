import KernelTree
namespace Tetra.Far.Fast
set_option maxHeartbeats 2000000
set_option maxRecDepth 8192
-- 242 terminal cells.
def w5799 : Proof := (G (-3911) 90942 41404 (-100) 100 (-100) 100 100 100 (-100) (-100) 100 100 (-100) (-100))
theorem k5800 : Valid (split (split (split (split (split (split (split (root ![0,3,4,2,1] 0) 2 5) 0 5) 5 1) 1 4) 0 3) 3 5) 4 5) := sound (split (split (split (split (split (split (split (root ![0,3,4,2,1] 0) 2 5) 0 5) 5 1) 1 4) 0 3) 3 5) 4 5) w5799 (by decide +kernel)
def w5801 : Proof := (T 85792 (-8333))
theorem k5802 : Valid (split (split (split (split (split (split (split (split (split (split (split (root ![0,3,4,2,1] 0) 2 5) 0 5) 5 1) 1 4) 0 3) 3 5) 5 4) 2 4) 0 4) 3 4) 1 4) := sound (split (split (split (split (split (split (split (split (split (split (split (root ![0,3,4,2,1] 0) 2 5) 0 5) 5 1) 1 4) 0 3) 3 5) 5 4) 2 4) 0 4) 3 4) 1 4) w5801 (by decide +kernel)
def w5803 : Proof := (.fork 2 4
(.fork 0 5
(.fork 3 5
(.fork 4 5
(.fork 1 5
(T 81438 (-4167))
(.fork 0 1
(G (-21049) 91136 35373 100 (-100) (-100) 100 (-100) (-100) (-100) (-100) 100 (-100) 100 (-100))
(T 82573 (-5208))))
(.fork 1 4
(T 87688 (-4167))
(.fork 0 1
(G (-21634) 91329 34511 100 (-100) (-100) 100 (-100) (-100) (-100) (-100) 100 (-100) 100 (-100))
(T 84656 (-5208)))))
(.fork 1 3
(T 86646 (-10417))
(.fork 1 4
(T 87688 (-6250))
(G (-6530) 89959 43183 100 100 100 100 100 100 100 (-100) (-100) (-100) (-100) 100))))
(.fork 0 1
(.fork 1 3
(T 86833 (-10417))
(.fork 1 4
(T 87875 (-6250))
(G (-6740) 89856 43365 100 100 100 100 100 100 100 (-100) (-100) (-100) (-100) 100)))
(T 85125 (-12500))))
(.fork 0 5
(.fork 3 5
(.fork 1 2
(T 79354 (-4167))
(.fork 1 5
(T 80396 (-4167))
(G (-27384) 89077 36269 100 100 100 (-100) 60 (-60) (-100) (-100) 100 100 (-60) (-60))))
(G (-5778) 89773 43674 100 100 100 100 100 100 100 (-100) (-100) (-100) (-100) 100))
(G (-5513) 90021 43195 100 100 100 100 100 100 100 (-100) (-100) (-100) (-100) 100)))
theorem k5804 : Valid (split (split (split (split (split (split (split (split (split (split (split (split (root ![0,3,4,2,1] 0) 2 5) 0 5) 5 1) 1 4) 0 3) 3 5) 5 4) 2 4) 0 4) 3 4) 4 1) 1 2) := sound (split (split (split (split (split (split (split (split (split (split (split (split (root ![0,3,4,2,1] 0) 2 5) 0 5) 5 1) 1 4) 0 3) 3 5) 5 4) 2 4) 0 4) 3 4) 4 1) 1 2) w5803 (by decide +kernel)
def w5805 : Proof := (.fork 1 5
(.fork 0 5
(.fork 4 5
(G (-20580) 91110 35712 100 (-100) (-100) 100 (-100) (-100) (-100) (-100) 100 (-100) 100 (-100))
(.fork 2 4
(T 88115 (-4167))
(G (-21196) 91364 34688 100 (-100) (-100) 100 (-100) (-100) (-100) (-100) 100 (-100) 100 (-100))))
(.fork 2 4
(.fork 0 3
(T 87688 (-6250))
(.fork 0 4
(T 89865 (-5208))
(G (-20463) 91958 33541 100 100 100 100 100 100 (-100) (-100) 100 100 (-100) (-100))))
(G (-20145) 91565 34786 100 100 100 100 100 100 (-100) (-100) 100 100 (-100) (-100))))
(.fork 2 4
(.fork 1 3
(.fork 0 3
(T 88635 (-7292))
(.fork 0 4
(T 90813 (-6250))
(G (-20357) 92099 33218 100 100 100 100 100 100 (-100) (-100) 100 100 (-100) (-100))))
(.fork 0 4
(.fork 1 4
(T 92802 (-5208))
(G (-20953) 92150 32702 100 100 100 100 100 100 (-100) (-100) 100 100 (-100) (-100)))
(G (-20334) 92146 33100 100 100 100 100 100 100 (-100) (-100) 100 100 (-100) (-100))))
(G (-20024) 91744 34380 100 100 100 100 100 100 (-100) (-100) 100 100 (-100) (-100))))
theorem k5806 : Valid (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (root ![0,3,4,2,1] 0) 2 5) 0 5) 5 1) 1 4) 0 3) 3 5) 5 4) 2 4) 0 4) 3 4) 4 1) 2 1) 0 1) 1 3) 3 5) := sound (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (root ![0,3,4,2,1] 0) 2 5) 0 5) 5 1) 1 4) 0 3) 3 5) 5 4) 2 4) 0 4) 3 4) 4 1) 2 1) 0 1) 1 3) 3 5) w5805 (by decide +kernel)
def w5807 : Proof := (.fork 2 3
(.fork 3 4
(.fork 1 5
(.fork 0 5
(T 89156 (-10417))
(.fork 0 4
(T 91333 (-9375))
(G (-6006) 91614 39634 100 100 100 100 100 100 100 (-100) (-100) (-100) (-100) 100)))
(.fork 0 4
(.fork 1 4
(T 93323 (-8333))
(G (-6467) 91704 39352 100 100 100 100 100 100 100 (-100) (-100) (-100) (-100) 100))
(G (-6184) 91733 39328 100 100 100 100 100 100 100 (-100) (-100) (-100) (-100) 100)))
(G (-5270) 91976 38893 100 100 100 100 100 100 100 (-100) (-100) (-100) (-100) 100))
(.fork 2 4
(.fork 1 5
(.fork 0 5
(T 89156 (-8333))
(.fork 0 4
(T 91333 (-7292))
(G (-6420) 91217 40474 100 100 100 100 100 100 100 (-100) (-100) (-100) (-100) 100)))
(.fork 0 4
(.fork 1 4
(T 93323 (-6250))
(G (-6887) 91309 40189 100 100 100 100 100 100 100 (-100) (-100) (-100) (-100) 100))
(G (-6597) 91342 40163 100 100 100 100 100 100 100 (-100) (-100) (-100) (-100) 100)))
(G (-6497) 90799 41392 100 100 100 100 100 100 100 (-100) (-100) (-100) (-100) 100)))
theorem k5808 : Valid (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (root ![0,3,4,2,1] 0) 2 5) 0 5) 5 1) 1 4) 0 3) 3 5) 5 4) 2 4) 0 4) 3 4) 4 1) 2 1) 0 1) 1 3) 5 3) := sound (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (root ![0,3,4,2,1] 0) 2 5) 0 5) 5 1) 1 4) 0 3) 3 5) 5 4) 2 4) 0 4) 3 4) 4 1) 2 1) 0 1) 1 3) 5 3) w5807 (by decide +kernel)
theorem k5809 : Valid (split (split (split (split (split (split (split (split (split (split (split (split (split (split (root ![0,3,4,2,1] 0) 2 5) 0 5) 5 1) 1 4) 0 3) 3 5) 5 4) 2 4) 0 4) 3 4) 4 1) 2 1) 0 1) 1 3) := glue (split (split (split (split (split (split (split (split (split (split (split (split (split (split (root ![0,3,4,2,1] 0) 2 5) 0 5) 5 1) 1 4) 0 3) 3 5) 5 4) 2 4) 0 4) 3 4) 4 1) 2 1) 0 1) 1 3) 3 5 k5806 k5808 (by decide +kernel)
def w5810 : Proof := (.fork 1 5
(.fork 3 5
(.fork 0 5
(.fork 4 5
(G (-20388) 90900 36353 100 (-100) (-100) 100 (-100) (-100) (-100) (-100) 100 (-100) 100 (-100))
(.fork 1 4
(.fork 2 4
(T 90198 (-2083))
(G (-21544) 91297 34653 100 (-100) (-100) 100 (-100) (-100) (-100) (-100) 100 (-100) 100 (-100)))
(G (-20992) 91168 35322 100 (-100) (-100) 100 (-100) (-100) (-100) (-100) 100 (-100) 100 (-100))))
(.fork 1 4
(.fork 2 4
(.fork 0 4
(T 91333 (-3125))
(G (-21170) 91853 33390 100 100 100 100 100 100 (-100) (-100) 100 100 (-100) (-100)))
(G (-20830) 91469 34635 100 100 100 100 100 100 (-100) (-100) 100 100 (-100) (-100)))
(G (-20314) 91461 34960 100 100 100 100 100 100 (-100) (-100) 100 100 (-100) (-100))))
(.fork 1 4
(.fork 2 4
(.fork 0 4
(.fork 3 4
(T 93844 (-3125))
(G (-21650) 92020 32613 100 100 100 100 100 100 (-100) (-100) 100 100 (-100) (-100)))
(G (-21032) 92018 33020 100 100 100 100 100 100 (-100) (-100) 100 100 (-100) (-100)))
(G (-20703) 91646 34240 100 100 100 100 100 100 (-100) (-100) 100 100 (-100) (-100)))
(G (-20190) 91645 34548 100 100 100 100 100 100 (-100) (-100) 100 100 (-100) (-100))))
(.fork 1 4
(.fork 4 5
(G (-20753) 91669 34147 100 100 100 100 100 100 (-100) (-100) 100 100 (-100) (-100))
(.fork 2 4
(.fork 0 4
(.fork 3 4
(.fork 1 4
(T 96448 (-2083))
(G (-23162) 91911 31873 100 100 100 100 100 100 (-100) (-100) 100 100 (-100) (-100)))
(G (-22198) 92023 32233 100 100 100 100 100 100 (-100) (-100) 100 100 (-100) (-100)))
(G (-21584) 92028 32635 100 100 100 100 100 100 (-100) (-100) 100 100 (-100) (-100)))
(G (-21265) 91665 33843 100 100 100 100 100 100 (-100) (-100) 100 100 (-100) (-100))))
(G (-20225) 91638 34546 100 100 100 100 100 100 (-100) (-100) 100 100 (-100) (-100))))
theorem k5811 : Valid (split (split (split (split (split (split (split (split (split (split (split (split (split (split (root ![0,3,4,2,1] 0) 2 5) 0 5) 5 1) 1 4) 0 3) 3 5) 5 4) 2 4) 0 4) 3 4) 4 1) 2 1) 0 1) 3 1) := sound (split (split (split (split (split (split (split (split (split (split (split (split (split (split (root ![0,3,4,2,1] 0) 2 5) 0 5) 5 1) 1 4) 0 3) 3 5) 5 4) 2 4) 0 4) 3 4) 4 1) 2 1) 0 1) 3 1) w5810 (by decide +kernel)
theorem k5812 : Valid (split (split (split (split (split (split (split (split (split (split (split (split (split (root ![0,3,4,2,1] 0) 2 5) 0 5) 5 1) 1 4) 0 3) 3 5) 5 4) 2 4) 0 4) 3 4) 4 1) 2 1) 0 1) := glue (split (split (split (split (split (split (split (split (split (split (split (split (split (root ![0,3,4,2,1] 0) 2 5) 0 5) 5 1) 1 4) 0 3) 3 5) 5 4) 2 4) 0 4) 3 4) 4 1) 2 1) 0 1) 1 3 k5809 k5811 (by decide +kernel)
def w5813 : Proof := (.fork 3 5
(.fork 1 5
(.fork 4 5
(.fork 2 5
(T 80490 (-5208))
(.fork 0 2
(G (-20599) 91143 35618 100 (-100) (-100) 100 (-100) (-100) (-100) (-100) 100 (-100) 100 (-100))
(T 81625 (-6250))))
(.fork 2 4
(T 86740 (-5208))
(.fork 0 2
(G (-21191) 91339 34760 100 (-100) (-100) 100 (-100) (-100) (-100) (-100) 100 (-100) 100 (-100))
(T 83708 (-6250)))))
(.fork 2 4
(.fork 0 4
(.fork 1 3
(T 88302 (-6250))
(.fork 1 4
(T 90479 (-5208))
(G (-13691) 95274 27117 (-100) 0 0 100 100 100 100 0 0 (-100) (-100) 100)))
(G (-26295) 90746 32766 100 100 100 (-100) 60 (-60) (-100) (-100) 100 100 (-60) (-60)))
(G (-26318) 90395 33707 100 100 100 (-100) 60 (-60) (-100) (-100) 100 100 (-60) (-60))))
(.fork 2 3
(.fork 3 4
(.fork 0 4
(.fork 1 5
(T 89250 (-9375))
(.fork 1 4
(T 91427 (-8333))
(G (-6261) 91470 39925 100 100 100 100 100 100 100 (-100) (-100) (-100) (-100) 100)))
(G (-5495) 91317 40386 100 100 100 100 100 100 100 (-100) (-100) (-100) (-100) 100))
(G (-4912) 91736 39501 100 100 100 100 100 100 100 (-100) (-100) (-100) (-100) 100))
(.fork 2 4
(.fork 0 4
(.fork 1 5
(T 89250 (-7292))
(.fork 1 4
(T 91427 (-6250))
(G (-6683) 91065 40773 100 100 100 100 100 100 100 (-100) (-100) (-100) (-100) 100)))
(G (-5912) 90907 41242 100 100 100 100 100 100 100 (-100) (-100) (-100) (-100) 100))
(G (-6147) 90528 42033 100 100 100 100 100 100 100 (-100) (-100) (-100) (-100) 100))))
theorem k5814 : Valid (split (split (split (split (split (split (split (split (split (split (split (split (split (split (root ![0,3,4,2,1] 0) 2 5) 0 5) 5 1) 1 4) 0 3) 3 5) 5 4) 2 4) 0 4) 3 4) 4 1) 2 1) 1 0) 0 5) := sound (split (split (split (split (split (split (split (split (split (split (split (split (split (split (root ![0,3,4,2,1] 0) 2 5) 0 5) 5 1) 1 4) 0 3) 3 5) 5 4) 2 4) 0 4) 3 4) 4 1) 2 1) 1 0) 0 5) w5813 (by decide +kernel)
def w5815 : Proof := (.fork 0 2
(.fork 2 3
(.fork 3 4
(.fork 4 5
(G (-5703) 91214 40590 100 100 100 100 100 100 100 (-100) (-100) (-100) (-100) 100)
(.fork 1 4
(T 91000 (-8333))
(G (-6316) 91321 40257 100 100 100 100 100 100 100 (-100) (-100) (-100) (-100) 100)))
(G (-5116) 91636 39708 100 100 100 100 100 100 100 (-100) (-100) (-100) (-100) 100))
(.fork 2 4
(.fork 4 5
(G (-6122) 90804 41439 100 100 100 100 100 100 100 (-100) (-100) (-100) (-100) 100)
(.fork 1 4
(T 91000 (-6250))
(G (-6742) 90913 41102 100 100 100 100 100 100 100 (-100) (-100) (-100) (-100) 100)))
(G (-6357) 90425 42224 100 100 100 100 100 100 100 (-100) (-100) (-100) (-100) 100)))
(.fork 0 4
(.fork 3 4
(.fork 4 5
(G (-5794) 91326 40324 100 100 100 100 100 100 100 (-100) (-100) (-100) (-100) 100)
(.fork 1 4
(T 91188 (-8333))
(G (-6409) 91432 39990 100 100 100 100 100 100 100 (-100) (-100) (-100) (-100) 100)))
(G (-5210) 91745 39443 100 100 100 100 100 100 100 (-100) (-100) (-100) (-100) 100))
(G (-4661) 91778 39434 100 100 100 100 100 100 100 (-100) (-100) (-100) (-100) 100)))
theorem k5816 : Valid (split (split (split (split (split (split (split (split (split (split (split (split (split (split (root ![0,3,4,2,1] 0) 2 5) 0 5) 5 1) 1 4) 0 3) 3 5) 5 4) 2 4) 0 4) 3 4) 4 1) 2 1) 1 0) 5 0) := sound (split (split (split (split (split (split (split (split (split (split (split (split (split (split (root ![0,3,4,2,1] 0) 2 5) 0 5) 5 1) 1 4) 0 3) 3 5) 5 4) 2 4) 0 4) 3 4) 4 1) 2 1) 1 0) 5 0) w5815 (by decide +kernel)
theorem k5817 : Valid (split (split (split (split (split (split (split (split (split (split (split (split (split (root ![0,3,4,2,1] 0) 2 5) 0 5) 5 1) 1 4) 0 3) 3 5) 5 4) 2 4) 0 4) 3 4) 4 1) 2 1) 1 0) := glue (split (split (split (split (split (split (split (split (split (split (split (split (split (root ![0,3,4,2,1] 0) 2 5) 0 5) 5 1) 1 4) 0 3) 3 5) 5 4) 2 4) 0 4) 3 4) 4 1) 2 1) 1 0) 0 5 k5814 k5816 (by decide +kernel)
theorem k5818 : Valid (split (split (split (split (split (split (split (split (split (split (split (split (root ![0,3,4,2,1] 0) 2 5) 0 5) 5 1) 1 4) 0 3) 3 5) 5 4) 2 4) 0 4) 3 4) 4 1) 2 1) := glue (split (split (split (split (split (split (split (split (split (split (split (split (root ![0,3,4,2,1] 0) 2 5) 0 5) 5 1) 1 4) 0 3) 3 5) 5 4) 2 4) 0 4) 3 4) 4 1) 2 1) 0 1 k5812 k5817 (by decide +kernel)
theorem k5819 : Valid (split (split (split (split (split (split (split (split (split (split (split (root ![0,3,4,2,1] 0) 2 5) 0 5) 5 1) 1 4) 0 3) 3 5) 5 4) 2 4) 0 4) 3 4) 4 1) := glue (split (split (split (split (split (split (split (split (split (split (split (root ![0,3,4,2,1] 0) 2 5) 0 5) 5 1) 1 4) 0 3) 3 5) 5 4) 2 4) 0 4) 3 4) 4 1) 1 2 k5804 k5818 (by decide +kernel)
theorem k5820 : Valid (split (split (split (split (split (split (split (split (split (split (root ![0,3,4,2,1] 0) 2 5) 0 5) 5 1) 1 4) 0 3) 3 5) 5 4) 2 4) 0 4) 3 4) := glue (split (split (split (split (split (split (split (split (split (split (root ![0,3,4,2,1] 0) 2 5) 0 5) 5 1) 1 4) 0 3) 3 5) 5 4) 2 4) 0 4) 3 4) 1 4 k5802 k5819 (by decide +kernel)
def w5821 : Proof := (.fork 1 2
(.fork 2 3
(.fork 3 5
(.fork 2 5
(.fork 0 5
(.fork 4 5
(.fork 3 5
(.fork 1 5
(T 77271 (-8333))
(G (-25648) 89504 36487 100 100 100 (-100) 60 (-60) (-100) (-100) 100 100 (-60) (-60)))
(G 19555 90234 38410 (-100) (-100) 100 100 100 100 100 (-100) (-100) (-100) (-100) 100))
(G (-4034) 91090 41065 100 100 100 100 100 100 100 (-100) (-100) (-100) (-100) 100))
(G (-3815) 91296 40626 100 100 100 100 100 100 100 (-100) (-100) (-100) (-100) 100))
(G (-3453) 91356 40523 100 100 100 100 100 100 100 (-100) (-100) (-100) (-100) 100))
(G (-2492) 92218 38595 100 100 100 100 100 100 100 (-100) (-100) (-100) (-100) 100))
(.fork 3 5
(.fork 0 5
(.fork 4 5
(.fork 1 2
(T 77271 (-6250))
(.fork 1 5
(T 78313 (-6250))
(G (-26594) 89154 36664 100 100 100 (-100) 60 (-60) (-100) (-100) 100 100 (-60) (-60))))
(G (-4998) 90022 43256 100 100 100 100 100 100 100 (-100) (-100) (-100) (-100) 100))
(G (-4742) 90259 42787 100 100 100 100 100 100 100 (-100) (-100) (-100) (-100) 100))
(G (-4351) 90351 42635 100 100 100 100 100 100 100 (-100) (-100) (-100) (-100) 100)))
(.fork 3 5
(.fork 0 1
(G (-17160) 93792 30143 (-100) 0 0 (-100) (-100) 100 100 0 0 100 100 100)
(.fork 0 5
(.fork 4 5
(.fork 1 5
(.fork 3 5
(.fork 2 5
(T 78406 (-7292))
(G (-25744) 89615 36145 100 100 100 (-100) 60 (-60) (-100) (-100) 100 100 (-60) (-60)))
(G (-24917) 90245 35142 100 100 100 (-100) 60 (-60) (-100) (-100) 100 100 (-60) (-60)))
(G (-25216) 90699 33731 100 100 100 (-100) 60 (-60) (-100) (-100) 100 100 (-60) (-60)))
(G (-4448) 91386 40359 100 100 100 100 100 100 100 (-100) (-100) (-100) (-100) 100))
(G (-4238) 91587 39924 100 100 100 100 100 100 100 (-100) (-100) (-100) (-100) 100)))
(G (-15214) 92636 34455 100 100 100 100 100 100 (-100) (-100) 100 100 (-100) (-100))))
theorem k5822 : Valid (split (split (split (split (split (split (split (split (split (split (root ![0,3,4,2,1] 0) 2 5) 0 5) 5 1) 1 4) 0 3) 3 5) 5 4) 2 4) 0 4) 4 3) := sound (split (split (split (split (split (split (split (split (split (split (root ![0,3,4,2,1] 0) 2 5) 0 5) 5 1) 1 4) 0 3) 3 5) 5 4) 2 4) 0 4) 4 3) w5821 (by decide +kernel)
theorem k5823 : Valid (split (split (split (split (split (split (split (split (split (root ![0,3,4,2,1] 0) 2 5) 0 5) 5 1) 1 4) 0 3) 3 5) 5 4) 2 4) 0 4) := glue (split (split (split (split (split (split (split (split (split (root ![0,3,4,2,1] 0) 2 5) 0 5) 5 1) 1 4) 0 3) 3 5) 5 4) 2 4) 0 4) 3 4 k5820 k5822 (by decide +kernel)
def w5824 : Proof := (.fork 2 3
(.fork 0 5
(.fork 3 5
(.fork 2 5
(.fork 4 5
(.fork 0 5
(.fork 3 5
(.fork 1 5
(T 75375 (-8333))
(G (-25461) 89322 37058 100 100 100 (-100) 60 (-60) (-100) (-100) 100 100 (-60) (-60)))
(G 20547 90337 37643 (-100) (-100) 100 100 100 100 100 (-100) (-100) (-100) (-100) 100))
(G (-3098) 94949 31227 (-100) 20 (-20) 100 100 100 100 (-20) (-20) (-100) (-100) 100))
(G (-3411) 90948 41434 100 100 100 100 100 100 100 (-100) (-100) (-100) (-100) 100))
(G (-3045) 91016 41315 100 100 100 100 100 100 100 (-100) (-100) (-100) (-100) 100))
(G (-2075) 91912 39344 100 100 100 100 100 100 100 (-100) (-100) (-100) (-100) 100))
(G (-1371) 92077 38986 100 100 100 100 100 100 100 (-100) (-100) (-100) (-100) 100))
(.fork 0 5
(.fork 3 5
(.fork 0 2
(.fork 4 5
(.fork 1 2
(T 75375 (-6250))
(.fork 1 5
(T 76417 (-6250))
(G (-26877) 88883 37113 100 100 100 (-100) 60 (-60) (-100) (-100) 100 100 (-60) (-60))))
(G (-4868) 89416 44509 100 100 100 100 100 100 100 (-100) (-100) (-100) (-100) 100))
(.fork 4 5
(.fork 0 5
(.fork 1 5
(T 74521 (-8333))
(G (-26028) 89240 36862 100 100 100 (-100) 60 (-60) (-100) (-100) 100 100 (-60) (-60)))
(G 21247 89438 39363 (-100) (-100) 100 100 100 100 100 (-100) (-100) (-100) (-100) 100))
(G (-3836) 90331 42726 100 100 100 100 100 100 100 (-100) (-100) (-100) (-100) 100)))
(G (-3946) 89981 43449 100 100 100 100 100 100 100 (-100) (-100) (-100) (-100) 100))
(G (-2730) 90631 42173 100 100 100 100 100 100 100 (-100) (-100) (-100) (-100) 100)))
theorem k5825 : Valid (split (split (split (split (split (split (split (split (split (split (root ![0,3,4,2,1] 0) 2 5) 0 5) 5 1) 1 4) 0 3) 3 5) 5 4) 2 4) 4 0) 1 2) := sound (split (split (split (split (split (split (split (split (split (split (root ![0,3,4,2,1] 0) 2 5) 0 5) 5 1) 1 4) 0 3) 3 5) 5 4) 2 4) 4 0) 1 2) w5824 (by decide +kernel)
def w5826 : Proof := (.fork 0 5
(.fork 3 5
(.fork 1 4
(.fork 4 5
(.fork 1 5
(.fork 0 5
(.fork 3 5
(.fork 2 5
(T 76510 (-7292))
(G (-25555) 89436 36718 100 100 100 (-100) 60 (-60) (-100) (-100) 100 100 (-60) (-60)))
(G (-24721) 90089 35677 100 100 100 (-100) 60 (-60) (-100) (-100) 100 100 (-60) (-60)))
(G (-24583) 90478 34777 100 100 100 (-100) 60 (-60) (-100) (-100) 100 100 (-60) (-60)))
(G (-24765) 90920 33470 100 100 100 (-100) 60 (-60) (-100) (-100) 100 100 (-60) (-60)))
(G (-3830) 91254 40718 100 100 100 100 100 100 100 (-100) (-100) (-100) (-100) 100))
(G (-18483) 91491 35886 100 (-100) (-100) 100 (-100) (-100) (-100) (-100) 100 (-100) 100 (-100)))
(G (-14198) 92345 35648 100 100 100 100 100 100 (-100) (-100) 100 100 (-100) (-100)))
(G (-12676) 92447 35956 100 100 100 100 100 100 (-100) (-100) 100 100 (-100) (-100)))
theorem k5827 : Valid (split (split (split (split (split (split (split (split (split (split (root ![0,3,4,2,1] 0) 2 5) 0 5) 5 1) 1 4) 0 3) 3 5) 5 4) 2 4) 4 0) 2 1) := sound (split (split (split (split (split (split (split (split (split (split (root ![0,3,4,2,1] 0) 2 5) 0 5) 5 1) 1 4) 0 3) 3 5) 5 4) 2 4) 4 0) 2 1) w5826 (by decide +kernel)
theorem k5828 : Valid (split (split (split (split (split (split (split (split (split (root ![0,3,4,2,1] 0) 2 5) 0 5) 5 1) 1 4) 0 3) 3 5) 5 4) 2 4) 4 0) := glue (split (split (split (split (split (split (split (split (split (root ![0,3,4,2,1] 0) 2 5) 0 5) 5 1) 1 4) 0 3) 3 5) 5 4) 2 4) 4 0) 1 2 k5825 k5827 (by decide +kernel)
theorem k5829 : Valid (split (split (split (split (split (split (split (split (root ![0,3,4,2,1] 0) 2 5) 0 5) 5 1) 1 4) 0 3) 3 5) 5 4) 2 4) := glue (split (split (split (split (split (split (split (split (root ![0,3,4,2,1] 0) 2 5) 0 5) 5 1) 1 4) 0 3) 3 5) 5 4) 2 4) 0 4 k5823 k5828 (by decide +kernel)
def w5830 : Proof := (.fork 1 2
(.fork 2 3
(G (-13280) 91328 38509 100 (-100) (-100) 100 (-100) (-100) (-100) (-100) 100 (-100) 100 (-100))
(.fork 0 2
(G (-17471) 89647 40721 (-100) (-100) 100 (-100) 20 (-20) 100 20 20 100 (-100) (-100))
(G (-12757) 90391 40825 100 (-100) (-100) 100 (-100) (-100) (-100) (-100) 100 (-100) 100 (-100))))
(G (-15519) 91495 37252 100 (-100) (-100) 100 (-100) (-100) (-100) (-100) 100 (-100) 100 (-100)))
theorem k5831 : Valid (split (split (split (split (split (split (split (split (root ![0,3,4,2,1] 0) 2 5) 0 5) 5 1) 1 4) 0 3) 3 5) 5 4) 4 2) := sound (split (split (split (split (split (split (split (split (root ![0,3,4,2,1] 0) 2 5) 0 5) 5 1) 1 4) 0 3) 3 5) 5 4) 4 2) w5830 (by decide +kernel)
theorem k5832 : Valid (split (split (split (split (split (split (split (root ![0,3,4,2,1] 0) 2 5) 0 5) 5 1) 1 4) 0 3) 3 5) 5 4) := glue (split (split (split (split (split (split (split (root ![0,3,4,2,1] 0) 2 5) 0 5) 5 1) 1 4) 0 3) 3 5) 5 4) 2 4 k5829 k5831 (by decide +kernel)
theorem k5833 : Valid (split (split (split (split (split (split (root ![0,3,4,2,1] 0) 2 5) 0 5) 5 1) 1 4) 0 3) 3 5) := glue (split (split (split (split (split (split (root ![0,3,4,2,1] 0) 2 5) 0 5) 5 1) 1 4) 0 3) 3 5) 4 5 k5800 k5832 (by decide +kernel)
def w5834 : Proof := (G (-15363) 93593 31692 100 100 100 100 100 100 (-100) (-100) 100 100 (-100) (-100))
theorem k5835 : Valid (split (split (split (split (split (split (split (split (split (split (split (root ![0,3,4,2,1] 0) 2 5) 0 5) 5 1) 1 4) 0 3) 5 3) 2 3) 3 4) 2 4) 0 4) 4 5) := sound (split (split (split (split (split (split (split (split (split (split (split (root ![0,3,4,2,1] 0) 2 5) 0 5) 5 1) 1 4) 0 3) 5 3) 2 3) 3 4) 2 4) 0 4) 4 5) w5834 (by decide +kernel)
def w5836 : Proof := (T 92042 (-20833))
theorem k5837 : Valid (split (split (split (split (split (split (split (split (split (split (split (split (root ![0,3,4,2,1] 0) 2 5) 0 5) 5 1) 1 4) 0 3) 5 3) 2 3) 3 4) 2 4) 0 4) 5 4) 1 4) := sound (split (split (split (split (split (split (split (split (split (split (split (split (root ![0,3,4,2,1] 0) 2 5) 0 5) 5 1) 1 4) 0 3) 5 3) 2 3) 3 4) 2 4) 0 4) 5 4) 1 4) w5836 (by decide +kernel)
def w5838 : Proof := (T 92042 (-25000))
theorem k5839 : Valid (split (split (split (split (split (split (split (split (split (split (split (split (split (root ![0,3,4,2,1] 0) 2 5) 0 5) 5 1) 1 4) 0 3) 5 3) 2 3) 3 4) 2 4) 0 4) 5 4) 4 1) 1 3) := sound (split (split (split (split (split (split (split (split (split (split (split (split (split (root ![0,3,4,2,1] 0) 2 5) 0 5) 5 1) 1 4) 0 3) 5 3) 2 3) 3 4) 2 4) 0 4) 5 4) 4 1) 1 3) w5838 (by decide +kernel)
def w5840 : Proof := (.fork 2 4
(.fork 3 4
(.fork 0 4
(.fork 4 5
(E 1148 (-31552) 94885)
(.fork 1 4
(T 95500 (-9375))
(E 7997 (-29590) 95187)))
(E (-4767) (-33181) 94214))
(E 3018 (-30499) 95188))
(E (-1290) (-32488) 94567))
theorem k5841 : Valid (split (split (split (split (split (split (split (split (split (split (split (split (split (split (root ![0,3,4,2,1] 0) 2 5) 0 5) 5 1) 1 4) 0 3) 5 3) 2 3) 3 4) 2 4) 0 4) 5 4) 4 1) 3 1) 1 2) := sound (split (split (split (split (split (split (split (split (split (split (split (split (split (split (root ![0,3,4,2,1] 0) 2 5) 0 5) 5 1) 1 4) 0 3) 5 3) 2 3) 3 4) 2 4) 0 4) 5 4) 4 1) 3 1) 1 2) w5840 (by decide +kernel)
def w5842 : Proof := (.fork 0 1
(.fork 1 5
(.fork 3 4
(.fork 4 5
(G (-5956) 92276 38075 100 100 100 100 100 100 100 (-100) (-100) (-100) (-100) 100)
(.fork 2 4
(.fork 0 4
(.fork 1 4
(T 96969 (-7292))
(G (-7214) 91881 38806 100 100 100 100 100 100 100 (-100) (-100) (-100) (-100) 100))
(G (-6932) 91914 38780 100 100 100 100 100 100 100 (-100) (-100) (-100) (-100) 100))
(G (-6744) 91943 38742 100 100 100 100 100 100 100 (-100) (-100) (-100) (-100) 100)))
(G (-5806) 92594 37317 100 100 100 100 100 100 100 (-100) (-100) (-100) (-100) 100))
(.fork 1 4
(.fork 3 4
(.fork 2 4
(.fork 0 4
(.fork 4 5
(G (-21820) 92402 31397 100 100 100 100 100 100 (-100) (-100) 100 100 (-100) (-100))
(.fork 1 4
(T 98010 (-5208))
(G (-22780) 92286 31054 100 100 100 100 100 100 (-100) (-100) 100 100 (-100) (-100))))
(G (-21209) 92412 31783 100 100 100 100 100 100 (-100) (-100) 100 100 (-100) (-100)))
(G (-20627) 92387 32236 100 100 100 100 100 100 (-100) (-100) 100 100 (-100) (-100)))
(G (-19765) 92697 31885 100 100 100 100 100 100 (-100) (-100) 100 100 (-100) (-100)))
(G (-19463) 92461 32744 100 100 100 100 100 100 (-100) (-100) 100 100 (-100) (-100))))
(.fork 3 4
(.fork 0 4
(.fork 4 5
(G (-5944) 92200 38259 100 100 100 100 100 100 100 (-100) (-100) (-100) (-100) 100)
(.fork 2 4
(.fork 1 4
(T 95594 (-8333))
(G (-6923) 91835 38966 100 100 100 100 100 100 100 (-100) (-100) (-100) (-100) 100))
(G (-6735) 91866 38927 100 100 100 100 100 100 100 (-100) (-100) (-100) (-100) 100)))
(G (-5404) 92241 38242 100 100 100 100 100 100 100 (-100) (-100) (-100) (-100) 100))
(G (-5288) 92626 37317 100 100 100 100 100 100 100 (-100) (-100) (-100) (-100) 100)))
theorem k5843 : Valid (split (split (split (split (split (split (split (split (split (split (split (split (split (split (root ![0,3,4,2,1] 0) 2 5) 0 5) 5 1) 1 4) 0 3) 5 3) 2 3) 3 4) 2 4) 0 4) 5 4) 4 1) 3 1) 2 1) := sound (split (split (split (split (split (split (split (split (split (split (split (split (split (split (root ![0,3,4,2,1] 0) 2 5) 0 5) 5 1) 1 4) 0 3) 5 3) 2 3) 3 4) 2 4) 0 4) 5 4) 4 1) 3 1) 2 1) w5842 (by decide +kernel)
theorem k5844 : Valid (split (split (split (split (split (split (split (split (split (split (split (split (split (root ![0,3,4,2,1] 0) 2 5) 0 5) 5 1) 1 4) 0 3) 5 3) 2 3) 3 4) 2 4) 0 4) 5 4) 4 1) 3 1) := glue (split (split (split (split (split (split (split (split (split (split (split (split (split (root ![0,3,4,2,1] 0) 2 5) 0 5) 5 1) 1 4) 0 3) 5 3) 2 3) 3 4) 2 4) 0 4) 5 4) 4 1) 3 1) 1 2 k5841 k5843 (by decide +kernel)
theorem k5845 : Valid (split (split (split (split (split (split (split (split (split (split (split (split (root ![0,3,4,2,1] 0) 2 5) 0 5) 5 1) 1 4) 0 3) 5 3) 2 3) 3 4) 2 4) 0 4) 5 4) 4 1) := glue (split (split (split (split (split (split (split (split (split (split (split (split (root ![0,3,4,2,1] 0) 2 5) 0 5) 5 1) 1 4) 0 3) 5 3) 2 3) 3 4) 2 4) 0 4) 5 4) 4 1) 1 3 k5839 k5844 (by decide +kernel)
theorem k5846 : Valid (split (split (split (split (split (split (split (split (split (split (split (root ![0,3,4,2,1] 0) 2 5) 0 5) 5 1) 1 4) 0 3) 5 3) 2 3) 3 4) 2 4) 0 4) 5 4) := glue (split (split (split (split (split (split (split (split (split (split (split (root ![0,3,4,2,1] 0) 2 5) 0 5) 5 1) 1 4) 0 3) 5 3) 2 3) 3 4) 2 4) 0 4) 5 4) 1 4 k5837 k5845 (by decide +kernel)
theorem k5847 : Valid (split (split (split (split (split (split (split (split (split (split (root ![0,3,4,2,1] 0) 2 5) 0 5) 5 1) 1 4) 0 3) 5 3) 2 3) 3 4) 2 4) 0 4) := glue (split (split (split (split (split (split (split (split (split (split (root ![0,3,4,2,1] 0) 2 5) 0 5) 5 1) 1 4) 0 3) 5 3) 2 3) 3 4) 2 4) 0 4) 4 5 k5835 k5846 (by decide +kernel)
def w5848 : Proof := (G (-12910) 93566 32843 100 100 100 100 100 100 (-100) (-100) 100 100 (-100) (-100))
theorem k5849 : Valid (split (split (split (split (split (split (split (split (split (split (root ![0,3,4,2,1] 0) 2 5) 0 5) 5 1) 1 4) 0 3) 5 3) 2 3) 3 4) 2 4) 4 0) := sound (split (split (split (split (split (split (split (split (split (split (root ![0,3,4,2,1] 0) 2 5) 0 5) 5 1) 1 4) 0 3) 5 3) 2 3) 3 4) 2 4) 4 0) w5848 (by decide +kernel)
theorem k5850 : Valid (split (split (split (split (split (split (split (split (split (root ![0,3,4,2,1] 0) 2 5) 0 5) 5 1) 1 4) 0 3) 5 3) 2 3) 3 4) 2 4) := glue (split (split (split (split (split (split (split (split (split (root ![0,3,4,2,1] 0) 2 5) 0 5) 5 1) 1 4) 0 3) 5 3) 2 3) 3 4) 2 4) 0 4 k5847 k5849 (by decide +kernel)
def w5851 : Proof := (G (-10713) 93448 33951 100 100 100 100 100 100 (-100) (-100) 100 100 (-100) (-100))
theorem k5852 : Valid (split (split (split (split (split (split (split (split (split (root ![0,3,4,2,1] 0) 2 5) 0 5) 5 1) 1 4) 0 3) 5 3) 2 3) 3 4) 4 2) := sound (split (split (split (split (split (split (split (split (split (root ![0,3,4,2,1] 0) 2 5) 0 5) 5 1) 1 4) 0 3) 5 3) 2 3) 3 4) 4 2) w5851 (by decide +kernel)
theorem k5853 : Valid (split (split (split (split (split (split (split (split (root ![0,3,4,2,1] 0) 2 5) 0 5) 5 1) 1 4) 0 3) 5 3) 2 3) 3 4) := glue (split (split (split (split (split (split (split (split (root ![0,3,4,2,1] 0) 2 5) 0 5) 5 1) 1 4) 0 3) 5 3) 2 3) 3 4) 2 4 k5850 k5852 (by decide +kernel)
def w5854 : Proof := (G (-7597) 94546 31677 100 100 100 100 100 100 (-100) (-100) 100 100 (-100) (-100))
theorem k5855 : Valid (split (split (split (split (split (split (split (split (root ![0,3,4,2,1] 0) 2 5) 0 5) 5 1) 1 4) 0 3) 5 3) 2 3) 4 3) := sound (split (split (split (split (split (split (split (split (root ![0,3,4,2,1] 0) 2 5) 0 5) 5 1) 1 4) 0 3) 5 3) 2 3) 4 3) w5854 (by decide +kernel)
theorem k5856 : Valid (split (split (split (split (split (split (split (root ![0,3,4,2,1] 0) 2 5) 0 5) 5 1) 1 4) 0 3) 5 3) 2 3) := glue (split (split (split (split (split (split (split (root ![0,3,4,2,1] 0) 2 5) 0 5) 5 1) 1 4) 0 3) 5 3) 2 3) 3 4 k5853 k5855 (by decide +kernel)
def w5857 : Proof := (G (-16276) 92376 34666 100 100 100 100 100 100 (-100) (-100) 100 100 (-100) (-100))
theorem k5858 : Valid (split (split (split (split (split (split (split (split (split (split (split (root ![0,3,4,2,1] 0) 2 5) 0 5) 5 1) 1 4) 0 3) 5 3) 3 2) 2 4) 3 4) 0 4) 4 5) := sound (split (split (split (split (split (split (split (split (split (split (split (root ![0,3,4,2,1] 0) 2 5) 0 5) 5 1) 1 4) 0 3) 5 3) 3 2) 2 4) 3 4) 0 4) 4 5) w5857 (by decide +kernel)
def w5859 : Proof := (T 87875 (-12500))
theorem k5860 : Valid (split (split (split (split (split (split (split (split (split (split (split (split (root ![0,3,4,2,1] 0) 2 5) 0 5) 5 1) 1 4) 0 3) 5 3) 3 2) 2 4) 3 4) 0 4) 5 4) 1 4) := sound (split (split (split (split (split (split (split (split (split (split (split (split (root ![0,3,4,2,1] 0) 2 5) 0 5) 5 1) 1 4) 0 3) 5 3) 3 2) 2 4) 3 4) 0 4) 5 4) 1 4) w5859 (by decide +kernel)
def w5861 : Proof := (.fork 2 4
(.fork 3 4
(.fork 0 4
(.fork 4 5
(E (-1824) (-33684) 94139)
(.fork 1 2
(T 92375 (-7292))
(.fork 1 4
(T 93938 (-8333))
(E 8998 (-30203) 94904))))
(E (-7577) (-35201) 93293))
(E (-5481) (-35161) 93454))
(E (-4099) (-36630) 92959))
theorem k5862 : Valid (split (split (split (split (split (split (split (split (split (split (split (split (split (root ![0,3,4,2,1] 0) 2 5) 0 5) 5 1) 1 4) 0 3) 5 3) 3 2) 2 4) 3 4) 0 4) 5 4) 4 1) 1 3) := sound (split (split (split (split (split (split (split (split (split (split (split (split (split (root ![0,3,4,2,1] 0) 2 5) 0 5) 5 1) 1 4) 0 3) 5 3) 3 2) 2 4) 3 4) 0 4) 5 4) 4 1) 1 3) w5861 (by decide +kernel)
def w5863 : Proof := (.fork 2 4
(.fork 0 1
(.fork 1 5
(.fork 4 5
(E 8558 (-31537) 94510)
(.fork 2 3
(.fork 3 4
(T 91854 (-8333))
(E 19738 (-27537) 94086))
(T 90292 (-7292))))
(.fork 2 3
(.fork 1 4
(.fork 3 4
(T 91854 (-6250))
(G (-6979) 90747 41429 100 100 100 100 100 100 100 (-100) (-100) (-100) (-100) 100))
(G (-7010) 90297 42395 100 100 100 100 100 100 100 (-100) (-100) (-100) (-100) 100))
(.fork 1 4
(T 90292 (-5208))
(G (-7314) 89753 43484 100 100 100 100 100 100 100 (-100) (-100) (-100) (-100) 100))))
(.fork 0 4
(.fork 4 5
(E 677 (-33280) 94297)
(.fork 2 3
(.fork 3 4
(T 92042 (-8333))
(E 12230 (-29508) 94761))
(T 90479 (-7292))))
(E (-5682) (-34975) 93512)))
(G (-5932) 90197 42771 100 100 100 100 100 100 100 (-100) (-100) (-100) (-100) 100))
theorem k5864 : Valid (split (split (split (split (split (split (split (split (split (split (split (split (split (split (root ![0,3,4,2,1] 0) 2 5) 0 5) 5 1) 1 4) 0 3) 5 3) 3 2) 2 4) 3 4) 0 4) 5 4) 4 1) 3 1) 1 2) := sound (split (split (split (split (split (split (split (split (split (split (split (split (split (split (root ![0,3,4,2,1] 0) 2 5) 0 5) 5 1) 1 4) 0 3) 5 3) 3 2) 2 4) 3 4) 0 4) 5 4) 4 1) 3 1) 1 2) w5863 (by decide +kernel)
def w5865 : Proof := (.fork 1 5
(.fork 2 5
(.fork 4 5
(G (-5668) 92026 38718 100 100 100 100 100 100 100 (-100) (-100) (-100) (-100) 100)
(.fork 3 4
(.fork 0 4
(.fork 1 4
(T 94885 (-7292))
(G (-6936) 91623 39460 100 100 100 100 100 100 100 (-100) (-100) (-100) (-100) 100))
(G (-6651) 91655 39435 100 100 100 100 100 100 100 (-100) (-100) (-100) (-100) 100))
(G (-6461) 91688 39390 100 100 100 100 100 100 100 (-100) (-100) (-100) (-100) 100)))
(.fork 2 4
(.fork 3 4
(.fork 0 4
(.fork 1 4
(T 94885 (-5208))
(G (-7364) 91225 40296 100 100 100 100 100 100 100 (-100) (-100) (-100) (-100) 100))
(G (-7072) 91260 40268 100 100 100 100 100 100 100 (-100) (-100) (-100) (-100) 100))
(G (-6876) 91299 40214 100 100 100 100 100 100 100 (-100) (-100) (-100) (-100) 100))
(G (-6899) 90866 41180 100 100 100 100 100 100 100 (-100) (-100) (-100) (-100) 100)))
(.fork 1 4
(.fork 2 4
(.fork 3 4
(.fork 0 4
(.fork 4 5
(G (-22090) 92093 32109 100 100 100 100 100 100 (-100) (-100) 100 100 (-100) (-100))
(.fork 1 4
(T 96969 (-3125))
(G (-23053) 91979 31755 100 100 100 100 100 100 (-100) (-100) 100 100 (-100) (-100))))
(G (-21476) 92098 32507 100 100 100 100 100 100 (-100) (-100) 100 100 (-100) (-100)))
(G (-20894) 92070 32963 100 100 100 100 100 100 (-100) (-100) 100 100 (-100) (-100)))
(G (-20564) 91734 34087 100 100 100 100 100 100 (-100) (-100) 100 100 (-100) (-100)))
(G (-20009) 91799 34242 100 100 100 100 100 100 (-100) (-100) 100 100 (-100) (-100))))
theorem k5866 : Valid (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (root ![0,3,4,2,1] 0) 2 5) 0 5) 5 1) 1 4) 0 3) 5 3) 3 2) 2 4) 3 4) 0 4) 5 4) 4 1) 3 1) 2 1) 0 1) := sound (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (root ![0,3,4,2,1] 0) 2 5) 0 5) 5 1) 1 4) 0 3) 5 3) 3 2) 2 4) 3 4) 0 4) 5 4) 4 1) 3 1) 2 1) 0 1) w5865 (by decide +kernel)
def w5867 : Proof := (.fork 0 2
(.fork 2 5
(.fork 4 5
(G (-5538) 91769 39342 100 100 100 100 100 100 100 (-100) (-100) (-100) (-100) 100)
(.fork 3 4
(.fork 1 4
(T 92469 (-8333))
(G (-6528) 91389 40068 100 100 100 100 100 100 100 (-100) (-100) (-100) (-100) 100))
(G (-6336) 91425 40017 100 100 100 100 100 100 100 (-100) (-100) (-100) (-100) 100)))
(.fork 2 4
(.fork 3 4
(.fork 1 4
(T 92469 (-6250))
(G (-6953) 90986 40905 100 100 100 100 100 100 100 (-100) (-100) (-100) (-100) 100))
(G (-6755) 91028 40844 100 100 100 100 100 100 100 (-100) (-100) (-100) (-100) 100))
(G (-6778) 90585 41813 100 100 100 100 100 100 100 (-100) (-100) (-100) (-100) 100)))
(.fork 0 4
(.fork 4 5
(G (-5633) 91876 39079 100 100 100 100 100 100 100 (-100) (-100) (-100) (-100) 100)
(.fork 3 4
(.fork 1 4
(T 92656 (-8333))
(G (-6621) 91499 39801 100 100 100 100 100 100 100 (-100) (-100) (-100) (-100) 100))
(G (-6430) 91533 39754 100 100 100 100 100 100 100 (-100) (-100) (-100) (-100) 100)))
(G (-5085) 91913 39066 100 100 100 100 100 100 100 (-100) (-100) (-100) (-100) 100)))
theorem k5868 : Valid (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (root ![0,3,4,2,1] 0) 2 5) 0 5) 5 1) 1 4) 0 3) 5 3) 3 2) 2 4) 3 4) 0 4) 5 4) 4 1) 3 1) 2 1) 1 0) := sound (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (root ![0,3,4,2,1] 0) 2 5) 0 5) 5 1) 1 4) 0 3) 5 3) 3 2) 2 4) 3 4) 0 4) 5 4) 4 1) 3 1) 2 1) 1 0) w5867 (by decide +kernel)
theorem k5869 : Valid (split (split (split (split (split (split (split (split (split (split (split (split (split (split (root ![0,3,4,2,1] 0) 2 5) 0 5) 5 1) 1 4) 0 3) 5 3) 3 2) 2 4) 3 4) 0 4) 5 4) 4 1) 3 1) 2 1) := glue (split (split (split (split (split (split (split (split (split (split (split (split (split (split (root ![0,3,4,2,1] 0) 2 5) 0 5) 5 1) 1 4) 0 3) 5 3) 3 2) 2 4) 3 4) 0 4) 5 4) 4 1) 3 1) 2 1) 0 1 k5866 k5868 (by decide +kernel)
theorem k5870 : Valid (split (split (split (split (split (split (split (split (split (split (split (split (split (root ![0,3,4,2,1] 0) 2 5) 0 5) 5 1) 1 4) 0 3) 5 3) 3 2) 2 4) 3 4) 0 4) 5 4) 4 1) 3 1) := glue (split (split (split (split (split (split (split (split (split (split (split (split (split (root ![0,3,4,2,1] 0) 2 5) 0 5) 5 1) 1 4) 0 3) 5 3) 3 2) 2 4) 3 4) 0 4) 5 4) 4 1) 3 1) 1 2 k5864 k5869 (by decide +kernel)
theorem k5871 : Valid (split (split (split (split (split (split (split (split (split (split (split (split (root ![0,3,4,2,1] 0) 2 5) 0 5) 5 1) 1 4) 0 3) 5 3) 3 2) 2 4) 3 4) 0 4) 5 4) 4 1) := glue (split (split (split (split (split (split (split (split (split (split (split (split (root ![0,3,4,2,1] 0) 2 5) 0 5) 5 1) 1 4) 0 3) 5 3) 3 2) 2 4) 3 4) 0 4) 5 4) 4 1) 1 3 k5862 k5870 (by decide +kernel)
theorem k5872 : Valid (split (split (split (split (split (split (split (split (split (split (split (root ![0,3,4,2,1] 0) 2 5) 0 5) 5 1) 1 4) 0 3) 5 3) 3 2) 2 4) 3 4) 0 4) 5 4) := glue (split (split (split (split (split (split (split (split (split (split (split (root ![0,3,4,2,1] 0) 2 5) 0 5) 5 1) 1 4) 0 3) 5 3) 3 2) 2 4) 3 4) 0 4) 5 4) 1 4 k5860 k5871 (by decide +kernel)
theorem k5873 : Valid (split (split (split (split (split (split (split (split (split (split (root ![0,3,4,2,1] 0) 2 5) 0 5) 5 1) 1 4) 0 3) 5 3) 3 2) 2 4) 3 4) 0 4) := glue (split (split (split (split (split (split (split (split (split (split (root ![0,3,4,2,1] 0) 2 5) 0 5) 5 1) 1 4) 0 3) 5 3) 3 2) 2 4) 3 4) 0 4) 4 5 k5858 k5872 (by decide +kernel)
def w5874 : Proof := (G (-13785) 92285 35966 100 100 100 100 100 100 (-100) (-100) 100 100 (-100) (-100))
theorem k5875 : Valid (split (split (split (split (split (split (split (split (split (split (root ![0,3,4,2,1] 0) 2 5) 0 5) 5 1) 1 4) 0 3) 5 3) 3 2) 2 4) 3 4) 4 0) := sound (split (split (split (split (split (split (split (split (split (split (root ![0,3,4,2,1] 0) 2 5) 0 5) 5 1) 1 4) 0 3) 5 3) 3 2) 2 4) 3 4) 4 0) w5874 (by decide +kernel)
theorem k5876 : Valid (split (split (split (split (split (split (split (split (split (root ![0,3,4,2,1] 0) 2 5) 0 5) 5 1) 1 4) 0 3) 5 3) 3 2) 2 4) 3 4) := glue (split (split (split (split (split (split (split (split (split (root ![0,3,4,2,1] 0) 2 5) 0 5) 5 1) 1 4) 0 3) 5 3) 3 2) 2 4) 3 4) 0 4 k5873 k5875 (by decide +kernel)
def w5877 : Proof := (G (-11604) 92147 37072 100 100 100 100 100 100 (-100) (-100) 100 100 (-100) (-100))
theorem k5878 : Valid (split (split (split (split (split (split (split (split (split (root ![0,3,4,2,1] 0) 2 5) 0 5) 5 1) 1 4) 0 3) 5 3) 3 2) 2 4) 4 3) := sound (split (split (split (split (split (split (split (split (split (root ![0,3,4,2,1] 0) 2 5) 0 5) 5 1) 1 4) 0 3) 5 3) 3 2) 2 4) 4 3) w5877 (by decide +kernel)
theorem k5879 : Valid (split (split (split (split (split (split (split (split (root ![0,3,4,2,1] 0) 2 5) 0 5) 5 1) 1 4) 0 3) 5 3) 3 2) 2 4) := glue (split (split (split (split (split (split (split (split (root ![0,3,4,2,1] 0) 2 5) 0 5) 5 1) 1 4) 0 3) 5 3) 3 2) 2 4) 3 4 k5876 k5878 (by decide +kernel)
def w5880 : Proof := (G (-10270) 90572 41125 100 100 100 100 100 100 (-100) (-100) 100 100 (-100) (-100))
theorem k5881 : Valid (split (split (split (split (split (split (split (split (root ![0,3,4,2,1] 0) 2 5) 0 5) 5 1) 1 4) 0 3) 5 3) 3 2) 4 2) := sound (split (split (split (split (split (split (split (split (root ![0,3,4,2,1] 0) 2 5) 0 5) 5 1) 1 4) 0 3) 5 3) 3 2) 4 2) w5880 (by decide +kernel)
theorem k5882 : Valid (split (split (split (split (split (split (split (root ![0,3,4,2,1] 0) 2 5) 0 5) 5 1) 1 4) 0 3) 5 3) 3 2) := glue (split (split (split (split (split (split (split (root ![0,3,4,2,1] 0) 2 5) 0 5) 5 1) 1 4) 0 3) 5 3) 3 2) 2 4 k5879 k5881 (by decide +kernel)
theorem k5883 : Valid (split (split (split (split (split (split (root ![0,3,4,2,1] 0) 2 5) 0 5) 5 1) 1 4) 0 3) 5 3) := glue (split (split (split (split (split (split (root ![0,3,4,2,1] 0) 2 5) 0 5) 5 1) 1 4) 0 3) 5 3) 2 3 k5856 k5882 (by decide +kernel)
theorem k5884 : Valid (split (split (split (split (split (root ![0,3,4,2,1] 0) 2 5) 0 5) 5 1) 1 4) 0 3) := glue (split (split (split (split (split (root ![0,3,4,2,1] 0) 2 5) 0 5) 5 1) 1 4) 0 3) 3 5 k5833 k5883 (by decide +kernel)
end Tetra.Far.Fast
