import KernelTree
namespace Tetra.Far.Fast
set_option maxHeartbeats 2000000
set_option maxRecDepth 8192
-- 706 terminal cells.
def w3987 : Proof := (.fork 2 4
(T 81625 25000)
(.fork 2 3
(T 77458 29167)
(.fork 0 2
(.fork 1 2
(G (-18500) 86304 47004 (-66) 100 (-66) 100 100 100 (-66) 66 (-100) 100 (-100) (-100))
(.fork 4 5
(G (-28201) 86710 41062 (-100) (-100) 100 100 100 100 100 100 100 100 (-100) (-100))
(.fork 0 1
(.fork 1 2
(E 34757 (-38063) 85692)
(T 75615 18750))
(G (-21295) 84476 49096 100 100 100 100 100 100 (-100) (-100) 100 100 (-100) (-100)))))
(.fork 4 5
(.fork 1 5
(.fork 0 5
(.fork 2 5
(G (-30569) 72926 61215 (-80) (-80) 100 (-80) (-100) 80 100 (-100) (-100) 100 100 100)
(.fork 0 2
(G (-17151) 84770 50199 (-100) 100 (-100) 100 100 100 (-100) (-100) 100 100 (-100) (-100))
(T 65052 30208)))
(.fork 0 2
(.fork 2 5
(T 67323 28125)
(G (-30483) 79563 52349 (-100) (-100) 100 (-100) 20 (-20) 100 100 100 100 (-20) (-20)))
(T 69594 28125)))
(.fork 1 2
(.fork 0 2
(G (-30384) 76282 57077 (-100) (-100) 100 (-100) (-100) 100 100 100 100 100 (-100) (-100))
(T 71583 25000))
(T 74427 26042)))
(.fork 1 2
(G (-19714) 84929 48974 50 (-50) (-100) 100 (-50) (-50) (-100) 100 (-100) 100 100 100)
(T 75469 19792))))))
theorem k3988 : Valid (split (split (split (split (split (split (split (split (split (root ![0,2,4,3,1] 0) 2 5) 0 5) 1 5) 5 3) 0 3) 1 3) 3 4) 0 4) 1 4) := sound (split (split (split (split (split (split (split (split (split (root ![0,2,4,3,1] 0) 2 5) 0 5) 1 5) 5 3) 0 3) 1 3) 3 4) 0 4) 1 4) w3987 (by decide +kernel)
def w3989 : Proof := (.fork 4 5
(.fork 0 5
(.fork 1 5
(.fork 2 5
(T 63729 43750)
(.fork 1 2
(.fork 2 3
(T 68938 39583)
(.fork 0 2
(G (-20983) 83556 50775 (-100) 100 (-100) 100 100 100 (-100) (-100) 100 100 (-100) (-100))
(T 67990 36458)))
(T 66854 41667)))
(.fork 1 3
(.fork 2 5
(T 68938 43750)
(.fork 2 3
(T 71021 41667)
(.fork 0 2
(G (-22561) 83463 50249 (-100) 100 (-100) 100 100 100 (-100) (-100) 100 100 (-100) (-100))
(T 70073 38542))))
(G (-32700) 71598 61680 (-80) (-80) 100 (-80) (-100) 80 100 (-100) (-100) 100 100 100)))
(.fork 0 1
(.fork 1 3
(.fork 2 3
(T 72250 41667)
(.fork 2 5
(T 71302 38542)
(G (-23822) 83826 49048 (-100) 100 (-100) 100 100 100 (-100) (-100) 100 100 (-100) (-100))))
(G (-32731) 72532 60562 (-80) (-80) 100 (-80) (-100) 80 100 (-100) (-100) 100 100 100))
(.fork 0 3
(.fork 2 3
(T 72437 39583)
(.fork 2 5
(T 71490 36458)
(.fork 2 4
(T 72865 35417)
(T 73906 33333))))
(T 72813 33333))))
(.fork 0 1
(G (-42342) 69366 58272 (-100) (-100) 100 (-20) 20 (-100) 20 20 100 100 (-100) (-100))
(T 76604 33333)))
theorem k3990 : Valid (split (split (split (split (split (split (split (split (split (split (split (root ![0,2,4,3,1] 0) 2 5) 0 5) 1 5) 5 3) 0 3) 1 3) 3 4) 0 4) 4 1) 2 3) 3 5) := sound (split (split (split (split (split (split (split (split (split (split (split (root ![0,2,4,3,1] 0) 2 5) 0 5) 1 5) 5 3) 0 3) 1 3) 3 4) 0 4) 4 1) 2 3) 3 5) w3989 (by decide +kernel)
def w3991 : Proof := (.fork 1 3
(.fork 2 3
(T 85792 39583)
(.fork 4 5
(.fork 0 5
(.fork 2 5
(T 80396 41667)
(.fork 1 2
(.fork 0 2
(.fork 2 4
(T 79781 35417)
(T 78740 33333))
(T 79448 36458))
(T 81438 39583)))
(.fork 0 1
(.fork 1 2
(.fork 2 5
(T 80677 36458)
(.fork 2 4
(T 81010 35417)
(T 79969 33333)))
(T 82667 39583))
(T 79917 33333)))
(T 82667 33333)))
(.fork 0 1
(.fork 1 4
(G (-43346) 70426 56226 (-100) (-100) 100 (-20) 20 (-100) 20 20 100 100 (-100) (-100))
(G (-45247) 64061 62040 (-100) 0 0 0 0 (-100) (-100) (-100) 100 100 (-100) (-100)))
(.fork 4 5
(.fork 0 5
(.fork 2 5
(T 78500 41667)
(.fork 2 3
(T 79542 39583)
(.fork 0 2
(.fork 2 4
(T 77885 35417)
(T 76844 33333))
(T 77552 36458))))
(.fork 0 2
(.fork 2 3
(T 79729 37500)
(T 77646 33333))
(T 79063 35417)))
(T 80771 33333))))
theorem k3992 : Valid (split (split (split (split (split (split (split (split (split (split (split (root ![0,2,4,3,1] 0) 2 5) 0 5) 1 5) 5 3) 0 3) 1 3) 3 4) 0 4) 4 1) 2 3) 5 3) := sound (split (split (split (split (split (split (split (split (split (split (split (root ![0,2,4,3,1] 0) 2 5) 0 5) 1 5) 5 3) 0 3) 1 3) 3 4) 0 4) 4 1) 2 3) 5 3) w3991 (by decide +kernel)
theorem k3993 : Valid (split (split (split (split (split (split (split (split (split (split (root ![0,2,4,3,1] 0) 2 5) 0 5) 1 5) 5 3) 0 3) 1 3) 3 4) 0 4) 4 1) 2 3) := glue (split (split (split (split (split (split (split (split (split (split (root ![0,2,4,3,1] 0) 2 5) 0 5) 1 5) 5 3) 0 3) 1 3) 3 4) 0 4) 4 1) 2 3) 3 5 k3990 k3992 (by decide +kernel)
def w3994 : Proof := (.fork 0 2
(G (-31502) 85811 40548 (-100) (-100) 100 100 100 100 100 100 100 100 (-100) (-100))
(.fork 4 5
(.fork 0 5
(G (-30557) 73082 61035 (-80) (-80) 100 (-80) (-100) 80 100 (-100) (-100) 100 100 100)
(.fork 0 1
(.fork 1 2
(.fork 2 5
(G (-29455) 68465 66670 (-60) (-100) 60 (-100) (-100) 100 100 (-100) (-100) 100 86 86)
(G (-19705) 84538 49649 (-100) 100 (-100) 100 100 100 (-100) (-100) 100 100 (-100) (-100)))
(G (-31406) 73459 60146 (-80) (-80) 100 (-80) (-100) 80 100 (-100) (-100) 100 100 100))
(.fork 0 2
(.fork 2 5
(T 69594 30208)
(G (-30921) 76028 57128 (-100) (-100) 100 (-100) (-100) 100 100 100 100 100 (-100) (-100)))
(T 71865 30208))))
(.fork 0 1
(G (-39902) 77315 49297 (-100) 100 (-100) (-100) (-100) 100 (-100) (-100) 100 100 (-100) (-100))
(.fork 2 4
(T 76698 28125)
(.fork 0 2
(G (-31155) 76368 56545 (-100) (-100) 100 (-100) (-100) 100 100 100 100 100 (-100) (-100))
(T 73854 27083))))))
theorem k3995 : Valid (split (split (split (split (split (split (split (split (split (split (root ![0,2,4,3,1] 0) 2 5) 0 5) 1 5) 5 3) 0 3) 1 3) 3 4) 0 4) 4 1) 3 2) := sound (split (split (split (split (split (split (split (split (split (split (root ![0,2,4,3,1] 0) 2 5) 0 5) 1 5) 5 3) 0 3) 1 3) 3 4) 0 4) 4 1) 3 2) w3994 (by decide +kernel)
theorem k3996 : Valid (split (split (split (split (split (split (split (split (split (root ![0,2,4,3,1] 0) 2 5) 0 5) 1 5) 5 3) 0 3) 1 3) 3 4) 0 4) 4 1) := glue (split (split (split (split (split (split (split (split (split (root ![0,2,4,3,1] 0) 2 5) 0 5) 1 5) 5 3) 0 3) 1 3) 3 4) 0 4) 4 1) 2 3 k3993 k3995 (by decide +kernel)
theorem k3997 : Valid (split (split (split (split (split (split (split (split (root ![0,2,4,3,1] 0) 2 5) 0 5) 1 5) 5 3) 0 3) 1 3) 3 4) 0 4) := glue (split (split (split (split (split (split (split (split (root ![0,2,4,3,1] 0) 2 5) 0 5) 1 5) 5 3) 0 3) 1 3) 3 4) 0 4) 1 4 k3988 k3996 (by decide +kernel)
def w3998 : Proof := (.fork 0 5
(.fork 1 5
(.fork 2 5
(T 60979 45833)
(.fork 0 2
(.fork 1 2
(.fork 2 3
(T 68083 39583)
(.fork 2 4
(T 67135 36458)
(G (-18884) 72316 66436 100 100 100 100 100 100 100 (-100) (-100) (-100) (-100) 100)))
(T 66000 41667))
(T 63250 43750)))
(.fork 1 3
(.fork 0 2
(.fork 2 5
(T 68083 43750)
(.fork 2 3
(T 70167 41667)
(.fork 2 4
(T 69219 38542)
(G (-25977) 80646 53117 100 100 100 100 100 100 (-100) (-100) 100 100 (-100) (-100)))))
(T 65333 45833))
(G (-32637) 70644 62803 (-80) (-80) 100 (-80) (-100) 80 100 (-100) (-100) 100 100 100)))
(.fork 0 2
(.fork 1 3
(.fork 2 5
(G (-28541) 84376 45454 (-100) (-100) 100 100 100 100 (-100) 100 (-100) 100 (-100) (-100))
(.fork 0 3
(.fork 2 3
(T 70354 42708)
(.fork 2 4
(T 69406 39583)
(G (-26571) 80635 52839 100 100 100 100 100 100 (-100) (-100) 100 100 (-100) (-100))))
(G (-32533) 72222 61038 (-80) (-80) 100 (-80) (-100) 80 100 (-100) (-100) 100 100 100)))
(G (-32329) 71338 62175 (-80) (-80) 100 (-80) (-100) 80 100 (-100) (-100) 100 100 100))
(G (-30168) 83714 45627 (-100) (-100) 100 100 100 100 (-100) 100 (-100) 100 (-100) (-100))))
theorem k3999 : Valid (split (split (split (split (split (split (split (split (split (split (split (root ![0,2,4,3,1] 0) 2 5) 0 5) 1 5) 5 3) 0 3) 1 3) 3 4) 4 0) 2 3) 3 5) 4 5) := sound (split (split (split (split (split (split (split (split (split (split (split (root ![0,2,4,3,1] 0) 2 5) 0 5) 1 5) 5 3) 0 3) 1 3) 3 4) 4 0) 2 3) 3 5) 4 5) w3998 (by decide +kernel)
def w4000 : Proof := (.fork 2 4
(.fork 4 5
(.fork 0 5
(T 71198 34375)
(.fork 0 2
(T 72427 33333)
(G (-57742) 75546 30964 100 (-100) (-100) (-100) 100 (-100) (-100) 100 (-100) (-100) (-100) 100)))
(.fork 0 4
(T 74604 31250)
(.fork 0 2
(T 73562 32292)
(G (-57657) 76156 29595 100 (-100) (-100) (-100) 100 (-100) (-100) 100 (-100) (-100) (-100) 100))))
(.fork 2 5
(.fork 0 5
(T 71010 34375)
(.fork 0 4
(T 72240 33333)
(.fork 0 3
(T 71385 35417)
(G (-31354) 70911 63155 (-100) (-100) 100 (-100) (-100) 100 100 (-100) (-100) 100 100 100))))
(.fork 0 2
(T 73854 31250)
(.fork 0 4
(T 73188 32292)
(.fork 0 3
(T 72333 34375)
(G (-31071) 71305 62851 (-100) (-100) 100 (-100) (-100) 100 100 (-100) (-100) 100 100 100))))))
theorem k4001 : Valid (split (split (split (split (split (split (split (split (split (split (split (split (split (split (root ![0,2,4,3,1] 0) 2 5) 0 5) 1 5) 5 3) 0 3) 1 3) 3 4) 4 0) 2 3) 3 5) 5 4) 0 4) 1 4) 3 4) := sound (split (split (split (split (split (split (split (split (split (split (split (split (split (split (root ![0,2,4,3,1] 0) 2 5) 0 5) 1 5) 5 3) 0 3) 1 3) 3 4) 4 0) 2 3) 3 5) 5 4) 0 4) 1 4) 3 4) w4000 (by decide +kernel)
def w4002 : Proof := (.fork 2 3
(.fork 0 3
(T 72719 40625)
(.fork 0 2
(T 71958 38542)
(G (-58478) 73847 33570 100 (-100) (-100) (-100) 100 (-100) (-100) 100 (-100) (-100) (-100) 100)))
(.fork 2 5
(.fork 0 3
(T 71771 36458)
(.fork 0 5
(T 70062 36458)
(.fork 0 4
(T 71292 36458)
(G (-31570) 70540 63462 (-100) (-100) 100 (-100) (-100) 100 100 (-100) (-100) 100 100 100))))
(.fork 0 2
(T 73667 33333)
(.fork 0 3
(T 72906 35417)
(.fork 0 4
(T 72240 35417)
(G (-31286) 70938 63159 (-100) (-100) 100 (-100) (-100) 100 100 (-100) (-100) 100 100 100))))))
theorem k4003 : Valid (split (split (split (split (split (split (split (split (split (split (split (split (split (split (root ![0,2,4,3,1] 0) 2 5) 0 5) 1 5) 5 3) 0 3) 1 3) 3 4) 4 0) 2 3) 3 5) 5 4) 0 4) 1 4) 4 3) := sound (split (split (split (split (split (split (split (split (split (split (split (split (split (split (root ![0,2,4,3,1] 0) 2 5) 0 5) 1 5) 5 3) 0 3) 1 3) 3 4) 4 0) 2 3) 3 5) 5 4) 0 4) 1 4) 4 3) w4002 (by decide +kernel)
theorem k4004 : Valid (split (split (split (split (split (split (split (split (split (split (split (split (split (root ![0,2,4,3,1] 0) 2 5) 0 5) 1 5) 5 3) 0 3) 1 3) 3 4) 4 0) 2 3) 3 5) 5 4) 0 4) 1 4) := glue (split (split (split (split (split (split (split (split (split (split (split (split (split (root ![0,2,4,3,1] 0) 2 5) 0 5) 1 5) 5 3) 0 3) 1 3) 3 4) 4 0) 2 3) 3 5) 5 4) 0 4) 1 4) 3 4 k4001 k4003 (by decide +kernel)
def w4005 : Proof := (.fork 1 3
(.fork 2 3
(.fork 0 3
(T 72531 42708)
(.fork 0 2
(T 71771 40625)
(G (-34405) 76734 54112 (-100) 100 (-100) (-100) 100 (-100) 100 100 100 100 (-100) (-100))))
(.fork 2 5
(.fork 0 3
(T 71583 38542)
(G (-58700) 38597 71166 (-100) 100 (-100) 100 (-100) (-100) (-100) (-100) 100 100 (-100) (-100)))
(G (-55798) 69094 45962 100 (-100) (-100) (-100) (-100) 100 (-100) (-100) 100 (-100) 100 (-100))))
(G (-32665) 72560 60565 (-80) (-80) 100 (-80) (-100) 80 100 (-100) (-100) 100 100 100))
theorem k4006 : Valid (split (split (split (split (split (split (split (split (split (split (split (split (split (root ![0,2,4,3,1] 0) 2 5) 0 5) 1 5) 5 3) 0 3) 1 3) 3 4) 4 0) 2 3) 3 5) 5 4) 0 4) 4 1) := sound (split (split (split (split (split (split (split (split (split (split (split (split (split (root ![0,2,4,3,1] 0) 2 5) 0 5) 1 5) 5 3) 0 3) 1 3) 3 4) 4 0) 2 3) 3 5) 5 4) 0 4) 4 1) w4005 (by decide +kernel)
theorem k4007 : Valid (split (split (split (split (split (split (split (split (split (split (split (split (root ![0,2,4,3,1] 0) 2 5) 0 5) 1 5) 5 3) 0 3) 1 3) 3 4) 4 0) 2 3) 3 5) 5 4) 0 4) := glue (split (split (split (split (split (split (split (split (split (split (split (split (root ![0,2,4,3,1] 0) 2 5) 0 5) 1 5) 5 3) 0 3) 1 3) 3 4) 4 0) 2 3) 3 5) 5 4) 0 4) 1 4 k4004 k4006 (by decide +kernel)
def w4008 : Proof := (.fork 0 2
(.fork 1 3
(.fork 0 3
(.fork 2 3
(.fork 3 4
(.fork 2 4
(G (-34407) 76308 54711 (-100) 100 (-100) (-100) 100 (-100) 100 100 100 100 (-100) (-100))
(T 70729 41667))
(T 71490 43750))
(.fork 2 5
(.fork 3 4
(G (-58049) 38451 71777 (-100) 100 (-100) 100 (-100) (-100) (-100) (-100) 100 100 (-100) (-100))
(T 70542 39583))
(G (-56075) 67977 47274 100 (-100) (-100) (-100) (-100) 100 (-100) (-100) 100 (-100) 100 (-100))))
(G (-32803) 72368 60719 (-80) (-80) 100 (-80) (-100) 80 100 (-100) (-100) 100 100 100))
(G (-32350) 72289 61056 (-80) (-80) 100 (-80) (-100) 80 100 (-100) (-100) 100 100 100))
(G (-31048) 84160 44193 (-100) (-100) 100 100 100 100 (-100) 100 (-100) 100 (-100) (-100)))
theorem k4009 : Valid (split (split (split (split (split (split (split (split (split (split (split (split (root ![0,2,4,3,1] 0) 2 5) 0 5) 1 5) 5 3) 0 3) 1 3) 3 4) 4 0) 2 3) 3 5) 5 4) 4 0) := sound (split (split (split (split (split (split (split (split (split (split (split (split (root ![0,2,4,3,1] 0) 2 5) 0 5) 1 5) 5 3) 0 3) 1 3) 3 4) 4 0) 2 3) 3 5) 5 4) 4 0) w4008 (by decide +kernel)
theorem k4010 : Valid (split (split (split (split (split (split (split (split (split (split (split (root ![0,2,4,3,1] 0) 2 5) 0 5) 1 5) 5 3) 0 3) 1 3) 3 4) 4 0) 2 3) 3 5) 5 4) := glue (split (split (split (split (split (split (split (split (split (split (split (root ![0,2,4,3,1] 0) 2 5) 0 5) 1 5) 5 3) 0 3) 1 3) 3 4) 4 0) 2 3) 3 5) 5 4) 0 4 k4007 k4009 (by decide +kernel)
theorem k4011 : Valid (split (split (split (split (split (split (split (split (split (split (root ![0,2,4,3,1] 0) 2 5) 0 5) 1 5) 5 3) 0 3) 1 3) 3 4) 4 0) 2 3) 3 5) := glue (split (split (split (split (split (split (split (split (split (split (root ![0,2,4,3,1] 0) 2 5) 0 5) 1 5) 5 3) 0 3) 1 3) 3 4) 4 0) 2 3) 3 5) 4 5 k3999 k4010 (by decide +kernel)
def w4012 : Proof := (.fork 2 3
(T 84083 43750)
(.fork 4 5
(.fork 2 5
(T 79729 43750)
(.fork 0 2
(.fork 1 2
(.fork 2 4
(T 78594 36458)
(G (-20180) 73987 64177 100 100 100 100 100 100 100 (-100) (-100) (-100) (-100) 100))
(T 80583 39583))
(T 79917 41667)))
(.fork 1 4
(.fork 2 4
(T 79437 35417)
(.fork 0 2
(T 78875 33333)
(T 79250 37500)))
(.fork 0 2
(.fork 1 2
(.fork 2 5
(T 79823 36458)
(G (-56334) 68816 45725 100 (-100) (-100) (-100) (-100) 100 (-100) (-100) 100 (-100) 100 (-100)))
(T 81812 39583))
(T 81146 41667)))))
theorem k4013 : Valid (split (split (split (split (split (split (split (split (split (split (split (split (root ![0,2,4,3,1] 0) 2 5) 0 5) 1 5) 5 3) 0 3) 1 3) 3 4) 4 0) 2 3) 5 3) 0 3) 1 3) := sound (split (split (split (split (split (split (split (split (split (split (split (split (root ![0,2,4,3,1] 0) 2 5) 0 5) 1 5) 5 3) 0 3) 1 3) 3 4) 4 0) 2 3) 5 3) 0 3) 1 3) w4012 (by decide +kernel)
def w4014 : Proof := (.fork 1 4
(.fork 4 5
(.fork 2 5
(T 77833 43750)
(.fork 0 2
(.fork 2 3
(T 78687 39583)
(.fork 2 4
(T 76698 36458)
(G (-27339) 81912 50428 100 100 100 100 100 100 (-100) (-100) 100 100 (-100) (-100))))
(T 78021 41667)))
(.fork 2 4
(T 78396 37500)
(.fork 0 2
(.fork 2 3
(T 78875 37500)
(T 76792 33333))
(T 78208 39583))))
(.fork 1 5
(.fork 2 5
(T 77646 45833)
(G (-57507) 68160 45245 100 (-100) (-100) (-100) (-100) 100 (-100) (-100) 100 (-100) 100 (-100)))
(G (-33032) 69005 64399 (-100) (-100) 100 (-100) (-100) 100 100 (-100) (-100) 100 100 100)))
theorem k4015 : Valid (split (split (split (split (split (split (split (split (split (split (split (split (root ![0,2,4,3,1] 0) 2 5) 0 5) 1 5) 5 3) 0 3) 1 3) 3 4) 4 0) 2 3) 5 3) 0 3) 3 1) := sound (split (split (split (split (split (split (split (split (split (split (split (split (root ![0,2,4,3,1] 0) 2 5) 0 5) 1 5) 5 3) 0 3) 1 3) 3 4) 4 0) 2 3) 5 3) 0 3) 3 1) w4014 (by decide +kernel)
theorem k4016 : Valid (split (split (split (split (split (split (split (split (split (split (split (root ![0,2,4,3,1] 0) 2 5) 0 5) 1 5) 5 3) 0 3) 1 3) 3 4) 4 0) 2 3) 5 3) 0 3) := glue (split (split (split (split (split (split (split (split (split (split (split (root ![0,2,4,3,1] 0) 2 5) 0 5) 1 5) 5 3) 0 3) 1 3) 3 4) 4 0) 2 3) 5 3) 0 3) 1 3 k4013 k4015 (by decide +kernel)
def w4017 : Proof := (.fork 2 5
(.fork 0 5
(T 74990 42708)
(.fork 0 2
(T 74229 40625)
(G (-59987) 72852 33077 100 (-100) (-100) (-100) 100 (-100) (-100) 100 (-100) (-100) (-100) 100)))
(.fork 2 3
(.fork 0 5
(T 75177 39583)
(.fork 3 4
(.fork 0 4
(T 74417 38542)
(.fork 0 2
(T 73562 38542)
(G (-59703) 73401 32371 100 (-100) (-100) (-100) 100 (-100) (-100) 100 (-100) (-100) (-100) 100)))
(.fork 0 2
(T 74604 40625)
(G (-60649) 72342 32990 100 (-100) (-100) (-100) 100 (-100) (-100) 100 (-100) (-100) (-100) 100))))
(.fork 0 2
(.fork 2 4
(T 74896 35417)
(T 74708 33333))
(.fork 0 5
(T 74042 36458)
(.fork 0 4
(T 73375 36458)
(G (-31700) 70744 63169 (-100) (-100) 100 (-100) (-100) 100 100 (-100) (-100) 100 100 100))))))
theorem k4018 : Valid (split (split (split (split (split (split (split (split (split (split (split (split (split (split (root ![0,2,4,3,1] 0) 2 5) 0 5) 1 5) 5 3) 0 3) 1 3) 3 4) 4 0) 2 3) 5 3) 3 0) 0 4) 1 4) 4 5) := sound (split (split (split (split (split (split (split (split (split (split (split (split (split (split (root ![0,2,4,3,1] 0) 2 5) 0 5) 1 5) 5 3) 0 3) 1 3) 3 4) 4 0) 2 3) 5 3) 3 0) 0 4) 1 4) 4 5) w4017 (by decide +kernel)
def w4019 : Proof := (.fork 2 4
(.fork 3 4
(.fork 0 4
(T 75740 32292)
(.fork 0 2
(T 74698 33333)
(G (-58447) 75623 29412 100 (-100) (-100) (-100) 100 (-100) (-100) 100 (-100) (-100) (-100) 100)))
(.fork 2 3
(G (-60104) 73595 31165 100 (-100) (-100) (-100) 100 (-100) (-100) 100 (-100) (-100) (-100) 100)
(.fork 0 2
(T 75552 34375)
(G (-59062) 74747 30406 100 (-100) (-100) (-100) 100 (-100) (-100) 100 (-100) (-100) (-100) 100))))
(.fork 2 3
(.fork 3 4
(.fork 0 4
(T 75365 34375)
(.fork 0 5
(T 74510 36458)
(G (-32187) 70883 62766 (-100) (-100) 100 (-100) (-100) 100 100 (-100) (-100) 100 100 100)))
(.fork 3 5
(.fork 0 5
(T 75458 38542)
(.fork 0 2
(T 74604 38542)
(G (-59878) 73495 31829 100 (-100) (-100) (-100) 100 (-100) (-100) 100 (-100) (-100) (-100) 100)))
(.fork 0 2
(T 75646 40625)
(G (-60818) 72445 32448 100 (-100) (-100) (-100) 100 (-100) (-100) 100 (-100) (-100) (-100) 100))))
(.fork 0 2
(T 74990 32292)
(.fork 0 4
(T 74323 33333)
(.fork 0 5
(T 73469 35417)
(G (-31485) 71115 62860 (-100) (-100) 100 (-100) (-100) 100 100 (-100) (-100) 100 100 100))))))
theorem k4020 : Valid (split (split (split (split (split (split (split (split (split (split (split (split (split (split (root ![0,2,4,3,1] 0) 2 5) 0 5) 1 5) 5 3) 0 3) 1 3) 3 4) 4 0) 2 3) 5 3) 3 0) 0 4) 1 4) 5 4) := sound (split (split (split (split (split (split (split (split (split (split (split (split (split (split (root ![0,2,4,3,1] 0) 2 5) 0 5) 1 5) 5 3) 0 3) 1 3) 3 4) 4 0) 2 3) 5 3) 3 0) 0 4) 1 4) 5 4) w4019 (by decide +kernel)
theorem k4021 : Valid (split (split (split (split (split (split (split (split (split (split (split (split (split (root ![0,2,4,3,1] 0) 2 5) 0 5) 1 5) 5 3) 0 3) 1 3) 3 4) 4 0) 2 3) 5 3) 3 0) 0 4) 1 4) := glue (split (split (split (split (split (split (split (split (split (split (split (split (split (root ![0,2,4,3,1] 0) 2 5) 0 5) 1 5) 5 3) 0 3) 1 3) 3 4) 4 0) 2 3) 5 3) 3 0) 0 4) 1 4) 4 5 k4018 k4020 (by decide +kernel)
def w4022 : Proof := (.fork 1 5
(.fork 2 5
(.fork 0 5
(T 74802 44792)
(G (-33534) 68828 64329 (-100) (-100) 100 (-100) (-100) 100 100 (-100) (-100) 100 100 100))
(G (-57037) 68696 45029 100 (-100) (-100) (-100) (-100) 100 (-100) (-100) 100 (-100) 100 (-100)))
(G (-57827) 69010 43517 100 (-100) (-100) (-100) (-100) 100 (-100) (-100) 100 (-100) 100 (-100)))
theorem k4023 : Valid (split (split (split (split (split (split (split (split (split (split (split (split (split (root ![0,2,4,3,1] 0) 2 5) 0 5) 1 5) 5 3) 0 3) 1 3) 3 4) 4 0) 2 3) 5 3) 3 0) 0 4) 4 1) := sound (split (split (split (split (split (split (split (split (split (split (split (split (split (root ![0,2,4,3,1] 0) 2 5) 0 5) 1 5) 5 3) 0 3) 1 3) 3 4) 4 0) 2 3) 5 3) 3 0) 0 4) 4 1) w4022 (by decide +kernel)
theorem k4024 : Valid (split (split (split (split (split (split (split (split (split (split (split (split (root ![0,2,4,3,1] 0) 2 5) 0 5) 1 5) 5 3) 0 3) 1 3) 3 4) 4 0) 2 3) 5 3) 3 0) 0 4) := glue (split (split (split (split (split (split (split (split (split (split (split (split (root ![0,2,4,3,1] 0) 2 5) 0 5) 1 5) 5 3) 0 3) 1 3) 3 4) 4 0) 2 3) 5 3) 3 0) 0 4) 1 4 k4021 k4023 (by decide +kernel)
def w4025 : Proof := (.fork 0 2
(.fork 1 5
(.fork 0 5
(.fork 2 5
(.fork 4 5
(T 73760 45833)
(G (-33913) 68258 64736 (-100) (-100) 100 (-100) (-100) 100 100 (-100) (-100) 100 100 100))
(G (-57307) 67601 46325 100 (-100) (-100) (-100) (-100) 100 (-100) (-100) 100 (-100) 100 (-100)))
(G (-57918) 67640 45502 100 (-100) (-100) (-100) (-100) 100 (-100) (-100) 100 (-100) 100 (-100)))
(G (-31580) 69116 65005 (-100) (-100) 100 (-100) (-100) 100 100 (-100) (-100) 100 100 100))
(G (-33469) 83320 44018 (-100) (-100) 100 100 100 100 (-100) 100 (-100) 100 (-100) (-100)))
theorem k4026 : Valid (split (split (split (split (split (split (split (split (split (split (split (split (root ![0,2,4,3,1] 0) 2 5) 0 5) 1 5) 5 3) 0 3) 1 3) 3 4) 4 0) 2 3) 5 3) 3 0) 4 0) := sound (split (split (split (split (split (split (split (split (split (split (split (split (root ![0,2,4,3,1] 0) 2 5) 0 5) 1 5) 5 3) 0 3) 1 3) 3 4) 4 0) 2 3) 5 3) 3 0) 4 0) w4025 (by decide +kernel)
theorem k4027 : Valid (split (split (split (split (split (split (split (split (split (split (split (root ![0,2,4,3,1] 0) 2 5) 0 5) 1 5) 5 3) 0 3) 1 3) 3 4) 4 0) 2 3) 5 3) 3 0) := glue (split (split (split (split (split (split (split (split (split (split (split (root ![0,2,4,3,1] 0) 2 5) 0 5) 1 5) 5 3) 0 3) 1 3) 3 4) 4 0) 2 3) 5 3) 3 0) 0 4 k4024 k4026 (by decide +kernel)
theorem k4028 : Valid (split (split (split (split (split (split (split (split (split (split (root ![0,2,4,3,1] 0) 2 5) 0 5) 1 5) 5 3) 0 3) 1 3) 3 4) 4 0) 2 3) 5 3) := glue (split (split (split (split (split (split (split (split (split (split (root ![0,2,4,3,1] 0) 2 5) 0 5) 1 5) 5 3) 0 3) 1 3) 3 4) 4 0) 2 3) 5 3) 0 3 k4016 k4027 (by decide +kernel)
theorem k4029 : Valid (split (split (split (split (split (split (split (split (split (root ![0,2,4,3,1] 0) 2 5) 0 5) 1 5) 5 3) 0 3) 1 3) 3 4) 4 0) 2 3) := glue (split (split (split (split (split (split (split (split (split (root ![0,2,4,3,1] 0) 2 5) 0 5) 1 5) 5 3) 0 3) 1 3) 3 4) 4 0) 2 3) 3 5 k4011 k4028 (by decide +kernel)
def w4030 : Proof := (G (-30391) 72296 62046 (-80) (-80) 100 (-80) (-100) 80 100 (-100) (-100) 100 100 100)
theorem k4031 : Valid (split (split (split (split (split (split (split (split (split (split (split (root ![0,2,4,3,1] 0) 2 5) 0 5) 1 5) 5 3) 0 3) 1 3) 3 4) 4 0) 3 2) 2 4) 4 5) := sound (split (split (split (split (split (split (split (split (split (split (split (root ![0,2,4,3,1] 0) 2 5) 0 5) 1 5) 5 3) 0 3) 1 3) 3 4) 4 0) 3 2) 2 4) 4 5) w4030 (by decide +kernel)
def w4032 : Proof := (.fork 3 4
(.fork 4 5
(.fork 2 5
(.fork 0 5
(T 69682 32813)
(.fork 0 3
(T 70911 31771)
(G (-57239) 75825 31213 100 (-100) (-100) (-100) 100 (-100) (-100) 100 (-100) (-100) (-100) 100)))
(.fork 0 2
(T 71385 28125)
(.fork 0 3
(T 71479 30208)
(G (-57113) 76263 30366 100 (-100) (-100) (-100) 100 (-100) (-100) 100 (-100) (-100) (-100) 100))))
(.fork 0 4
(T 73656 28125)
(.fork 0 2
(T 72141 28646)
(.fork 0 3
(T 72234 30729)
(G (-57516) 76370 29317 100 (-100) (-100) (-100) 100 (-100) (-100) 100 (-100) (-100) (-100) 100)))))
(.fork 3 5
(.fork 2 5
(.fork 0 5
(T 69495 32813)
(.fork 0 4
(T 70724 31771)
(G (-42565) 90193 7305 100 86 86 100 (-100) (-100) (-60) (-100) 60 (-100) (-100) 100)))
(.fork 0 2
(T 71198 28125)
(.fork 0 4
(T 71292 30208)
(.fork 0 3
(T 69870 31771)
(G (-57709) 75451 31255 100 (-100) (-100) (-100) 100 (-100) (-100) 100 (-100) (-100) (-100) 100)))))
(G (-54163) 71249 44609 100 (-100) (-100) (-100) (-100) 100 (-100) (-100) 100 (-100) 100 (-100))))
theorem k4033 : Valid (split (split (split (split (split (split (split (split (split (split (split (split (split (split (root ![0,2,4,3,1] 0) 2 5) 0 5) 1 5) 5 3) 0 3) 1 3) 3 4) 4 0) 3 2) 2 4) 5 4) 0 4) 1 4) 2 4) := sound (split (split (split (split (split (split (split (split (split (split (split (split (split (split (root ![0,2,4,3,1] 0) 2 5) 0 5) 1 5) 5 3) 0 3) 1 3) 3 4) 4 0) 3 2) 2 4) 5 4) 0 4) 1 4) 2 4) w4032 (by decide +kernel)
def w4034 : Proof := (.fork 2 5
(.fork 3 5
(.fork 4 5
(.fork 0 5
(T 67411 32813)
(.fork 0 2
(T 67599 31771)
(.fork 0 3
(T 68260 33333)
(G (-57618) 74909 32691 100 (-100) (-100) (-100) 100 (-100) (-100) 100 (-100) (-100) (-100) 100))))
(.fork 0 4
(T 69115 28125)
(.fork 0 2
(T 68167 30208)
(.fork 0 3
(T 68828 31771)
(G (-57512) 75368 31813 100 (-100) (-100) (-100) 100 (-100) (-100) 100 (-100) (-100) (-100) 100)))))
(G (-53800) 71138 45222 100 (-100) (-100) (-100) (-100) 100 (-100) (-100) 100 (-100) 100 (-100)))
(G (-53340) 71814 44693 100 (-100) (-100) (-100) (-100) 100 (-100) (-100) 100 (-100) 100 (-100)))
theorem k4035 : Valid (split (split (split (split (split (split (split (split (split (split (split (split (split (split (root ![0,2,4,3,1] 0) 2 5) 0 5) 1 5) 5 3) 0 3) 1 3) 3 4) 4 0) 3 2) 2 4) 5 4) 0 4) 1 4) 4 2) := sound (split (split (split (split (split (split (split (split (split (split (split (split (split (split (root ![0,2,4,3,1] 0) 2 5) 0 5) 1 5) 5 3) 0 3) 1 3) 3 4) 4 0) 3 2) 2 4) 5 4) 0 4) 1 4) 4 2) w4034 (by decide +kernel)
theorem k4036 : Valid (split (split (split (split (split (split (split (split (split (split (split (split (split (root ![0,2,4,3,1] 0) 2 5) 0 5) 1 5) 5 3) 0 3) 1 3) 3 4) 4 0) 3 2) 2 4) 5 4) 0 4) 1 4) := glue (split (split (split (split (split (split (split (split (split (split (split (split (split (root ![0,2,4,3,1] 0) 2 5) 0 5) 1 5) 5 3) 0 3) 1 3) 3 4) 4 0) 3 2) 2 4) 5 4) 0 4) 1 4) 2 4 k4033 k4035 (by decide +kernel)
def w4037 : Proof := (.fork 1 2
(.fork 2 5
(.fork 3 5
(G (-58065) 39629 71120 (-100) 100 (-100) 100 (-100) (-100) (-100) (-100) 100 100 (-100) (-100))
(G (-54641) 70563 45113 100 (-100) (-100) (-100) (-100) 100 (-100) (-100) 100 (-100) 100 (-100)))
(G (-54186) 71252 44575 100 (-100) (-100) (-100) (-100) 100 (-100) (-100) 100 (-100) 100 (-100)))
(G (-31335) 73492 60141 (-80) (-80) 100 (-80) (-100) 80 100 (-100) (-100) 100 100 100))
theorem k4038 : Valid (split (split (split (split (split (split (split (split (split (split (split (split (split (root ![0,2,4,3,1] 0) 2 5) 0 5) 1 5) 5 3) 0 3) 1 3) 3 4) 4 0) 3 2) 2 4) 5 4) 0 4) 4 1) := sound (split (split (split (split (split (split (split (split (split (split (split (split (split (root ![0,2,4,3,1] 0) 2 5) 0 5) 1 5) 5 3) 0 3) 1 3) 3 4) 4 0) 3 2) 2 4) 5 4) 0 4) 4 1) w4037 (by decide +kernel)
theorem k4039 : Valid (split (split (split (split (split (split (split (split (split (split (split (split (root ![0,2,4,3,1] 0) 2 5) 0 5) 1 5) 5 3) 0 3) 1 3) 3 4) 4 0) 3 2) 2 4) 5 4) 0 4) := glue (split (split (split (split (split (split (split (split (split (split (split (split (root ![0,2,4,3,1] 0) 2 5) 0 5) 1 5) 5 3) 0 3) 1 3) 3 4) 4 0) 3 2) 2 4) 5 4) 0 4) 1 4 k4036 k4038 (by decide +kernel)
def w4040 : Proof := (.fork 0 2
(.fork 1 2
(.fork 2 5
(.fork 3 5
(G (-57195) 39052 72136 (-100) 100 (-100) 100 (-100) (-100) (-100) (-100) 100 100 (-100) (-100))
(G (-28620) 80693 51668 100 100 100 100 100 100 (-100) 100 (-100) 100 (-100) (-100)))
(G (-27886) 81027 51546 100 100 100 100 100 100 (-100) 100 (-100) 100 (-100) (-100)))
(.fork 1 5
(.fork 3 5
(G (-57028) 37722 72971 (-100) 100 (-100) 100 (-100) (-100) (-100) (-100) 100 100 (-100) (-100))
(G (-55692) 69683 45196 100 (-100) (-100) (-100) (-100) 100 (-100) (-100) 100 (-100) 100 (-100)))
(G (-56896) 69598 43806 100 (-100) (-100) (-100) (-100) 100 (-100) (-100) 100 (-100) 100 (-100))))
(G (-31146) 72325 61636 (-80) (-80) 100 (-80) (-100) 80 100 (-100) (-100) 100 100 100))
theorem k4041 : Valid (split (split (split (split (split (split (split (split (split (split (split (split (root ![0,2,4,3,1] 0) 2 5) 0 5) 1 5) 5 3) 0 3) 1 3) 3 4) 4 0) 3 2) 2 4) 5 4) 4 0) := sound (split (split (split (split (split (split (split (split (split (split (split (split (root ![0,2,4,3,1] 0) 2 5) 0 5) 1 5) 5 3) 0 3) 1 3) 3 4) 4 0) 3 2) 2 4) 5 4) 4 0) w4040 (by decide +kernel)
theorem k4042 : Valid (split (split (split (split (split (split (split (split (split (split (split (root ![0,2,4,3,1] 0) 2 5) 0 5) 1 5) 5 3) 0 3) 1 3) 3 4) 4 0) 3 2) 2 4) 5 4) := glue (split (split (split (split (split (split (split (split (split (split (split (root ![0,2,4,3,1] 0) 2 5) 0 5) 1 5) 5 3) 0 3) 1 3) 3 4) 4 0) 3 2) 2 4) 5 4) 0 4 k4039 k4041 (by decide +kernel)
theorem k4043 : Valid (split (split (split (split (split (split (split (split (split (split (root ![0,2,4,3,1] 0) 2 5) 0 5) 1 5) 5 3) 0 3) 1 3) 3 4) 4 0) 3 2) 2 4) := glue (split (split (split (split (split (split (split (split (split (split (root ![0,2,4,3,1] 0) 2 5) 0 5) 1 5) 5 3) 0 3) 1 3) 3 4) 4 0) 3 2) 2 4) 4 5 k4031 k4042 (by decide +kernel)
def w4044 : Proof := (G (-15130) 82262 54810 (-100) 100 (-100) 100 100 100 (-100) (-100) 100 100 (-100) (-100))
theorem k4045 : Valid (split (split (split (split (split (split (split (split (split (split (root ![0,2,4,3,1] 0) 2 5) 0 5) 1 5) 5 3) 0 3) 1 3) 3 4) 4 0) 3 2) 4 2) := sound (split (split (split (split (split (split (split (split (split (split (root ![0,2,4,3,1] 0) 2 5) 0 5) 1 5) 5 3) 0 3) 1 3) 3 4) 4 0) 3 2) 4 2) w4044 (by decide +kernel)
theorem k4046 : Valid (split (split (split (split (split (split (split (split (split (root ![0,2,4,3,1] 0) 2 5) 0 5) 1 5) 5 3) 0 3) 1 3) 3 4) 4 0) 3 2) := glue (split (split (split (split (split (split (split (split (split (root ![0,2,4,3,1] 0) 2 5) 0 5) 1 5) 5 3) 0 3) 1 3) 3 4) 4 0) 3 2) 2 4 k4043 k4045 (by decide +kernel)
theorem k4047 : Valid (split (split (split (split (split (split (split (split (root ![0,2,4,3,1] 0) 2 5) 0 5) 1 5) 5 3) 0 3) 1 3) 3 4) 4 0) := glue (split (split (split (split (split (split (split (split (root ![0,2,4,3,1] 0) 2 5) 0 5) 1 5) 5 3) 0 3) 1 3) 3 4) 4 0) 2 3 k4029 k4046 (by decide +kernel)
theorem k4048 : Valid (split (split (split (split (split (split (split (root ![0,2,4,3,1] 0) 2 5) 0 5) 1 5) 5 3) 0 3) 1 3) 3 4) := glue (split (split (split (split (split (split (split (root ![0,2,4,3,1] 0) 2 5) 0 5) 1 5) 5 3) 0 3) 1 3) 3 4) 0 4 k3997 k4047 (by decide +kernel)
def w4049 : Proof := (.fork 4 5
(G (-36598) 76251 53351 (-100) (-100) 100 (-100) 80 (-80) (-80) 80 (-100) 100 (-100) (-100))
(.fork 0 4
(.fork 1 4
(.fork 2 4
(T 83708 54167)
(.fork 2 5
(T 79542 54167)
(G (-42515) 71464 55547 (-100) (-100) 100 (-100) 0 0 100 100 100 100 0 0)))
(G (-41849) 69092 58949 (-100) (-100) 100 (-60) (-100) 60 (-86) 86 (-100) 100 (-100) (-100)))
(G (-40534) 68476 60564 (-100) (-100) 100 (-60) (-100) 60 (-86) 86 (-100) 100 (-100) (-100))))
theorem k4050 : Valid (split (split (split (split (split (split (split (split (split (root ![0,2,4,3,1] 0) 2 5) 0 5) 1 5) 5 3) 0 3) 1 3) 4 3) 2 3) 3 5) := sound (split (split (split (split (split (split (split (split (split (root ![0,2,4,3,1] 0) 2 5) 0 5) 1 5) 5 3) 0 3) 1 3) 4 3) 2 3) 3 5) w4049 (by decide +kernel)
def w4051 : Proof := (.fork 1 3
(.fork 3 4
(.fork 0 4
(.fork 1 4
(.fork 2 4
(T 90813 62500)
(.fork 2 3
(T 88729 64583)
(G (-44770) 62450 63998 (-100) (-100) 100 (-100) 80 (-80) 100 (-30) (-30) 100 100 100)))
(.fork 2 3
(T 88729 68750)
(G (-41845) 60637 67617 (-100) (-100) 100 (-60) (-60) 100 100 (-86) (-86) 100 100 100)))
(.fork 2 3
(T 85979 70833)
(G (-41961) 59436 68605 (-100) (-100) 100 (-60) (-60) 100 100 (-86) (-86) 100 100 100)))
(.fork 2 3
(T 87875 79167)
(.fork 2 4
(T 85792 72917)
(G (-35955) 75818 54395 (-100) 100 (-100) 100 100 100 (-100) (-100) 100 100 (-100) (-100)))))
(.fork 1 4
(.fork 0 4
(.fork 2 4
(.fork 3 4
(T 88729 58333)
(.fork 1 5
(G (-41860) 61181 67117 (-100) (-100) 100 (-60) (-60) 100 100 (-86) (-86) 100 100 100)
(G (-40196) 63831 65650 (-100) (-100) 100 (-100) (-100) 100 100 (-100) (-100) 100 100 100)))
(.fork 1 5
(.fork 0 2
(G (-33143) 77887 53246 (-100) 100 (-100) 100 100 100 (-100) (-100) 100 100 (-100) (-100))
(G (-41413) 61116 67452 (-100) (-100) 100 (-60) (-60) 100 100 (-86) (-86) 100 100 100))
(G (-38724) 64179 66192 (-100) (-100) 100 (-100) (-100) 100 100 (-100) (-100) 100 100 100)))
(G (-41272) 60294 68273 (-100) (-100) 100 (-60) (-60) 100 100 (-86) (-86) 100 100 100))
(G (-38521) 72628 56932 100 100 100 (-100) 100 (-100) (-100) (-100) 100 100 (-100) (-100))))
theorem k4052 : Valid (split (split (split (split (split (split (split (split (split (split (root ![0,2,4,3,1] 0) 2 5) 0 5) 1 5) 5 3) 0 3) 1 3) 4 3) 2 3) 5 3) 0 3) := sound (split (split (split (split (split (split (split (split (split (split (root ![0,2,4,3,1] 0) 2 5) 0 5) 1 5) 5 3) 0 3) 1 3) 4 3) 2 3) 5 3) 0 3) w4051 (by decide +kernel)
def w4053 : Proof := (.fork 0 4
(.fork 1 4
(.fork 3 4
(.fork 2 4
(T 85979 56250)
(.fork 1 5
(.fork 2 3
(T 81906 59375)
(G (-43327) 70485 56166 (-100) (-100) 100 (-100) 0 0 100 100 100 100 0 0))
(G (-37998) 65515 65299 (-100) (-100) 100 (-100) (-100) 100 100 (-100) (-100) 100 100 100)))
(.fork 1 3
(G (-40786) 60793 68123 (-100) (-100) 100 (-60) (-60) 100 100 (-86) (-86) 100 100 100)
(G (-44639) 62685 63859 (-100) (-100) 100 (-100) 80 (-80) 100 (-30) (-30) 100 100 100)))
(G (-42755) 68184 59354 (-100) (-100) 100 (-60) (-100) 60 (-86) 86 (-100) 100 (-100) (-100)))
(G (-41461) 67541 60985 (-100) (-100) 100 (-60) (-100) 60 (-86) 86 (-100) 100 (-100) (-100)))
theorem k4054 : Valid (split (split (split (split (split (split (split (split (split (split (root ![0,2,4,3,1] 0) 2 5) 0 5) 1 5) 5 3) 0 3) 1 3) 4 3) 2 3) 5 3) 3 0) := sound (split (split (split (split (split (split (split (split (split (split (root ![0,2,4,3,1] 0) 2 5) 0 5) 1 5) 5 3) 0 3) 1 3) 4 3) 2 3) 5 3) 3 0) w4053 (by decide +kernel)
theorem k4055 : Valid (split (split (split (split (split (split (split (split (split (root ![0,2,4,3,1] 0) 2 5) 0 5) 1 5) 5 3) 0 3) 1 3) 4 3) 2 3) 5 3) := glue (split (split (split (split (split (split (split (split (split (root ![0,2,4,3,1] 0) 2 5) 0 5) 1 5) 5 3) 0 3) 1 3) 4 3) 2 3) 5 3) 0 3 k4052 k4054 (by decide +kernel)
theorem k4056 : Valid (split (split (split (split (split (split (split (split (root ![0,2,4,3,1] 0) 2 5) 0 5) 1 5) 5 3) 0 3) 1 3) 4 3) 2 3) := glue (split (split (split (split (split (split (split (split (root ![0,2,4,3,1] 0) 2 5) 0 5) 1 5) 5 3) 0 3) 1 3) 4 3) 2 3) 3 5 k4050 k4055 (by decide +kernel)
def w4057 : Proof := (.fork 3 5
(.fork 0 5
(G (-32739) 90634 26714 (-86) (-86) 100 100 (-100) (-100) 100 (-60) (-60) 100 100 100)
(.fork 0 2
(.fork 1 4
(.fork 2 5
(G (-29760) 83590 46121 (-100) (-100) 100 100 100 100 (-100) 100 (-100) 100 (-100) (-100))
(.fork 2 3
(G (-34864) 78460 51270 (-100) (-100) 100 (-100) 100 (-100) (-100) 100 (-100) 100 (-100) (-100))
(.fork 0 4
(.fork 2 4
(T 71208 42708)
(G (-26563) 80204 53496 100 100 100 100 100 100 (-100) (-100) 100 100 (-100) (-100)))
(G (-26022) 79780 54388 100 100 100 100 100 100 (-100) (-100) 100 100 (-100) (-100)))))
(G (-26095) 78309 56451 100 100 100 100 100 100 (-100) (-100) 100 100 (-100) (-100)))
(G (-31393) 82865 46346 (-100) (-100) 100 100 100 100 (-100) 100 (-100) 100 (-100) (-100))))
(.fork 0 2
(.fork 1 4
(.fork 3 4
(.fork 2 5
(G (-35302) 78141 51457 (-100) (-100) 100 (-100) 100 (-100) (-100) 100 (-100) 100 (-100) (-100))
(.fork 0 4
(.fork 2 4
(T 73104 44792)
(G (-27537) 80040 53248 100 100 100 100 100 100 (-100) (-100) 100 100 (-100) (-100)))
(G (-27005) 79623 54138 100 100 100 100 100 100 (-100) (-100) 100 100 (-100) (-100))))
(G (-27260) 78503 55625 100 100 100 100 100 100 (-100) (-100) 100 100 (-100) (-100)))
(G (-26813) 78383 56010 100 100 100 100 100 100 (-100) (-100) 100 100 (-100) (-100)))
(G (-37026) 77729 50865 (-100) (-100) 100 (-100) 80 (-80) (-80) 80 (-100) 100 (-100) (-100))))
theorem k4058 : Valid (split (split (split (split (split (split (split (split (split (split (root ![0,2,4,3,1] 0) 2 5) 0 5) 1 5) 5 3) 0 3) 1 3) 4 3) 3 2) 2 4) 4 5) := sound (split (split (split (split (split (split (split (split (split (split (root ![0,2,4,3,1] 0) 2 5) 0 5) 1 5) 5 3) 0 3) 1 3) 4 3) 3 2) 2 4) 4 5) w4057 (by decide +kernel)
def w4059 : Proof := (.fork 0 4
(.fork 1 4
(.fork 3 4
(.fork 2 4
(T 85792 47917)
(.fork 2 5
(T 81625 45833)
(G (-58332) 66732 46305 100 (-100) (-100) (-100) (-100) 100 (-100) (-100) 100 (-100) 100 (-100))))
(.fork 3 5
(.fork 2 5
(T 79542 47917)
(G (-58875) 65671 47128 100 (-100) (-100) (-100) (-100) 100 (-100) (-100) 100 (-100) 100 (-100)))
(G (-35022) 67971 64447 (-100) (-100) 100 (-100) (-100) 100 100 (-100) (-100) 100 100 100)))
(.fork 1 5
(.fork 3 5
(.fork 2 5
(T 77458 47917)
(G (-58282) 66314 46965 100 (-100) (-100) (-100) (-100) 100 (-100) (-100) 100 (-100) 100 (-100)))
(G (-34254) 67879 64955 (-100) (-100) 100 (-100) (-100) 100 100 (-100) (-100) 100 100 100))
(G (-33347) 68087 65208 (-100) (-100) 100 (-100) (-100) 100 100 (-100) (-100) 100 100 100)))
(.fork 0 2
(.fork 1 5
(.fork 3 5
(.fork 0 5
(.fork 2 5
(T 74521 46875)
(G (-57920) 65940 47929 100 (-100) (-100) (-100) (-100) 100 (-100) (-100) 100 (-100) 100 (-100)))
(G (-58543) 65953 47147 100 (-100) (-100) (-100) (-100) 100 (-100) (-100) 100 (-100) 100 (-100)))
(G (-32875) 68197 65334 (-100) (-100) 100 (-100) (-100) 100 100 (-100) (-100) 100 100 100))
(G (-31984) 68391 65572 (-100) (-100) 100 (-100) (-100) 100 100 (-100) (-100) 100 100 100))
(.fork 0 5
(G (-39818) 69604 59748 (-100) (-100) 100 (-60) (-100) 60 (-86) 86 (-100) 100 (-100) (-100))
(G (-32133) 66507 67411 (-100) (-100) 100 (-100) (-100) 100 100 (-100) (-100) 100 100 100))))
theorem k4060 : Valid (split (split (split (split (split (split (split (split (split (split (root ![0,2,4,3,1] 0) 2 5) 0 5) 1 5) 5 3) 0 3) 1 3) 4 3) 3 2) 2 4) 5 4) := sound (split (split (split (split (split (split (split (split (split (split (root ![0,2,4,3,1] 0) 2 5) 0 5) 1 5) 5 3) 0 3) 1 3) 4 3) 3 2) 2 4) 5 4) w4059 (by decide +kernel)
theorem k4061 : Valid (split (split (split (split (split (split (split (split (split (root ![0,2,4,3,1] 0) 2 5) 0 5) 1 5) 5 3) 0 3) 1 3) 4 3) 3 2) 2 4) := glue (split (split (split (split (split (split (split (split (split (root ![0,2,4,3,1] 0) 2 5) 0 5) 1 5) 5 3) 0 3) 1 3) 4 3) 3 2) 2 4) 4 5 k4058 k4060 (by decide +kernel)
def w4062 : Proof := (G (-17191) 80860 56268 (-100) 100 (-100) 100 100 100 (-100) (-100) 100 100 (-100) (-100))
theorem k4063 : Valid (split (split (split (split (split (split (split (split (split (root ![0,2,4,3,1] 0) 2 5) 0 5) 1 5) 5 3) 0 3) 1 3) 4 3) 3 2) 4 2) := sound (split (split (split (split (split (split (split (split (split (root ![0,2,4,3,1] 0) 2 5) 0 5) 1 5) 5 3) 0 3) 1 3) 4 3) 3 2) 4 2) w4062 (by decide +kernel)
theorem k4064 : Valid (split (split (split (split (split (split (split (split (root ![0,2,4,3,1] 0) 2 5) 0 5) 1 5) 5 3) 0 3) 1 3) 4 3) 3 2) := glue (split (split (split (split (split (split (split (split (root ![0,2,4,3,1] 0) 2 5) 0 5) 1 5) 5 3) 0 3) 1 3) 4 3) 3 2) 2 4 k4061 k4063 (by decide +kernel)
theorem k4065 : Valid (split (split (split (split (split (split (split (root ![0,2,4,3,1] 0) 2 5) 0 5) 1 5) 5 3) 0 3) 1 3) 4 3) := glue (split (split (split (split (split (split (split (root ![0,2,4,3,1] 0) 2 5) 0 5) 1 5) 5 3) 0 3) 1 3) 4 3) 2 3 k4056 k4064 (by decide +kernel)
theorem k4066 : Valid (split (split (split (split (split (split (root ![0,2,4,3,1] 0) 2 5) 0 5) 1 5) 5 3) 0 3) 1 3) := glue (split (split (split (split (split (split (root ![0,2,4,3,1] 0) 2 5) 0 5) 1 5) 5 3) 0 3) 1 3) 3 4 k4048 k4065 (by decide +kernel)
def w4067 : Proof := (.fork 3 4
(T 77458 16667)
(.fork 1 5
(.fork 2 3
(.fork 4 5
(.fork 0 5
(G (-51560) 40118 75711 (-100) 100 (-100) 100 (-100) (-100) (-100) (-100) 100 100 (-100) (-100))
(.fork 0 3
(G (-1521) 98696 16026 (-100) 100 (-100) 100 (-100) (-100) (-100) (-100) 100 100 100 100)
(T 70542 31250)))
(G (-28078) 73959 61169 (-100) (-100) 100 (-100) (-100) 100 100 (-100) (-100) (-100) 100 (-100)))
(T 71208 25000))
(.fork 2 3
(.fork 1 3
(.fork 0 3
(G (-2156) 99225 12235 (-100) 100 (-100) 100 (-100) (-100) (-100) (-100) 100 100 100 100)
(T 75562 27083))
(T 75375 20833))
(T 75375 16667))))
theorem k4068 : Valid (split (split (split (split (split (split (split (split (split (root ![0,2,4,3,1] 0) 2 5) 0 5) 1 5) 5 3) 0 3) 3 1) 1 4) 0 4) 2 4) := sound (split (split (split (split (split (split (split (split (split (root ![0,2,4,3,1] 0) 2 5) 0 5) 1 5) 5 3) 0 3) 3 1) 1 4) 0 4) 2 4) w4067 (by decide +kernel)
def w4069 : Proof := (.fork 0 2
(G (-30060) 79395 52848 (-100) 100 (-100) (-100) (-66) 66 (-66) (-100) 66 100 (-100) (-100))
(.fork 3 4
(.fork 4 5
(.fork 0 5
(G (-50885) 43622 74215 (-100) 100 (-100) 100 (-100) (-100) (-100) (-100) 100 100 (-100) (-100))
(.fork 0 2
(.fork 2 5
(T 66281 26042)
(G (-28771) 76331 57843 (-100) (-100) 100 (-100) (-100) 100 100 100 100 100 (-100) (-100)))
(T 68552 26042)))
(.fork 1 4
(.fork 0 2
(G (-21568) 84903 48231 100 100 100 100 100 100 (-100) (-100) 100 100 (-100) (-100))
(T 71490 17708))
(.fork 0 2
(G (-28483) 76707 57487 (-100) (-100) 100 (-100) (-100) 100 100 100 100 100 (-100) (-100))
(T 69406 21875))))
(.fork 0 5
(G (-52446) 40225 75043 (-100) 100 (-100) 100 (-100) (-100) (-100) (-100) 100 100 (-100) (-100))
(.fork 0 3
(G (-56740) 40013 71969 (-100) 100 (-100) 100 (-100) (-100) (-100) (-100) 100 100 (-100) (-100))
(.fork 0 2
(.fork 2 5
(T 68552 28125)
(G (-50829) 73479 44914 100 (-100) (-100) (-100) (-100) 100 (-100) (-100) 100 (-100) 100 (-100)))
(T 70823 28125))))))
theorem k4070 : Valid (split (split (split (split (split (split (split (split (split (split (root ![0,2,4,3,1] 0) 2 5) 0 5) 1 5) 5 3) 0 3) 3 1) 1 4) 0 4) 4 2) 1 5) := sound (split (split (split (split (split (split (split (split (split (split (root ![0,2,4,3,1] 0) 2 5) 0 5) 1 5) 5 3) 0 3) 3 1) 1 4) 0 4) 4 2) 1 5) w4069 (by decide +kernel)
def w4071 : Proof := (.fork 0 2
(G (-24495) 85805 45139 (-100) (-100) 100 (-100) 20 (-20) 100 20 20 100 (-100) (-100))
(.fork 3 4
(.fork 1 2
(.fork 4 5
(.fork 0 2
(G (-47677) 75596 44856 100 (-100) (-100) (-100) (-100) 100 (-100) (-100) 100 (-100) 100 (-100))
(T 70542 18750))
(.fork 0 2
(G (-21043) 85651 47129 100 100 100 100 100 100 (-100) (-100) 100 100 (-100) (-100))
(.fork 3 4
(T 72625 12500)
(T 72625 16667))))
(.fork 1 3
(.fork 4 5
(T 71302 17708)
(.fork 3 4
(T 73385 11458)
(.fork 0 2
(G (-47132) 77070 42880 100 (-100) (-100) (-100) (-100) 100 (-100) (-100) 100 (-100) 100 (-100))
(T 74047 17188))))
(T 72344 11458)))
(.fork 1 3
(.fork 0 3
(G (-20103) 85365 48048 (-100) 100 (-100) 100 100 100 (-100) (-100) 100 100 (-100) (-100))
(.fork 0 2
(G (-50649) 74661 43132 100 (-100) (-100) (-100) (-100) 100 (-100) (-100) 100 (-100) 100 (-100))
(T 72719 26042)))
(.fork 1 2
(.fork 0 2
(G (-48591) 75966 43223 100 (-100) (-100) (-100) (-100) 100 (-100) (-100) 100 (-100) 100 (-100))
(T 71583 20833))
(T 72344 17708)))))
theorem k4072 : Valid (split (split (split (split (split (split (split (split (split (split (root ![0,2,4,3,1] 0) 2 5) 0 5) 1 5) 5 3) 0 3) 3 1) 1 4) 0 4) 4 2) 5 1) := sound (split (split (split (split (split (split (split (split (split (split (root ![0,2,4,3,1] 0) 2 5) 0 5) 1 5) 5 3) 0 3) 3 1) 1 4) 0 4) 4 2) 5 1) w4071 (by decide +kernel)
theorem k4073 : Valid (split (split (split (split (split (split (split (split (split (root ![0,2,4,3,1] 0) 2 5) 0 5) 1 5) 5 3) 0 3) 3 1) 1 4) 0 4) 4 2) := glue (split (split (split (split (split (split (split (split (split (root ![0,2,4,3,1] 0) 2 5) 0 5) 1 5) 5 3) 0 3) 3 1) 1 4) 0 4) 4 2) 1 5 k4070 k4072 (by decide +kernel)
theorem k4074 : Valid (split (split (split (split (split (split (split (split (root ![0,2,4,3,1] 0) 2 5) 0 5) 1 5) 5 3) 0 3) 3 1) 1 4) 0 4) := glue (split (split (split (split (split (split (split (split (root ![0,2,4,3,1] 0) 2 5) 0 5) 1 5) 5 3) 0 3) 3 1) 1 4) 0 4) 2 4 k4068 k4073 (by decide +kernel)
def w4075 : Proof := (.fork 0 1
(.fork 1 5
(.fork 2 4
(.fork 4 5
(G (-51906) 40001 75536 (-100) 100 (-100) 100 (-100) (-100) (-100) (-100) 100 100 (-100) (-100))
(.fork 3 4
(.fork 2 4
(T 69115 28125)
(.fork 2 5
(T 66844 28125)
(G (-50518) 74101 44237 100 (-100) (-100) (-100) (-100) 100 (-100) (-100) 100 (-100) 100 (-100))))
(G (-56195) 39817 72504 (-100) 100 (-100) 100 (-100) (-100) (-100) (-100) 100 100 (-100) (-100))))
(G (-14307) 84365 51748 (-100) 100 (-100) 100 100 100 (-100) (-100) 100 100 (-100) (-100)))
(.fork 2 4
(.fork 1 3
(.fork 3 4
(.fork 2 4
(T 71010 26042)
(G (-50340) 75265 42440 100 (-100) (-100) (-100) (-100) 100 (-100) (-100) 100 (-100) 100 (-100)))
(G (-20404) 85692 47334 (-100) 100 (-100) 100 100 100 (-100) (-100) 100 100 (-100) (-100)))
(.fork 1 2
(.fork 2 4
(T 69875 20833)
(G (-48260) 76552 42553 100 (-100) (-100) (-100) (-100) 100 (-100) (-100) 100 (-100) 100 (-100)))
(T 70635 17708)))
(G (-14213) 86292 48495 (-100) 100 (-100) 100 100 100 (-100) (-100) 100 100 (-100) (-100))))
(.fork 2 4
(.fork 4 5
(G (-53320) 36387 76374 (-100) 100 (-100) 100 (-100) (-100) (-100) (-100) 100 100 (-100) (-100))
(.fork 0 4
(.fork 3 4
(.fork 2 4
(G (-32125) 78660 52732 (-100) 100 (-100) (-100) 100 (-100) 100 100 100 100 (-100) (-100))
(.fork 2 5
(.fork 1 5
(.fork 4 5
(G (-31213) 76771 55964 (-100) (-100) 100 (-100) (-100) 100 (-100) 100 (-100) 100 (-100) (-100))
(.fork 0 4
(T 68260 28125)
(G (-31289) 77043 55546 (-100) (-100) 100 (-100) (-100) 100 (-100) 100 (-100) 100 (-100) (-100))))
(G (-52723) 73345 42905 100 (-100) (-100) (-100) (-100) 100 (-100) (-100) 100 (-100) 100 (-100)))
(G (-52591) 73296 43148 100 (-100) (-100) (-100) (-100) 100 (-100) (-100) 100 (-100) 100 (-100))))
(G (-58328) 37956 71813 (-100) 100 (-100) 100 (-100) (-100) (-100) (-100) 100 100 (-100) (-100)))
(G (-57280) 35861 73709 (-100) 100 (-100) 100 (-100) (-100) (-100) (-100) 100 100 (-100) (-100))))
(G (-15729) 83011 53496 (-100) 100 (-100) 100 100 100 (-100) (-100) 100 100 (-100) (-100))))
theorem k4076 : Valid (split (split (split (split (split (split (split (split (root ![0,2,4,3,1] 0) 2 5) 0 5) 1 5) 5 3) 0 3) 3 1) 1 4) 4 0) := sound (split (split (split (split (split (split (split (split (root ![0,2,4,3,1] 0) 2 5) 0 5) 1 5) 5 3) 0 3) 3 1) 1 4) 4 0) w4075 (by decide +kernel)
theorem k4077 : Valid (split (split (split (split (split (split (split (root ![0,2,4,3,1] 0) 2 5) 0 5) 1 5) 5 3) 0 3) 3 1) 1 4) := glue (split (split (split (split (split (split (split (root ![0,2,4,3,1] 0) 2 5) 0 5) 1 5) 5 3) 0 3) 3 1) 1 4) 0 4 k4074 k4076 (by decide +kernel)
def w4078 : Proof := (G (-30140) 86772 39525 (-100) (-100) 100 100 100 100 100 100 100 100 (-100) (-100))
theorem k4079 : Valid (split (split (split (split (split (split (split (root ![0,2,4,3,1] 0) 2 5) 0 5) 1 5) 5 3) 0 3) 3 1) 4 1) := sound (split (split (split (split (split (split (split (root ![0,2,4,3,1] 0) 2 5) 0 5) 1 5) 5 3) 0 3) 3 1) 4 1) w4078 (by decide +kernel)
theorem k4080 : Valid (split (split (split (split (split (split (root ![0,2,4,3,1] 0) 2 5) 0 5) 1 5) 5 3) 0 3) 3 1) := glue (split (split (split (split (split (split (root ![0,2,4,3,1] 0) 2 5) 0 5) 1 5) 5 3) 0 3) 3 1) 1 4 k4077 k4079 (by decide +kernel)
theorem k4081 : Valid (split (split (split (split (split (root ![0,2,4,3,1] 0) 2 5) 0 5) 1 5) 5 3) 0 3) := glue (split (split (split (split (split (root ![0,2,4,3,1] 0) 2 5) 0 5) 1 5) 5 3) 0 3) 1 3 k4066 k4080 (by decide +kernel)
def w4082 : Proof := (.fork 4 5
(.fork 1 5
(.fork 2 5
(G (-24072) 76786 59367 100 100 100 (-100) 100 (-100) 100 (-100) (-100) 100 100 100)
(.fork 0 5
(T 68458 18750)
(.fork 0 4
(T 68833 16667)
(.fork 1 2
(G (-36217) 86106 35693 100 (-100) (-100) (-100) (-66) 66 (-100) 100 (-100) (-66) (-100) 66)
(G (-29240) 92186 25431 100 (-100) (-100) (-100) 100 (-100) 100 100 100 100 (-100) (-100))))))
(.fork 0 4
(T 71583 14583)
(.fork 2 5
(G (-28712) 92683 24197 100 (-100) (-100) (-100) 100 (-100) 100 100 100 100 (-100) (-100))
(.fork 0 2
(T 70917 8333)
(G (-21453) 78494 58124 (-100) 100 (-100) 100 60 60 100 (-100) (-100) 60 100 60)))))
(.fork 0 4
(T 79917 8333)
(.fork 0 5
(T 74042 10417)
(.fork 0 2
(T 72333 6250)
(G (-35166) 92495 14425 100 100 100 100 (-100) (-100) 100 (-100) (-100) (-100) 100 (-100))))))
theorem k4083 : Valid (split (split (split (split (split (split (split (split (split (root ![0,2,4,3,1] 0) 2 5) 0 5) 1 5) 5 3) 3 0) 0 4) 1 4) 3 4) 2 4) := sound (split (split (split (split (split (split (split (split (split (root ![0,2,4,3,1] 0) 2 5) 0 5) 1 5) 5 3) 3 0) 0 4) 1 4) 3 4) 2 4) w4082 (by decide +kernel)
def w4084 : Proof := (.fork 0 5
(.fork 3 5
(G (-27285) 66242 69767 (-66) (-100) 66 (-66) (-66) 100 100 (-100) (-100) 100 100 100)
(.fork 2 3
(T 64760 26042)
(.fork 2 5
(T 62490 26042)
(.fork 0 2
(G (-28088) 76202 58346 (-100) (-100) 100 (-100) (-100) 100 100 100 100 100 (-100) (-100))
(T 61542 22917)))))
(.fork 0 4
(.fork 2 3
(T 63906 21875)
(.fork 2 5
(T 60688 20833)
(.fork 1 2
(.fork 0 2
(G (-20545) 83654 50793 100 100 100 100 100 100 (-100) (-100) 100 100 (-100) (-100))
(T 62250 17708))
(T 62490 19792))))
(.fork 0 2
(.fork 2 3
(T 63333 18750)
(.fork 2 5
(T 60115 17708)
(.fork 1 2
(.fork 2 4
(T 61677 14583)
(G (-9641) 81066 57753 100 (-100) (-100) 100 (-100) (-100) 100 100 100 (-100) (-100) 100))
(T 61917 16667))))
(G (-27121) 84451 46179 100 100 100 (-100) (-100) 100 100 (-100) (-100) (-100) 100 (-100)))))
theorem k4085 : Valid (split (split (split (split (split (split (split (split (split (split (split (split (root ![0,2,4,3,1] 0) 2 5) 0 5) 1 5) 5 3) 3 0) 0 4) 1 4) 3 4) 4 2) 1 5) 2 3) 4 5) := sound (split (split (split (split (split (split (split (split (split (split (split (split (root ![0,2,4,3,1] 0) 2 5) 0 5) 1 5) 5 3) 3 0) 0 4) 1 4) 3 4) 4 2) 1 5) 2 3) 4 5) w4084 (by decide +kernel)
def w4086 : Proof := (.fork 1 4
(.fork 2 3
(T 68740 15625)
(.fork 4 5
(.fork 0 2
(G (-21027) 84581 49029 100 100 100 100 100 100 (-100) (-100) 100 100 (-100) (-100))
(T 65000 15625))
(.fork 0 4
(G 69930 (-48684) (-52341) 100 100 100 100 (-100) (-100) (-100) (-100) 100 100 (-100) (-100))
(.fork 0 2
(G (-29894) 82683 47643 100 100 100 (-100) 100 (-100) (-100) (-100) 100 100 (-100) (-100))
(T 65708 12500)))))
(.fork 2 3
(T 66656 19792)
(.fork 1 2
(.fork 0 2
(G (-20821) 84217 49739 100 100 100 100 100 100 (-100) (-100) 100 100 (-100) (-100))
(T 64052 16667))
(T 64292 18750))))
theorem k4087 : Valid (split (split (split (split (split (split (split (split (split (split (split (split (split (root ![0,2,4,3,1] 0) 2 5) 0 5) 1 5) 5 3) 3 0) 0 4) 1 4) 3 4) 4 2) 1 5) 2 3) 5 4) 0 5) := sound (split (split (split (split (split (split (split (split (split (split (split (split (split (root ![0,2,4,3,1] 0) 2 5) 0 5) 1 5) 5 3) 3 0) 0 4) 1 4) 3 4) 4 2) 1 5) 2 3) 5 4) 0 5) w4086 (by decide +kernel)
def w4088 : Proof := (.fork 1 4
(.fork 2 3
(T 68167 12500)
(.fork 4 5
(.fork 2 5
(T 64094 11458)
(G (-9112) 82299 56070 100 (-100) (-100) 100 (-100) (-100) 100 100 100 (-100) (-100) 100))
(G (-8844) 83083 54945 100 (-100) (-100) 100 (-100) (-100) 100 100 100 (-100) (-100) 100)))
(.fork 2 3
(T 66083 16667)
(.fork 1 2
(.fork 2 5
(T 63479 13542)
(G (-9495) 81683 56901 100 (-100) (-100) 100 (-100) (-100) 100 100 100 (-100) (-100) 100))
(T 63719 15625))))
theorem k4089 : Valid (split (split (split (split (split (split (split (split (split (split (split (split (split (split (root ![0,2,4,3,1] 0) 2 5) 0 5) 1 5) 5 3) 3 0) 0 4) 1 4) 3 4) 4 2) 1 5) 2 3) 5 4) 5 0) 0 2) := sound (split (split (split (split (split (split (split (split (split (split (split (split (split (split (root ![0,2,4,3,1] 0) 2 5) 0 5) 1 5) 5 3) 3 0) 0 4) 1 4) 3 4) 4 2) 1 5) 2 3) 5 4) 5 0) 0 2) w4088 (by decide +kernel)
def w4090 : Proof := (.fork 1 4
(.fork 0 4
(T 67219 9375)
(.fork 0 3
(.fork 2 3
(.fork 3 4
(.fork 0 1
(T 66411 10938)
(G (-12562) 78444 60735 100 100 100 100 100 100 100 (-100) (-100) (-100) 100 (-100)))
(.fork 1 3
(G (-14982) 77237 61724 100 100 100 100 100 100 100 (-100) (-100) (-100) 100 (-100))
(.fork 0 1
(T 67786 14063)
(G (-13839) 77684 61431 100 100 100 100 100 100 100 (-100) (-100) (-100) 100 (-100)))))
(.fork 0 1
(T 64422 9896)
(G (-11808) 78556 60742 100 100 100 100 100 100 100 (-100) (-100) (-100) 100 (-100))))
(.fork 0 1
(.fork 1 3
(G (-10968) 78937 60405 100 100 100 100 100 100 100 (-100) (-100) (-100) 100 (-100))
(T 63333 8333))
(G (-9984) 79386 59985 100 100 100 100 100 100 100 (-100) (-100) (-100) 100 (-100)))))
(.fork 0 1
(T 64094 15625)
(.fork 0 3
(.fork 1 3
(.fork 2 3
(.fork 3 4
(.fork 0 4
(T 67266 15104)
(G (-14018) 77389 61761 100 100 100 100 100 100 100 (-100) (-100) (-100) 100 (-100)))
(G (-15154) 76943 62050 100 100 100 100 100 100 100 (-100) (-100) (-100) 100 (-100)))
(.fork 0 4
(T 64943 13021)
(G (-12931) 77776 61512 100 100 100 100 100 100 100 (-100) (-100) (-100) 100 (-100))))
(.fork 0 4
(T 63333 12500)
(G (-12277) 77863 61535 100 100 100 100 100 100 100 (-100) (-100) (-100) 100 (-100))))
(.fork 0 4
(.fork 3 4
(T 62292 10417)
(G (-11349) 78355 61087 100 100 100 100 100 100 100 (-100) (-100) (-100) 100 (-100)))
(G (-10355) 78818 60667 100 100 100 100 100 100 100 (-100) (-100) (-100) 100 (-100))))))
theorem k4091 : Valid (split (split (split (split (split (split (split (split (split (split (split (split (split (split (root ![0,2,4,3,1] 0) 2 5) 0 5) 1 5) 5 3) 3 0) 0 4) 1 4) 3 4) 4 2) 1 5) 2 3) 5 4) 5 0) 2 0) := sound (split (split (split (split (split (split (split (split (split (split (split (split (split (split (root ![0,2,4,3,1] 0) 2 5) 0 5) 1 5) 5 3) 3 0) 0 4) 1 4) 3 4) 4 2) 1 5) 2 3) 5 4) 5 0) 2 0) w4090 (by decide +kernel)
theorem k4092 : Valid (split (split (split (split (split (split (split (split (split (split (split (split (split (root ![0,2,4,3,1] 0) 2 5) 0 5) 1 5) 5 3) 3 0) 0 4) 1 4) 3 4) 4 2) 1 5) 2 3) 5 4) 5 0) := glue (split (split (split (split (split (split (split (split (split (split (split (split (split (root ![0,2,4,3,1] 0) 2 5) 0 5) 1 5) 5 3) 3 0) 0 4) 1 4) 3 4) 4 2) 1 5) 2 3) 5 4) 5 0) 0 2 k4089 k4091 (by decide +kernel)
theorem k4093 : Valid (split (split (split (split (split (split (split (split (split (split (split (split (root ![0,2,4,3,1] 0) 2 5) 0 5) 1 5) 5 3) 3 0) 0 4) 1 4) 3 4) 4 2) 1 5) 2 3) 5 4) := glue (split (split (split (split (split (split (split (split (split (split (split (split (root ![0,2,4,3,1] 0) 2 5) 0 5) 1 5) 5 3) 3 0) 0 4) 1 4) 3 4) 4 2) 1 5) 2 3) 5 4) 0 5 k4087 k4092 (by decide +kernel)
theorem k4094 : Valid (split (split (split (split (split (split (split (split (split (split (split (root ![0,2,4,3,1] 0) 2 5) 0 5) 1 5) 5 3) 3 0) 0 4) 1 4) 3 4) 4 2) 1 5) 2 3) := glue (split (split (split (split (split (split (split (split (split (split (split (root ![0,2,4,3,1] 0) 2 5) 0 5) 1 5) 5 3) 3 0) 0 4) 1 4) 3 4) 4 2) 1 5) 2 3) 4 5 k4085 k4093 (by decide +kernel)
def w4095 : Proof := (G (-24720) 67479 69537 (-66) (-100) 66 (-66) (-66) 100 100 (-100) (-100) 100 100 100)
theorem k4096 : Valid (split (split (split (split (split (split (split (split (split (split (split (split (split (root ![0,2,4,3,1] 0) 2 5) 0 5) 1 5) 5 3) 3 0) 0 4) 1 4) 3 4) 4 2) 1 5) 3 2) 4 5) 0 5) := sound (split (split (split (split (split (split (split (split (split (split (split (split (split (root ![0,2,4,3,1] 0) 2 5) 0 5) 1 5) 5 3) 3 0) 0 4) 1 4) 3 4) 4 2) 1 5) 3 2) 4 5) 0 5) w4095 (by decide +kernel)
def w4097 : Proof := (G (-22864) 69819 67842 (-66) (-100) 66 (-66) (-66) 100 100 (-100) (-100) 100 100 100)
theorem k4098 : Valid (split (split (split (split (split (split (split (split (split (split (split (split (split (split (root ![0,2,4,3,1] 0) 2 5) 0 5) 1 5) 5 3) 3 0) 0 4) 1 4) 3 4) 4 2) 1 5) 3 2) 4 5) 5 0) 0 2) := sound (split (split (split (split (split (split (split (split (split (split (split (split (split (split (root ![0,2,4,3,1] 0) 2 5) 0 5) 1 5) 5 3) 3 0) 0 4) 1 4) 3 4) 4 2) 1 5) 3 2) 4 5) 5 0) 0 2) w4097 (by decide +kernel)
def w4099 : Proof := (.fork 1 2
(.fork 2 5
(.fork 3 5
(T 56802 17708)
(.fork 0 3
(G (-18991) 83433 51752 100 100 100 100 100 100 (-100) (-100) 100 100 (-100) (-100))
(T 58271 15625)))
(.fork 2 4
(.fork 0 3
(G (-18668) 83539 51699 100 100 100 100 100 100 (-100) (-100) 100 100 (-100) (-100))
(T 58177 14583))
(.fork 0 3
(G (-17195) 83870 51674 100 100 100 100 100 100 (-100) (-100) 100 100 (-100) (-100))
(.fork 0 2
(G (-16894) 84109 51384 100 100 100 100 100 100 (-100) (-100) 100 100 (-100) (-100))
(T 56990 11458)))))
(.fork 3 5
(T 58510 19792)
(.fork 1 3
(.fork 0 3
(G (-19536) 83471 51487 100 100 100 100 100 100 (-100) (-100) 100 100 (-100) (-100))
(T 60073 16667))
(T 60312 18750))))
theorem k4100 : Valid (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (root ![0,2,4,3,1] 0) 2 5) 0 5) 1 5) 5 3) 3 0) 0 4) 1 4) 3 4) 4 2) 1 5) 3 2) 4 5) 5 0) 2 0) 0 4) := sound (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (root ![0,2,4,3,1] 0) 2 5) 0 5) 1 5) 5 3) 3 0) 0 4) 1 4) 3 4) 4 2) 1 5) 3 2) 4 5) 5 0) 2 0) 0 4) w4099 (by decide +kernel)
def w4101 : Proof := (.fork 1 2
(.fork 2 5
(.fork 3 5
(T 56229 14583)
(.fork 3 4
(T 57698 12500)
(G (-46420) 74277 48251 100 (-100) (-100) (-100) (-100) 100 (-100) (-100) 100 100 100 100)))
(.fork 3 4
(.fork 2 4
(T 57271 10417)
(G (-44849) 75402 47991 100 (-100) (-100) (-100) (-100) 100 (-100) (-100) 100 100 100 100))
(G (-45722) 75271 47368 100 (-100) (-100) (-100) (-100) 100 (-100) (-100) 100 100 100 100)))
(.fork 3 5
(T 57938 16667)
(.fork 1 3
(.fork 3 4
(T 59500 13542)
(G (-46827) 74135 48075 100 (-100) (-100) (-100) (-100) 100 (-100) (-100) 100 100 100 100))
(T 59740 15625))))
theorem k4102 : Valid (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (root ![0,2,4,3,1] 0) 2 5) 0 5) 1 5) 5 3) 3 0) 0 4) 1 4) 3 4) 4 2) 1 5) 3 2) 4 5) 5 0) 2 0) 4 0) 0 3) := sound (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (root ![0,2,4,3,1] 0) 2 5) 0 5) 1 5) 5 3) 3 0) 0 4) 1 4) 3 4) 4 2) 1 5) 3 2) 4 5) 5 0) 2 0) 4 0) 0 3) w4101 (by decide +kernel)
def w4103 : Proof := (.fork 0 1
(.fork 1 2
(.fork 2 5
(T 56323 13542)
(.fork 0 2
(.fork 2 4
(T 56323 9375)
(G (-44313) 75697 48024 100 (-100) (-100) (-100) (-100) 100 (-100) (-100) 100 100 100 100))
(T 56844 10417)))
(T 58031 15625))
(.fork 0 5
(.fork 2 5
(T 55656 13542)
(.fork 0 2
(.fork 1 2
(.fork 2 4
(T 55563 8333)
(G (-43282) 78284 44701 100 (-100) (-100) (-100) (-100) 100 (-100) (-100) 100 (-100) 100 (-100)))
(T 56083 9375))
(T 55750 10417)))
(.fork 0 2
(.fork 2 5
(T 55938 8333)
(.fork 1 2
(.fork 2 4
(T 55750 6250)
(G (-19720) 78352 58924 (-100) (-100) 100 (-100) (-100) 100 100 100 100 100 (-100) (-100)))
(T 56271 7292)))
(G (-9357) 78773 60887 100 100 100 100 100 100 100 (-100) (-100) (-100) 100 (-100)))))
theorem k4104 : Valid (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (root ![0,2,4,3,1] 0) 2 5) 0 5) 1 5) 5 3) 3 0) 0 4) 1 4) 3 4) 4 2) 1 5) 3 2) 4 5) 5 0) 2 0) 4 0) 3 0) := sound (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (root ![0,2,4,3,1] 0) 2 5) 0 5) 1 5) 5 3) 3 0) 0 4) 1 4) 3 4) 4 2) 1 5) 3 2) 4 5) 5 0) 2 0) 4 0) 3 0) w4103 (by decide +kernel)
theorem k4105 : Valid (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (root ![0,2,4,3,1] 0) 2 5) 0 5) 1 5) 5 3) 3 0) 0 4) 1 4) 3 4) 4 2) 1 5) 3 2) 4 5) 5 0) 2 0) 4 0) := glue (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (root ![0,2,4,3,1] 0) 2 5) 0 5) 1 5) 5 3) 3 0) 0 4) 1 4) 3 4) 4 2) 1 5) 3 2) 4 5) 5 0) 2 0) 4 0) 0 3 k4102 k4104 (by decide +kernel)
theorem k4106 : Valid (split (split (split (split (split (split (split (split (split (split (split (split (split (split (root ![0,2,4,3,1] 0) 2 5) 0 5) 1 5) 5 3) 3 0) 0 4) 1 4) 3 4) 4 2) 1 5) 3 2) 4 5) 5 0) 2 0) := glue (split (split (split (split (split (split (split (split (split (split (split (split (split (split (root ![0,2,4,3,1] 0) 2 5) 0 5) 1 5) 5 3) 3 0) 0 4) 1 4) 3 4) 4 2) 1 5) 3 2) 4 5) 5 0) 2 0) 0 4 k4100 k4105 (by decide +kernel)
theorem k4107 : Valid (split (split (split (split (split (split (split (split (split (split (split (split (split (root ![0,2,4,3,1] 0) 2 5) 0 5) 1 5) 5 3) 3 0) 0 4) 1 4) 3 4) 4 2) 1 5) 3 2) 4 5) 5 0) := glue (split (split (split (split (split (split (split (split (split (split (split (split (split (root ![0,2,4,3,1] 0) 2 5) 0 5) 1 5) 5 3) 3 0) 0 4) 1 4) 3 4) 4 2) 1 5) 3 2) 4 5) 5 0) 0 2 k4098 k4106 (by decide +kernel)
theorem k4108 : Valid (split (split (split (split (split (split (split (split (split (split (split (split (root ![0,2,4,3,1] 0) 2 5) 0 5) 1 5) 5 3) 3 0) 0 4) 1 4) 3 4) 4 2) 1 5) 3 2) 4 5) := glue (split (split (split (split (split (split (split (split (split (split (split (split (root ![0,2,4,3,1] 0) 2 5) 0 5) 1 5) 5 3) 3 0) 0 4) 1 4) 3 4) 4 2) 1 5) 3 2) 4 5) 0 5 k4096 k4107 (by decide +kernel)
def w4109 : Proof := (G (-28343) 80562 52023 (-100) 100 (-100) (-100) (-66) 66 (-66) (-100) 66 100 (-100) (-100))
theorem k4110 : Valid (split (split (split (split (split (split (split (split (split (split (split (split (split (root ![0,2,4,3,1] 0) 2 5) 0 5) 1 5) 5 3) 3 0) 0 4) 1 4) 3 4) 4 2) 1 5) 3 2) 5 4) 0 2) := sound (split (split (split (split (split (split (split (split (split (split (split (split (split (root ![0,2,4,3,1] 0) 2 5) 0 5) 1 5) 5 3) 3 0) 0 4) 1 4) 3 4) 4 2) 1 5) 3 2) 5 4) 0 2) w4109 (by decide +kernel)
def w4111 : Proof := (.fork 4 5
(.fork 2 5
(.fork 0 3
(G (-20043) 84341 49849 100 100 100 100 100 100 (-100) (-100) 100 100 (-100) (-100))
(T 62823 14583))
(.fork 2 4
(.fork 0 3
(G (-19231) 84770 49440 100 100 100 100 100 100 (-100) (-100) 100 100 (-100) (-100))
(T 62490 11458))
(.fork 1 2
(.fork 0 3
(G (-8130) 80777 58387 100 100 100 100 100 100 100 (-100) (-100) (-100) (-100) 100)
(.fork 0 2
(G (-7587) 81053 58077 100 100 100 100 100 100 100 (-100) (-100) (-100) (-100) 100)
(T 58885 9375)))
(.fork 0 3
(G (-18541) 84714 49798 100 100 100 100 100 100 (-100) (-100) 100 100 (-100) (-100))
(T 61115 10417)))))
(.fork 2 4
(.fork 0 4
(E 15659 (-44389) 88229)
(.fork 0 3
(G 68967 (-47291) (-54837) 100 100 100 100 (-100) (-100) (-100) (-100) 100 100 (-100) (-100))
(T 64573 9375)))
(.fork 2 5
(.fork 0 3
(G (-19100) 85294 48582 100 100 100 100 100 100 (-100) (-100) 100 100 (-100) (-100))
(T 63531 9375))
(.fork 1 2
(G 35695 84481 39860 (-100) 100 (-100) 100 (-100) (-100) 100 100 100 (-100) 100 (-100))
(.fork 0 3
(G (-18413) 85248 48926 100 100 100 100 100 100 (-100) (-100) 100 100 (-100) (-100))
(T 62156 8333))))))
theorem k4112 : Valid (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (root ![0,2,4,3,1] 0) 2 5) 0 5) 1 5) 5 3) 3 0) 0 4) 1 4) 3 4) 4 2) 1 5) 3 2) 5 4) 2 0) 0 5) 1 4) := sound (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (root ![0,2,4,3,1] 0) 2 5) 0 5) 1 5) 5 3) 3 0) 0 4) 1 4) 3 4) 4 2) 1 5) 3 2) 5 4) 2 0) 0 5) 1 4) w4111 (by decide +kernel)
def w4113 : Proof := (.fork 1 2
(.fork 2 5
(.fork 0 3
(G (-19399) 84047 50594 100 100 100 100 100 100 (-100) (-100) 100 100 (-100) (-100))
(T 60927 14583))
(.fork 2 4
(.fork 0 3
(G (-18589) 84529 50092 100 100 100 100 100 100 (-100) (-100) 100 100 (-100) (-100))
(T 60594 11458))
(.fork 0 3
(G (-17247) 84228 51070 100 100 100 100 100 100 (-100) (-100) 100 100 (-100) (-100))
(.fork 0 2
(G (-16954) 84472 50765 100 100 100 100 100 100 (-100) (-100) 100 100 (-100) (-100))
(T 58365 10417)))))
(.fork 1 3
(.fork 0 3
(G (-19821) 84051 50423 100 100 100 100 100 100 (-100) (-100) 100 100 (-100) (-100))
(T 61875 15625))
(T 62115 17708)))
theorem k4114 : Valid (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (root ![0,2,4,3,1] 0) 2 5) 0 5) 1 5) 5 3) 3 0) 0 4) 1 4) 3 4) 4 2) 1 5) 3 2) 5 4) 2 0) 0 5) 4 1) := sound (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (root ![0,2,4,3,1] 0) 2 5) 0 5) 1 5) 5 3) 3 0) 0 4) 1 4) 3 4) 4 2) 1 5) 3 2) 5 4) 2 0) 0 5) 4 1) w4113 (by decide +kernel)
theorem k4115 : Valid (split (split (split (split (split (split (split (split (split (split (split (split (split (split (root ![0,2,4,3,1] 0) 2 5) 0 5) 1 5) 5 3) 3 0) 0 4) 1 4) 3 4) 4 2) 1 5) 3 2) 5 4) 2 0) 0 5) := glue (split (split (split (split (split (split (split (split (split (split (split (split (split (split (root ![0,2,4,3,1] 0) 2 5) 0 5) 1 5) 5 3) 3 0) 0 4) 1 4) 3 4) 4 2) 1 5) 3 2) 5 4) 2 0) 0 5) 1 4 k4112 k4114 (by decide +kernel)
def w4116 : Proof := (.fork 1 4
(.fork 2 4
(.fork 4 5
(.fork 3 5
(T 62958 8333)
(G (-8204) 82715 55596 100 (-100) (-100) 100 (-100) (-100) 100 100 100 (-100) (-100) 100))
(G (-7921) 83477 54487 100 (-100) (-100) 100 (-100) (-100) 100 100 100 (-100) (-100) 100))
(.fork 1 2
(G 35679 85139 38450 (-100) 100 (-100) 100 (-100) (-100) 100 100 100 (-100) 100 (-100))
(.fork 3 5
(T 61917 8333)
(G (-8087) 82488 55949 100 (-100) (-100) 100 (-100) (-100) 100 100 100 (-100) (-100) 100))))
(.fork 1 2
(.fork 2 4
(.fork 3 5
(T 60875 10417)
(G (-45728) 75095 47641 100 (-100) (-100) (-100) (-100) 100 (-100) (-100) 100 100 100 100))
(.fork 3 5
(.fork 2 5
(T 58646 9375)
(G (-44693) 75834 47453 100 (-100) (-100) (-100) (-100) 100 (-100) (-100) 100 100 100 100))
(G (-45555) 75695 46850 100 (-100) (-100) (-100) (-100) 100 (-100) (-100) 100 100 100 100)))
(.fork 1 3
(.fork 3 5
(T 61302 12500)
(G (-46292) 74519 48000 100 (-100) (-100) (-100) (-100) 100 (-100) (-100) 100 100 100 100))
(T 61542 14583))))
theorem k4117 : Valid (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (root ![0,2,4,3,1] 0) 2 5) 0 5) 1 5) 5 3) 3 0) 0 4) 1 4) 3 4) 4 2) 1 5) 3 2) 5 4) 2 0) 5 0) 0 3) := sound (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (root ![0,2,4,3,1] 0) 2 5) 0 5) 1 5) 5 3) 3 0) 0 4) 1 4) 3 4) 4 2) 1 5) 3 2) 5 4) 2 0) 5 0) 0 3) w4116 (by decide +kernel)
def w4118 : Proof := (.fork 1 4
(.fork 0 4
(.fork 2 4
(T 64948 5208)
(.fork 0 2
(.fork 1 2
(G 35385 85563 37773 (-100) 100 (-100) 100 (-100) (-100) 100 100 100 (-100) 100 (-100))
(T 61490 6250))
(T 62198 5208)))
(.fork 0 2
(.fork 2 4
(T 60490 5208)
(.fork 1 2
(G 35316 85666 37605 (-100) 100 (-100) 100 (-100) (-100) 100 100 100 (-100) 100 (-100))
(T 59781 6250)))
(.fork 0 1
(T 61010 6250)
(G (-8839) 79745 59688 100 100 100 100 100 100 100 (-100) (-100) (-100) 100 (-100)))))
(.fork 0 1
(.fork 1 2
(.fork 0 2
(.fork 2 4
(T 59927 9375)
(.fork 2 5
(T 57698 8333)
(G (-44158) 76129 47481 100 (-100) (-100) (-100) (-100) 100 (-100) (-100) 100 100 100 100)))
(T 59594 10417))
(T 60781 13542))
(.fork 0 2
(.fork 1 2
(.fork 2 4
(T 59260 7292)
(.fork 2 5
(T 57031 6250)
(G (-19989) 78424 58738 (-100) (-100) 100 (-100) (-100) 100 100 100 100 100 (-100) (-100))))
(T 58927 8333))
(.fork 0 4
(T 59969 8333)
(G (-9227) 79176 60383 100 100 100 100 100 100 100 (-100) (-100) (-100) 100 (-100))))))
theorem k4119 : Valid (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (root ![0,2,4,3,1] 0) 2 5) 0 5) 1 5) 5 3) 3 0) 0 4) 1 4) 3 4) 4 2) 1 5) 3 2) 5 4) 2 0) 5 0) 3 0) := sound (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (root ![0,2,4,3,1] 0) 2 5) 0 5) 1 5) 5 3) 3 0) 0 4) 1 4) 3 4) 4 2) 1 5) 3 2) 5 4) 2 0) 5 0) 3 0) w4118 (by decide +kernel)
theorem k4120 : Valid (split (split (split (split (split (split (split (split (split (split (split (split (split (split (root ![0,2,4,3,1] 0) 2 5) 0 5) 1 5) 5 3) 3 0) 0 4) 1 4) 3 4) 4 2) 1 5) 3 2) 5 4) 2 0) 5 0) := glue (split (split (split (split (split (split (split (split (split (split (split (split (split (split (root ![0,2,4,3,1] 0) 2 5) 0 5) 1 5) 5 3) 3 0) 0 4) 1 4) 3 4) 4 2) 1 5) 3 2) 5 4) 2 0) 5 0) 0 3 k4117 k4119 (by decide +kernel)
theorem k4121 : Valid (split (split (split (split (split (split (split (split (split (split (split (split (split (root ![0,2,4,3,1] 0) 2 5) 0 5) 1 5) 5 3) 3 0) 0 4) 1 4) 3 4) 4 2) 1 5) 3 2) 5 4) 2 0) := glue (split (split (split (split (split (split (split (split (split (split (split (split (split (root ![0,2,4,3,1] 0) 2 5) 0 5) 1 5) 5 3) 3 0) 0 4) 1 4) 3 4) 4 2) 1 5) 3 2) 5 4) 2 0) 0 5 k4115 k4120 (by decide +kernel)
theorem k4122 : Valid (split (split (split (split (split (split (split (split (split (split (split (split (root ![0,2,4,3,1] 0) 2 5) 0 5) 1 5) 5 3) 3 0) 0 4) 1 4) 3 4) 4 2) 1 5) 3 2) 5 4) := glue (split (split (split (split (split (split (split (split (split (split (split (split (root ![0,2,4,3,1] 0) 2 5) 0 5) 1 5) 5 3) 3 0) 0 4) 1 4) 3 4) 4 2) 1 5) 3 2) 5 4) 0 2 k4110 k4121 (by decide +kernel)
theorem k4123 : Valid (split (split (split (split (split (split (split (split (split (split (split (root ![0,2,4,3,1] 0) 2 5) 0 5) 1 5) 5 3) 3 0) 0 4) 1 4) 3 4) 4 2) 1 5) 3 2) := glue (split (split (split (split (split (split (split (split (split (split (split (root ![0,2,4,3,1] 0) 2 5) 0 5) 1 5) 5 3) 3 0) 0 4) 1 4) 3 4) 4 2) 1 5) 3 2) 4 5 k4108 k4122 (by decide +kernel)
theorem k4124 : Valid (split (split (split (split (split (split (split (split (split (split (root ![0,2,4,3,1] 0) 2 5) 0 5) 1 5) 5 3) 3 0) 0 4) 1 4) 3 4) 4 2) 1 5) := glue (split (split (split (split (split (split (split (split (split (split (root ![0,2,4,3,1] 0) 2 5) 0 5) 1 5) 5 3) 3 0) 0 4) 1 4) 3 4) 4 2) 1 5) 2 3 k4094 k4123 (by decide +kernel)
def w4125 : Proof := (.fork 4 5
(.fork 2 3
(T 67885 15625)
(G (-46313) 76414 44900 100 (-100) (-100) (-100) (-100) 100 (-100) (-100) 100 (-100) 100 (-100)))
(.fork 2 3
(T 69969 11458)
(G (-8828) 83207 54760 100 (-100) (-100) 100 (-100) (-100) 100 100 100 (-100) (-100) 100)))
theorem k4126 : Valid (split (split (split (split (split (split (split (split (split (split (split (split (split (root ![0,2,4,3,1] 0) 2 5) 0 5) 1 5) 5 3) 3 0) 0 4) 1 4) 3 4) 4 2) 5 1) 2 3) 1 2) 0 2) := sound (split (split (split (split (split (split (split (split (split (split (split (split (split (root ![0,2,4,3,1] 0) 2 5) 0 5) 1 5) 5 3) 3 0) 0 4) 1 4) 3 4) 4 2) 5 1) 2 3) 1 2) 0 2) w4125 (by decide +kernel)
def w4127 : Proof := (.fork 0 5
(T 65896 14583)
(.fork 0 3
(.fork 1 3
(.fork 3 5
(.fork 0 4
(T 65797 13021)
(G (-12951) 77922 61323 100 100 100 100 100 100 100 (-100) (-100) (-100) 100 (-100)))
(.fork 2 3
(.fork 3 4
(.fork 0 4
(T 69729 15625)
(G (-14724) 77424 61552 100 100 100 100 100 100 100 (-100) (-100) (-100) 100 (-100)))
(G (-15877) 76970 61835 100 100 100 100 100 100 100 (-100) (-100) (-100) 100 (-100)))
(.fork 0 4
(T 67406 13542)
(G (-13622) 77823 61303 100 100 100 100 100 100 100 (-100) (-100) (-100) 100 (-100)))))
(.fork 0 4
(T 66036 10938)
(G (-23259) 78804 57000 (-100) (-100) 100 (-100) (-100) 100 100 (-100) (-100) (-100) 100 (-100))))
(.fork 0 4
(.fork 3 4
(T 64094 9375)
(G (-22370) 79118 56921 (-100) (-100) 100 (-100) (-100) 100 100 (-100) (-100) (-100) 100 (-100)))
(G (-21416) 79642 56556 (-100) (-100) 100 (-100) (-100) 100 100 (-100) (-100) (-100) 100 (-100)))))
theorem k4128 : Valid (split (split (split (split (split (split (split (split (split (split (split (split (split (split (root ![0,2,4,3,1] 0) 2 5) 0 5) 1 5) 5 3) 3 0) 0 4) 1 4) 3 4) 4 2) 5 1) 2 3) 1 2) 2 0) 4 5) := sound (split (split (split (split (split (split (split (split (split (split (split (split (split (split (root ![0,2,4,3,1] 0) 2 5) 0 5) 1 5) 5 3) 3 0) 0 4) 1 4) 3 4) 4 2) 5 1) 2 3) 1 2) 2 0) 4 5) w4127 (by decide +kernel)
def w4129 : Proof := (.fork 0 4
(T 69021 8333)
(.fork 0 3
(.fork 1 3
(.fork 2 3
(.fork 3 4
(.fork 0 5
(T 68875 11458)
(G (-13252) 78484 60537 100 100 100 100 100 100 100 (-100) (-100) (-100) 100 (-100)))
(.fork 3 5
(.fork 0 5
(T 70250 14583)
(G (-14546) 77715 61227 100 100 100 100 100 100 100 (-100) (-100) (-100) 100 (-100)))
(G (-15708) 77260 61515 100 100 100 100 100 100 100 (-100) (-100) (-100) 100 (-100))))
(.fork 0 5
(T 66885 10417)
(G (-12487) 78604 60543 100 100 100 100 100 100 100 (-100) (-100) (-100) 100 (-100))))
(.fork 0 5
(T 67078 8854)
(.fork 0 1
(T 66885 8333)
(G (-12015) 78924 60222 100 100 100 100 100 100 100 (-100) (-100) (-100) 100 (-100)))))
(.fork 0 5
(.fork 3 5
(T 65135 7292)
(.fork 1 3
(G (-11087) 79224 60005 100 100 100 100 100 100 100 (-100) (-100) (-100) 100 (-100))
(T 64943 6771)))
(.fork 0 1
(.fork 1 3
(G (-10380) 79620 59606 100 100 100 100 100 100 100 (-100) (-100) (-100) 100 (-100))
(T 64042 5208))
(G (-9576) 79894 59374 100 100 100 100 100 100 100 (-100) (-100) (-100) 100 (-100))))))
theorem k4130 : Valid (split (split (split (split (split (split (split (split (split (split (split (split (split (split (root ![0,2,4,3,1] 0) 2 5) 0 5) 1 5) 5 3) 3 0) 0 4) 1 4) 3 4) 4 2) 5 1) 2 3) 1 2) 2 0) 5 4) := sound (split (split (split (split (split (split (split (split (split (split (split (split (split (split (root ![0,2,4,3,1] 0) 2 5) 0 5) 1 5) 5 3) 3 0) 0 4) 1 4) 3 4) 4 2) 5 1) 2 3) 1 2) 2 0) 5 4) w4129 (by decide +kernel)
theorem k4131 : Valid (split (split (split (split (split (split (split (split (split (split (split (split (split (root ![0,2,4,3,1] 0) 2 5) 0 5) 1 5) 5 3) 3 0) 0 4) 1 4) 3 4) 4 2) 5 1) 2 3) 1 2) 2 0) := glue (split (split (split (split (split (split (split (split (split (split (split (split (split (root ![0,2,4,3,1] 0) 2 5) 0 5) 1 5) 5 3) 3 0) 0 4) 1 4) 3 4) 4 2) 5 1) 2 3) 1 2) 2 0) 4 5 k4128 k4130 (by decide +kernel)
theorem k4132 : Valid (split (split (split (split (split (split (split (split (split (split (split (split (root ![0,2,4,3,1] 0) 2 5) 0 5) 1 5) 5 3) 3 0) 0 4) 1 4) 3 4) 4 2) 5 1) 2 3) 1 2) := glue (split (split (split (split (split (split (split (split (split (split (split (split (root ![0,2,4,3,1] 0) 2 5) 0 5) 1 5) 5 3) 3 0) 0 4) 1 4) 3 4) 4 2) 5 1) 2 3) 1 2) 0 2 k4126 k4131 (by decide +kernel)
def w4133 : Proof := (.fork 4 5
(G (-30202) 94778 10242 (-100) 100 (-100) 100 (-100) (-100) (-80) (-100) 80 (-100) (-80) 80)
(.fork 0 4
(T 71677 7292)
(.fork 1 3
(.fork 0 3
(.fork 2 3
(.fork 3 4
(.fork 0 5
(T 70203 10938)
(G (-13172) 78808 60131 100 100 100 100 100 100 100 (-100) (-100) (-100) 100 (-100)))
(.fork 3 5
(.fork 0 5
(T 71578 14063)
(G (-14468) 78039 60832 100 100 100 100 100 100 100 (-100) (-100) (-100) 100 (-100)))
(G (-15636) 77577 61134 100 100 100 100 100 100 100 (-100) (-100) (-100) 100 (-100))))
(.fork 0 5
(T 69922 9896)
(.fork 0 2
(T 69729 9375)
(G (-12791) 78946 60033 100 100 100 100 100 100 100 (-100) (-100) (-100) 100 (-100)))))
(.fork 0 5
(.fork 3 5
(T 67979 8333)
(.fork 2 3
(G (-11854) 79256 59816 100 100 100 100 100 100 100 (-100) (-100) (-100) 100 (-100))
(T 67786 7813)))
(.fork 0 2
(.fork 2 3
(G (-11146) 79656 59420 100 100 100 100 100 100 100 (-100) (-100) (-100) 100 (-100))
(T 66885 6250))
(G (-10332) 79943 59180 100 100 100 100 100 100 100 (-100) (-100) (-100) 100 (-100)))))
(.fork 0 5
(T 69260 6250)
(.fork 0 1
(T 68594 4167)
(.fork 0 2
(T 66411 4688)
(G (-9403) 80575 58475 100 100 100 100 100 100 100 (-100) (-100) (-100) 100 (-100))))))))
theorem k4134 : Valid (split (split (split (split (split (split (split (split (split (split (split (split (root ![0,2,4,3,1] 0) 2 5) 0 5) 1 5) 5 3) 3 0) 0 4) 1 4) 3 4) 4 2) 5 1) 2 3) 2 1) := sound (split (split (split (split (split (split (split (split (split (split (split (split (root ![0,2,4,3,1] 0) 2 5) 0 5) 1 5) 5 3) 3 0) 0 4) 1 4) 3 4) 4 2) 5 1) 2 3) 2 1) w4133 (by decide +kernel)
theorem k4135 : Valid (split (split (split (split (split (split (split (split (split (split (split (root ![0,2,4,3,1] 0) 2 5) 0 5) 1 5) 5 3) 3 0) 0 4) 1 4) 3 4) 4 2) 5 1) 2 3) := glue (split (split (split (split (split (split (split (split (split (split (split (root ![0,2,4,3,1] 0) 2 5) 0 5) 1 5) 5 3) 3 0) 0 4) 1 4) 3 4) 4 2) 5 1) 2 3) 1 2 k4132 k4134 (by decide +kernel)
def w4136 : Proof := (G (-21067) 86840 44889 (-100) (-100) 100 (-100) 20 (-20) 100 20 20 100 (-100) (-100))
theorem k4137 : Valid (split (split (split (split (split (split (split (split (split (split (split (split (root ![0,2,4,3,1] 0) 2 5) 0 5) 1 5) 5 3) 3 0) 0 4) 1 4) 3 4) 4 2) 5 1) 3 2) 0 2) := sound (split (split (split (split (split (split (split (split (split (split (split (split (root ![0,2,4,3,1] 0) 2 5) 0 5) 1 5) 5 3) 3 0) 0 4) 1 4) 3 4) 4 2) 5 1) 3 2) 0 2) w4136 (by decide +kernel)
def w4138 : Proof := (.fork 0 3
(.fork 4 5
(G (-44987) 77169 44958 100 (-100) (-100) (-100) (-100) 100 (-100) (-100) 100 (-100) 100 (-100))
(G (-7727) 83293 54796 100 (-100) (-100) 100 (-100) (-100) 100 100 100 (-100) (-100) 100))
(.fork 4 5
(.fork 0 5
(G (-22576) 77246 59359 (-100) (-100) 100 (-100) (-100) 100 100 (-100) (-100) 100 100 100)
(.fork 0 2
(G (-21338) 78153 58624 (-100) (-100) 100 (-100) (-100) 100 100 (-100) (-100) 100 100 100)
(G (-37621) 92556 4261 100 86 86 100 (-100) (-100) (-60) (-100) 60 (-100) (-100) 100)))
(.fork 0 4
(G (-7157) 84036 53728 100 (-100) (-100) 100 (-100) (-100) 100 100 100 (-100) (-100) 100)
(.fork 0 2
(.fork 2 4
(T 62292 4167)
(G (-21387) 78814 57715 (-100) (-100) 100 (-100) (-100) 100 100 100 100 100 (-100) (-100)))
(.fork 0 5
(T 62813 5208)
(.fork 0 1
(T 61672 3646)
(G (-8418) 80258 59058 100 100 100 100 100 100 100 (-100) (-100) (-100) 100 (-100))))))))
theorem k4139 : Valid (split (split (split (split (split (split (split (split (split (split (split (split (split (root ![0,2,4,3,1] 0) 2 5) 0 5) 1 5) 5 3) 3 0) 0 4) 1 4) 3 4) 4 2) 5 1) 3 2) 2 0) 1 3) := sound (split (split (split (split (split (split (split (split (split (split (split (split (split (root ![0,2,4,3,1] 0) 2 5) 0 5) 1 5) 5 3) 3 0) 0 4) 1 4) 3 4) 4 2) 5 1) 3 2) 2 0) 1 3) w4138 (by decide +kernel)
def w4140 : Proof := (.fork 4 5
(G (-23243) 80881 54018 (-100) (-100) 100 (-100) (-100) 100 (-100) 100 (-100) 100 (-100) (-100))
(.fork 0 4
(.fork 1 2
(.fork 2 4
(T 67510 3125)
(.fork 0 2
(G (-17344) 86546 47000 100 100 100 100 100 100 (-100) (-100) 100 100 (-100) (-100))
(T 64760 3125)))
(T 69406 3125))
(.fork 1 2
(.fork 0 2
(.fork 2 4
(T 63052 3125)
(G (-20901) 79083 57524 (-100) (-100) 100 (-100) (-100) 100 100 100 100 100 (-100) (-100)))
(.fork 0 5
(T 63573 4167)
(.fork 0 3
(T 62432 2604)
(G (-23336) 81917 52394 (-100) 100 (-100) (-100) 100 (-100) 100 100 100 100 (-100) (-100)))))
(.fork 0 5
(T 67177 4167)
(.fork 0 1
(T 66510 2083)
(.fork 0 3
(T 64328 2604)
(G (-23979) 82284 51521 (-100) 100 (-100) (-100) 100 (-100) 100 100 100 100 (-100) (-100))))))))
theorem k4141 : Valid (split (split (split (split (split (split (split (split (split (split (split (split (split (root ![0,2,4,3,1] 0) 2 5) 0 5) 1 5) 5 3) 3 0) 0 4) 1 4) 3 4) 4 2) 5 1) 3 2) 2 0) 3 1) := sound (split (split (split (split (split (split (split (split (split (split (split (split (split (root ![0,2,4,3,1] 0) 2 5) 0 5) 1 5) 5 3) 3 0) 0 4) 1 4) 3 4) 4 2) 5 1) 3 2) 2 0) 3 1) w4140 (by decide +kernel)
theorem k4142 : Valid (split (split (split (split (split (split (split (split (split (split (split (split (root ![0,2,4,3,1] 0) 2 5) 0 5) 1 5) 5 3) 3 0) 0 4) 1 4) 3 4) 4 2) 5 1) 3 2) 2 0) := glue (split (split (split (split (split (split (split (split (split (split (split (split (root ![0,2,4,3,1] 0) 2 5) 0 5) 1 5) 5 3) 3 0) 0 4) 1 4) 3 4) 4 2) 5 1) 3 2) 2 0) 1 3 k4139 k4141 (by decide +kernel)
theorem k4143 : Valid (split (split (split (split (split (split (split (split (split (split (split (root ![0,2,4,3,1] 0) 2 5) 0 5) 1 5) 5 3) 3 0) 0 4) 1 4) 3 4) 4 2) 5 1) 3 2) := glue (split (split (split (split (split (split (split (split (split (split (split (root ![0,2,4,3,1] 0) 2 5) 0 5) 1 5) 5 3) 3 0) 0 4) 1 4) 3 4) 4 2) 5 1) 3 2) 0 2 k4137 k4142 (by decide +kernel)
theorem k4144 : Valid (split (split (split (split (split (split (split (split (split (split (root ![0,2,4,3,1] 0) 2 5) 0 5) 1 5) 5 3) 3 0) 0 4) 1 4) 3 4) 4 2) 5 1) := glue (split (split (split (split (split (split (split (split (split (split (root ![0,2,4,3,1] 0) 2 5) 0 5) 1 5) 5 3) 3 0) 0 4) 1 4) 3 4) 4 2) 5 1) 2 3 k4135 k4143 (by decide +kernel)
theorem k4145 : Valid (split (split (split (split (split (split (split (split (split (root ![0,2,4,3,1] 0) 2 5) 0 5) 1 5) 5 3) 3 0) 0 4) 1 4) 3 4) 4 2) := glue (split (split (split (split (split (split (split (split (split (root ![0,2,4,3,1] 0) 2 5) 0 5) 1 5) 5 3) 3 0) 0 4) 1 4) 3 4) 4 2) 1 5 k4124 k4144 (by decide +kernel)
theorem k4146 : Valid (split (split (split (split (split (split (split (split (root ![0,2,4,3,1] 0) 2 5) 0 5) 1 5) 5 3) 3 0) 0 4) 1 4) 3 4) := glue (split (split (split (split (split (split (split (split (root ![0,2,4,3,1] 0) 2 5) 0 5) 1 5) 5 3) 3 0) 0 4) 1 4) 3 4) 2 4 k4083 k4145 (by decide +kernel)
def w4147 : Proof := (.fork 2 4
(.fork 0 5
(.fork 4 5
(G (-51164) 39246 76433 (-100) 100 (-100) 100 (-100) (-100) (-100) (-100) 100 100 (-100) (-100))
(.fork 3 4
(.fork 2 4
(G (-30424) 78436 54057 (-100) 100 (-100) (-100) 100 (-100) 100 100 100 100 (-100) (-100))
(.fork 2 5
(.fork 0 3
(.fork 1 5
(.fork 4 5
(G (-30447) 76684 56503 (-100) (-100) 100 (-100) (-100) 100 (-100) 100 (-100) 100 (-100) (-100))
(.fork 3 4
(T 65417 27083)
(G (-30525) 76965 56076 (-100) (-100) 100 (-100) (-100) 100 (-100) 100 (-100) 100 (-100) (-100))))
(G (-51991) 73405 43688 100 (-100) (-100) (-100) (-100) 100 (-100) (-100) 100 (-100) 100 (-100)))
(T 62292 27083))
(G (-26421) 73770 62128 (-100) (-100) 100 (-100) (-100) 100 100 (-100) (-100) 100 100 100)))
(G (-55562) 38843 73513 (-100) 100 (-100) 100 (-100) (-100) (-100) (-100) 100 100 (-100) (-100))))
(.fork 0 3
(.fork 3 4
(.fork 2 4
(G (-29364) 78693 54269 (-100) 100 (-100) (-100) 100 (-100) 100 100 100 100 (-100) (-100))
(G (-25955) 73784 62308 (-100) (-100) 100 (-100) (-100) 100 100 (-100) (-100) 100 100 100))
(G (-56365) 38083 73298 (-100) 100 (-100) 100 (-100) (-100) (-100) (-100) 100 100 (-100) (-100)))
(.fork 0 2
(.fork 2 4
(G (-28135) 79295 54044 (-100) 100 (-100) (-100) 100 (-100) 100 100 100 100 (-100) (-100))
(G (-24390) 75105 61355 (-100) (-100) 100 (-100) (-100) 100 100 (-100) (-100) 100 100 100))
(G (-49167) 83635 24243 100 (-100) (-100) (-100) 100 (-100) (-100) 100 (-100) (-100) (-100) 100))))
(.fork 0 5
(G (-24719) 68541 68492 (-80) (-100) 80 (-80) (-80) 100 100 (-100) (-100) 100 100 100)
(.fork 0 2
(G (-21387) 74468 63223 (-100) (-100) 100 (-100) (-100) 100 100 (-100) (-100) 100 100 100)
(.fork 0 3
(G (-55006) 39968 73327 (-100) 100 (-100) 100 (-100) (-100) (-100) (-100) 100 100 (-100) (-100))
(.fork 0 4
(G (-22342) 75651 61463 (-100) (-100) 100 (-100) (-100) 100 100 (-100) (-100) 100 100 100)
(.fork 0 5
(G (-35569) 93412 3011 100 86 86 100 (-100) (-100) (-60) (-100) 60 (-100) (-100) 100)
(.fork 0 1
(G (-35150) 93604 1639 100 86 86 100 (-100) (-100) (-60) (-100) 60 (-100) (-100) 100)
(.fork 0 2
(G (-35855) 93323 2284 100 86 86 100 (-100) (-100) (-60) (-100) 60 (-100) (-100) 100)
(G (-10170) 78164 61538 100 100 100 100 100 100 100 (-100) (-100) (-100) 100 (-100))))))))))
theorem k4148 : Valid (split (split (split (split (split (split (split (split (split (root ![0,2,4,3,1] 0) 2 5) 0 5) 1 5) 5 3) 3 0) 0 4) 1 4) 4 3) 1 3) := sound (split (split (split (split (split (split (split (split (split (root ![0,2,4,3,1] 0) 2 5) 0 5) 1 5) 5 3) 3 0) 0 4) 1 4) 4 3) 1 3) w4147 (by decide +kernel)
def w4149 : Proof := (.fork 2 4
(.fork 0 5
(.fork 4 5
(G (-49774) 43203 75207 (-100) 100 (-100) 100 (-100) (-100) (-100) (-100) 100 100 (-100) (-100))
(.fork 2 4
(T 65135 26042)
(.fork 2 5
(T 62865 26042)
(G (-25652) 74255 61872 (-100) (-100) 100 (-100) (-100) 100 100 (-100) (-100) 100 100 100))))
(.fork 0 2
(.fork 2 4
(T 64375 20833)
(G (-24718) 75128 61195 (-100) (-100) 100 (-100) (-100) 100 100 (-100) (-100) 100 100 100))
(G (-47866) 84115 25171 100 (-100) (-100) (-100) 100 (-100) (-100) 100 (-100) (-100) (-100) 100)))
(.fork 0 5
(G (-24631) 67533 69517 (-66) (-100) 66 (-66) (-66) 100 100 (-100) (-100) 100 100 100)
(.fork 0 2
(G (-20987) 75641 61951 (-100) (-100) 100 (-100) (-100) 100 100 (-100) (-100) 100 100 100)
(.fork 0 4
(G (-22674) 75682 61303 (-100) (-100) 100 (-100) (-100) 100 100 (-100) (-100) 100 100 100)
(.fork 0 1
(G (-22845) 75716 61198 (-100) (-100) 100 (-100) (-100) 100 100 (-100) (-100) 100 100 100)
(.fork 0 5
(G (-35897) 93256 3832 100 86 86 100 (-100) (-100) (-60) (-100) 60 (-100) (-100) 100)
(.fork 0 2
(G (-35300) 93505 3259 100 86 86 100 (-100) (-100) (-60) (-100) 60 (-100) (-100) 100)
(G (-43984) 87032 22154 100 (-100) (-100) (-100) 100 (-100) (-100) 100 (-100) (-100) (-100) 100))))))))
theorem k4150 : Valid (split (split (split (split (split (split (split (split (split (split (root ![0,2,4,3,1] 0) 2 5) 0 5) 1 5) 5 3) 3 0) 0 4) 1 4) 4 3) 3 1) 1 5) := sound (split (split (split (split (split (split (split (split (split (split (root ![0,2,4,3,1] 0) 2 5) 0 5) 1 5) 5 3) 3 0) 0 4) 1 4) 4 3) 3 1) 1 5) w4149 (by decide +kernel)
def w4151 : Proof := (.fork 2 4
(.fork 1 2
(.fork 0 2
(.fork 2 4
(T 67219 17708)
(G (-47449) 76592 43385 100 (-100) (-100) (-100) (-100) 100 (-100) (-100) 100 (-100) 100 (-100)))
(.fork 0 5
(T 65229 16667)
(.fork 0 3
(.fork 3 4
(.fork 1 4
(G (-14338) 77110 62036 100 100 100 100 100 100 100 (-100) (-100) (-100) 100 (-100))
(G (-24787) 77174 58564 (-100) (-100) 100 (-100) (-100) 100 100 (-100) (-100) 100 100 100))
(G (-24223) 76756 59345 (-100) (-100) 100 (-100) (-100) 100 100 (-100) (-100) 100 100 100))
(.fork 0 4
(.fork 1 4
(G (-13483) 77682 61512 100 100 100 100 100 100 100 (-100) (-100) (-100) 100 (-100))
(G (-22568) 78894 57152 (-100) (-100) 100 (-100) (-100) 100 100 (-100) (-100) (-100) 100 (-100)))
(G (-21291) 79481 56828 (-100) (-100) 100 (-100) (-100) 100 100 (-100) (-100) (-100) 100 (-100))))))
(.fork 1 3
(.fork 0 5
(T 67031 17708)
(G (-22703) 93819 26127 (-100) 100 (-100) 40 (-40) (-100) (-100) (-100) 100 40 40 100))
(G (-30561) 94207 13826 (-86) 86 (-100) 100 (-100) (-100) (-60) (-100) 60 (-100) (-100) 100)))
(.fork 0 2
(G (-11035) 87205 47681 (-100) 100 (-100) 100 100 100 (-100) (-100) 100 100 (-100) (-100))
(.fork 1 4
(.fork 0 4
(G (-46156) 77356 43425 100 (-100) (-100) (-100) (-100) 100 (-100) (-100) 100 (-100) 100 (-100))
(.fork 0 5
(G (-22459) 76841 59926 (-100) (-100) 100 (-100) (-100) 100 100 (-100) (-100) 100 100 100)
(.fork 0 2
(G (-21205) 77774 59174 (-100) (-100) 100 (-100) (-100) 100 100 (-100) (-100) 100 100 100)
(G (-20130) 79325 57465 (-100) (-100) 100 (-100) (-100) 100 100 (-100) (-100) (-100) 100 (-100)))))
(G (-22897) 80604 54578 (-100) (-100) 100 (-100) (-100) 100 (-100) 100 (-100) 100 (-100) (-100)))))
theorem k4152 : Valid (split (split (split (split (split (split (split (split (split (split (root ![0,2,4,3,1] 0) 2 5) 0 5) 1 5) 5 3) 3 0) 0 4) 1 4) 4 3) 3 1) 5 1) := sound (split (split (split (split (split (split (split (split (split (split (root ![0,2,4,3,1] 0) 2 5) 0 5) 1 5) 5 3) 3 0) 0 4) 1 4) 4 3) 3 1) 5 1) w4151 (by decide +kernel)
theorem k4153 : Valid (split (split (split (split (split (split (split (split (split (root ![0,2,4,3,1] 0) 2 5) 0 5) 1 5) 5 3) 3 0) 0 4) 1 4) 4 3) 3 1) := glue (split (split (split (split (split (split (split (split (split (root ![0,2,4,3,1] 0) 2 5) 0 5) 1 5) 5 3) 3 0) 0 4) 1 4) 4 3) 3 1) 1 5 k4150 k4152 (by decide +kernel)
theorem k4154 : Valid (split (split (split (split (split (split (split (split (root ![0,2,4,3,1] 0) 2 5) 0 5) 1 5) 5 3) 3 0) 0 4) 1 4) 4 3) := glue (split (split (split (split (split (split (split (split (root ![0,2,4,3,1] 0) 2 5) 0 5) 1 5) 5 3) 3 0) 0 4) 1 4) 4 3) 1 3 k4148 k4153 (by decide +kernel)
theorem k4155 : Valid (split (split (split (split (split (split (split (root ![0,2,4,3,1] 0) 2 5) 0 5) 1 5) 5 3) 3 0) 0 4) 1 4) := glue (split (split (split (split (split (split (split (root ![0,2,4,3,1] 0) 2 5) 0 5) 1 5) 5 3) 3 0) 0 4) 1 4) 3 4 k4146 k4154 (by decide +kernel)
def w4156 : Proof := (.fork 1 5
(.fork 3 4
(.fork 4 5
(.fork 0 5
(G (-25882) 82246 50653 (-100) (-100) 100 (-100) 66 (-66) (-66) 66 (-100) 100 (-100) (-100))
(.fork 0 2
(G (-20358) 74985 62950 (-100) (-100) 100 (-100) (-100) 100 100 (-100) (-100) 100 100 100)
(G (-21867) 78788 57570 (-100) (-100) 100 (-100) (-100) 100 (-100) 100 (-100) 100 (-100) (-100))))
(.fork 0 2
(G (-10551) 87577 47105 (-100) 100 (-100) 100 100 100 (-100) (-100) 100 100 (-100) (-100))
(G (-21486) 79994 56030 (-100) (-100) 100 (-100) (-100) 100 (-100) 100 (-100) 100 (-100) (-100))))
(.fork 0 5
(G (-24118) 67647 69586 (-80) (-100) 80 (-80) (-80) 100 100 (-100) (-100) 100 100 100)
(.fork 0 2
(G (-20829) 73749 64243 (-100) (-100) 100 (-100) (-100) 100 100 (-100) (-100) 100 100 100)
(G (-22488) 77873 58567 (-100) (-100) 100 (-100) (-100) 100 (-100) 100 (-100) 100 (-100) (-100)))))
(.fork 1 3
(.fork 3 4
(.fork 0 2
(G (-30888) 83139 46194 (-100) (-100) 100 (-100) 100 (-100) 100 100 100 100 (-100) (-100))
(G (-20056) 79982 56574 (-100) (-100) 100 (-100) (-100) 100 (-100) 100 (-100) 100 (-100) (-100)))
(.fork 0 2
(G (-61239) 28644 73684 100 100 100 100 (-100) (-100) (-100) (-100) 100 100 (-100) (-100))
(G (-21271) 77986 58870 (-100) (-100) 100 (-100) (-100) 100 (-100) 100 (-100) 100 (-100) (-100))))
(.fork 0 2
(G (-31172) 83479 45383 (-100) (-100) 100 (-100) 100 (-100) 100 100 100 100 (-100) (-100))
(.fork 0 1
(G (-39130) 84478 36501 100 (-100) (-100) (-100) (-100) 100 (-100) (-100) 100 (-100) 100 (-100))
(G (-17751) 80682 56349 (-100) (-100) 100 (-100) (-100) 100 (-100) 100 (-100) 100 (-100) (-100))))))
theorem k4157 : Valid (split (split (split (split (split (split (split (root ![0,2,4,3,1] 0) 2 5) 0 5) 1 5) 5 3) 3 0) 0 4) 4 1) := sound (split (split (split (split (split (split (split (root ![0,2,4,3,1] 0) 2 5) 0 5) 1 5) 5 3) 3 0) 0 4) 4 1) w4156 (by decide +kernel)
theorem k4158 : Valid (split (split (split (split (split (split (root ![0,2,4,3,1] 0) 2 5) 0 5) 1 5) 5 3) 3 0) 0 4) := glue (split (split (split (split (split (split (root ![0,2,4,3,1] 0) 2 5) 0 5) 1 5) 5 3) 3 0) 0 4) 1 4 k4155 k4157 (by decide +kernel)
def w4159 : Proof := (.fork 0 5
(.fork 1 5
(.fork 4 5
(G (-22612) 66844 70856 (-80) (-100) 80 (-80) (-80) 100 100 (-100) (-100) 100 100 100)
(.fork 2 4
(G (-20439) 77133 60272 (-100) (-100) 100 (-100) (-100) 100 (-100) 100 (-100) 100 (-100) (-100))
(G (-19364) 73017 65525 (-100) (-100) 100 (-100) (-100) 100 100 (-100) (-100) 100 100 100)))
(.fork 1 3
(.fork 2 4
(G (-19335) 77201 60550 (-100) (-100) 100 (-100) (-100) 100 (-100) 100 (-100) 100 (-100) (-100))
(G (-59084) 26809 76094 100 100 100 100 (-100) (-100) (-100) (-100) 100 100 (-100) (-100)))
(.fork 2 4
(.fork 1 4
(G (-16607) 78923 59122 (-100) (-100) 100 (-100) (-100) 100 (-100) 100 (-100) 100 (-100) (-100))
(G (-40061) 83463 37803 100 (-100) (-100) (-100) (-100) 100 (-100) (-100) 100 (-100) 100 (-100)))
(G (-57960) 26699 76993 100 100 100 100 (-100) (-100) (-100) (-100) 100 100 (-100) (-100)))))
(.fork 0 2
(.fork 1 3
(.fork 2 4
(G (-18032) 77479 60596 (-100) (-100) 100 (-100) (-100) 100 (-100) 100 (-100) 100 (-100) (-100))
(G (-60461) 26752 75025 100 100 100 100 (-100) (-100) (-100) (-100) 100 100 (-100) (-100)))
(.fork 2 4
(.fork 1 4
(G (-15191) 79219 59106 (-100) (-100) 100 (-100) (-100) 100 (-100) 100 (-100) 100 (-100) (-100))
(G (-4426) 88623 46113 (-100) 100 (-100) 100 100 100 (-100) (-100) 100 100 (-100) (-100)))
(G (-59298) 26672 75976 100 100 100 100 (-100) (-100) (-100) (-100) 100 100 (-100) (-100))))
(G (-13924) 92493 35372 (-100) (-100) 100 100 100 100 (-100) 100 (-100) 100 (-100) (-100))))
theorem k4160 : Valid (split (split (split (split (split (split (root ![0,2,4,3,1] 0) 2 5) 0 5) 1 5) 5 3) 3 0) 4 0) := sound (split (split (split (split (split (split (root ![0,2,4,3,1] 0) 2 5) 0 5) 1 5) 5 3) 3 0) 4 0) w4159 (by decide +kernel)
theorem k4161 : Valid (split (split (split (split (split (root ![0,2,4,3,1] 0) 2 5) 0 5) 1 5) 5 3) 3 0) := glue (split (split (split (split (split (root ![0,2,4,3,1] 0) 2 5) 0 5) 1 5) 5 3) 3 0) 0 4 k4158 k4160 (by decide +kernel)
theorem k4162 : Valid (split (split (split (split (root ![0,2,4,3,1] 0) 2 5) 0 5) 1 5) 5 3) := glue (split (split (split (split (root ![0,2,4,3,1] 0) 2 5) 0 5) 1 5) 5 3) 0 3 k4081 k4161 (by decide +kernel)
end Tetra.Far.Fast
