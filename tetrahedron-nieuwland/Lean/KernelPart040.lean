import KernelTree
namespace Tetra.Far.Fast
set_option maxHeartbeats 2000000
set_option maxRecDepth 8192
-- 796 terminal cells.
def w5610 : Proof := (.fork 1 3
(E 8455 (-32701) 94123)
(.fork 1 4
(.fork 2 4
(.fork 0 4
(.fork 3 4
(T 77458 (-16667))
(.fork 2 3
(.fork 1 3
(E 11922 (-31721) 94083)
(T 73292 (-25000)))
(T 73292 (-20833))))
(.fork 2 3
(.fork 0 1
(.fork 1 3
(G 58 92514 37963 100 100 100 100 100 100 100 (-100) (-100) (-100) (-100) 100)
(T 69500 (-25000)))
(G 696 92630 37673 100 100 100 100 100 100 100 (-100) (-100) (-100) (-100) 100))
(.fork 0 1
(T 69500 (-20833))
(G (-449) 91318 40753 100 100 100 100 100 100 100 (-100) (-100) (-100) (-100) 100))))
(.fork 2 3
(G (-12526) 91966 37220 100 (-100) (-100) 100 (-100) (-100) (-100) (-100) 100 (-100) 100 (-100))
(.fork 0 2
(.fork 1 2
(E 36021 (-37142) 85574)
(G (-12534) 90103 41526 100 (-100) (-100) 100 (-100) (-100) (-100) (-100) 100 (-100) 100 (-100)))
(G (-11897) 91103 39480 100 (-100) (-100) 100 (-100) (-100) (-100) (-100) 100 (-100) 100 (-100)))))
(G 1712 90562 42375 (-100) 100 (-100) 100 100 100 (-100) (-100) 100 100 (-100) (-100))))
theorem k5611 : Valid (split (split (split (split (split (root ![0,3,4,2,1] 0) 2 5) 0 5) 1 5) 5 3) 0 3) := sound (split (split (split (split (split (root ![0,3,4,2,1] 0) 2 5) 0 5) 1 5) 5 3) 0 3) w5610 (by decide +kernel)
def w5612 : Proof := (.fork 0 5
(T 67417 (-20833))
(.fork 0 4
(T 69875 (-14583))
(.fork 0 3
(.fork 1 3
(E (-38559) (-42823) 81728)
(.fork 2 5
(G (-16583) 89681 41017 40 100 40 40 40 100 (-100) (-100) 100 (-100) 100 (-100))
(.fork 1 2
(E (-36666) (-44965) 81448)
(.fork 1 5
(.fork 0 2
(T 69875 (-8333))
(G (-5504) 83931 54086 100 100 100 100 100 100 100 (-100) (-100) (-100) 100 (-100)))
(.fork 0 1
(T 71771 (-6250))
(.fork 0 2
(T 71010 (-7292))
(G (-6064) 83907 54063 100 100 100 100 100 100 100 (-100) (-100) (-100) 100 (-100))))))))
(.fork 0 2
(.fork 2 5
(G (-16921) 89111 42106 40 100 40 40 40 100 (-100) (-100) 100 (-100) 100 (-100))
(.fork 1 2
(E (-38588) (-46342) 79771)
(.fork 1 5
(.fork 2 3
(G (-5966) 83278 55038 100 100 100 100 100 100 100 (-100) (-100) (-100) 100 (-100))
(T 67979 (-6250)))
(.fork 1 3
(.fork 2 3
(G (-6519) 83253 55012 100 100 100 100 100 100 100 (-100) (-100) (-100) 100 (-100))
(T 69115 (-5208)))
(T 69875 (-4167))))))
(G (-29200) 94726 13207 100 100 100 100 (-100) (-100) 100 (-100) (-100) (-100) 100 (-100))))))
theorem k5613 : Valid (split (split (split (split (split (split (split (split (split (split (root ![0,3,4,2,1] 0) 2 5) 0 5) 1 5) 5 3) 3 0) 0 4) 1 4) 2 4) 3 4) 4 5) := sound (split (split (split (split (split (split (split (split (split (split (root ![0,3,4,2,1] 0) 2 5) 0 5) 1 5) 5 3) 3 0) 0 4) 1 4) 2 4) 3 4) 4 5) w5612 (by decide +kernel)
def w5614 : Proof := (.fork 0 4
(T 79917 (-8333))
(.fork 0 5
(T 74042 (-10417))
(.fork 0 3
(.fork 1 3
(E (-47581) (-43771) 76290)
(.fork 2 4
(G (-30437) 94299 13465 100 100 100 100 (-100) (-100) 100 (-100) (-100) (-100) 100 (-100))
(.fork 1 2
(E (-43924) (-45507) 77458)
(.fork 1 4
(E (-58719) (-44275) 67762)
(.fork 0 1
(T 72812 (-5208))
(.fork 0 2
(T 72052 (-6250))
(G (-6683) 83722 54277 100 100 100 100 100 100 100 (-100) (-100) (-100) 100 (-100))))))))
(.fork 0 2
(.fork 2 4
(G (-31490) 93901 13824 100 100 100 100 (-100) (-100) 100 (-100) (-100) (-100) 100 (-100))
(.fork 1 2
(E (-45500) (-46784) 75770)
(.fork 1 4
(E (-59582) (-45367) 66271)
(.fork 1 3
(.fork 2 3
(G (-7130) 83069 55215 100 100 100 100 100 100 100 (-100) (-100) (-100) 100 (-100))
(T 70156 (-4167)))
(T 70917 (-3125))))))
(G (-31794) 93855 13432 100 100 100 100 (-100) (-100) 100 (-100) (-100) (-100) 100 (-100))))))
theorem k5615 : Valid (split (split (split (split (split (split (split (split (split (split (root ![0,3,4,2,1] 0) 2 5) 0 5) 1 5) 5 3) 3 0) 0 4) 1 4) 2 4) 3 4) 5 4) := sound (split (split (split (split (split (split (split (split (split (split (root ![0,3,4,2,1] 0) 2 5) 0 5) 1 5) 5 3) 3 0) 0 4) 1 4) 2 4) 3 4) 5 4) w5614 (by decide +kernel)
theorem k5616 : Valid (split (split (split (split (split (split (split (split (split (root ![0,3,4,2,1] 0) 2 5) 0 5) 1 5) 5 3) 3 0) 0 4) 1 4) 2 4) 3 4) := glue (split (split (split (split (split (split (split (split (split (root ![0,3,4,2,1] 0) 2 5) 0 5) 1 5) 5 3) 3 0) 0 4) 1 4) 2 4) 3 4) 4 5 k5613 k5615 (by decide +kernel)
def w5617 : Proof := (G (-3159) 91366 40524 100 (-100) (-100) 100 (-100) (-100) 100 100 100 (-100) 100 (-100))
theorem k5618 : Valid (split (split (split (split (split (split (split (split (split (split (root ![0,3,4,2,1] 0) 2 5) 0 5) 1 5) 5 3) 3 0) 0 4) 1 4) 2 4) 4 3) 1 3) := sound (split (split (split (split (split (split (split (split (split (split (root ![0,3,4,2,1] 0) 2 5) 0 5) 1 5) 5 3) 3 0) 0 4) 1 4) 2 4) 4 3) 1 3) w5617 (by decide +kernel)
def w5619 : Proof := (T 65708 (-20833))
theorem k5620 : Valid (split (split (split (split (split (split (split (split (split (split (split (root ![0,3,4,2,1] 0) 2 5) 0 5) 1 5) 5 3) 3 0) 0 4) 1 4) 2 4) 4 3) 3 1) 0 5) := sound (split (split (split (split (split (split (split (split (split (split (split (root ![0,3,4,2,1] 0) 2 5) 0 5) 1 5) 5 3) 3 0) 0 4) 1 4) 2 4) 4 3) 3 1) 0 5) w5619 (by decide +kernel)
def w5621 : Proof := (.fork 1 4
(G (-2348) 90486 42505 100 100 100 100 100 100 100 (-100) (-100) (-100) (-100) 100)
(.fork 1 3
(.fork 0 3
(T 66365 (-17708))
(.fork 4 5
(.fork 0 5
(T 63427 (-17708))
(.fork 0 1
(T 66031 (-15625))
(G (-2636) 89742 44040 100 100 100 100 100 100 100 (-100) (-100) (-100) (-100) 100)))
(.fork 0 1
(T 68875 (-14583))
(G (-3112) 89903 43678 100 100 100 100 100 100 100 (-100) (-100) (-100) (-100) 100))))
(.fork 1 5
(.fork 4 5
(.fork 0 5
(T 63146 (-16667))
(.fork 0 3
(T 65750 (-14583))
(G (-47285) 86909 14523 100 (-100) (-100) 100 100 100 100 100 100 (-100) 100 (-100))))
(.fork 0 3
(T 68594 (-13542))
(G (-47710) 86660 14621 100 (-100) (-100) 100 100 100 100 100 100 (-100) 100 (-100))))
(.fork 1 2
(.fork 0 3
(T 69969 (-11458))
(.fork 0 2
(T 69635 (-11458))
(G (-24476) 84727 47141 (-100) 100 (-100) (-100) 100 (-100) 100 100 100 100 (-100) (-100))))
(G (-25335) 84683 46764 (-100) 100 (-100) (-100) 100 (-100) 100 100 100 100 (-100) (-100))))))
theorem k5622 : Valid (split (split (split (split (split (split (split (split (split (split (split (split (split (root ![0,3,4,2,1] 0) 2 5) 0 5) 1 5) 5 3) 3 0) 0 4) 1 4) 2 4) 4 3) 3 1) 5 0) 0 4) 2 3) := sound (split (split (split (split (split (split (split (split (split (split (split (split (split (root ![0,3,4,2,1] 0) 2 5) 0 5) 1 5) 5 3) 3 0) 0 4) 1 4) 2 4) 4 3) 3 1) 5 0) 0 4) 2 3) w5621 (by decide +kernel)
def w5623 : Proof := (.fork 1 4
(E (-25163) (-42133) 87130)
(.fork 2 5
(.fork 1 5
(G (-47219) 86808 15323 100 (-100) (-100) 100 100 100 100 100 100 (-100) 100 (-100))
(.fork 1 2
(.fork 0 2
(T 67885 (-11458))
(.fork 0 3
(T 68594 (-11458))
(G (-4947) 84256 53633 100 100 100 100 100 100 100 (-100) (-100) (-100) 100 (-100))))
(.fork 1 3
(.fork 0 3
(T 69875 (-10417))
(G (-24807) 84530 47322 (-100) 100 (-100) (-100) 100 (-100) 100 100 100 100 (-100) (-100)))
(G (-25548) 84468 47037 (-100) 100 (-100) (-100) 100 (-100) 100 100 100 100 (-100) (-100)))))
(.fork 1 2
(G (-4624) 88266 46773 100 100 100 100 100 100 100 (-100) (-100) (-100) (-100) 100)
(.fork 1 5
(.fork 0 2
(T 70729 (-8333))
(.fork 0 5
(T 69021 (-10417))
(.fork 0 3
(T 69729 (-10417))
(G (-5706) 83993 53968 100 100 100 100 100 100 100 (-100) (-100) (-100) 100 (-100)))))
(.fork 1 3
(.fork 0 2
(T 72198 (-7292))
(.fork 0 3
(T 71010 (-9375))
(G (-25441) 84519 47003 (-100) 100 (-100) (-100) 100 (-100) 100 100 100 100 (-100) (-100))))
(.fork 0 1
(T 73052 (-5208))
(.fork 0 2
(T 72292 (-6250))
(G (-25719) 84516 46857 (-100) 100 (-100) (-100) 100 (-100) 100 100 100 100 (-100) (-100)))))))))
theorem k5624 : Valid (split (split (split (split (split (split (split (split (split (split (split (split (split (root ![0,3,4,2,1] 0) 2 5) 0 5) 1 5) 5 3) 3 0) 0 4) 1 4) 2 4) 4 3) 3 1) 5 0) 0 4) 3 2) := sound (split (split (split (split (split (split (split (split (split (split (split (split (split (root ![0,3,4,2,1] 0) 2 5) 0 5) 1 5) 5 3) 3 0) 0 4) 1 4) 2 4) 4 3) 3 1) 5 0) 0 4) 3 2) w5623 (by decide +kernel)
theorem k5625 : Valid (split (split (split (split (split (split (split (split (split (split (split (split (root ![0,3,4,2,1] 0) 2 5) 0 5) 1 5) 5 3) 3 0) 0 4) 1 4) 2 4) 4 3) 3 1) 5 0) 0 4) := glue (split (split (split (split (split (split (split (split (split (split (split (split (root ![0,3,4,2,1] 0) 2 5) 0 5) 1 5) 5 3) 3 0) 0 4) 1 4) 2 4) 4 3) 3 1) 5 0) 0 4) 2 3 k5622 k5624 (by decide +kernel)
def w5626 : Proof := (.fork 3 4
(.fork 4 5
(.fork 1 5
(G (-20026) 87273 44523 100 100 100 100 100 100 (-100) 100 (-100) 100 (-100) (-100))
(.fork 0 2
(T 64990 (-15625))
(G (-21389) 84654 48747 (-100) 100 (-100) (-100) 100 (-100) 100 100 100 100 (-100) (-100))))
(.fork 1 4
(G (-21731) 87064 44132 100 100 100 100 100 100 (-100) 100 (-100) 100 (-100) (-100))
(.fork 0 2
(T 66125 (-14583))
(G (-22025) 84718 48350 (-100) 100 (-100) (-100) 100 (-100) 100 100 100 100 (-100) (-100)))))
(.fork 3 5
(.fork 1 5
(G (-19809) 87418 44337 100 100 100 100 100 100 (-100) 100 (-100) 100 (-100) (-100))
(.fork 0 2
(T 64896 (-16667))
(G (-21130) 84751 48690 (-100) 100 (-100) (-100) 100 (-100) 100 100 100 100 (-100) (-100))))
(.fork 2 3
(.fork 0 3
(T 64656 (-19792))
(.fork 0 2
(T 64443 (-18229))
(G (-20959) 84905 48495 (-100) 100 (-100) (-100) 100 (-100) 100 100 100 100 (-100) (-100))))
(.fork 0 2
(T 65938 (-16667))
(.fork 0 3
(T 64870 (-17188))
(G (-21378) 84765 48557 (-100) 100 (-100) (-100) 100 (-100) 100 100 100 100 (-100) (-100)))))))
theorem k5627 : Valid (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (root ![0,3,4,2,1] 0) 2 5) 0 5) 1 5) 5 3) 3 0) 0 4) 1 4) 2 4) 4 3) 3 1) 5 0) 4 0) 2 3) 0 3) 1 3) := sound (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (root ![0,3,4,2,1] 0) 2 5) 0 5) 1 5) 5 3) 3 0) 0 4) 1 4) 2 4) 4 3) 3 1) 5 0) 4 0) 2 3) 0 3) 1 3) w5626 (by decide +kernel)
def w5628 : Proof := (.fork 1 5
(.fork 4 5
(.fork 3 5
(G (-45410) 87974 14087 100 (-100) (-100) 100 100 100 100 100 100 (-100) 100 (-100))
(.fork 0 2
(T 64708 (-14583))
(G (-21487) 84446 49063 (-100) 100 (-100) (-100) 100 (-100) 100 100 100 100 (-100) (-100))))
(.fork 3 4
(G (-47644) 86724 14459 100 (-100) (-100) 100 100 100 100 100 100 (-100) 100 (-100))
(.fork 0 2
(T 65844 (-13542))
(G (-22120) 84511 48668 (-100) 100 (-100) (-100) 100 (-100) 100 100 100 100 (-100) (-100)))))
(.fork 1 2
(.fork 3 4
(.fork 2 4
(.fork 4 5
(.fork 0 1
(T 67099 (-10938))
(G (-4147) 84389 53491 100 100 100 100 100 100 100 (-100) (-100) (-100) 100 (-100)))
(.fork 1 4
(G (-4845) 84214 53708 100 100 100 100 100 100 100 (-100) (-100) (-100) 100 (-100))
(.fork 0 1
(T 68021 (-10417))
(G (-4683) 84247 53670 100 100 100 100 100 100 100 (-100) (-100) (-100) 100 (-100)))))
(.fork 0 2
(T 67740 (-11458))
(.fork 0 1
(T 67099 (-10938))
(G (-4076) 84394 53488 100 100 100 100 100 100 100 (-100) (-100) (-100) 100 (-100)))))
(.fork 0 2
(T 68073 (-11458))
(.fork 0 1
(T 67432 (-10938))
(G (-22836) 84476 48398 (-100) 100 (-100) (-100) 100 (-100) 100 100 100 100 (-100) (-100)))))
(.fork 1 4
(G (-20160) 87674 43668 (-100) 100 (-100) (-100) 100 (-100) 100 100 100 (-100) (-100) 100)
(G (-28547) 95659 5864 (-100) 100 (-100) 100 (-100) (-100) (-100) (-100) 100 (-100) (-100) 100))))
theorem k5629 : Valid (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (root ![0,3,4,2,1] 0) 2 5) 0 5) 1 5) 5 3) 3 0) 0 4) 1 4) 2 4) 4 3) 3 1) 5 0) 4 0) 2 3) 0 3) 3 1) := sound (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (root ![0,3,4,2,1] 0) 2 5) 0 5) 1 5) 5 3) 3 0) 0 4) 1 4) 2 4) 4 3) 3 1) 5 0) 4 0) 2 3) 0 3) 3 1) w5628 (by decide +kernel)
theorem k5630 : Valid (split (split (split (split (split (split (split (split (split (split (split (split (split (split (root ![0,3,4,2,1] 0) 2 5) 0 5) 1 5) 5 3) 3 0) 0 4) 1 4) 2 4) 4 3) 3 1) 5 0) 4 0) 2 3) 0 3) := glue (split (split (split (split (split (split (split (split (split (split (split (split (split (split (root ![0,3,4,2,1] 0) 2 5) 0 5) 1 5) 5 3) 3 0) 0 4) 1 4) 2 4) 4 3) 3 1) 5 0) 4 0) 2 3) 0 3) 1 3 k5627 k5629 (by decide +kernel)
def w5631 : Proof := (.fork 0 2
(.fork 1 5
(G (-47285) 86864 14793 100 (-100) (-100) 100 100 100 100 100 100 (-100) 100 (-100))
(.fork 1 2
(.fork 2 4
(.fork 4 5
(.fork 1 3
(G (-4389) 84057 53992 100 100 100 100 100 100 100 (-100) (-100) (-100) 100 (-100))
(T 66151 (-9896)))
(.fork 1 4
(G (-5072) 83890 54191 100 100 100 100 100 100 100 (-100) (-100) (-100) 100 (-100))
(.fork 1 3
(G (-4921) 83918 54163 100 100 100 100 100 100 100 (-100) (-100) (-100) 100 (-100))
(T 67073 (-9375)))))
(.fork 2 3
(.fork 1 3
(G (-4323) 84061 53991 100 100 100 100 100 100 100 (-100) (-100) (-100) 100 (-100))
(T 66151 (-9896)))
(T 66792 (-10417))))
(.fork 1 4
(.fork 4 5
(G (-16981) 79757 57884 (-100) 100 (-100) 30 (-30) (-100) 80 80 100 (-100) (-100) 100)
(.fork 2 4
(G (-5378) 83803 54296 100 100 100 100 100 100 100 (-100) (-100) (-100) 100 (-100))
(G (-20361) 87323 44272 (-100) 100 (-100) (-100) 100 (-100) 100 100 100 (-100) (-100) 100)))
(.fork 1 3
(G (-20230) 87331 44318 (-100) 100 (-100) (-100) 100 (-100) 100 100 100 (-100) (-100) 100)
(T 68500 (-6250))))))
(G (-28648) 94956 12751 100 100 100 100 (-100) (-100) 100 (-100) (-100) (-100) 100 (-100)))
theorem k5632 : Valid (split (split (split (split (split (split (split (split (split (split (split (split (split (split (root ![0,3,4,2,1] 0) 2 5) 0 5) 1 5) 5 3) 3 0) 0 4) 1 4) 2 4) 4 3) 3 1) 5 0) 4 0) 2 3) 3 0) := sound (split (split (split (split (split (split (split (split (split (split (split (split (split (split (root ![0,3,4,2,1] 0) 2 5) 0 5) 1 5) 5 3) 3 0) 0 4) 1 4) 2 4) 4 3) 3 1) 5 0) 4 0) 2 3) 3 0) w5631 (by decide +kernel)
theorem k5633 : Valid (split (split (split (split (split (split (split (split (split (split (split (split (split (root ![0,3,4,2,1] 0) 2 5) 0 5) 1 5) 5 3) 3 0) 0 4) 1 4) 2 4) 4 3) 3 1) 5 0) 4 0) 2 3) := glue (split (split (split (split (split (split (split (split (split (split (split (split (split (root ![0,3,4,2,1] 0) 2 5) 0 5) 1 5) 5 3) 3 0) 0 4) 1 4) 2 4) 4 3) 3 1) 5 0) 4 0) 2 3) 0 3 k5630 k5632 (by decide +kernel)
def w5634 : Proof := (.fork 2 5
(.fork 1 5
(G (-47919) 86260 16218 100 (-100) (-100) 100 100 100 100 100 100 (-100) 100 (-100))
(.fork 1 2
(.fork 2 4
(.fork 3 4
(G (-5421) 83603 54600 100 100 100 100 100 100 100 (-100) (-100) (-100) 100 (-100))
(T 66698 (-9375)))
(T 65990 (-9375)))
(.fork 1 3
(.fork 3 4
(.fork 4 5
(T 67125 (-8333))
(.fork 2 4
(.fork 1 4
(G (-5879) 83576 54593 100 100 100 100 100 100 100 (-100) (-100) (-100) 100 (-100))
(T 67760 (-8333)))
(T 67786 (-7813))))
(T 67979 (-8333)))
(G (-25250) 83950 48113 (-100) 100 (-100) (-100) 100 (-100) 100 100 100 100 (-100) (-100)))))
(.fork 1 2
(G (-4972) 87405 48329 100 100 100 100 100 100 100 (-100) (-100) (-100) (-100) 100)
(.fork 1 5
(.fork 2 4
(.fork 4 5
(T 67125 (-8333))
(.fork 3 4
(G (-6170) 83343 54917 100 100 100 100 100 100 100 (-100) (-100) (-100) 100 (-100))
(T 67833 (-8333))))
(T 68833 (-6250)))
(.fork 1 3
(.fork 2 4
(.fork 3 4
(G (-25138) 84008 48071 (-100) 100 (-100) (-100) 100 (-100) 100 100 100 100 (-100) (-100))
(T 69115 (-7292)))
(T 70302 (-5208)))
(.fork 1 4
(.fork 2 4
(G (-25417) 84003 47931 (-100) 100 (-100) (-100) 100 (-100) 100 100 100 100 (-100) (-100))
(T 70396 (-4167)))
(T 71156 (-3125)))))))
theorem k5635 : Valid (split (split (split (split (split (split (split (split (split (split (split (split (split (split (root ![0,3,4,2,1] 0) 2 5) 0 5) 1 5) 5 3) 3 0) 0 4) 1 4) 2 4) 4 3) 3 1) 5 0) 4 0) 3 2) 0 2) := sound (split (split (split (split (split (split (split (split (split (split (split (split (split (split (root ![0,3,4,2,1] 0) 2 5) 0 5) 1 5) 5 3) 3 0) 0 4) 1 4) 2 4) 4 3) 3 1) 5 0) 4 0) 3 2) 0 2) w5634 (by decide +kernel)
def w5636 : Proof := (.fork 0 3
(.fork 1 5
(G (-48190) 86178 15845 100 (-100) (-100) 100 100 100 100 100 100 (-100) 100 (-100))
(.fork 1 3
(.fork 3 4
(.fork 4 5
(T 65938 (-8333))
(.fork 1 4
(G (-5927) 83399 54858 100 100 100 100 100 100 100 (-100) (-100) (-100) 100 (-100))
(T 66859 (-7813))))
(T 66792 (-8333)))
(.fork 1 4
(G (-20811) 87019 44660 (-100) 100 (-100) (-100) 100 (-100) 100 100 100 (-100) (-100) 100)
(T 68073 (-5208)))))
(G (-29450) 94646 13220 100 100 100 100 (-100) (-100) 100 (-100) (-100) (-100) 100 (-100)))
theorem k5637 : Valid (split (split (split (split (split (split (split (split (split (split (split (split (split (split (root ![0,3,4,2,1] 0) 2 5) 0 5) 1 5) 5 3) 3 0) 0 4) 1 4) 2 4) 4 3) 3 1) 5 0) 4 0) 3 2) 2 0) := sound (split (split (split (split (split (split (split (split (split (split (split (split (split (split (root ![0,3,4,2,1] 0) 2 5) 0 5) 1 5) 5 3) 3 0) 0 4) 1 4) 2 4) 4 3) 3 1) 5 0) 4 0) 3 2) 2 0) w5636 (by decide +kernel)
theorem k5638 : Valid (split (split (split (split (split (split (split (split (split (split (split (split (split (root ![0,3,4,2,1] 0) 2 5) 0 5) 1 5) 5 3) 3 0) 0 4) 1 4) 2 4) 4 3) 3 1) 5 0) 4 0) 3 2) := glue (split (split (split (split (split (split (split (split (split (split (split (split (split (root ![0,3,4,2,1] 0) 2 5) 0 5) 1 5) 5 3) 3 0) 0 4) 1 4) 2 4) 4 3) 3 1) 5 0) 4 0) 3 2) 0 2 k5635 k5637 (by decide +kernel)
theorem k5639 : Valid (split (split (split (split (split (split (split (split (split (split (split (split (root ![0,3,4,2,1] 0) 2 5) 0 5) 1 5) 5 3) 3 0) 0 4) 1 4) 2 4) 4 3) 3 1) 5 0) 4 0) := glue (split (split (split (split (split (split (split (split (split (split (split (split (root ![0,3,4,2,1] 0) 2 5) 0 5) 1 5) 5 3) 3 0) 0 4) 1 4) 2 4) 4 3) 3 1) 5 0) 4 0) 2 3 k5633 k5638 (by decide +kernel)
theorem k5640 : Valid (split (split (split (split (split (split (split (split (split (split (split (root ![0,3,4,2,1] 0) 2 5) 0 5) 1 5) 5 3) 3 0) 0 4) 1 4) 2 4) 4 3) 3 1) 5 0) := glue (split (split (split (split (split (split (split (split (split (split (split (root ![0,3,4,2,1] 0) 2 5) 0 5) 1 5) 5 3) 3 0) 0 4) 1 4) 2 4) 4 3) 3 1) 5 0) 0 4 k5625 k5639 (by decide +kernel)
theorem k5641 : Valid (split (split (split (split (split (split (split (split (split (split (root ![0,3,4,2,1] 0) 2 5) 0 5) 1 5) 5 3) 3 0) 0 4) 1 4) 2 4) 4 3) 3 1) := glue (split (split (split (split (split (split (split (split (split (split (root ![0,3,4,2,1] 0) 2 5) 0 5) 1 5) 5 3) 3 0) 0 4) 1 4) 2 4) 4 3) 3 1) 0 5 k5620 k5640 (by decide +kernel)
theorem k5642 : Valid (split (split (split (split (split (split (split (split (split (root ![0,3,4,2,1] 0) 2 5) 0 5) 1 5) 5 3) 3 0) 0 4) 1 4) 2 4) 4 3) := glue (split (split (split (split (split (split (split (split (split (root ![0,3,4,2,1] 0) 2 5) 0 5) 1 5) 5 3) 3 0) 0 4) 1 4) 2 4) 4 3) 1 3 k5618 k5641 (by decide +kernel)
theorem k5643 : Valid (split (split (split (split (split (split (split (split (root ![0,3,4,2,1] 0) 2 5) 0 5) 1 5) 5 3) 3 0) 0 4) 1 4) 2 4) := glue (split (split (split (split (split (split (split (split (root ![0,3,4,2,1] 0) 2 5) 0 5) 1 5) 5 3) 3 0) 0 4) 1 4) 2 4) 3 4 k5616 k5642 (by decide +kernel)
def w5644 : Proof := (G (-48499) 82845 28009 100 (-100) (-100) (-100) 100 (-100) (-100) 100 (-100) 100 100 100)
theorem k5645 : Valid (split (split (split (split (split (split (split (split (split (split (root ![0,3,4,2,1] 0) 2 5) 0 5) 1 5) 5 3) 3 0) 0 4) 1 4) 4 2) 2 3) 1 3) := sound (split (split (split (split (split (split (split (split (split (split (root ![0,3,4,2,1] 0) 2 5) 0 5) 1 5) 5 3) 3 0) 0 4) 1 4) 4 2) 2 3) 1 3) w5644 (by decide +kernel)
def w5646 : Proof := (G 112 89924 43746 100 100 100 100 100 100 100 (-100) (-100) (-100) (-100) 100)
theorem k5647 : Valid (split (split (split (split (split (split (split (split (split (split (split (split (root ![0,3,4,2,1] 0) 2 5) 0 5) 1 5) 5 3) 3 0) 0 4) 1 4) 4 2) 2 3) 3 1) 0 5) 1 5) := sound (split (split (split (split (split (split (split (split (split (split (split (split (root ![0,3,4,2,1] 0) 2 5) 0 5) 1 5) 5 3) 3 0) 0 4) 1 4) 4 2) 2 3) 3 1) 0 5) 1 5) w5646 (by decide +kernel)
def w5648 : Proof := (G (-1383) 89012 45552 100 100 100 100 100 100 100 (-100) (-100) (-100) (-100) 100)
theorem k5649 : Valid (split (split (split (split (split (split (split (split (split (split (split (split (split (root ![0,3,4,2,1] 0) 2 5) 0 5) 1 5) 5 3) 3 0) 0 4) 1 4) 4 2) 2 3) 3 1) 0 5) 5 1) 1 2) := sound (split (split (split (split (split (split (split (split (split (split (split (split (split (root ![0,3,4,2,1] 0) 2 5) 0 5) 1 5) 5 3) 3 0) 0 4) 1 4) 4 2) 2 3) 3 1) 0 5) 5 1) 1 2) w5648 (by decide +kernel)
def w5650 : Proof := (.fork 0 4
(.fork 1 4
(G (-3624) 88153 47074 100 100 100 100 100 100 100 (-100) (-100) (-100) (-100) 100)
(.fork 1 5
(G (-56531) 73696 37057 100 (-100) (-100) (-100) 100 (-100) (-100) (-100) 100 (-100) 100 (-100))
(.fork 1 2
(G (-57778) 72053 38341 100 (-100) (-100) (-100) 100 (-100) (-100) (-100) 100 (-100) 100 (-100))
(T 70260 (-7292)))))
(.fork 0 1
(.fork 1 5
(.fork 2 5
(T 65240 (-15625))
(.fork 2 4
(T 65427 (-13542))
(.fork 1 2
(.fork 0 2
(G (-2559) 88648 46206 100 100 100 100 100 100 100 (-100) (-100) (-100) (-100) 100)
(T 65000 (-13542)))
(T 65854 (-13542)))))
(.fork 1 2
(.fork 2 4
(T 66469 (-11458))
(G (-16200) 82177 54630 (-100) (-100) 100 (-100) (-100) 100 100 100 100 100 (-100) (-100)))
(T 68365 (-9375))))
(.fork 0 2
(.fork 2 5
(T 63438 (-16667))
(.fork 2 4
(T 63625 (-14583))
(.fork 1 2
(G (-2257) 88656 46207 100 100 100 100 100 100 100 (-100) (-100) (-100) (-100) 100)
(T 63625 (-14583)))))
(T 61635 (-17708)))))
theorem k5651 : Valid (split (split (split (split (split (split (split (split (split (split (split (split (split (split (root ![0,3,4,2,1] 0) 2 5) 0 5) 1 5) 5 3) 3 0) 0 4) 1 4) 4 2) 2 3) 3 1) 0 5) 5 1) 2 1) 3 4) := sound (split (split (split (split (split (split (split (split (split (split (split (split (split (split (root ![0,3,4,2,1] 0) 2 5) 0 5) 1 5) 5 3) 3 0) 0 4) 1 4) 4 2) 2 3) 3 1) 0 5) 5 1) 2 1) 3 4) w5650 (by decide +kernel)
def w5652 : Proof := (.fork 1 3
(G 26387 87752 40040 (-100) (-100) 100 100 100 100 100 (-100) (-100) (-100) (-100) 100)
(.fork 0 1
(.fork 1 5
(.fork 2 5
(T 66281 (-15625))
(.fork 1 2
(.fork 0 2
(G (-14351) 90144 40843 100 100 100 100 100 100 (-100) (-100) 100 100 (-100) (-100))
(T 66042 (-13542)))
(T 66896 (-13542))))
(G (-17304) 82336 54050 (-100) (-100) 100 (-100) (-100) 100 100 100 100 100 (-100) (-100)))
(.fork 0 2
(.fork 2 5
(T 64479 (-16667))
(.fork 1 2
(G (-13950) 90116 41043 100 100 100 100 100 100 (-100) (-100) 100 100 (-100) (-100))
(T 64667 (-14583))))
(T 62677 (-17708)))))
theorem k5653 : Valid (split (split (split (split (split (split (split (split (split (split (split (split (split (split (root ![0,3,4,2,1] 0) 2 5) 0 5) 1 5) 5 3) 3 0) 0 4) 1 4) 4 2) 2 3) 3 1) 0 5) 5 1) 2 1) 4 3) := sound (split (split (split (split (split (split (split (split (split (split (split (split (split (split (root ![0,3,4,2,1] 0) 2 5) 0 5) 1 5) 5 3) 3 0) 0 4) 1 4) 4 2) 2 3) 3 1) 0 5) 5 1) 2 1) 4 3) w5652 (by decide +kernel)
theorem k5654 : Valid (split (split (split (split (split (split (split (split (split (split (split (split (split (root ![0,3,4,2,1] 0) 2 5) 0 5) 1 5) 5 3) 3 0) 0 4) 1 4) 4 2) 2 3) 3 1) 0 5) 5 1) 2 1) := glue (split (split (split (split (split (split (split (split (split (split (split (split (split (root ![0,3,4,2,1] 0) 2 5) 0 5) 1 5) 5 3) 3 0) 0 4) 1 4) 4 2) 2 3) 3 1) 0 5) 5 1) 2 1) 3 4 k5651 k5653 (by decide +kernel)
theorem k5655 : Valid (split (split (split (split (split (split (split (split (split (split (split (split (root ![0,3,4,2,1] 0) 2 5) 0 5) 1 5) 5 3) 3 0) 0 4) 1 4) 4 2) 2 3) 3 1) 0 5) 5 1) := glue (split (split (split (split (split (split (split (split (split (split (split (split (root ![0,3,4,2,1] 0) 2 5) 0 5) 1 5) 5 3) 3 0) 0 4) 1 4) 4 2) 2 3) 3 1) 0 5) 5 1) 1 2 k5649 k5654 (by decide +kernel)
theorem k5656 : Valid (split (split (split (split (split (split (split (split (split (split (split (root ![0,3,4,2,1] 0) 2 5) 0 5) 1 5) 5 3) 3 0) 0 4) 1 4) 4 2) 2 3) 3 1) 0 5) := glue (split (split (split (split (split (split (split (split (split (split (split (root ![0,3,4,2,1] 0) 2 5) 0 5) 1 5) 5 3) 3 0) 0 4) 1 4) 4 2) 2 3) 3 1) 0 5) 1 5 k5647 k5655 (by decide +kernel)
def w5657 : Proof := (G (-1862) 88245 47003 100 100 100 100 100 100 100 (-100) (-100) (-100) (-100) 100)
theorem k5658 : Valid (split (split (split (split (split (split (split (split (split (split (split (split (split (root ![0,3,4,2,1] 0) 2 5) 0 5) 1 5) 5 3) 3 0) 0 4) 1 4) 4 2) 2 3) 3 1) 5 0) 0 2) 1 2) := sound (split (split (split (split (split (split (split (split (split (split (split (split (split (root ![0,3,4,2,1] 0) 2 5) 0 5) 1 5) 5 3) 3 0) 0 4) 1 4) 4 2) 2 3) 3 1) 5 0) 0 2) 1 2) w5657 (by decide +kernel)
def w5659 : Proof := (.fork 0 1
(.fork 4 5
(.fork 1 5
(.fork 2 5
(T 61917 (-14583))
(.fork 2 4
(T 63813 (-12500))
(.fork 1 2
(G (-14303) 89604 42030 100 100 100 100 100 100 (-100) (-100) 100 100 (-100) (-100))
(T 63813 (-12500)))))
(.fork 1 2
(.fork 2 4
(T 65708 (-10417))
(G (-16392) 81972 54881 (-100) (-100) 100 (-100) (-100) 100 100 100 100 100 (-100) (-100)))
(T 67604 (-8333))))
(.fork 1 4
(G (-16922) 89320 41660 100 100 100 100 100 100 (-100) (-100) 100 100 (-100) (-100))
(.fork 1 2
(G (-16290) 89573 41368 100 100 100 100 100 100 (-100) (-100) 100 100 (-100) (-100))
(T 69500 (-6250)))))
(.fork 0 4
(.fork 4 5
(.fork 2 5
(T 62010 (-13542))
(G (-14849) 89366 42346 100 100 100 100 100 100 (-100) (-100) 100 100 (-100) (-100)))
(G (-16240) 89097 42402 100 100 100 100 100 100 (-100) (-100) 100 100 (-100) (-100)))
(.fork 0 5
(.fork 2 5
(T 60208 (-14583))
(G (-14165) 89334 42648 100 100 100 100 100 100 (-100) (-100) 100 100 (-100) (-100)))
(G (-14169) 88993 43353 100 100 100 100 100 100 (-100) (-100) 100 100 (-100) (-100)))))
theorem k5660 : Valid (split (split (split (split (split (split (split (split (split (split (split (split (split (split (root ![0,3,4,2,1] 0) 2 5) 0 5) 1 5) 5 3) 3 0) 0 4) 1 4) 4 2) 2 3) 3 1) 5 0) 0 2) 2 1) 3 4) := sound (split (split (split (split (split (split (split (split (split (split (split (split (split (split (root ![0,3,4,2,1] 0) 2 5) 0 5) 1 5) 5 3) 3 0) 0 4) 1 4) 4 2) 2 3) 3 1) 5 0) 0 2) 2 1) 3 4) w5659 (by decide +kernel)
def w5661 : Proof := (.fork 0 1
(.fork 1 3
(.fork 3 5
(.fork 2 5
(T 62104 (-16667))
(G (-14087) 90183 40848 100 100 100 100 100 100 (-100) (-100) 100 100 (-100) (-100)))
(G (-14000) 90488 40200 100 100 100 100 100 100 (-100) (-100) 100 100 (-100) (-100)))
(.fork 1 5
(.fork 2 5
(T 62958 (-14583))
(G (-15316) 82309 54687 (-100) (-100) 100 (-100) (-100) 100 100 100 100 100 (-100) (-100)))
(G (-17492) 82134 54296 (-100) (-100) 100 (-100) (-100) 100 100 100 100 100 (-100) (-100))))
(.fork 3 5
(.fork 0 5
(.fork 2 5
(T 59260 (-17708))
(G (-13379) 89879 41747 100 100 100 100 100 100 (-100) (-100) 100 100 (-100) (-100)))
(G (-13376) 89544 42462 100 100 100 100 100 100 (-100) (-100) 100 100 (-100) (-100)))
(G (-13371) 89950 41596 100 100 100 100 100 100 (-100) (-100) 100 100 (-100) (-100))))
theorem k5662 : Valid (split (split (split (split (split (split (split (split (split (split (split (split (split (split (root ![0,3,4,2,1] 0) 2 5) 0 5) 1 5) 5 3) 3 0) 0 4) 1 4) 4 2) 2 3) 3 1) 5 0) 0 2) 2 1) 4 3) := sound (split (split (split (split (split (split (split (split (split (split (split (split (split (split (root ![0,3,4,2,1] 0) 2 5) 0 5) 1 5) 5 3) 3 0) 0 4) 1 4) 4 2) 2 3) 3 1) 5 0) 0 2) 2 1) 4 3) w5661 (by decide +kernel)
theorem k5663 : Valid (split (split (split (split (split (split (split (split (split (split (split (split (split (root ![0,3,4,2,1] 0) 2 5) 0 5) 1 5) 5 3) 3 0) 0 4) 1 4) 4 2) 2 3) 3 1) 5 0) 0 2) 2 1) := glue (split (split (split (split (split (split (split (split (split (split (split (split (split (root ![0,3,4,2,1] 0) 2 5) 0 5) 1 5) 5 3) 3 0) 0 4) 1 4) 4 2) 2 3) 3 1) 5 0) 0 2) 2 1) 3 4 k5660 k5662 (by decide +kernel)
theorem k5664 : Valid (split (split (split (split (split (split (split (split (split (split (split (split (root ![0,3,4,2,1] 0) 2 5) 0 5) 1 5) 5 3) 3 0) 0 4) 1 4) 4 2) 2 3) 3 1) 5 0) 0 2) := glue (split (split (split (split (split (split (split (split (split (split (split (split (root ![0,3,4,2,1] 0) 2 5) 0 5) 1 5) 5 3) 3 0) 0 4) 1 4) 4 2) 2 3) 3 1) 5 0) 0 2) 1 2 k5658 k5663 (by decide +kernel)
def w5665 : Proof := (.fork 0 4
(.fork 1 2
(.fork 2 4
(T 65042 (-8333))
(.fork 0 5
(.fork 2 5
(T 60302 (-13542))
(.fork 0 2
(G (-14290) 88970 43361 100 100 100 100 100 100 (-100) (-100) 100 100 (-100) (-100))
(T 60917 (-11458))))
(.fork 0 2
(.fork 2 5
(T 61958 (-9375))
(G (-14991) 88771 43532 100 100 100 100 100 100 (-100) (-100) 100 100 (-100) (-100)))
(T 63427 (-7292)))))
(T 66844 (-7292)))
(.fork 1 2
(.fork 0 3
(.fork 4 5
(.fork 2 5
(T 59969 (-13542))
(.fork 2 4
(T 60583 (-11458))
(.fork 2 3
(T 61104 (-11458))
(.fork 0 2
(G (-13698) 88858 43779 100 100 100 100 100 100 (-100) (-100) 100 100 (-100) (-100))
(T 59089 (-10938))))))
(.fork 2 4
(T 63094 (-7292))
(.fork 2 5
(T 61625 (-9375))
(.fork 2 3
(T 62146 (-9375))
(.fork 0 2
(G (-14395) 88658 43960 100 100 100 100 100 100 (-100) (-100) 100 100 (-100) (-100))
(T 60130 (-8854)))))))
(G (-20956) 83020 51658 (-100) 100 (-100) (-100) 100 (-100) 100 100 100 100 (-100) (-100)))
(.fork 0 3
(T 64708 (-8333))
(G (-22720) 83311 50428 (-100) 100 (-100) (-100) 100 (-100) 100 100 100 100 (-100) (-100)))))
theorem k5666 : Valid (split (split (split (split (split (split (split (split (split (split (split (split (split (root ![0,3,4,2,1] 0) 2 5) 0 5) 1 5) 5 3) 3 0) 0 4) 1 4) 4 2) 2 3) 3 1) 5 0) 2 0) 3 4) := sound (split (split (split (split (split (split (split (split (split (split (split (split (split (root ![0,3,4,2,1] 0) 2 5) 0 5) 1 5) 5 3) 3 0) 0 4) 1 4) 4 2) 2 3) 3 1) 5 0) 2 0) 3 4) w5665 (by decide +kernel)
def w5667 : Proof := (.fork 3 5
(.fork 2 5
(.fork 1 5
(G (-18931) 87146 45245 100 100 100 100 100 100 (-100) 100 (-100) 100 (-100) (-100))
(.fork 0 4
(T 61391 (-15104))
(G (-20065) 84000 50412 (-100) 100 (-100) (-100) 100 (-100) 100 100 100 100 (-100) (-100))))
(.fork 2 4
(.fork 0 4
(T 61958 (-14583))
(.fork 1 3
(G (-19597) 86987 45268 100 100 100 100 100 100 (-100) 100 (-100) 100 (-100) (-100))
(.fork 1 5
(G (-19873) 86747 45607 100 100 100 100 100 100 (-100) 100 (-100) 100 (-100) (-100))
(G (-20988) 97227 (-10316) 100 (-100) (-100) 100 100 100 (-100) (-100) 100 (-100) (-100) 100))))
(.fork 2 3
(.fork 1 3
(G (-18893) 86993 45555 100 100 100 100 100 100 (-100) 100 (-100) 100 (-100) (-100))
(.fork 1 5
(G (-19168) 86752 45899 100 100 100 100 100 100 (-100) 100 (-100) 100 (-100) (-100))
(G (-18309) 97720 (-10747) 100 (-100) (-100) 100 100 100 (-100) (-100) 100 (-100) (-100) 100)))
(.fork 1 2
(G (-18790) 86415 46684 100 100 100 100 100 100 (-100) 100 (-100) 100 (-100) (-100))
(.fork 1 5
(G (-19134) 86559 46276 100 100 100 100 100 100 (-100) 100 (-100) 100 (-100) (-100))
(G (-19166) 97562 (-10692) 100 (-100) (-100) 100 100 100 (-100) (-100) 100 (-100) (-100) 100))))))
(.fork 1 3
(G (-20123) 87255 44516 100 100 100 100 100 100 (-100) 100 (-100) 100 (-100) (-100))
(.fork 2 4
(.fork 0 4
(T 63901 (-14063))
(.fork 1 5
(G (-20362) 87128 44655 100 100 100 100 100 100 (-100) 100 (-100) 100 (-100) (-100))
(G (-19916) 97415 (-10666) 100 (-100) (-100) 100 100 100 (-100) (-100) 100 (-100) (-100) 100)))
(.fork 2 5
(.fork 1 5
(G (-19659) 87142 44941 100 100 100 100 100 100 (-100) 100 (-100) 100 (-100) (-100))
(G (-17298) 97868 (-11076) 100 (-100) (-100) 100 100 100 (-100) (-100) 100 (-100) (-100) 100))
(G (-16961) 97922 (-11120) 100 (-100) (-100) 100 100 100 (-100) (-100) 100 (-100) (-100) 100)))))
theorem k5668 : Valid (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (root ![0,3,4,2,1] 0) 2 5) 0 5) 1 5) 5 3) 3 0) 0 4) 1 4) 4 2) 2 3) 3 1) 5 0) 2 0) 4 3) 0 3) 1 2) := sound (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (root ![0,3,4,2,1] 0) 2 5) 0 5) 1 5) 5 3) 3 0) 0 4) 1 4) 4 2) 2 3) 3 1) 5 0) 2 0) 4 3) 0 3) 1 2) w5667 (by decide +kernel)
def w5669 : Proof := (.fork 1 3
(.fork 3 5
(.fork 1 5
(.fork 2 5
(G (-19449) 87322 44684 100 100 100 100 100 100 (-100) 100 (-100) 100 (-100) (-100))
(.fork 0 4
(T 62766 (-15104))
(G (-20610) 84206 49845 (-100) 100 (-100) (-100) 100 (-100) 100 100 100 100 (-100) (-100))))
(.fork 0 4
(T 64708 (-14583))
(G (-21456) 84435 49096 (-100) 100 (-100) (-100) 100 (-100) 100 100 100 100 (-100) (-100))))
(.fork 2 3
(.fork 3 4
(.fork 0 4
(T 65797 (-16146))
(.fork 0 3
(T 64729 (-16667))
(G (-21410) 84657 48732 (-100) 100 (-100) (-100) 100 (-100) 100 100 100 100 (-100) (-100))))
(.fork 0 3
(T 64516 (-19271))
(.fork 0 4
(T 64302 (-17708))
(G (-20987) 84798 48671 (-100) 100 (-100) (-100) 100 (-100) 100 100 100 100 (-100) (-100)))))
(.fork 0 4
(T 65276 (-14063))
(G (-21761) 84460 48917 (-100) 100 (-100) (-100) 100 (-100) 100 100 100 100 (-100) (-100)))))
(.fork 1 5
(.fork 3 5
(.fork 2 5
(G (-45166) 88086 14176 100 (-100) (-100) 100 100 100 100 100 100 (-100) 100 (-100))
(.fork 0 4
(T 63620 (-13021))
(G (-21362) 84060 49774 (-100) 100 (-100) (-100) 100 (-100) 100 100 100 100 (-100) (-100))))
(.fork 0 4
(T 65563 (-12500))
(G (-22195) 84288 49021 (-100) 100 (-100) (-100) 100 (-100) 100 100 100 100 (-100) (-100))))
(G (-17862) 82132 54178 (-100) (-100) 100 (-100) (-100) 100 100 100 100 100 (-100) (-100))))
theorem k5670 : Valid (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (root ![0,3,4,2,1] 0) 2 5) 0 5) 1 5) 5 3) 3 0) 0 4) 1 4) 4 2) 2 3) 3 1) 5 0) 2 0) 4 3) 0 3) 2 1) := sound (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (root ![0,3,4,2,1] 0) 2 5) 0 5) 1 5) 5 3) 3 0) 0 4) 1 4) 4 2) 2 3) 3 1) 5 0) 2 0) 4 3) 0 3) 2 1) w5669 (by decide +kernel)
theorem k5671 : Valid (split (split (split (split (split (split (split (split (split (split (split (split (split (split (root ![0,3,4,2,1] 0) 2 5) 0 5) 1 5) 5 3) 3 0) 0 4) 1 4) 4 2) 2 3) 3 1) 5 0) 2 0) 4 3) 0 3) := glue (split (split (split (split (split (split (split (split (split (split (split (split (split (split (root ![0,3,4,2,1] 0) 2 5) 0 5) 1 5) 5 3) 3 0) 0 4) 1 4) 4 2) 2 3) 3 1) 5 0) 2 0) 4 3) 0 3) 1 2 k5668 k5670 (by decide +kernel)
def w5672 : Proof := (.fork 0 4
(.fork 2 5
(.fork 1 5
(G (-19591) 86807 45615 100 100 100 100 100 100 (-100) 100 (-100) 100 (-100) (-100))
(.fork 3 4
(T 62005 (-11979))
(G (-20936) 83714 50534 (-100) 100 (-100) (-100) 100 (-100) 100 100 100 100 (-100) (-100))))
(.fork 2 4
(.fork 3 4
(T 62573 (-11458))
(.fork 0 5
(.fork 1 5
(G (-19721) 86582 45986 100 100 100 100 100 100 (-100) 100 (-100) 100 (-100) (-100))
(.fork 2 3
(G (-21247) 83741 50359 (-100) 100 (-100) (-100) 100 (-100) 100 100 100 100 (-100) (-100))
(T 61198 (-11458))))
(.fork 2 3
(G (-21687) 83727 50194 (-100) 100 (-100) (-100) 100 (-100) 100 100 100 100 (-100) (-100))
(T 61813 (-10417)))))
(.fork 0 2
(.fork 1 2
(G (-19126) 86237 46876 100 100 100 100 100 100 (-100) 100 (-100) 100 (-100) (-100))
(.fork 1 5
(G (-19468) 86382 46466 100 100 100 100 100 100 (-100) 100 (-100) 100 (-100) (-100))
(G (-22034) 96990 (-10368) 100 (-100) (-100) 100 100 100 (-100) (-100) 100 (-100) (-100) 100)))
(.fork 0 5
(.fork 1 5
(G (-19348) 86407 46470 100 100 100 100 100 100 (-100) 100 (-100) 100 (-100) (-100))
(.fork 3 4
(T 60036 (-10938))
(G (-20875) 83525 50871 (-100) 100 (-100) (-100) 100 (-100) 100 100 100 100 (-100) (-100))))
(.fork 3 4
(T 60651 (-9896))
(G (-21318) 83511 50709 (-100) 100 (-100) (-100) 100 (-100) 100 100 100 100 (-100) (-100)))))))
(G (-20118) 83291 51554 (-100) 100 (-100) (-100) 100 (-100) 100 100 100 100 (-100) (-100)))
theorem k5673 : Valid (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (root ![0,3,4,2,1] 0) 2 5) 0 5) 1 5) 5 3) 3 0) 0 4) 1 4) 4 2) 2 3) 3 1) 5 0) 2 0) 4 3) 3 0) 1 2) := sound (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (root ![0,3,4,2,1] 0) 2 5) 0 5) 1 5) 5 3) 3 0) 0 4) 1 4) 4 2) 2 3) 3 1) 5 0) 2 0) 4 3) 3 0) 1 2) w5672 (by decide +kernel)
def w5674 : Proof := (.fork 0 4
(.fork 1 5
(.fork 2 5
(G (-46328) 87378 14792 100 (-100) (-100) 100 100 100 100 100 100 (-100) 100 (-100))
(.fork 3 4
(T 63807 (-10938))
(G (-21837) 83850 49924 (-100) 100 (-100) (-100) 100 (-100) 100 100 100 100 (-100) (-100))))
(.fork 1 4
(.fork 3 4
(T 66177 (-9375))
(.fork 1 3
(G (-22521) 83930 49483 (-100) 100 (-100) (-100) 100 (-100) 100 100 100 100 (-100) (-100))
(T 65536 (-8854))))
(.fork 1 3
(G (-16238) 79328 58680 (-100) 100 (-100) 30 (-30) (-100) 80 80 100 (-100) (-100) 100)
(T 67458 (-6250)))))
(G (-21909) 83587 50331 (-100) 100 (-100) (-100) 100 (-100) 100 100 100 100 (-100) (-100)))
theorem k5675 : Valid (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (root ![0,3,4,2,1] 0) 2 5) 0 5) 1 5) 5 3) 3 0) 0 4) 1 4) 4 2) 2 3) 3 1) 5 0) 2 0) 4 3) 3 0) 2 1) := sound (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (root ![0,3,4,2,1] 0) 2 5) 0 5) 1 5) 5 3) 3 0) 0 4) 1 4) 4 2) 2 3) 3 1) 5 0) 2 0) 4 3) 3 0) 2 1) w5674 (by decide +kernel)
theorem k5676 : Valid (split (split (split (split (split (split (split (split (split (split (split (split (split (split (root ![0,3,4,2,1] 0) 2 5) 0 5) 1 5) 5 3) 3 0) 0 4) 1 4) 4 2) 2 3) 3 1) 5 0) 2 0) 4 3) 3 0) := glue (split (split (split (split (split (split (split (split (split (split (split (split (split (split (root ![0,3,4,2,1] 0) 2 5) 0 5) 1 5) 5 3) 3 0) 0 4) 1 4) 4 2) 2 3) 3 1) 5 0) 2 0) 4 3) 3 0) 1 2 k5673 k5675 (by decide +kernel)
theorem k5677 : Valid (split (split (split (split (split (split (split (split (split (split (split (split (split (root ![0,3,4,2,1] 0) 2 5) 0 5) 1 5) 5 3) 3 0) 0 4) 1 4) 4 2) 2 3) 3 1) 5 0) 2 0) 4 3) := glue (split (split (split (split (split (split (split (split (split (split (split (split (split (root ![0,3,4,2,1] 0) 2 5) 0 5) 1 5) 5 3) 3 0) 0 4) 1 4) 4 2) 2 3) 3 1) 5 0) 2 0) 4 3) 0 3 k5671 k5676 (by decide +kernel)
theorem k5678 : Valid (split (split (split (split (split (split (split (split (split (split (split (split (root ![0,3,4,2,1] 0) 2 5) 0 5) 1 5) 5 3) 3 0) 0 4) 1 4) 4 2) 2 3) 3 1) 5 0) 2 0) := glue (split (split (split (split (split (split (split (split (split (split (split (split (root ![0,3,4,2,1] 0) 2 5) 0 5) 1 5) 5 3) 3 0) 0 4) 1 4) 4 2) 2 3) 3 1) 5 0) 2 0) 3 4 k5666 k5677 (by decide +kernel)
theorem k5679 : Valid (split (split (split (split (split (split (split (split (split (split (split (root ![0,3,4,2,1] 0) 2 5) 0 5) 1 5) 5 3) 3 0) 0 4) 1 4) 4 2) 2 3) 3 1) 5 0) := glue (split (split (split (split (split (split (split (split (split (split (split (root ![0,3,4,2,1] 0) 2 5) 0 5) 1 5) 5 3) 3 0) 0 4) 1 4) 4 2) 2 3) 3 1) 5 0) 0 2 k5664 k5678 (by decide +kernel)
theorem k5680 : Valid (split (split (split (split (split (split (split (split (split (split (root ![0,3,4,2,1] 0) 2 5) 0 5) 1 5) 5 3) 3 0) 0 4) 1 4) 4 2) 2 3) 3 1) := glue (split (split (split (split (split (split (split (split (split (split (root ![0,3,4,2,1] 0) 2 5) 0 5) 1 5) 5 3) 3 0) 0 4) 1 4) 4 2) 2 3) 3 1) 0 5 k5656 k5679 (by decide +kernel)
theorem k5681 : Valid (split (split (split (split (split (split (split (split (split (root ![0,3,4,2,1] 0) 2 5) 0 5) 1 5) 5 3) 3 0) 0 4) 1 4) 4 2) 2 3) := glue (split (split (split (split (split (split (split (split (split (root ![0,3,4,2,1] 0) 2 5) 0 5) 1 5) 5 3) 3 0) 0 4) 1 4) 4 2) 2 3) 1 3 k5645 k5680 (by decide +kernel)
def w5682 : Proof := (.fork 1 2
(G (-2205) 85898 51154 100 100 100 100 100 100 100 (-100) (-100) (-100) (-100) 100)
(G (-13204) 89395 42828 100 (-100) (-100) 100 (-100) (-100) (-100) (-100) 100 (-100) 100 (-100)))
theorem k5683 : Valid (split (split (split (split (split (split (split (split (split (split (root ![0,3,4,2,1] 0) 2 5) 0 5) 1 5) 5 3) 3 0) 0 4) 1 4) 4 2) 3 2) 0 2) := sound (split (split (split (split (split (split (split (split (split (split (root ![0,3,4,2,1] 0) 2 5) 0 5) 1 5) 5 3) 3 0) 0 4) 1 4) 4 2) 3 2) 0 2) w5682 (by decide +kernel)
def w5684 : Proof := (.fork 1 5
(G (-388) 88628 46313 100 100 100 100 100 100 100 (-100) (-100) (-100) (-100) 100)
(.fork 1 3
(G (-1991) 87616 48161 100 100 100 100 100 100 100 (-100) (-100) (-100) (-100) 100)
(.fork 1 2
(G (-26214) 87014 41731 100 100 100 (-100) 60 (-60) (-100) (-100) 100 100 (-60) (-60))
(.fork 0 4
(.fork 1 4
(G (-16351) 89398 41721 100 100 100 100 100 100 (-100) (-100) 100 100 (-100) (-100))
(.fork 1 5
(G (-32335) 85247 41078 100 (-100) (-100) (-66) (-100) 66 (-100) (-66) 66 (-100) 100 (-100))
(.fork 1 3
(G (-33672) 85010 40490 100 (-100) (-100) (-66) (-100) 66 (-100) (-66) 66 (-100) 100 (-100))
(T 69219 (-5208)))))
(.fork 0 1
(.fork 1 5
(.fork 2 5
(.fork 3 5
(T 64104 (-15625))
(.fork 3 4
(T 64292 (-13542))
(G (-16345) 98345 (-7816) 100 (-100) (-100) 100 100 100 (-100) (-100) 100 (-100) (-100) 100)))
(.fork 3 4
(T 64385 (-10417))
(G (-16006) 81826 55212 (-100) (-100) 100 (-100) (-100) 100 100 100 100 100 (-100) (-100))))
(.fork 1 3
(.fork 3 4
(T 65427 (-9375))
(G (-16620) 81812 55051 (-100) (-100) 100 (-100) (-100) 100 100 100 100 100 (-100) (-100)))
(T 67323 (-7292))))
(.fork 2 5
(.fork 0 3
(.fork 3 5
(T 62302 (-16667))
(.fork 3 4
(T 62490 (-14583))
(G (-13558) 82291 55176 (-100) (-100) 100 (-100) (-100) 100 100 100 100 100 (-100) (-100))))
(T 60500 (-17708)))
(.fork 0 2
(.fork 3 4
(T 62583 (-10417))
(G (-15571) 81630 55624 (-100) (-100) 100 (-100) (-100) 100 100 100 100 100 (-100) (-100)))
(.fork 0 3
(.fork 3 4
(T 61635 (-13542))
(G (-16190) 98361 (-7942) 100 (-100) (-100) 100 100 100 (-100) (-100) 100 (-100) (-100) 100))
(T 59740 (-15625))))))))))
theorem k5685 : Valid (split (split (split (split (split (split (split (split (split (split (split (root ![0,3,4,2,1] 0) 2 5) 0 5) 1 5) 5 3) 3 0) 0 4) 1 4) 4 2) 3 2) 2 0) 0 5) := sound (split (split (split (split (split (split (split (split (split (split (split (root ![0,3,4,2,1] 0) 2 5) 0 5) 1 5) 5 3) 3 0) 0 4) 1 4) 4 2) 3 2) 2 0) 0 5) w5684 (by decide +kernel)
def w5686 : Proof := (.fork 1 3
(G (-2509) 86791 49608 100 100 100 100 100 100 100 (-100) (-100) (-100) (-100) 100)
(.fork 1 2
(G (-27045) 86613 42033 100 100 100 (-100) 60 (-60) (-100) (-100) 100 100 (-60) (-60))
(.fork 0 1
(.fork 4 5
(.fork 1 5
(.fork 2 5
(.fork 3 5
(T 59927 (-14583))
(.fork 3 4
(T 61823 (-12500))
(G (-17800) 98041 (-8437) 100 (-100) (-100) 100 100 100 (-100) (-100) 100 (-100) (-100) 100)))
(.fork 3 4
(T 62771 (-9375))
(G (-16085) 81537 55615 (-100) (-100) 100 (-100) (-100) 100 100 100 100 100 (-100) (-100))))
(.fork 1 3
(.fork 3 4
(T 64667 (-8333))
(G (-16804) 81603 55304 (-100) (-100) 100 (-100) (-100) 100 100 100 100 100 (-100) (-100)))
(T 66563 (-6250))))
(.fork 1 4
(G (-17075) 88971 42340 100 100 100 100 100 100 (-100) (-100) 100 100 (-100) (-100))
(.fork 1 3
(G (-16443) 89221 42063 100 100 100 100 100 100 (-100) (-100) 100 100 (-100) (-100))
(T 68458 (-4167)))))
(.fork 0 4
(.fork 4 5
(.fork 2 5
(.fork 3 5
(T 60021 (-13542))
(G (-14522) 89255 42694 100 100 100 100 100 100 (-100) (-100) 100 100 (-100) (-100)))
(G (-15321) 88912 43127 100 100 100 100 100 100 (-100) (-100) 100 100 (-100) (-100)))
(G (-16389) 88737 43094 100 100 100 100 100 100 (-100) (-100) 100 100 (-100) (-100)))
(.fork 2 5
(.fork 0 5
(.fork 3 5
(T 58219 (-14583))
(G (-13836) 89215 43003 100 100 100 100 100 100 (-100) (-100) 100 100 (-100) (-100)))
(G (-13832) 88866 43720 100 100 100 100 100 100 (-100) (-100) 100 100 (-100) (-100)))
(G (-14709) 88607 43959 100 100 100 100 100 100 (-100) (-100) 100 100 (-100) (-100)))))))
theorem k5687 : Valid (split (split (split (split (split (split (split (split (split (split (split (split (root ![0,3,4,2,1] 0) 2 5) 0 5) 1 5) 5 3) 3 0) 0 4) 1 4) 4 2) 3 2) 2 0) 5 0) 0 3) := sound (split (split (split (split (split (split (split (split (split (split (split (split (root ![0,3,4,2,1] 0) 2 5) 0 5) 1 5) 5 3) 3 0) 0 4) 1 4) 4 2) 3 2) 2 0) 5 0) 0 3) w5686 (by decide +kernel)
def w5688 : Proof := (.fork 1 2
(.fork 3 4
(.fork 4 5
(.fork 2 5
(T 60115 (-9375))
(.fork 2 4
(T 61063 (-6250))
(.fork 0 2
(G (-14897) 87087 46839 100 100 100 100 100 100 (-100) (-100) 100 100 (-100) (-100))
(T 60208 (-4167)))))
(.fork 2 4
(T 65802 (-3125))
(.fork 2 5
(T 62958 (-4167))
(.fork 0 2
(G (-15702) 86894 46934 100 100 100 100 100 100 (-100) (-100) 100 100 (-100) (-100))
(T 62104 (-2083))))))
(.fork 2 5
(.fork 1 5
(G (-2849) 83472 54994 100 100 100 100 100 100 100 (-100) (-100) (-100) 100 (-100))
(.fork 0 3
(G (-14495) 88230 44781 100 100 100 100 100 100 (-100) (-100) 100 100 (-100) (-100))
(T 60302 (-6250))))
(.fork 0 2
(G (-14483) 87174 46808 100 100 100 100 100 100 (-100) (-100) 100 100 (-100) (-100))
(.fork 0 3
(G (-14895) 87768 45551 100 100 100 100 100 100 (-100) (-100) 100 100 (-100) (-100))
(T 60396 (-4167))))))
(.fork 1 3
(.fork 3 4
(T 64000 (-6250))
(.fork 2 5
(.fork 0 5
(.fork 3 5
(T 58312 (-13542))
(.fork 0 3
(G (-13948) 88839 43738 100 100 100 100 100 100 (-100) (-100) 100 100 (-100) (-100))
(T 58927 (-11458))))
(.fork 0 3
(.fork 3 5
(T 59969 (-9375))
(G (-14643) 88641 43912 100 100 100 100 100 100 (-100) (-100) 100 100 (-100) (-100)))
(T 61437 (-7292))))
(.fork 0 3
(G (-15177) 88484 44048 100 100 100 100 100 100 (-100) (-100) 100 100 (-100) (-100))
(T 62292 (-5208)))))
(T 65802 (-5208))))
theorem k5689 : Valid (split (split (split (split (split (split (split (split (split (split (split (split (split (root ![0,3,4,2,1] 0) 2 5) 0 5) 1 5) 5 3) 3 0) 0 4) 1 4) 4 2) 3 2) 2 0) 5 0) 3 0) 0 4) := sound (split (split (split (split (split (split (split (split (split (split (split (split (split (root ![0,3,4,2,1] 0) 2 5) 0 5) 1 5) 5 3) 3 0) 0 4) 1 4) 4 2) 3 2) 2 0) 5 0) 3 0) 0 4) w5688 (by decide +kernel)
def w5690 : Proof := (.fork 1 2
(.fork 0 2
(.fork 2 5
(.fork 0 5
(.fork 1 5
(G (-2249) 83611 54810 100 100 100 100 100 100 100 (-100) (-100) (-100) 100 (-100))
(.fork 3 4
(T 58406 (-7292))
(.fork 1 3
(G (-2585) 86631 49885 100 100 100 100 100 100 100 (-100) (-100) (-100) (-100) 100)
(T 57365 (-8333)))))
(.fork 3 4
(T 57646 (-5208))
(.fork 1 3
(G (-18771) 85468 48403 100 100 100 100 100 100 (-100) 100 (-100) 100 (-100) (-100))
(T 56604 (-6250)))))
(.fork 2 4
(.fork 3 4
(T 58594 (-3125))
(.fork 1 3
(G (-19395) 85239 48561 100 100 100 100 100 100 (-100) 100 (-100) 100 (-100) (-100))
(T 57552 (-4167))))
(G (-16312) 79839 57963 (-100) (-100) 100 (-100) (-100) 100 100 100 100 100 (-100) (-100))))
(G (-20766) 82449 52639 (-100) 100 (-100) (-100) 100 (-100) 100 100 100 100 (-100) (-100)))
(G (-22169) 82988 51200 (-100) 100 (-100) (-100) 100 (-100) 100 100 100 100 (-100) (-100)))
theorem k5691 : Valid (split (split (split (split (split (split (split (split (split (split (split (split (split (root ![0,3,4,2,1] 0) 2 5) 0 5) 1 5) 5 3) 3 0) 0 4) 1 4) 4 2) 3 2) 2 0) 5 0) 3 0) 4 0) := sound (split (split (split (split (split (split (split (split (split (split (split (split (split (root ![0,3,4,2,1] 0) 2 5) 0 5) 1 5) 5 3) 3 0) 0 4) 1 4) 4 2) 3 2) 2 0) 5 0) 3 0) 4 0) w5690 (by decide +kernel)
theorem k5692 : Valid (split (split (split (split (split (split (split (split (split (split (split (split (root ![0,3,4,2,1] 0) 2 5) 0 5) 1 5) 5 3) 3 0) 0 4) 1 4) 4 2) 3 2) 2 0) 5 0) 3 0) := glue (split (split (split (split (split (split (split (split (split (split (split (split (root ![0,3,4,2,1] 0) 2 5) 0 5) 1 5) 5 3) 3 0) 0 4) 1 4) 4 2) 3 2) 2 0) 5 0) 3 0) 0 4 k5689 k5691 (by decide +kernel)
theorem k5693 : Valid (split (split (split (split (split (split (split (split (split (split (split (root ![0,3,4,2,1] 0) 2 5) 0 5) 1 5) 5 3) 3 0) 0 4) 1 4) 4 2) 3 2) 2 0) 5 0) := glue (split (split (split (split (split (split (split (split (split (split (split (root ![0,3,4,2,1] 0) 2 5) 0 5) 1 5) 5 3) 3 0) 0 4) 1 4) 4 2) 3 2) 2 0) 5 0) 0 3 k5687 k5692 (by decide +kernel)
theorem k5694 : Valid (split (split (split (split (split (split (split (split (split (split (root ![0,3,4,2,1] 0) 2 5) 0 5) 1 5) 5 3) 3 0) 0 4) 1 4) 4 2) 3 2) 2 0) := glue (split (split (split (split (split (split (split (split (split (split (root ![0,3,4,2,1] 0) 2 5) 0 5) 1 5) 5 3) 3 0) 0 4) 1 4) 4 2) 3 2) 2 0) 0 5 k5685 k5693 (by decide +kernel)
theorem k5695 : Valid (split (split (split (split (split (split (split (split (split (root ![0,3,4,2,1] 0) 2 5) 0 5) 1 5) 5 3) 3 0) 0 4) 1 4) 4 2) 3 2) := glue (split (split (split (split (split (split (split (split (split (root ![0,3,4,2,1] 0) 2 5) 0 5) 1 5) 5 3) 3 0) 0 4) 1 4) 4 2) 3 2) 0 2 k5683 k5694 (by decide +kernel)
theorem k5696 : Valid (split (split (split (split (split (split (split (split (root ![0,3,4,2,1] 0) 2 5) 0 5) 1 5) 5 3) 3 0) 0 4) 1 4) 4 2) := glue (split (split (split (split (split (split (split (split (root ![0,3,4,2,1] 0) 2 5) 0 5) 1 5) 5 3) 3 0) 0 4) 1 4) 4 2) 2 3 k5681 k5695 (by decide +kernel)
theorem k5697 : Valid (split (split (split (split (split (split (split (root ![0,3,4,2,1] 0) 2 5) 0 5) 1 5) 5 3) 3 0) 0 4) 1 4) := glue (split (split (split (split (split (split (split (root ![0,3,4,2,1] 0) 2 5) 0 5) 1 5) 5 3) 3 0) 0 4) 1 4) 2 4 k5643 k5696 (by decide +kernel)
def w5698 : Proof := (.fork 4 5
(G 11095 93160 34613 (-100) 40 (-40) 100 100 100 100 (-40) (-40) (-100) (-100) 100)
(.fork 2 4
(.fork 1 4
(.fork 3 4
(.fork 0 4
(G (-16616) 88337 43824 (-50) (-50) 100 (-50) (-100) 50 100 (-100) (-100) 100 100 100)
(.fork 0 1
(G (-14935) 88559 43980 (-50) (-50) 100 (-50) (-100) 50 100 (-100) (-100) 100 100 100)
(.fork 0 2
(.fork 2 5
(T 62396 (-17708))
(G (-13049) 82635 54783 (-100) (-100) 100 (-100) (-100) 100 100 100 100 100 (-100) (-100)))
(T 60594 (-18750)))))
(.fork 1 3
(G 27176 88237 38415 (-100) (-100) 100 100 100 100 100 (-100) (-100) (-100) (-100) 100)
(.fork 0 1
(G (-41535) 82812 37644 100 100 100 (-100) (-100) 100 (-100) (-100) 100 100 (-100) (-100))
(.fork 0 2
(G (-41927) 82697 37460 100 100 100 (-100) (-100) 100 (-100) (-100) 100 100 (-100) (-100))
(T 60594 (-19792))))))
(.fork 1 3
(.fork 3 4
(.fork 0 4
(G (-41256) 83137 37230 100 100 100 (-100) (-100) 100 (-100) (-100) 100 100 (-100) (-100))
(.fork 0 2
(G (-41652) 83017 37058 100 100 100 (-100) (-100) 100 (-100) (-100) 100 100 (-100) (-100))
(T 58510 (-21875))))
(G (-370) 90264 43039 100 100 100 100 100 100 100 (-100) (-100) (-100) (-100) 100))
(.fork 0 1
(G (-10455) 90377 41506 100 100 100 100 100 100 (-100) (-100) 100 100 (-100) (-100))
(.fork 0 4
(G (-40792) 82956 38135 100 100 100 (-100) (-100) 100 (-100) (-100) 100 100 (-100) (-100))
(.fork 0 2
(G (-41186) 82843 37957 100 100 100 (-100) (-100) 100 (-100) (-100) 100 100 (-100) (-100))
(T 56427 (-22917)))))))
(G 8754 92978 35756 (-100) 40 (-40) 100 100 100 100 (-40) (-40) (-100) (-100) 100)))
theorem k5699 : Valid (split (split (split (split (split (split (split (split (split (split (split (root ![0,3,4,2,1] 0) 2 5) 0 5) 1 5) 5 3) 3 0) 0 4) 4 1) 1 5) 2 3) 3 4) 0 5) := sound (split (split (split (split (split (split (split (split (split (split (split (root ![0,3,4,2,1] 0) 2 5) 0 5) 1 5) 5 3) 3 0) 0 4) 4 1) 1 5) 2 3) 3 4) 0 5) w5698 (by decide +kernel)
def w5700 : Proof := (.fork 0 4
(.fork 3 4
(.fork 4 5
(.fork 1 5
(.fork 2 5
(T 60875 (-15625))
(G (-15795) 98231 (-10058) 100 (-100) (-100) 100 100 100 (-100) (-100) 100 (-100) (-100) 100))
(G (-15659) 98178 (-10761) 100 (-100) (-100) 100 100 100 (-100) (-100) 100 (-100) (-100) 100))
(G (-16667) 82176 54491 (-100) (-100) 100 (-100) (-100) 100 100 100 100 100 (-100) (-100)))
(.fork 1 3
(.fork 3 5
(.fork 2 5
(T 61063 (-17708))
(G (-13501) 90353 40669 100 100 100 100 100 100 (-100) (-100) 100 100 (-100) (-100)))
(G (-13414) 90662 40006 100 100 100 100 100 100 (-100) (-100) 100 100 (-100) (-100)))
(.fork 1 5
(.fork 2 5
(T 60875 (-16667))
(G (-42464) 82415 37477 100 100 100 (-100) (-100) 100 (-100) (-100) 100 100 (-100) (-100)))
(G (-42066) 82531 37671 100 100 100 (-100) (-100) 100 (-100) (-100) 100 100 (-100) (-100)))))
(.fork 0 1
(.fork 1 3
(.fork 3 5
(.fork 2 5
(T 59073 (-17708))
(G (-12956) 89989 41642 100 100 100 100 100 100 (-100) (-100) 100 100 (-100) (-100)))
(G (-12875) 90310 40968 100 100 100 100 100 100 (-100) (-100) 100 100 (-100) (-100)))
(.fork 1 5
(.fork 2 5
(T 58885 (-16667))
(G (-42327) 82197 38107 100 100 100 (-100) (-100) 100 (-100) (-100) 100 100 (-100) (-100)))
(G (-41925) 82310 38306 100 100 100 (-100) (-100) 100 (-100) (-100) 100 100 (-100) (-100))))
(.fork 3 5
(.fork 0 5
(.fork 2 5
(T 57271 (-17708))
(G (-12829) 89712 42276 100 100 100 100 100 100 (-100) (-100) 100 100 (-100) (-100)))
(G (-12820) 89367 43003 100 100 100 100 100 100 (-100) (-100) 100 100 (-100) (-100)))
(G (-12825) 89790 42111 100 100 100 100 100 100 (-100) (-100) 100 100 (-100) (-100)))))
theorem k5701 : Valid (split (split (split (split (split (split (split (split (split (split (split (split (split (split (root ![0,3,4,2,1] 0) 2 5) 0 5) 1 5) 5 3) 3 0) 0 4) 4 1) 1 5) 2 3) 3 4) 5 0) 0 2) 2 4) 1 4) := sound (split (split (split (split (split (split (split (split (split (split (split (split (split (split (root ![0,3,4,2,1] 0) 2 5) 0 5) 1 5) 5 3) 3 0) 0 4) 4 1) 1 5) 2 3) 3 4) 5 0) 0 2) 2 4) 1 4) w5700 (by decide +kernel)
def w5702 : Proof := (.fork 0 1
(.fork 1 3
(.fork 3 4
(.fork 4 5
(.fork 2 5
(.fork 1 5
(.fork 0 5
(T 56328 (-21354))
(G (-41423) 82786 37824 100 100 100 (-100) (-100) 100 (-100) (-100) 100 100 (-100) (-100)))
(G (-41472) 83277 36675 100 100 100 (-100) (-100) 100 (-100) (-100) 100 100 (-100) (-100)))
(G (-41921) 83043 36694 100 100 100 (-100) (-100) 100 (-100) (-100) 100 100 (-100) (-100)))
(G (-41516) 83171 36865 100 100 100 (-100) (-100) 100 (-100) (-100) 100 100 (-100) (-100)))
(G (-430) 89783 44032 100 100 100 100 100 100 100 (-100) (-100) (-100) (-100) 100))
(.fork 1 5
(.fork 4 5
(.fork 2 5
(.fork 3 5
(.fork 0 5
(T 54245 (-22396))
(G (-40935) 82588 38775 100 100 100 (-100) (-100) 100 (-100) (-100) 100 100 (-100) (-100)))
(G (-41000) 83103 37588 100 100 100 (-100) (-100) 100 (-100) (-100) 100 100 (-100) (-100)))
(G (-41455) 82879 37584 100 100 100 (-100) (-100) 100 (-100) (-100) 100 100 (-100) (-100)))
(G (-41051) 83000 37760 100 100 100 (-100) (-100) 100 (-100) (-100) 100 100 (-100) (-100)))
(G (-9978) 89854 42741 100 100 100 100 100 100 (-100) (-100) 100 100 (-100) (-100))))
(.fork 0 4
(.fork 3 4
(.fork 4 5
(.fork 2 5
(.fork 1 5
(T 56849 (-19271))
(G (-41618) 82526 38176 100 100 100 (-100) (-100) 100 (-100) (-100) 100 100 (-100) (-100)))
(G (-42069) 82505 37724 100 100 100 (-100) (-100) 100 (-100) (-100) 100 100 (-100) (-100)))
(G (-41664) 82625 37911 100 100 100 (-100) (-100) 100 (-100) (-100) 100 100 (-100) (-100)))
(G (-869) 89342 44914 100 100 100 100 100 100 100 (-100) (-100) (-100) (-100) 100))
(G (-1054) 88712 46141 100 100 100 100 100 100 100 (-100) (-100) (-100) (-100) 100)))
theorem k5703 : Valid (split (split (split (split (split (split (split (split (split (split (split (split (split (split (root ![0,3,4,2,1] 0) 2 5) 0 5) 1 5) 5 3) 3 0) 0 4) 4 1) 1 5) 2 3) 3 4) 5 0) 0 2) 2 4) 4 1) := sound (split (split (split (split (split (split (split (split (split (split (split (split (split (split (root ![0,3,4,2,1] 0) 2 5) 0 5) 1 5) 5 3) 3 0) 0 4) 4 1) 1 5) 2 3) 3 4) 5 0) 0 2) 2 4) 4 1) w5702 (by decide +kernel)
theorem k5704 : Valid (split (split (split (split (split (split (split (split (split (split (split (split (split (root ![0,3,4,2,1] 0) 2 5) 0 5) 1 5) 5 3) 3 0) 0 4) 4 1) 1 5) 2 3) 3 4) 5 0) 0 2) 2 4) := glue (split (split (split (split (split (split (split (split (split (split (split (split (split (root ![0,3,4,2,1] 0) 2 5) 0 5) 1 5) 5 3) 3 0) 0 4) 4 1) 1 5) 2 3) 3 4) 5 0) 0 2) 2 4) 1 4 k5701 k5703 (by decide +kernel)
def w5705 : Proof := (G 8851 92871 36008 (-100) 40 (-40) 100 100 100 100 (-40) (-40) (-100) (-100) 100)
theorem k5706 : Valid (split (split (split (split (split (split (split (split (split (split (split (split (split (root ![0,3,4,2,1] 0) 2 5) 0 5) 1 5) 5 3) 3 0) 0 4) 4 1) 1 5) 2 3) 3 4) 5 0) 0 2) 4 2) := sound (split (split (split (split (split (split (split (split (split (split (split (split (split (root ![0,3,4,2,1] 0) 2 5) 0 5) 1 5) 5 3) 3 0) 0 4) 4 1) 1 5) 2 3) 3 4) 5 0) 0 2) 4 2) w5705 (by decide +kernel)
theorem k5707 : Valid (split (split (split (split (split (split (split (split (split (split (split (split (root ![0,3,4,2,1] 0) 2 5) 0 5) 1 5) 5 3) 3 0) 0 4) 4 1) 1 5) 2 3) 3 4) 5 0) 0 2) := glue (split (split (split (split (split (split (split (split (split (split (split (split (root ![0,3,4,2,1] 0) 2 5) 0 5) 1 5) 5 3) 3 0) 0 4) 4 1) 1 5) 2 3) 3 4) 5 0) 0 2) 2 4 k5704 k5706 (by decide +kernel)
def w5708 : Proof := (.fork 2 4
(.fork 3 4
(T 62677 (-11458))
(.fork 1 3
(T 61156 (-16667))
(T 60781 (-14583))))
(.fork 1 2
(.fork 0 3
(.fork 3 5
(G (-18790) 83837 51169 (-100) 100 (-100) (-100) 100 (-100) 100 100 100 100 (-100) (-100))
(G (-12671) 90056 41585 100 100 100 100 100 100 (-100) (-100) 100 100 (-100) (-100)))
(G (-18741) 83476 51773 (-100) 100 (-100) (-100) 100 (-100) 100 100 100 100 (-100) (-100)))
(.fork 1 3
(T 59167 (-16667))
(T 58792 (-14583)))))
theorem k5709 : Valid (split (split (split (split (split (split (split (split (split (split (split (split (split (split (root ![0,3,4,2,1] 0) 2 5) 0 5) 1 5) 5 3) 3 0) 0 4) 4 1) 1 5) 2 3) 3 4) 5 0) 2 0) 0 1) 1 4) := sound (split (split (split (split (split (split (split (split (split (split (split (split (split (split (root ![0,3,4,2,1] 0) 2 5) 0 5) 1 5) 5 3) 3 0) 0 4) 4 1) 1 5) 2 3) 3 4) 5 0) 2 0) 0 1) 1 4) w5708 (by decide +kernel)
def w5710 : Proof := (.fork 1 2
(.fork 2 4
(.fork 3 4
(.fork 4 5
(.fork 1 5
(T 55901 (-18229))
(G 11117 99315 3591 100 (-100) (-100) 100 100 100 (-100) (-100) 100 100 (-100) (-100)))
(G 1861 99836 5410 100 100 100 100 (-100) (-100) (-100) (-100) 100 100 100 100))
(.fork 0 3
(G (-574) 89626 44349 100 100 100 100 100 100 100 (-100) (-100) (-100) (-100) 100)
(.fork 1 5
(T 56089 (-18229))
(G (-4318) 99044 (-13099) 100 (-100) (-100) 100 100 100 (-100) (-100) 100 (-100) (-100) 100))))
(.fork 0 3
(G (-752) 88998 45593 100 100 100 100 100 100 100 (-100) (-100) (-100) (-100) 100)
(.fork 2 5
(.fork 1 5
(T 54286 (-18229))
(G (-7186) 91281 40201 20 20 100 (-100) 100 (-100) 20 (-20) (-100) (-100) (-100) 100))
(.fork 0 2
(G (-1183) 87962 47552 100 100 100 100 100 100 100 (-100) (-100) (-100) (-100) 100)
(G (-7556) 91275 40148 20 20 100 (-100) 100 (-100) 20 (-20) (-100) (-100) (-100) 100)))))
(.fork 1 3
(.fork 3 4
(.fork 4 5
(.fork 1 5
(.fork 2 5
(T 55380 (-20313))
(G 11838 99234 3528 100 (-100) (-100) 100 100 100 (-100) (-100) 100 100 (-100) (-100)))
(G 12796 99119 3422 100 (-100) (-100) 100 100 100 (-100) (-100) 100 100 (-100) (-100)))
(G 2670 99806 5626 100 100 100 100 (-100) (-100) (-100) (-100) 100 100 100 100))
(.fork 0 3
(G (-146) 90061 43462 100 100 100 100 100 100 100 (-100) (-100) (-100) (-100) 100)
(.fork 1 5
(.fork 2 5
(T 55568 (-20313))
(G (-2142) 99181 (-12592) 100 (-100) (-100) 100 100 100 (-100) (-100) 100 (-100) (-100) 100))
(G (-714) 99131 (-13133) 100 (-100) (-100) 100 100 100 (-100) (-100) 100 (-100) (-100) 100))))
(.fork 1 5
(.fork 4 5
(.fork 3 5
(.fork 2 5
(T 53297 (-21354))
(G 13067 99066 3906 100 (-100) (-100) 100 100 100 (-100) (-100) 100 100 (-100) (-100)))
(G 13987 98945 3786 100 (-100) (-100) 100 100 100 (-100) (-100) 100 100 (-100) (-100)))
(G 3336 99766 5970 100 100 100 100 (-100) (-100) (-100) (-100) 100 100 100 100))
(G 5952 99618 6383 100 100 100 100 (-100) (-100) (-100) (-100) 100 100 100 100))))
theorem k5711 : Valid (split (split (split (split (split (split (split (split (split (split (split (split (split (split (root ![0,3,4,2,1] 0) 2 5) 0 5) 1 5) 5 3) 3 0) 0 4) 4 1) 1 5) 2 3) 3 4) 5 0) 2 0) 0 1) 4 1) := sound (split (split (split (split (split (split (split (split (split (split (split (split (split (split (root ![0,3,4,2,1] 0) 2 5) 0 5) 1 5) 5 3) 3 0) 0 4) 4 1) 1 5) 2 3) 3 4) 5 0) 2 0) 0 1) 4 1) w5710 (by decide +kernel)
theorem k5712 : Valid (split (split (split (split (split (split (split (split (split (split (split (split (split (root ![0,3,4,2,1] 0) 2 5) 0 5) 1 5) 5 3) 3 0) 0 4) 4 1) 1 5) 2 3) 3 4) 5 0) 2 0) 0 1) := glue (split (split (split (split (split (split (split (split (split (split (split (split (split (root ![0,3,4,2,1] 0) 2 5) 0 5) 1 5) 5 3) 3 0) 0 4) 4 1) 1 5) 2 3) 3 4) 5 0) 2 0) 0 1) 1 4 k5709 k5711 (by decide +kernel)
def w5713 : Proof := (.fork 0 3
(.fork 2 4
(.fork 3 4
(G (-21673) 84006 49732 (-100) 100 (-100) (-100) 100 (-100) 100 100 100 100 (-100) (-100))
(.fork 1 3
(.fork 3 5
(G (-20004) 84387 49786 (-100) 100 (-100) (-100) 100 (-100) 100 100 100 100 (-100) (-100))
(.fork 2 3
(.fork 0 3
(T 63047 (-19271))
(G (-20517) 84775 48910 (-100) 100 (-100) (-100) 100 (-100) 100 100 100 100 (-100) (-100)))
(G (-21086) 84508 49131 (-100) 100 (-100) (-100) 100 (-100) 100 100 100 100 (-100) (-100))))
(G (-19940) 84043 50390 (-100) 100 (-100) (-100) 100 (-100) 100 100 100 100 (-100) (-100))))
(.fork 1 3
(.fork 3 5
(G (-18895) 83970 50912 (-100) 100 (-100) (-100) 100 (-100) 100 100 100 100 (-100) (-100))
(.fork 3 4
(G (-20003) 84098 50272 (-100) 100 (-100) (-100) 100 (-100) 100 100 100 100 (-100) (-100))
(G (-19243) 87383 44654 100 100 100 100 100 100 (-100) 100 (-100) 100 (-100) (-100))))
(G (-18839) 83612 51518 (-100) 100 (-100) (-100) 100 (-100) 100 100 100 100 (-100) (-100))))
(.fork 2 4
(G (-21012) 83514 50832 (-100) 100 (-100) (-100) 100 (-100) 100 100 100 100 (-100) (-100))
(G (-19187) 83211 52036 (-100) 100 (-100) (-100) 100 (-100) 100 100 100 100 (-100) (-100))))
theorem k5714 : Valid (split (split (split (split (split (split (split (split (split (split (split (split (split (root ![0,3,4,2,1] 0) 2 5) 0 5) 1 5) 5 3) 3 0) 0 4) 4 1) 1 5) 2 3) 3 4) 5 0) 2 0) 1 0) := sound (split (split (split (split (split (split (split (split (split (split (split (split (split (root ![0,3,4,2,1] 0) 2 5) 0 5) 1 5) 5 3) 3 0) 0 4) 4 1) 1 5) 2 3) 3 4) 5 0) 2 0) 1 0) w5713 (by decide +kernel)
theorem k5715 : Valid (split (split (split (split (split (split (split (split (split (split (split (split (root ![0,3,4,2,1] 0) 2 5) 0 5) 1 5) 5 3) 3 0) 0 4) 4 1) 1 5) 2 3) 3 4) 5 0) 2 0) := glue (split (split (split (split (split (split (split (split (split (split (split (split (root ![0,3,4,2,1] 0) 2 5) 0 5) 1 5) 5 3) 3 0) 0 4) 4 1) 1 5) 2 3) 3 4) 5 0) 2 0) 0 1 k5712 k5714 (by decide +kernel)
theorem k5716 : Valid (split (split (split (split (split (split (split (split (split (split (split (root ![0,3,4,2,1] 0) 2 5) 0 5) 1 5) 5 3) 3 0) 0 4) 4 1) 1 5) 2 3) 3 4) 5 0) := glue (split (split (split (split (split (split (split (split (split (split (split (root ![0,3,4,2,1] 0) 2 5) 0 5) 1 5) 5 3) 3 0) 0 4) 4 1) 1 5) 2 3) 3 4) 5 0) 0 2 k5707 k5715 (by decide +kernel)
theorem k5717 : Valid (split (split (split (split (split (split (split (split (split (split (root ![0,3,4,2,1] 0) 2 5) 0 5) 1 5) 5 3) 3 0) 0 4) 4 1) 1 5) 2 3) 3 4) := glue (split (split (split (split (split (split (split (split (split (split (root ![0,3,4,2,1] 0) 2 5) 0 5) 1 5) 5 3) 3 0) 0 4) 4 1) 1 5) 2 3) 3 4) 0 5 k5699 k5716 (by decide +kernel)
def w5718 : Proof := (.fork 0 3
(G (-7094) 91020 40804 100 100 100 100 100 100 (-100) (-100) 100 100 (-100) (-100))
(.fork 0 5
(G 10413 94073 32277 (-100) 30 (-30) 100 100 100 100 (-30) (-30) (-100) (-100) 100)
(.fork 0 2
(G 9268 93334 34682 (-100) 40 (-40) 100 100 100 100 (-40) (-40) (-100) (-100) 100)
(.fork 0 1
(.fork 1 3
(.fork 0 3
(G (-16966) 87369 45594 100 100 100 100 100 100 (-100) 100 (-100) 100 (-100) (-100))
(.fork 0 4
(G (-17362) 87426 45335 100 100 100 100 100 100 (-100) 100 (-100) 100 (-100) (-100))
(G (-16612) 83722 52102 (-100) 100 (-100) (-100) 100 (-100) 100 100 100 100 (-100) (-100))))
(.fork 1 2
(.fork 0 4
(G (-270) 89336 44933 100 100 100 100 100 100 100 (-100) (-100) (-100) (-100) 100)
(.fork 2 5
(.fork 1 5
(T 53339 (-20313))
(G (-6459) 91561 39684 20 20 100 (-100) 100 (-100) 20 (-20) (-100) (-100) (-100) 100))
(.fork 0 2
(G (-672) 88326 46883 100 100 100 100 100 100 100 (-100) (-100) (-100) (-100) 100)
(G (-6820) 91560 39628 20 20 100 (-100) 100 (-100) 20 (-20) (-100) (-100) (-100) 100))))
(.fork 1 4
(.fork 0 4
(G 209 89993 43604 100 100 100 100 100 100 100 (-100) (-100) (-100) (-100) 100)
(.fork 1 5
(.fork 2 5
(T 53672 (-21354))
(G 256 99192 (-12682) 100 (-100) (-100) 100 100 100 (-100) (-100) 100 (-100) (-100) 100))
(G 1544 99111 (-13218) 100 (-100) (-100) 100 100 100 (-100) (-100) 100 (-100) (-100) 100)))
(.fork 1 5
(.fork 4 5
(.fork 2 5
(T 52443 (-22396))
(G 15367 98718 4306 100 (-100) (-100) 100 100 100 (-100) (-100) 100 100 (-100) (-100)))
(G 16226 98588 4150 100 (-100) (-100) 100 100 100 (-100) (-100) 100 100 (-100) (-100)))
(G 17945 98284 4275 100 (-100) (-100) 100 100 100 (-100) (-100) 100 100 (-100) (-100))))))
(.fork 0 4
(.fork 1 3
(G (-17756) 87161 45691 100 100 100 100 100 100 (-100) 100 (-100) 100 (-100) (-100))
(.fork 1 4
(G (-18147) 87216 45432 100 100 100 100 100 100 (-100) 100 (-100) 100 (-100) (-100))
(G (-17616) 83685 51831 (-100) 100 (-100) (-100) 100 (-100) 100 100 100 100 (-100) (-100))))
(G (-17866) 83456 52115 (-100) 100 (-100) (-100) 100 (-100) 100 100 100 100 (-100) (-100)))))))
theorem k5719 : Valid (split (split (split (split (split (split (split (split (split (split (root ![0,3,4,2,1] 0) 2 5) 0 5) 1 5) 5 3) 3 0) 0 4) 4 1) 1 5) 2 3) 4 3) := sound (split (split (split (split (split (split (split (split (split (split (root ![0,3,4,2,1] 0) 2 5) 0 5) 1 5) 5 3) 3 0) 0 4) 4 1) 1 5) 2 3) 4 3) w5718 (by decide +kernel)
theorem k5720 : Valid (split (split (split (split (split (split (split (split (split (root ![0,3,4,2,1] 0) 2 5) 0 5) 1 5) 5 3) 3 0) 0 4) 4 1) 1 5) 2 3) := glue (split (split (split (split (split (split (split (split (split (root ![0,3,4,2,1] 0) 2 5) 0 5) 1 5) 5 3) 3 0) 0 4) 4 1) 1 5) 2 3) 3 4 k5717 k5719 (by decide +kernel)
def w5721 : Proof := (G (-13314) 91692 37622 (-100) (-100) 100 50 (-100) (-50) 100 (-50) (-50) 100 100 100)
theorem k5722 : Valid (split (split (split (split (split (split (split (split (split (split (root ![0,3,4,2,1] 0) 2 5) 0 5) 1 5) 5 3) 3 0) 0 4) 4 1) 1 5) 3 2) 0 2) := sound (split (split (split (split (split (split (split (split (split (split (root ![0,3,4,2,1] 0) 2 5) 0 5) 1 5) 5 3) 3 0) 0 4) 4 1) 1 5) 3 2) 0 2) w5721 (by decide +kernel)
def w5723 : Proof := (G 11386 92078 37309 (-100) 40 (-40) 100 100 100 100 (-40) (-40) (-100) (-100) 100)
theorem k5724 : Valid (split (split (split (split (split (split (split (split (split (split (split (split (root ![0,3,4,2,1] 0) 2 5) 0 5) 1 5) 5 3) 3 0) 0 4) 4 1) 1 5) 3 2) 2 0) 0 5) 4 5) := sound (split (split (split (split (split (split (split (split (split (split (split (split (root ![0,3,4,2,1] 0) 2 5) 0 5) 1 5) 5 3) 3 0) 0 4) 4 1) 1 5) 3 2) 2 0) 0 5) 4 5) w5723 (by decide +kernel)
def w5725 : Proof := (.fork 2 4
(.fork 0 4
(G (-16841) 87929 44552 (-50) (-50) 100 (-50) (-100) 50 100 (-100) (-100) 100 100 100)
(.fork 2 5
(.fork 0 1
(G (-14568) 88409 44403 (-50) (-50) 100 (-50) (-100) 50 100 (-100) (-100) 100 100 100)
(.fork 0 3
(.fork 3 5
(T 61260 (-17708))
(G (-12764) 82435 55150 (-100) (-100) 100 (-100) (-100) 100 100 100 100 100 (-100) (-100)))
(T 59458 (-18750))))
(.fork 0 2
(G (-15146) 81748 55568 (-100) (-100) 100 (-100) (-100) 100 100 100 100 100 (-100) (-100))
(.fork 0 1
(G (-13551) 82175 55350 (-100) (-100) 100 (-100) (-100) 100 100 100 100 100 (-100) (-100))
(.fork 0 3
(G (-13216) 82177 55428 (-100) (-100) 100 (-100) (-100) 100 100 100 100 100 (-100) (-100))
(T 58698 (-16667)))))))
(.fork 2 5
(.fork 4 5
(.fork 0 1
(G (-41081) 81721 40423 100 100 100 (-100) (-100) 100 (-100) (-100) 100 100 (-100) (-100))
(.fork 0 3
(G (-41471) 81626 40216 100 100 100 (-100) (-100) 100 (-100) (-100) 100 100 (-100) (-100))
(T 58417 (-18750))))
(.fork 0 4
(G (-14014) 89161 43057 100 100 100 100 100 100 (-100) (-100) 100 100 (-100) (-100))
(.fork 0 1
(G (-41342) 81352 40897 100 100 100 (-100) (-100) 100 (-100) (-100) 100 100 (-100) (-100))
(.fork 0 3
(G (-41738) 81260 40679 100 100 100 (-100) (-100) 100 (-100) (-100) 100 100 (-100) (-100))
(T 57656 (-16667))))))
(.fork 0 2
(G (-13545) 88033 45461 100 100 100 100 100 100 (-100) (-100) 100 100 (-100) (-100))
(.fork 0 4
(G (-13651) 88816 43880 100 100 100 100 100 100 (-100) (-100) 100 100 (-100) (-100))
(.fork 0 1
(G (-41489) 81138 41174 100 100 100 (-100) (-100) 100 (-100) (-100) 100 100 (-100) (-100))
(.fork 0 3
(G (-41892) 81045 40949 100 100 100 (-100) (-100) 100 (-100) (-100) 100 100 (-100) (-100))
(T 55854 (-16667))))))))
theorem k5726 : Valid (split (split (split (split (split (split (split (split (split (split (split (split (split (split (root ![0,3,4,2,1] 0) 2 5) 0 5) 1 5) 5 3) 3 0) 0 4) 4 1) 1 5) 3 2) 2 0) 0 5) 5 4) 3 4) 1 4) := sound (split (split (split (split (split (split (split (split (split (split (split (split (split (split (root ![0,3,4,2,1] 0) 2 5) 0 5) 1 5) 5 3) 3 0) 0 4) 4 1) 1 5) 3 2) 2 0) 0 5) 5 4) 3 4) 1 4) w5725 (by decide +kernel)
def w5727 : Proof := (.fork 1 2
(.fork 2 5
(.fork 1 5
(.fork 0 4
(G (-40962) 81877 40228 100 100 100 (-100) (-100) 100 (-100) (-100) 100 100 (-100) (-100))
(.fork 0 3
(G (-41354) 81779 40026 100 100 100 (-100) (-100) 100 (-100) (-100) 100 100 (-100) (-100))
(T 57375 (-19792))))
(.fork 0 1
(G (-11709) 88960 44147 100 100 100 100 100 100 (-100) (-100) 100 100 (-100) (-100))
(.fork 0 4
(G (-41115) 81657 40518 100 100 100 (-100) (-100) 100 (-100) (-100) 100 100 (-100) (-100))
(.fork 0 3
(G (-41513) 81558 40310 100 100 100 (-100) (-100) 100 (-100) (-100) 100 100 (-100) (-100))
(T 55573 (-18750))))))
(.fork 0 2
(G (-12383) 87918 46011 100 100 100 100 100 100 (-100) (-100) 100 100 (-100) (-100))
(.fork 0 1
(G (-11913) 88653 44707 100 100 100 100 100 100 (-100) (-100) 100 100 (-100) (-100))
(.fork 0 4
(G (-41380) 81287 40989 100 100 100 (-100) (-100) 100 (-100) (-100) 100 100 (-100) (-100))
(.fork 0 3
(G (-41784) 81191 40769 100 100 100 (-100) (-100) 100 (-100) (-100) 100 100 (-100) (-100))
(T 54813 (-17708)))))))
(.fork 0 1
(G (-10587) 89786 42737 100 100 100 100 100 100 (-100) (-100) 100 100 (-100) (-100))
(.fork 2 5
(.fork 0 4
(G (-40606) 82371 39575 100 100 100 (-100) (-100) 100 (-100) (-100) 100 100 (-100) (-100))
(.fork 0 3
(G (-40996) 82269 39384 100 100 100 (-100) (-100) 100 (-100) (-100) 100 100 (-100) (-100))
(T 56333 (-21875))))
(.fork 0 2
(G (-11066) 89275 43676 100 100 100 100 100 100 (-100) (-100) 100 100 (-100) (-100))
(.fork 0 4
(G (-40760) 82150 39876 100 100 100 (-100) (-100) 100 (-100) (-100) 100 100 (-100) (-100))
(.fork 0 3
(G (-41156) 82048 39678 100 100 100 (-100) (-100) 100 (-100) (-100) 100 100 (-100) (-100))
(T 54531 (-20833))))))))
theorem k5728 : Valid (split (split (split (split (split (split (split (split (split (split (split (split (split (split (root ![0,3,4,2,1] 0) 2 5) 0 5) 1 5) 5 3) 3 0) 0 4) 4 1) 1 5) 3 2) 2 0) 0 5) 5 4) 3 4) 4 1) := sound (split (split (split (split (split (split (split (split (split (split (split (split (split (split (root ![0,3,4,2,1] 0) 2 5) 0 5) 1 5) 5 3) 3 0) 0 4) 4 1) 1 5) 3 2) 2 0) 0 5) 5 4) 3 4) 4 1) w5727 (by decide +kernel)
theorem k5729 : Valid (split (split (split (split (split (split (split (split (split (split (split (split (split (root ![0,3,4,2,1] 0) 2 5) 0 5) 1 5) 5 3) 3 0) 0 4) 4 1) 1 5) 3 2) 2 0) 0 5) 5 4) 3 4) := glue (split (split (split (split (split (split (split (split (split (split (split (split (split (root ![0,3,4,2,1] 0) 2 5) 0 5) 1 5) 5 3) 3 0) 0 4) 4 1) 1 5) 3 2) 2 0) 0 5) 5 4) 3 4) 1 4 k5726 k5728 (by decide +kernel)
def w5730 : Proof := (G 8894 91818 38604 (-100) 40 (-40) 100 100 100 100 (-40) (-40) (-100) (-100) 100)
theorem k5731 : Valid (split (split (split (split (split (split (split (split (split (split (split (split (split (root ![0,3,4,2,1] 0) 2 5) 0 5) 1 5) 5 3) 3 0) 0 4) 4 1) 1 5) 3 2) 2 0) 0 5) 5 4) 4 3) := sound (split (split (split (split (split (split (split (split (split (split (split (split (split (root ![0,3,4,2,1] 0) 2 5) 0 5) 1 5) 5 3) 3 0) 0 4) 4 1) 1 5) 3 2) 2 0) 0 5) 5 4) 4 3) w5730 (by decide +kernel)
theorem k5732 : Valid (split (split (split (split (split (split (split (split (split (split (split (split (root ![0,3,4,2,1] 0) 2 5) 0 5) 1 5) 5 3) 3 0) 0 4) 4 1) 1 5) 3 2) 2 0) 0 5) 5 4) := glue (split (split (split (split (split (split (split (split (split (split (split (split (root ![0,3,4,2,1] 0) 2 5) 0 5) 1 5) 5 3) 3 0) 0 4) 4 1) 1 5) 3 2) 2 0) 0 5) 5 4) 3 4 k5729 k5731 (by decide +kernel)
theorem k5733 : Valid (split (split (split (split (split (split (split (split (split (split (split (root ![0,3,4,2,1] 0) 2 5) 0 5) 1 5) 5 3) 3 0) 0 4) 4 1) 1 5) 3 2) 2 0) 0 5) := glue (split (split (split (split (split (split (split (split (split (split (split (root ![0,3,4,2,1] 0) 2 5) 0 5) 1 5) 5 3) 3 0) 0 4) 4 1) 1 5) 3 2) 2 0) 0 5) 4 5 k5724 k5732 (by decide +kernel)
def w5734 : Proof := (.fork 2 4
(.fork 0 4
(.fork 4 5
(.fork 2 5
(.fork 1 5
(.fork 3 5
(T 58885 (-15625))
(G (-15755) 98298 (-9450) 100 (-100) (-100) 100 100 100 (-100) (-100) 100 (-100) (-100) 100))
(G (-15638) 98244 (-10173) 100 (-100) (-100) 100 100 100 (-100) (-100) 100 (-100) (-100) 100))
(G (-15655) 81655 55564 (-100) (-100) 100 (-100) (-100) 100 100 100 100 100 (-100) (-100)))
(G (-17233) 81670 55074 (-100) (-100) 100 (-100) (-100) 100 100 100 100 100 (-100) (-100)))
(.fork 0 1
(.fork 2 5
(.fork 1 5
(.fork 3 5
(T 57937 (-15625))
(G (-42172) 81578 39580 100 100 100 (-100) (-100) 100 (-100) (-100) 100 100 (-100) (-100)))
(G (-41771) 81679 39796 100 100 100 (-100) (-100) 100 (-100) (-100) 100 100 (-100) (-100)))
(G (-14288) 89163 42964 100 100 100 100 100 100 (-100) (-100) 100 100 (-100) (-100)))
(.fork 2 5
(.fork 0 5
(.fork 3 5
(T 57177 (-15625))
(G (-13250) 89373 42860 100 100 100 100 100 100 (-100) (-100) 100 100 (-100) (-100)))
(G (-13242) 89021 43589 100 100 100 100 100 100 (-100) (-100) 100 100 (-100) (-100)))
(G (-14109) 88760 43847 100 100 100 100 100 100 (-100) (-100) 100 100 (-100) (-100)))))
(.fork 2 5
(.fork 0 1
(.fork 4 5
(.fork 1 5
(.fork 3 5
(T 55948 (-16667))
(G (-42013) 81344 40225 100 100 100 (-100) (-100) 100 (-100) (-100) 100 100 (-100) (-100)))
(G (-41609) 81442 40446 100 100 100 (-100) (-100) 100 (-100) (-100) 100 100 (-100) (-100)))
(G (-13638) 88917 43678 100 100 100 100 100 100 (-100) (-100) 100 100 (-100) (-100)))
(G (-25369) 87393 41460 100 100 100 (-100) 60 (-60) (-100) (-100) 100 100 (-60) (-60)))
(G (-13439) 87925 45702 100 100 100 100 100 100 (-100) (-100) 100 100 (-100) (-100))))
theorem k5735 : Valid (split (split (split (split (split (split (split (split (split (split (split (split (split (split (root ![0,3,4,2,1] 0) 2 5) 0 5) 1 5) 5 3) 3 0) 0 4) 4 1) 1 5) 3 2) 2 0) 5 0) 0 3) 3 4) 1 4) := sound (split (split (split (split (split (split (split (split (split (split (split (split (split (split (root ![0,3,4,2,1] 0) 2 5) 0 5) 1 5) 5 3) 3 0) 0 4) 4 1) 1 5) 3 2) 2 0) 5 0) 0 3) 3 4) 1 4) w5734 (by decide +kernel)
def w5736 : Proof := (.fork 1 2
(.fork 2 5
(.fork 0 4
(.fork 1 5
(.fork 4 5
(.fork 3 5
(T 54906 (-17708))
(G (-41901) 81492 40042 100 100 100 (-100) (-100) 100 (-100) (-100) 100 100 (-100) (-100)))
(G (-41496) 81594 40257 100 100 100 (-100) (-100) 100 (-100) (-100) 100 100 (-100) (-100)))
(G (-11901) 88757 44504 100 100 100 100 100 100 (-100) (-100) 100 100 (-100) (-100)))
(G (-1386) 87529 48339 100 100 100 100 100 100 100 (-100) (-100) (-100) (-100) 100))
(G (-12271) 87808 46251 100 100 100 100 100 100 (-100) (-100) 100 100 (-100) (-100)))
(.fork 0 1
(.fork 1 5
(.fork 2 5
(.fork 4 5
(.fork 3 5
(.fork 0 5
(T 53724 (-21354))
(G (-40876) 82218 39614 100 100 100 (-100) (-100) 100 (-100) (-100) 100 100 (-100) (-100)))
(G (-41345) 82226 39108 100 100 100 (-100) (-100) 100 (-100) (-100) 100 100 (-100) (-100)))
(G (-40943) 82334 39303 100 100 100 (-100) (-100) 100 (-100) (-100) 100 100 (-100) (-100)))
(G (-10772) 89124 44055 100 100 100 100 100 100 (-100) (-100) 100 100 (-100) (-100)))
(G (-10111) 89239 43980 100 100 100 100 100 100 (-100) (-100) 100 100 (-100) (-100)))
(.fork 0 4
(.fork 2 5
(.fork 4 5
(.fork 3 5
(.fork 1 5
(T 54859 (-19271))
(G (-41348) 82028 39518 100 100 100 (-100) (-100) 100 (-100) (-100) 100 100 (-100) (-100)))
(G (-41815) 82031 39017 100 100 100 (-100) (-100) 100 (-100) (-100) 100 100 (-100) (-100)))
(G (-41410) 82142 39217 100 100 100 (-100) (-100) 100 (-100) (-100) 100 100 (-100) (-100)))
(G (-11400) 88912 44325 100 100 100 100 100 100 (-100) (-100) 100 100 (-100) (-100)))
(G (-1089) 87833 47792 100 100 100 100 100 100 100 (-100) (-100) (-100) (-100) 100))))
theorem k5737 : Valid (split (split (split (split (split (split (split (split (split (split (split (split (split (split (root ![0,3,4,2,1] 0) 2 5) 0 5) 1 5) 5 3) 3 0) 0 4) 4 1) 1 5) 3 2) 2 0) 5 0) 0 3) 3 4) 4 1) := sound (split (split (split (split (split (split (split (split (split (split (split (split (split (split (root ![0,3,4,2,1] 0) 2 5) 0 5) 1 5) 5 3) 3 0) 0 4) 4 1) 1 5) 3 2) 2 0) 5 0) 0 3) 3 4) 4 1) w5736 (by decide +kernel)
theorem k5738 : Valid (split (split (split (split (split (split (split (split (split (split (split (split (split (root ![0,3,4,2,1] 0) 2 5) 0 5) 1 5) 5 3) 3 0) 0 4) 4 1) 1 5) 3 2) 2 0) 5 0) 0 3) 3 4) := glue (split (split (split (split (split (split (split (split (split (split (split (split (split (root ![0,3,4,2,1] 0) 2 5) 0 5) 1 5) 5 3) 3 0) 0 4) 4 1) 1 5) 3 2) 2 0) 5 0) 0 3) 3 4) 1 4 k5735 k5737 (by decide +kernel)
def w5739 : Proof := (G 8985 91686 38896 (-100) 40 (-40) 100 100 100 100 (-40) (-40) (-100) (-100) 100)
theorem k5740 : Valid (split (split (split (split (split (split (split (split (split (split (split (split (split (root ![0,3,4,2,1] 0) 2 5) 0 5) 1 5) 5 3) 3 0) 0 4) 4 1) 1 5) 3 2) 2 0) 5 0) 0 3) 4 3) := sound (split (split (split (split (split (split (split (split (split (split (split (split (split (root ![0,3,4,2,1] 0) 2 5) 0 5) 1 5) 5 3) 3 0) 0 4) 4 1) 1 5) 3 2) 2 0) 5 0) 0 3) 4 3) w5739 (by decide +kernel)
theorem k5741 : Valid (split (split (split (split (split (split (split (split (split (split (split (split (root ![0,3,4,2,1] 0) 2 5) 0 5) 1 5) 5 3) 3 0) 0 4) 4 1) 1 5) 3 2) 2 0) 5 0) 0 3) := glue (split (split (split (split (split (split (split (split (split (split (split (split (root ![0,3,4,2,1] 0) 2 5) 0 5) 1 5) 5 3) 3 0) 0 4) 4 1) 1 5) 3 2) 2 0) 5 0) 0 3) 3 4 k5738 k5740 (by decide +kernel)
def w5742 : Proof := (.fork 2 4
(.fork 3 4
(T 61635 (-9375))
(.fork 1 3
(G (-19811) 83098 51982 (-100) 100 (-100) (-100) 100 (-100) 100 100 100 100 (-100) (-100))
(T 58792 (-11458))))
(.fork 2 5
(.fork 1 3
(.fork 4 5
(.fork 3 5
(T 54240 (-15625))
(.fork 0 3
(G (-1666) 87331 48688 100 100 100 100 100 100 100 (-100) (-100) (-100) (-100) 100)
(T 54333 (-13542))))
(G (-36314) 83548 41244 100 (-100) (-100) (-100) (-100) 100 (-100) (-100) 100 (-100) 100 (-100)))
(T 56802 (-12500)))
(G (-13022) 88137 45412 100 (-100) (-100) 100 (-100) (-100) (-100) (-100) 100 (-100) 100 (-100))))
theorem k5743 : Valid (split (split (split (split (split (split (split (split (split (split (split (split (split (split (root ![0,3,4,2,1] 0) 2 5) 0 5) 1 5) 5 3) 3 0) 0 4) 4 1) 1 5) 3 2) 2 0) 5 0) 3 0) 0 1) 1 4) := sound (split (split (split (split (split (split (split (split (split (split (split (split (split (split (root ![0,3,4,2,1] 0) 2 5) 0 5) 1 5) 5 3) 3 0) 0 4) 4 1) 1 5) 3 2) 2 0) 5 0) 3 0) 0 1) 1 4) w5742 (by decide +kernel)
def w5744 : Proof := (.fork 1 2
(.fork 2 5
(.fork 3 4
(.fork 1 5
(T 54813 (-15625))
(G (-7232) 99048 (-11715) 100 (-100) (-100) 100 100 100 (-100) (-100) 100 (-100) (-100) 100))
(.fork 1 5
(.fork 3 5
(T 53198 (-16667))
(.fork 0 3
(G (-1316) 87390 48592 100 100 100 100 100 100 100 (-100) (-100) (-100) (-100) 100)
(T 53292 (-14583))))
(G (-7795) 99054 (-11293) 100 (-100) (-100) 100 100 100 (-100) (-100) 100 (-100) (-100) 100)))
(G (-11932) 88069 45842 100 (-100) (-100) 100 (-100) (-100) (-100) (-100) 100 (-100) 100 (-100)))
(.fork 1 3
(.fork 3 4
(.fork 2 5
(.fork 4 5
(.fork 1 5
(T 53911 (-18229))
(G 11782 99216 4156 100 (-100) (-100) 100 100 100 (-100) (-100) 100 100 (-100) (-100)))
(G 10351 99399 3573 100 (-100) (-100) 100 100 100 (-100) (-100) 100 100 (-100) (-100)))
(G 12387 99131 4437 100 (-100) (-100) 100 100 100 (-100) (-100) 100 100 (-100) (-100)))
(.fork 2 5
(.fork 3 5
(.fork 1 5
(T 53151 (-18229))
(G (-7211) 90794 41286 20 20 100 (-100) 100 (-100) 20 (-20) (-100) (-100) (-100) 100))
(G (-7768) 90569 41677 20 20 100 (-100) 100 (-100) 20 (-20) (-100) (-100) (-100) 100))
(G (-4521) 99127 (-12386) 100 (-100) (-100) 100 100 100 (-100) (-100) 100 (-100) (-100) 100)))
(.fork 1 5
(.fork 2 5
(.fork 4 5
(.fork 3 5
(T 52776 (-20313))
(G 13020 99060 4202 100 (-100) (-100) 100 100 100 (-100) (-100) 100 100 (-100) (-100)))
(G 11584 99262 3590 100 (-100) (-100) 100 100 100 (-100) (-100) 100 100 (-100) (-100)))
(G 13601 98970 4455 100 (-100) (-100) 100 100 100 (-100) (-100) 100 100 (-100) (-100)))
(G 6659 99558 6625 100 100 100 100 (-100) (-100) (-100) (-100) 100 100 100 100))))
theorem k5745 : Valid (split (split (split (split (split (split (split (split (split (split (split (split (split (split (root ![0,3,4,2,1] 0) 2 5) 0 5) 1 5) 5 3) 3 0) 0 4) 4 1) 1 5) 3 2) 2 0) 5 0) 3 0) 0 1) 4 1) := sound (split (split (split (split (split (split (split (split (split (split (split (split (split (split (root ![0,3,4,2,1] 0) 2 5) 0 5) 1 5) 5 3) 3 0) 0 4) 4 1) 1 5) 3 2) 2 0) 5 0) 3 0) 0 1) 4 1) w5744 (by decide +kernel)
theorem k5746 : Valid (split (split (split (split (split (split (split (split (split (split (split (split (split (root ![0,3,4,2,1] 0) 2 5) 0 5) 1 5) 5 3) 3 0) 0 4) 4 1) 1 5) 3 2) 2 0) 5 0) 3 0) 0 1) := glue (split (split (split (split (split (split (split (split (split (split (split (split (split (root ![0,3,4,2,1] 0) 2 5) 0 5) 1 5) 5 3) 3 0) 0 4) 4 1) 1 5) 3 2) 2 0) 5 0) 3 0) 0 1) 1 4 k5743 k5745 (by decide +kernel)
def w5747 : Proof := (.fork 2 4
(G (-20849) 83051 51651 (-100) 100 (-100) (-100) 100 (-100) 100 100 100 100 (-100) (-100))
(.fork 0 2
(.fork 2 5
(.fork 0 5
(.fork 4 5
(.fork 3 5
(T 53385 (-15625))
(.fork 1 3
(G (-1629) 87197 48929 100 100 100 100 100 100 100 (-100) (-100) (-100) (-100) 100)
(T 53479 (-13542))))
(.fork 1 3
(.fork 3 4
(T 56323 (-9375))
(G (-2174) 86808 49595 100 100 100 100 100 100 100 (-100) (-100) (-100) (-100) 100))
(T 55281 (-10417))))
(.fork 1 3
(.fork 3 4
(T 55562 (-7292))
(G (-18214) 85585 48408 100 100 100 100 100 100 (-100) 100 (-100) 100 (-100) (-100)))
(T 54521 (-8333))))
(G (-14921) 80199 57841 (-100) (-100) 100 (-100) (-100) 100 100 100 100 100 (-100) (-100)))
(G (-19420) 82497 53076 (-100) 100 (-100) (-100) 100 (-100) 100 100 100 100 (-100) (-100))))
theorem k5748 : Valid (split (split (split (split (split (split (split (split (split (split (split (split (split (root ![0,3,4,2,1] 0) 2 5) 0 5) 1 5) 5 3) 3 0) 0 4) 4 1) 1 5) 3 2) 2 0) 5 0) 3 0) 1 0) := sound (split (split (split (split (split (split (split (split (split (split (split (split (split (root ![0,3,4,2,1] 0) 2 5) 0 5) 1 5) 5 3) 3 0) 0 4) 4 1) 1 5) 3 2) 2 0) 5 0) 3 0) 1 0) w5747 (by decide +kernel)
theorem k5749 : Valid (split (split (split (split (split (split (split (split (split (split (split (split (root ![0,3,4,2,1] 0) 2 5) 0 5) 1 5) 5 3) 3 0) 0 4) 4 1) 1 5) 3 2) 2 0) 5 0) 3 0) := glue (split (split (split (split (split (split (split (split (split (split (split (split (root ![0,3,4,2,1] 0) 2 5) 0 5) 1 5) 5 3) 3 0) 0 4) 4 1) 1 5) 3 2) 2 0) 5 0) 3 0) 0 1 k5746 k5748 (by decide +kernel)
theorem k5750 : Valid (split (split (split (split (split (split (split (split (split (split (split (root ![0,3,4,2,1] 0) 2 5) 0 5) 1 5) 5 3) 3 0) 0 4) 4 1) 1 5) 3 2) 2 0) 5 0) := glue (split (split (split (split (split (split (split (split (split (split (split (root ![0,3,4,2,1] 0) 2 5) 0 5) 1 5) 5 3) 3 0) 0 4) 4 1) 1 5) 3 2) 2 0) 5 0) 0 3 k5741 k5749 (by decide +kernel)
theorem k5751 : Valid (split (split (split (split (split (split (split (split (split (split (root ![0,3,4,2,1] 0) 2 5) 0 5) 1 5) 5 3) 3 0) 0 4) 4 1) 1 5) 3 2) 2 0) := glue (split (split (split (split (split (split (split (split (split (split (root ![0,3,4,2,1] 0) 2 5) 0 5) 1 5) 5 3) 3 0) 0 4) 4 1) 1 5) 3 2) 2 0) 0 5 k5733 k5750 (by decide +kernel)
theorem k5752 : Valid (split (split (split (split (split (split (split (split (split (root ![0,3,4,2,1] 0) 2 5) 0 5) 1 5) 5 3) 3 0) 0 4) 4 1) 1 5) 3 2) := glue (split (split (split (split (split (split (split (split (split (root ![0,3,4,2,1] 0) 2 5) 0 5) 1 5) 5 3) 3 0) 0 4) 4 1) 1 5) 3 2) 0 2 k5722 k5751 (by decide +kernel)
theorem k5753 : Valid (split (split (split (split (split (split (split (split (root ![0,3,4,2,1] 0) 2 5) 0 5) 1 5) 5 3) 3 0) 0 4) 4 1) 1 5) := glue (split (split (split (split (split (split (split (split (root ![0,3,4,2,1] 0) 2 5) 0 5) 1 5) 5 3) 3 0) 0 4) 4 1) 1 5) 2 3 k5720 k5752 (by decide +kernel)
def w5754 : Proof := (.fork 1 3
(.fork 2 3
(.fork 3 4
(.fork 0 2
(G (-11181) 89823 42506 100 (-100) (-100) 100 (-100) (-100) (-100) (-100) 100 (-100) 100 (-100))
(.fork 0 1
(G (-12151) 89665 42574 100 (-100) (-100) 100 (-100) (-100) (-100) (-100) 100 (-100) 100 (-100))
(.fork 0 5
(G (-13086) 89483 42679 100 (-100) (-100) 100 (-100) (-100) (-100) (-100) 100 (-100) 100 (-100))
(.fork 0 3
(G (-13724) 82230 55226 (-100) (-100) 100 (-100) (-100) 100 100 100 100 100 (-100) (-100))
(G (-20472) 83258 51468 (-100) 100 (-100) (-100) 100 (-100) 100 100 100 100 (-100) (-100))))))
(.fork 0 3
(G (-7323) 90528 41845 100 100 100 100 100 100 (-100) (-100) 100 100 (-100) (-100))
(.fork 0 2
(G (-8788) 89612 43503 100 100 100 100 100 100 (-100) (-100) 100 100 (-100) (-100))
(.fork 0 1
(G (-43142) 84321 32074 100 100 100 (-100) (-100) 100 (-100) (-100) 100 100 (-100) (-100))
(.fork 0 5
(G (-8792) 82780 55409 (-100) (-100) 100 (-100) (-100) 100 100 100 100 100 (-100) (-100))
(.fork 0 4
(G (-10977) 82586 55309 (-100) (-100) 100 (-100) (-100) 100 100 100 100 100 (-100) (-100))
(G (-18252) 83353 52146 (-100) 100 (-100) (-100) 100 (-100) 100 100 100 100 (-100) (-100))))))))
(.fork 0 2
(G (-20268) 88719 41452 (-100) (-100) 100 (-100) 100 (-100) 100 100 100 100 (-100) (-100))
(.fork 0 3
(G (-10799) 88843 44613 100 (-100) (-100) 100 (-100) (-100) (-100) (-100) 100 (-100) 100 (-100))
(.fork 0 1
(G (-11736) 88662 44736 100 (-100) (-100) 100 (-100) (-100) (-100) (-100) 100 (-100) 100 (-100))
(.fork 0 5
(G (-12635) 88456 44900 100 (-100) (-100) 100 (-100) (-100) (-100) (-100) 100 (-100) 100 (-100))
(.fork 2 4
(G (-21212) 82937 51687 (-100) 100 (-100) (-100) 100 (-100) 100 100 100 100 (-100) (-100))
(.fork 0 2
(G (-14740) 80397 57611 (-100) (-100) 100 (-100) (-100) 100 100 100 100 100 (-100) (-100))
(G (-19801) 82372 53130 (-100) 100 (-100) (-100) 100 (-100) 100 100 100 100 (-100) (-100)))))))))
(.fork 0 2
(G (-1336) 89846 43885 (-100) 100 (-100) 100 100 100 (-100) (-100) 100 100 (-100) (-100))
(.fork 0 1
(G (-33091) 87591 35111 100 (-100) (-100) (-100) (-100) 100 (-100) (-100) 100 (-100) 100 (-100))
(G (-13525) 83740 52959 (-100) (-100) 100 (-100) (-100) 100 (-100) 100 (-100) 100 (-100) (-100)))))
theorem k5755 : Valid (split (split (split (split (split (split (split (split (root ![0,3,4,2,1] 0) 2 5) 0 5) 1 5) 5 3) 3 0) 0 4) 4 1) 5 1) := sound (split (split (split (split (split (split (split (split (root ![0,3,4,2,1] 0) 2 5) 0 5) 1 5) 5 3) 3 0) 0 4) 4 1) 5 1) w5754 (by decide +kernel)
theorem k5756 : Valid (split (split (split (split (split (split (split (root ![0,3,4,2,1] 0) 2 5) 0 5) 1 5) 5 3) 3 0) 0 4) 4 1) := glue (split (split (split (split (split (split (split (root ![0,3,4,2,1] 0) 2 5) 0 5) 1 5) 5 3) 3 0) 0 4) 4 1) 1 5 k5753 k5755 (by decide +kernel)
theorem k5757 : Valid (split (split (split (split (split (split (root ![0,3,4,2,1] 0) 2 5) 0 5) 1 5) 5 3) 3 0) 0 4) := glue (split (split (split (split (split (split (root ![0,3,4,2,1] 0) 2 5) 0 5) 1 5) 5 3) 3 0) 0 4) 1 4 k5697 k5756 (by decide +kernel)
def w5758 : Proof := (.fork 0 5
(G 13472 92896 34479 (-100) 40 (-40) 100 100 100 100 (-40) (-40) (-100) (-100) 100)
(.fork 2 4
(.fork 1 3
(.fork 3 5
(T 45521 (-28125))
(.fork 0 3
(G 995 89558 44479 100 100 100 100 100 100 100 (-100) (-100) (-100) (-100) 100)
(.fork 0 4
(G (-13783) 87200 46970 100 100 100 100 100 100 (-100) 100 (-100) 100 (-100) (-100))
(G 36060 85877 36399 (-100) (-100) 100 100 100 100 100 (-100) (-100) (-100) (-100) 100))))
(T 46000 (-27083)))
(G (-42020) 83633 35211 100 100 100 (-100) (-100) 100 (-100) (-100) 100 100 (-100) (-100))))
theorem k5759 : Valid (split (split (split (split (split (split (split (split (split (split (split (root ![0,3,4,2,1] 0) 2 5) 0 5) 1 5) 5 3) 3 0) 4 0) 0 5) 1 5) 2 3) 3 4) 4 5) := sound (split (split (split (split (split (split (split (split (split (split (split (root ![0,3,4,2,1] 0) 2 5) 0 5) 1 5) 5 3) 3 0) 4 0) 0 5) 1 5) 2 3) 3 4) 4 5) w5758 (by decide +kernel)
def w5760 : Proof := (.fork 1 4
(G (-15251) 82946 53734 (-100) 100 (-100) (-100) 100 (-100) 100 100 100 100 (-100) (-100))
(.fork 1 3
(G (-14091) 83346 53431 (-100) 100 (-100) (-100) 100 (-100) 100 100 100 100 (-100) (-100))
(.fork 1 2
(.fork 0 5
(.fork 2 5
(.fork 1 5
(T 50401 (-21354))
(.fork 2 3
(G (-6747) 82435 56204 (-100) (-100) 100 (-100) (-100) 100 100 100 100 100 (-100) (-100))
(.fork 0 4
(G (-6567) 91174 40549 20 20 100 (-100) 100 (-100) 20 (-20) (-100) (-100) (-100) 100)
(.fork 1 2
(T 49500 (-20833))
(G (-6646) 82239 56503 (-100) (-100) 100 (-100) (-100) 100 100 100 100 100 (-100) (-100))))))
(.fork 0 2
(.fork 2 4
(G (-6784) 91162 40540 20 20 100 (-100) 100 (-100) 20 (-20) (-100) (-100) (-100) 100)
(G (-518) 87947 47594 100 100 100 100 100 100 100 (-100) (-100) (-100) (-100) 100))
(.fork 3 5
(.fork 0 4
(G (-6649) 91099 40704 20 20 100 (-100) 100 (-100) 20 (-20) (-100) (-100) (-100) 100)
(.fork 1 5
(T 48693 (-20313))
(G (-6682) 82074 56738 (-100) (-100) 100 (-100) (-100) 100 100 100 100 100 (-100) (-100))))
(G (-6786) 82271 56439 (-100) (-100) 100 (-100) (-100) 100 100 100 100 100 (-100) (-100)))))
(G (-6110) 81907 57043 (-100) (-100) 100 (-100) (-100) 100 100 100 100 100 (-100) (-100)))
(.fork 0 5
(.fork 1 5
(.fork 2 5
(T 50120 (-22396))
(G (-6353) 82485 56177 (-100) (-100) 100 (-100) (-100) 100 100 100 100 100 (-100) (-100)))
(G (-5556) 82622 56060 (-100) (-100) 100 (-100) (-100) 100 100 100 100 100 (-100) (-100)))
(G (-4584) 82268 56665 (-100) (-100) 100 (-100) (-100) 100 100 100 100 100 (-100) (-100))))))
theorem k5761 : Valid (split (split (split (split (split (split (split (split (split (split (split (split (root ![0,3,4,2,1] 0) 2 5) 0 5) 1 5) 5 3) 3 0) 4 0) 0 5) 1 5) 2 3) 3 4) 5 4) 2 4) := sound (split (split (split (split (split (split (split (split (split (split (split (split (root ![0,3,4,2,1] 0) 2 5) 0 5) 1 5) 5 3) 3 0) 4 0) 0 5) 1 5) 2 3) 3 4) 5 4) 2 4) w5760 (by decide +kernel)
def w5762 : Proof := (.fork 2 5
(.fork 1 3
(.fork 0 3
(G 297 88970 45653 100 100 100 100 100 100 100 (-100) (-100) (-100) (-100) 100)
(.fork 0 5
(G (-14535) 86882 47331 100 100 100 100 100 100 (-100) 100 (-100) 100 (-100) (-100))
(G 35112 85859 37356 (-100) (-100) 100 100 100 100 100 (-100) (-100) (-100) (-100) 100)))
(.fork 1 4
(.fork 0 5
(G (-15258) 86989 46906 100 100 100 100 100 100 (-100) 100 (-100) 100 (-100) (-100))
(G 34340 86207 37272 (-100) (-100) 100 100 100 100 100 (-100) (-100) (-100) (-100) 100))
(.fork 0 5
(.fork 1 5
(G 32695 86270 38581 (-100) (-100) 100 100 100 100 100 (-100) (-100) (-100) (-100) 100)
(G (-4551) 82860 55799 (-100) (-100) 100 (-100) (-100) 100 100 100 100 100 (-100) (-100)))
(G (-3586) 82512 56382 (-100) (-100) 100 (-100) (-100) 100 100 100 100 100 (-100) (-100)))))
(G (-43091) 83102 35174 100 100 100 (-100) (-100) 100 (-100) (-100) 100 100 (-100) (-100)))
theorem k5763 : Valid (split (split (split (split (split (split (split (split (split (split (split (split (root ![0,3,4,2,1] 0) 2 5) 0 5) 1 5) 5 3) 3 0) 4 0) 0 5) 1 5) 2 3) 3 4) 5 4) 4 2) := sound (split (split (split (split (split (split (split (split (split (split (split (split (root ![0,3,4,2,1] 0) 2 5) 0 5) 1 5) 5 3) 3 0) 4 0) 0 5) 1 5) 2 3) 3 4) 5 4) 4 2) w5762 (by decide +kernel)
theorem k5764 : Valid (split (split (split (split (split (split (split (split (split (split (split (root ![0,3,4,2,1] 0) 2 5) 0 5) 1 5) 5 3) 3 0) 4 0) 0 5) 1 5) 2 3) 3 4) 5 4) := glue (split (split (split (split (split (split (split (split (split (split (split (root ![0,3,4,2,1] 0) 2 5) 0 5) 1 5) 5 3) 3 0) 4 0) 0 5) 1 5) 2 3) 3 4) 5 4) 2 4 k5761 k5763 (by decide +kernel)
theorem k5765 : Valid (split (split (split (split (split (split (split (split (split (split (root ![0,3,4,2,1] 0) 2 5) 0 5) 1 5) 5 3) 3 0) 4 0) 0 5) 1 5) 2 3) 3 4) := glue (split (split (split (split (split (split (split (split (split (split (root ![0,3,4,2,1] 0) 2 5) 0 5) 1 5) 5 3) 3 0) 4 0) 0 5) 1 5) 2 3) 3 4) 4 5 k5759 k5764 (by decide +kernel)
def w5766 : Proof := (G (-42240) 85069 31291 100 100 100 (-100) (-100) 100 (-100) (-100) 100 100 (-100) (-100))
theorem k5767 : Valid (split (split (split (split (split (split (split (split (split (split (root ![0,3,4,2,1] 0) 2 5) 0 5) 1 5) 5 3) 3 0) 4 0) 0 5) 1 5) 2 3) 4 3) := sound (split (split (split (split (split (split (split (split (split (split (root ![0,3,4,2,1] 0) 2 5) 0 5) 1 5) 5 3) 3 0) 4 0) 0 5) 1 5) 2 3) 4 3) w5766 (by decide +kernel)
theorem k5768 : Valid (split (split (split (split (split (split (split (split (split (root ![0,3,4,2,1] 0) 2 5) 0 5) 1 5) 5 3) 3 0) 4 0) 0 5) 1 5) 2 3) := glue (split (split (split (split (split (split (split (split (split (root ![0,3,4,2,1] 0) 2 5) 0 5) 1 5) 5 3) 3 0) 4 0) 0 5) 1 5) 2 3) 3 4 k5765 k5767 (by decide +kernel)
def w5769 : Proof := (.fork 2 5
(.fork 0 5
(G 31250 87555 36846 (-80) (-80) 100 100 100 100 100 (-100) (-100) (-80) (-100) 80)
(.fork 3 4
(T 45813 (-27083))
(G (-41237) 83043 37461 100 100 100 (-100) (-100) 100 (-100) (-100) 100 100 (-100) (-100))))
(.fork 3 4
(.fork 1 2
(.fork 0 2
(G (-432) 86887 49502 100 100 100 100 100 100 100 (-100) (-100) (-100) (-100) 100)
(G 33175 84818 41296 (-100) (-100) 100 100 100 100 100 (-100) (-100) (-100) (-100) 100))
(G 33434 85880 38818 (-100) (-100) 100 100 100 100 100 (-100) (-100) (-100) (-100) 100))
(G (-42150) 81942 38844 100 100 100 (-100) (-100) 100 (-100) (-100) 100 100 (-100) (-100))))
theorem k5770 : Valid (split (split (split (split (split (split (split (split (split (split (split (root ![0,3,4,2,1] 0) 2 5) 0 5) 1 5) 5 3) 3 0) 4 0) 0 5) 1 5) 3 2) 2 4) 4 5) := sound (split (split (split (split (split (split (split (split (split (split (split (root ![0,3,4,2,1] 0) 2 5) 0 5) 1 5) 5 3) 3 0) 4 0) 0 5) 1 5) 3 2) 2 4) 4 5) w5769 (by decide +kernel)
def w5771 : Proof := (.fork 2 4
(G (-17426) 82366 53965 (-100) 100 (-100) (-100) 100 (-100) 100 100 100 100 (-100) (-100))
(.fork 2 5
(.fork 4 5
(.fork 0 5
(.fork 3 5
(T 51583 (-16667))
(.fork 1 3
(G (-16833) 86069 48051 100 100 100 100 100 100 (-100) 100 (-100) 100 (-100) (-100))
(T 51677 (-14583))))
(.fork 0 3
(.fork 1 3
(G (-16627) 85871 48474 100 100 100 100 100 100 (-100) 100 (-100) 100 (-100) (-100))
(.fork 1 2
(G (-16587) 85956 48336 100 100 100 100 100 100 (-100) 100 (-100) 100 (-100) (-100))
(G (-16585) 82590 53887 (-100) 100 (-100) (-100) 100 (-100) 100 100 100 100 (-100) (-100))))
(.fork 0 2
(T 49875 (-13542))
(G (-15424) 82272 54712 (-100) 100 (-100) (-100) 100 (-100) 100 100 100 100 (-100) (-100)))))
(.fork 0 3
(.fork 1 3
(G (-17401) 85530 48804 100 100 100 100 100 100 (-100) 100 (-100) 100 (-100) (-100))
(.fork 1 4
(G (-29487) 86256 41115 (-100) (-100) 100 (-100) 100 (-100) (-100) 100 (-100) 100 100 100)
(.fork 1 2
(G (-28904) 86451 41118 (-100) (-100) 100 (-100) 100 (-100) (-100) 100 (-100) 100 100 100)
(G (-17426) 82447 53841 (-100) 100 (-100) (-100) 100 (-100) 100 100 100 100 (-100) (-100)))))
(.fork 0 2
(.fork 1 4
(G (-2609) 82664 56213 100 100 100 100 100 100 100 (-100) (-100) (-100) 100 (-100))
(.fork 1 2
(G (-28404) 86400 41571 (-100) (-100) 100 (-100) 100 (-100) (-100) 100 (-100) 100 100 100)
(G (-17039) 82297 54193 (-100) 100 (-100) (-100) 100 (-100) 100 100 100 100 (-100) (-100))))
(G (-16550) 81985 54814 (-100) 100 (-100) (-100) 100 (-100) 100 100 100 100 (-100) (-100)))))
(G (-13189) 80224 58226 (-100) (-100) 100 (-100) (-100) 100 100 100 100 100 (-100) (-100))))
theorem k5772 : Valid (split (split (split (split (split (split (split (split (split (split (split (split (split (split (root ![0,3,4,2,1] 0) 2 5) 0 5) 1 5) 5 3) 3 0) 4 0) 0 5) 1 5) 3 2) 2 4) 5 4) 3 4) 1 4) 0 4) := sound (split (split (split (split (split (split (split (split (split (split (split (split (split (split (root ![0,3,4,2,1] 0) 2 5) 0 5) 1 5) 5 3) 3 0) 4 0) 0 5) 1 5) 3 2) 2 4) 5 4) 3 4) 1 4) 0 4) w5771 (by decide +kernel)
def w5773 : Proof := (.fork 0 2
(.fork 2 5
(.fork 0 5
(.fork 4 5
(.fork 3 5
(T 50542 (-17708))
(.fork 1 3
(G (-16289) 86104 48175 100 100 100 100 100 100 (-100) 100 (-100) 100 (-100) (-100))
(T 50635 (-15625))))
(.fork 1 3
(G (-48180) 81339 32600 100 (-100) (-100) (-100) 100 (-100) (-100) 100 (-100) 100 100 100)
(.fork 2 4
(G (-15104) 82346 54690 (-100) 100 (-100) (-100) 100 (-100) 100 100 100 100 (-100) (-100))
(T 49688 (-14583)))))
(G (-9121) 98745 (-12890) 100 (-100) (-100) 100 100 100 (-100) (-100) 100 (-100) (-100) 100))
(G (-11341) 80339 58456 (-100) (-100) 100 (-100) (-100) 100 100 100 100 100 (-100) (-100)))
(G (-13318) 82119 55490 (-100) 100 (-100) (-100) 100 (-100) 100 100 100 100 (-100) (-100)))
theorem k5774 : Valid (split (split (split (split (split (split (split (split (split (split (split (split (split (split (root ![0,3,4,2,1] 0) 2 5) 0 5) 1 5) 5 3) 3 0) 4 0) 0 5) 1 5) 3 2) 2 4) 5 4) 3 4) 1 4) 4 0) := sound (split (split (split (split (split (split (split (split (split (split (split (split (split (split (root ![0,3,4,2,1] 0) 2 5) 0 5) 1 5) 5 3) 3 0) 4 0) 0 5) 1 5) 3 2) 2 4) 5 4) 3 4) 1 4) 4 0) w5773 (by decide +kernel)
theorem k5775 : Valid (split (split (split (split (split (split (split (split (split (split (split (split (split (root ![0,3,4,2,1] 0) 2 5) 0 5) 1 5) 5 3) 3 0) 4 0) 0 5) 1 5) 3 2) 2 4) 5 4) 3 4) 1 4) := glue (split (split (split (split (split (split (split (split (split (split (split (split (split (root ![0,3,4,2,1] 0) 2 5) 0 5) 1 5) 5 3) 3 0) 4 0) 0 5) 1 5) 3 2) 2 4) 5 4) 3 4) 1 4) 0 4 k5772 k5774 (by decide +kernel)
def w5776 : Proof := (.fork 0 2
(.fork 2 5
(.fork 0 5
(.fork 1 5
(.fork 3 5
(T 51302 (-17708))
(.fork 3 4
(T 51396 (-15625))
(G (-931) 87313 48740 100 100 100 100 100 100 100 (-100) (-100) (-100) (-100) 100)))
(G (-6432) 99195 (-10903) 100 (-100) (-100) 100 100 100 (-100) (-100) 100 (-100) (-100) 100))
(G (-6260) 99115 (-11706) 100 (-100) (-100) 100 100 100 (-100) (-100) 100 (-100) (-100) 100))
(G (-11065) 87462 47201 100 (-100) (-100) 100 (-100) (-100) (-100) (-100) 100 (-100) 100 (-100)))
(.fork 0 5
(.fork 2 5
(.fork 1 5
(.fork 3 5
(T 49406 (-19792))
(.fork 0 3
(G (-7624) 90301 42279 20 20 100 (-100) 100 (-100) 20 (-20) (-100) (-100) (-100) 100)
(T 48552 (-18750))))
(G (-8544) 81469 57357 (-100) (-100) 100 (-100) (-100) 100 100 100 100 100 (-100) (-100)))
(G (-8386) 81112 57883 (-100) (-100) 100 (-100) (-100) 100 100 100 100 100 (-100) (-100)))
(G (-6926) 81041 58175 (-100) (-100) 100 (-100) (-100) 100 100 100 100 100 (-100) (-100))))
theorem k5777 : Valid (split (split (split (split (split (split (split (split (split (split (split (split (split (split (root ![0,3,4,2,1] 0) 2 5) 0 5) 1 5) 5 3) 3 0) 4 0) 0 5) 1 5) 3 2) 2 4) 5 4) 3 4) 4 1) 1 2) := sound (split (split (split (split (split (split (split (split (split (split (split (split (split (split (root ![0,3,4,2,1] 0) 2 5) 0 5) 1 5) 5 3) 3 0) 4 0) 0 5) 1 5) 3 2) 2 4) 5 4) 3 4) 4 1) 1 2) w5776 (by decide +kernel)
def w5778 : Proof := (.fork 1 3
(.fork 0 5
(.fork 2 5
(.fork 3 5
(.fork 1 5
(T 50307 (-20313))
(.fork 0 4
(G (-6728) 90913 41104 20 20 100 (-100) 100 (-100) 20 (-20) (-100) (-100) (-100) 100)
(.fork 1 3
(T 49359 (-20313))
(G (-6843) 82091 56694 (-100) (-100) 100 (-100) (-100) 100 100 100 100 100 (-100) (-100)))))
(.fork 0 3
(G (-7457) 90476 41934 20 20 100 (-100) 100 (-100) 20 (-20) (-100) (-100) (-100) 100)
(.fork 0 4
(G (-6812) 90835 41263 20 20 100 (-100) 100 (-100) 20 (-20) (-100) (-100) (-100) 100)
(.fork 1 5
(T 48552 (-19792))
(G (-6878) 81926 56928 (-100) (-100) 100 (-100) (-100) 100 100 100 100 100 (-100) (-100))))))
(G (-8464) 81623 57149 (-100) (-100) 100 (-100) (-100) 100 100 100 100 100 (-100) (-100)))
(G (-6865) 81467 57585 (-100) (-100) 100 (-100) (-100) 100 100 100 100 100 (-100) (-100)))
(.fork 0 5
(.fork 1 5
(.fork 2 5
(.fork 3 5
(T 50026 (-21354))
(G (-6953) 82206 56514 (-100) (-100) 100 (-100) (-100) 100 100 100 100 100 (-100) (-100)))
(G (-7308) 81942 56852 (-100) (-100) 100 (-100) (-100) 100 100 100 100 100 (-100) (-100)))
(G (-6319) 82185 56619 (-100) (-100) 100 (-100) (-100) 100 100 100 100 100 (-100) (-100)))
(G (-5347) 81827 57235 (-100) (-100) 100 (-100) (-100) 100 100 100 100 100 (-100) (-100))))
theorem k5779 : Valid (split (split (split (split (split (split (split (split (split (split (split (split (split (split (root ![0,3,4,2,1] 0) 2 5) 0 5) 1 5) 5 3) 3 0) 4 0) 0 5) 1 5) 3 2) 2 4) 5 4) 3 4) 4 1) 2 1) := sound (split (split (split (split (split (split (split (split (split (split (split (split (split (split (root ![0,3,4,2,1] 0) 2 5) 0 5) 1 5) 5 3) 3 0) 4 0) 0 5) 1 5) 3 2) 2 4) 5 4) 3 4) 4 1) 2 1) w5778 (by decide +kernel)
theorem k5780 : Valid (split (split (split (split (split (split (split (split (split (split (split (split (split (root ![0,3,4,2,1] 0) 2 5) 0 5) 1 5) 5 3) 3 0) 4 0) 0 5) 1 5) 3 2) 2 4) 5 4) 3 4) 4 1) := glue (split (split (split (split (split (split (split (split (split (split (split (split (split (root ![0,3,4,2,1] 0) 2 5) 0 5) 1 5) 5 3) 3 0) 4 0) 0 5) 1 5) 3 2) 2 4) 5 4) 3 4) 4 1) 1 2 k5777 k5779 (by decide +kernel)
theorem k5781 : Valid (split (split (split (split (split (split (split (split (split (split (split (split (root ![0,3,4,2,1] 0) 2 5) 0 5) 1 5) 5 3) 3 0) 4 0) 0 5) 1 5) 3 2) 2 4) 5 4) 3 4) := glue (split (split (split (split (split (split (split (split (split (split (split (split (root ![0,3,4,2,1] 0) 2 5) 0 5) 1 5) 5 3) 3 0) 4 0) 0 5) 1 5) 3 2) 2 4) 5 4) 3 4) 1 4 k5775 k5780 (by decide +kernel)
def w5782 : Proof := (.fork 3 5
(.fork 1 2
(.fork 0 2
(G (-1030) 86513 50145 100 100 100 100 100 100 100 (-100) (-100) (-100) (-100) 100)
(G 32772 85081 41077 (-100) (-100) 100 100 100 100 100 (-100) (-100) (-100) (-100) 100))
(G 33059 86137 38567 (-100) (-100) 100 100 100 100 100 (-100) (-100) (-100) (-100) 100))
(G (-42833) 81925 38127 100 100 100 (-100) (-100) 100 (-100) (-100) 100 100 (-100) (-100)))
theorem k5783 : Valid (split (split (split (split (split (split (split (split (split (split (split (split (root ![0,3,4,2,1] 0) 2 5) 0 5) 1 5) 5 3) 3 0) 4 0) 0 5) 1 5) 3 2) 2 4) 5 4) 4 3) := sound (split (split (split (split (split (split (split (split (split (split (split (split (root ![0,3,4,2,1] 0) 2 5) 0 5) 1 5) 5 3) 3 0) 4 0) 0 5) 1 5) 3 2) 2 4) 5 4) 4 3) w5782 (by decide +kernel)
theorem k5784 : Valid (split (split (split (split (split (split (split (split (split (split (split (root ![0,3,4,2,1] 0) 2 5) 0 5) 1 5) 5 3) 3 0) 4 0) 0 5) 1 5) 3 2) 2 4) 5 4) := glue (split (split (split (split (split (split (split (split (split (split (split (root ![0,3,4,2,1] 0) 2 5) 0 5) 1 5) 5 3) 3 0) 4 0) 0 5) 1 5) 3 2) 2 4) 5 4) 3 4 k5781 k5783 (by decide +kernel)
theorem k5785 : Valid (split (split (split (split (split (split (split (split (split (split (root ![0,3,4,2,1] 0) 2 5) 0 5) 1 5) 5 3) 3 0) 4 0) 0 5) 1 5) 3 2) 2 4) := glue (split (split (split (split (split (split (split (split (split (split (root ![0,3,4,2,1] 0) 2 5) 0 5) 1 5) 5 3) 3 0) 4 0) 0 5) 1 5) 3 2) 2 4) 4 5 k5770 k5784 (by decide +kernel)
def w5786 : Proof := (G (-41826) 81488 40127 100 100 100 (-100) (-100) 100 (-100) (-100) 100 100 (-100) (-100))
theorem k5787 : Valid (split (split (split (split (split (split (split (split (split (split (root ![0,3,4,2,1] 0) 2 5) 0 5) 1 5) 5 3) 3 0) 4 0) 0 5) 1 5) 3 2) 4 2) := sound (split (split (split (split (split (split (split (split (split (split (root ![0,3,4,2,1] 0) 2 5) 0 5) 1 5) 5 3) 3 0) 4 0) 0 5) 1 5) 3 2) 4 2) w5786 (by decide +kernel)
theorem k5788 : Valid (split (split (split (split (split (split (split (split (split (root ![0,3,4,2,1] 0) 2 5) 0 5) 1 5) 5 3) 3 0) 4 0) 0 5) 1 5) 3 2) := glue (split (split (split (split (split (split (split (split (split (root ![0,3,4,2,1] 0) 2 5) 0 5) 1 5) 5 3) 3 0) 4 0) 0 5) 1 5) 3 2) 2 4 k5785 k5787 (by decide +kernel)
theorem k5789 : Valid (split (split (split (split (split (split (split (split (root ![0,3,4,2,1] 0) 2 5) 0 5) 1 5) 5 3) 3 0) 4 0) 0 5) 1 5) := glue (split (split (split (split (split (split (split (split (root ![0,3,4,2,1] 0) 2 5) 0 5) 1 5) 5 3) 3 0) 4 0) 0 5) 1 5) 2 3 k5768 k5788 (by decide +kernel)
def w5790 : Proof := (.fork 1 3
(.fork 2 3
(.fork 3 4
(.fork 2 4
(.fork 1 4
(.fork 4 5
(G (-7098) 82130 56607 (-100) (-100) 100 (-100) (-100) 100 100 100 100 100 (-100) (-100))
(G (-15671) 82834 53786 (-100) 100 (-100) (-100) 100 (-100) 100 100 100 100 (-100) (-100)))
(G (-42467) 83970 33847 100 100 100 (-100) (-100) 100 (-100) (-100) 100 100 (-100) (-100)))
(G (-42892) 83930 33407 100 100 100 (-100) (-100) 100 (-100) (-100) 100 100 (-100) (-100)))
(G (-42936) 85357 29507 100 100 100 (-100) (-100) 100 (-100) (-100) 100 100 (-100) (-100)))
(.fork 2 4
(.fork 3 4
(.fork 1 4
(.fork 4 5
(G (-10018) 87872 46672 100 (-100) (-100) 100 (-100) (-100) (-100) (-100) 100 (-100) 100 (-100))
(.fork 0 4
(.fork 2 4
(G (-17823) 82239 54028 (-100) 100 (-100) (-100) 100 (-100) 100 100 100 100 (-100) (-100))
(G (-13030) 80418 57993 (-100) (-100) 100 (-100) (-100) 100 100 100 100 100 (-100) (-100)))
(G (-9752) 80726 58209 (-100) (-100) 100 (-100) (-100) 100 100 100 100 100 (-100) (-100))))
(G (-42231) 82749 37002 100 100 100 (-100) (-100) 100 (-100) (-100) 100 100 (-100) (-100)))
(G (-42729) 82759 36403 100 100 100 (-100) (-100) 100 (-100) (-100) 100 100 (-100) (-100)))
(G (-42721) 81939 38221 100 100 100 (-100) (-100) 100 (-100) (-100) 100 100 (-100) (-100))))
(.fork 2 4
(.fork 1 4
(G (-10196) 83802 53603 (-100) (-100) 100 (-100) (-100) 100 (-100) 100 (-100) 100 (-100) (-100))
(G (-30062) 88547 35437 100 (-100) (-100) (-100) (-100) 100 (-100) (-100) 100 (-100) 100 (-100)))
(G (-41281) 82162 39309 100 100 100 (-100) (-100) 100 (-100) (-100) 100 100 (-100) (-100))))
theorem k5791 : Valid (split (split (split (split (split (split (split (split (root ![0,3,4,2,1] 0) 2 5) 0 5) 1 5) 5 3) 3 0) 4 0) 0 5) 5 1) := sound (split (split (split (split (split (split (split (split (root ![0,3,4,2,1] 0) 2 5) 0 5) 1 5) 5 3) 3 0) 4 0) 0 5) 5 1) w5790 (by decide +kernel)
theorem k5792 : Valid (split (split (split (split (split (split (split (root ![0,3,4,2,1] 0) 2 5) 0 5) 1 5) 5 3) 3 0) 4 0) 0 5) := glue (split (split (split (split (split (split (split (root ![0,3,4,2,1] 0) 2 5) 0 5) 1 5) 5 3) 3 0) 4 0) 0 5) 1 5 k5789 k5791 (by decide +kernel)
def w5793 : Proof := (.fork 0 3
(.fork 1 3
(.fork 2 3
(.fork 3 4
(.fork 2 4
(.fork 1 4
(G (-13669) 82691 54547 (-100) 100 (-100) (-100) 100 (-100) 100 100 100 100 (-100) (-100))
(G (-43722) 84028 32059 100 100 100 (-100) (-100) 100 (-100) (-100) 100 100 (-100) (-100)))
(G (-44161) 83927 31719 100 100 100 (-100) (-100) 100 (-100) (-100) 100 100 (-100) (-100)))
(G (-44181) 85259 27908 100 100 100 (-100) (-100) 100 (-100) (-100) 100 100 (-100) (-100)))
(.fork 2 4
(.fork 3 4
(.fork 1 4
(.fork 0 4
(.fork 4 5
(G (-9430) 80601 58434 (-100) (-100) 100 (-100) (-100) 100 100 100 100 100 (-100) (-100))
(.fork 2 4
(G (-17149) 82097 54462 (-100) 100 (-100) (-100) 100 (-100) 100 100 100 100 (-100) (-100))
(G (-12718) 80305 58218 (-100) (-100) 100 (-100) (-100) 100 100 100 100 100 (-100) (-100))))
(G (-7634) 80861 58337 (-100) (-100) 100 (-100) (-100) 100 100 100 100 100 (-100) (-100)))
(G (-43504) 82861 35235 100 100 100 (-100) (-100) 100 (-100) (-100) 100 100 (-100) (-100)))
(G (-44016) 82805 34728 100 100 100 (-100) (-100) 100 (-100) (-100) 100 100 (-100) (-100)))
(G (-44021) 81975 36637 100 100 100 (-100) (-100) 100 (-100) (-100) 100 100 (-100) (-100))))
(.fork 2 4
(.fork 1 4
(G (-9731) 83379 54343 (-100) (-100) 100 (-100) (-100) 100 (-100) 100 (-100) 100 (-100) (-100))
(G (-31621) 88392 34452 100 (-100) (-100) (-100) (-100) 100 (-100) (-100) 100 (-100) 100 (-100)))
(G (-42515) 82291 37691 100 100 100 (-100) (-100) 100 (-100) (-100) 100 100 (-100) (-100))))
(.fork 0 2
(.fork 2 4
(.fork 1 4
(G (-10324) 82015 56276 (-100) (-100) 100 (-100) (-100) 100 (-100) 100 (-100) 100 (-100) (-100))
(G 1004 90283 42987 (-100) 100 (-100) 100 100 100 (-100) (-100) 100 100 (-100) (-100)))
(G (-42544) 80660 41036 100 100 100 (-100) (-100) 100 (-100) (-100) 100 100 (-100) (-100)))
(.fork 0 4
(G (-8894) 94158 32483 (-100) (-100) 100 60 60 100 (-100) 100 (-100) 60 (-60) (-100))
(G 10484 96015 25907 (-100) 100 (-100) 100 (-100) (-100) (-100) (-100) 100 100 100 100))))
theorem k5794 : Valid (split (split (split (split (split (split (split (root ![0,3,4,2,1] 0) 2 5) 0 5) 1 5) 5 3) 3 0) 4 0) 5 0) := sound (split (split (split (split (split (split (split (root ![0,3,4,2,1] 0) 2 5) 0 5) 1 5) 5 3) 3 0) 4 0) 5 0) w5793 (by decide +kernel)
theorem k5795 : Valid (split (split (split (split (split (split (root ![0,3,4,2,1] 0) 2 5) 0 5) 1 5) 5 3) 3 0) 4 0) := glue (split (split (split (split (split (split (root ![0,3,4,2,1] 0) 2 5) 0 5) 1 5) 5 3) 3 0) 4 0) 0 5 k5792 k5794 (by decide +kernel)
theorem k5796 : Valid (split (split (split (split (split (root ![0,3,4,2,1] 0) 2 5) 0 5) 1 5) 5 3) 3 0) := glue (split (split (split (split (split (root ![0,3,4,2,1] 0) 2 5) 0 5) 1 5) 5 3) 3 0) 0 4 k5757 k5795 (by decide +kernel)
theorem k5797 : Valid (split (split (split (split (root ![0,3,4,2,1] 0) 2 5) 0 5) 1 5) 5 3) := glue (split (split (split (split (root ![0,3,4,2,1] 0) 2 5) 0 5) 1 5) 5 3) 0 3 k5611 k5796 (by decide +kernel)
end Tetra.Far.Fast
