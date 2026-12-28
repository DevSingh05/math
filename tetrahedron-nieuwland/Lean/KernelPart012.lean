import KernelTree
namespace Tetra.Far.Fast
set_option maxHeartbeats 2000000
set_option maxRecDepth 8192
-- 732 terminal cells.
def w1848 : Proof := (G (-13133) 86219 48926 (-100) (-100) 100 (-100) (-100) 100 100 (-100) (-100) 100 100 100)
theorem k1849 : Valid (split (split (split (split (split (split (split (root ![0,3,4,1,2] 0) 2 5) 0 5) 5 1) 1 4) 0 3) 3 5) 4 5) := sound (split (split (split (split (split (split (split (root ![0,3,4,1,2] 0) 2 5) 0 5) 5 1) 1 4) 0 3) 3 5) 4 5) w1848 (by decide +kernel)
def w1850 : Proof := (T 85792 (-12500))
theorem k1851 : Valid (split (split (split (split (split (split (split (split (split (split (split (root ![0,3,4,1,2] 0) 2 5) 0 5) 5 1) 1 4) 0 3) 3 5) 5 4) 2 4) 0 4) 3 4) 1 4) := sound (split (split (split (split (split (split (split (split (split (split (split (root ![0,3,4,1,2] 0) 2 5) 0 5) 5 1) 1 4) 0 3) 3 5) 5 4) 2 4) 0 4) 3 4) 1 4) w1850 (by decide +kernel)
def w1852 : Proof := (T 83708 (-14583))
theorem k1853 : Valid (split (split (split (split (split (split (split (split (split (split (split (split (root ![0,3,4,1,2] 0) 2 5) 0 5) 5 1) 1 4) 0 3) 3 5) 5 4) 2 4) 0 4) 3 4) 4 1) 1 2) := sound (split (split (split (split (split (split (split (split (split (split (split (split (root ![0,3,4,1,2] 0) 2 5) 0 5) 5 1) 1 4) 0 3) 3 5) 5 4) 2 4) 0 4) 3 4) 4 1) 1 2) w1852 (by decide +kernel)
def w1854 : Proof := (.fork 1 5
(.fork 0 5
(T 84990 (-6250))
(.fork 2 4
(.fork 0 3
(T 87688 (-7292))
(.fork 0 4
(T 89865 (-6250))
(G (-20330) 92249 32816 100 100 100 100 100 100 (-100) (-100) 100 100 (-100) (-100))))
(G (-44515) 84101 30747 100 100 100 (-100) (-100) 100 (-100) (-100) 100 100 (-100) (-100))))
(.fork 2 4
(.fork 1 3
(.fork 0 3
(T 88635 (-8333))
(.fork 0 4
(T 90813 (-7292))
(G (-20222) 92385 32498 100 100 100 100 100 100 (-100) (-100) 100 100 (-100) (-100))))
(.fork 0 4
(.fork 1 4
(T 92802 (-6250))
(G (-20812) 92431 31989 100 100 100 100 100 100 (-100) (-100) 100 100 (-100) (-100)))
(G (-20195) 92430 32385 100 100 100 100 100 100 (-100) (-100) 100 100 (-100) (-100))))
(G (-44785) 84405 29497 100 100 100 (-100) (-100) 100 (-100) (-100) 100 100 (-100) (-100))))
theorem k1855 : Valid (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (root ![0,3,4,1,2] 0) 2 5) 0 5) 5 1) 1 4) 0 3) 3 5) 5 4) 2 4) 0 4) 3 4) 4 1) 2 1) 0 1) 1 3) 3 5) := sound (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (root ![0,3,4,1,2] 0) 2 5) 0 5) 5 1) 1 4) 0 3) 3 5) 5 4) 2 4) 0 4) 3 4) 4 1) 2 1) 0 1) 1 3) 3 5) w1854 (by decide +kernel)
def w1856 : Proof := (.fork 2 3
(.fork 3 4
(.fork 1 5
(.fork 0 5
(T 89156 (-11458))
(.fork 0 4
(T 91333 (-10417))
(G (-5709) 91969 38846 100 100 100 100 100 100 100 (-100) (-100) (-100) (-100) 100)))
(.fork 0 4
(.fork 1 4
(T 93323 (-9375))
(G (-6164) 92058 38566 100 100 100 100 100 100 100 (-100) (-100) (-100) (-100) 100))
(G (-5887) 92085 38544 100 100 100 100 100 100 100 (-100) (-100) (-100) (-100) 100)))
(G (-4990) 92317 38115 100 100 100 100 100 100 100 (-100) (-100) (-100) (-100) 100))
(.fork 2 4
(.fork 1 5
(.fork 0 5
(T 89156 (-10417))
(.fork 0 4
(T 91333 (-9375))
(G (-19994) 92687 31770 100 100 100 100 100 100 (-100) (-100) 100 100 (-100) (-100))))
(.fork 0 4
(.fork 1 4
(T 93323 (-8333))
(G (-20577) 92728 31274 100 100 100 100 100 100 (-100) (-100) 100 100 (-100) (-100)))
(G (-19962) 92731 31662 100 100 100 100 100 100 (-100) (-100) 100 100 (-100) (-100))))
(G (-44756) 84645 28847 100 100 100 (-100) (-100) 100 (-100) (-100) 100 100 (-100) (-100))))
theorem k1857 : Valid (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (root ![0,3,4,1,2] 0) 2 5) 0 5) 5 1) 1 4) 0 3) 3 5) 5 4) 2 4) 0 4) 3 4) 4 1) 2 1) 0 1) 1 3) 5 3) := sound (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (root ![0,3,4,1,2] 0) 2 5) 0 5) 5 1) 1 4) 0 3) 3 5) 5 4) 2 4) 0 4) 3 4) 4 1) 2 1) 0 1) 1 3) 5 3) w1856 (by decide +kernel)
theorem k1858 : Valid (split (split (split (split (split (split (split (split (split (split (split (split (split (split (root ![0,3,4,1,2] 0) 2 5) 0 5) 5 1) 1 4) 0 3) 3 5) 5 4) 2 4) 0 4) 3 4) 4 1) 2 1) 0 1) 1 3) := glue (split (split (split (split (split (split (split (split (split (split (split (split (split (split (root ![0,3,4,1,2] 0) 2 5) 0 5) 5 1) 1 4) 0 3) 3 5) 5 4) 2 4) 0 4) 3 4) 4 1) 2 1) 0 1) 1 3) 3 5 k1855 k1857 (by decide +kernel)
def w1859 : Proof := (.fork 1 5
(.fork 3 5
(.fork 0 5
(.fork 4 5
(G (-11950) 99283 (-136) 100 100 100 100 (-100) (-100) (-100) (-100) 100 100 100 100)
(.fork 1 4
(T 89156 (-4167))
(G (-12439) 99223 (-124) 100 100 100 100 (-100) (-100) (-100) (-100) 100 100 100 100)))
(.fork 1 4
(.fork 2 4
(.fork 0 4
(T 91333 (-4167))
(G (-21032) 92144 32667 100 100 100 100 100 100 (-100) (-100) 100 100 (-100) (-100)))
(G (-44873) 84151 30085 100 100 100 (-100) (-100) 100 (-100) (-100) 100 100 (-100) (-100)))
(G (-44863) 84127 30166 100 100 100 (-100) (-100) 100 (-100) (-100) 100 100 (-100) (-100))))
(.fork 1 4
(.fork 2 4
(.fork 0 4
(.fork 3 4
(T 93844 (-4167))
(G (-21505) 92303 31900 100 100 100 100 100 100 (-100) (-100) 100 100 (-100) (-100)))
(G (-20889) 92304 32305 100 100 100 100 100 100 (-100) (-100) 100 100 (-100) (-100)))
(G (-45129) 84436 28878 100 100 100 (-100) (-100) 100 (-100) (-100) 100 100 (-100) (-100)))
(G (-45118) 84413 28962 100 100 100 (-100) (-100) 100 (-100) (-100) 100 100 (-100) (-100))))
(.fork 1 4
(.fork 4 5
(G (-45546) 84510 27994 100 100 100 (-100) (-100) 100 (-100) (-100) 100 100 (-100) (-100))
(.fork 2 4
(.fork 0 4
(.fork 3 4
(.fork 1 4
(T 96448 (-3125))
(G (-23007) 92191 31168 100 100 100 100 100 100 (-100) (-100) 100 100 (-100) (-100)))
(G (-22045) 92304 31527 100 100 100 100 100 100 (-100) (-100) 100 100 (-100) (-100)))
(G (-21432) 92311 31927 100 100 100 100 100 100 (-100) (-100) 100 100 (-100) (-100)))
(G (-45556) 84533 27906 100 100 100 (-100) (-100) 100 (-100) (-100) 100 100 (-100) (-100))))
(G (-45741) 84910 26420 100 100 100 (-100) (-100) 100 (-100) (-100) 100 100 (-100) (-100))))
theorem k1860 : Valid (split (split (split (split (split (split (split (split (split (split (split (split (split (split (root ![0,3,4,1,2] 0) 2 5) 0 5) 5 1) 1 4) 0 3) 3 5) 5 4) 2 4) 0 4) 3 4) 4 1) 2 1) 0 1) 3 1) := sound (split (split (split (split (split (split (split (split (split (split (split (split (split (split (root ![0,3,4,1,2] 0) 2 5) 0 5) 5 1) 1 4) 0 3) 3 5) 5 4) 2 4) 0 4) 3 4) 4 1) 2 1) 0 1) 3 1) w1859 (by decide +kernel)
theorem k1861 : Valid (split (split (split (split (split (split (split (split (split (split (split (split (split (root ![0,3,4,1,2] 0) 2 5) 0 5) 5 1) 1 4) 0 3) 3 5) 5 4) 2 4) 0 4) 3 4) 4 1) 2 1) 0 1) := glue (split (split (split (split (split (split (split (split (split (split (split (split (split (root ![0,3,4,1,2] 0) 2 5) 0 5) 5 1) 1 4) 0 3) 3 5) 5 4) 2 4) 0 4) 3 4) 4 1) 2 1) 0 1) 1 3 k1858 k1860 (by decide +kernel)
def w1862 : Proof := (.fork 1 5
(T 83615 (-7292))
(.fork 2 4
(.fork 0 4
(.fork 1 3
(T 88302 (-7292))
(.fork 1 4
(T 90479 (-6250))
(.fork 0 1
(G (-20500) 92332 32474 100 100 100 100 100 100 (-100) (-100) 100 100 (-100) (-100))
(T 88536 (-7813)))))
(.fork 0 1
(.fork 1 3
(T 85365 (-9375))
(.fork 1 4
(T 86547 (-8854))
(G (-19910) 92317 32880 100 100 100 100 100 100 (-100) (-100) 100 100 (-100) (-100))))
(T 83896 (-9375))))
(.fork 0 2
(G (-44443) 84225 30512 100 100 100 (-100) (-100) 100 (-100) (-100) 100 100 (-100) (-100))
(.fork 0 1
(G (-44777) 83860 31025 100 100 100 (-100) (-100) 100 (-100) (-100) 100 100 (-100) (-100))
(T 82854 (-10417))))))
theorem k1863 : Valid (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (root ![0,3,4,1,2] 0) 2 5) 0 5) 5 1) 1 4) 0 3) 3 5) 5 4) 2 4) 0 4) 3 4) 4 1) 2 1) 1 0) 0 5) 3 5) := sound (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (root ![0,3,4,1,2] 0) 2 5) 0 5) 5 1) 1 4) 0 3) 3 5) 5 4) 2 4) 0 4) 3 4) 4 1) 2 1) 1 0) 0 5) 3 5) w1862 (by decide +kernel)
def w1864 : Proof := (.fork 2 3
(.fork 3 4
(.fork 0 4
(.fork 1 5
(T 89250 (-10417))
(.fork 1 4
(T 91427 (-9375))
(G (-5959) 91831 39136 100 100 100 100 100 100 100 (-100) (-100) (-100) (-100) 100)))
(G (-5199) 91681 39592 100 100 100 100 100 100 100 (-100) (-100) (-100) (-100) 100))
(G (-4633) 92085 38716 100 100 100 100 100 100 100 (-100) (-100) (-100) (-100) 100))
(.fork 2 4
(.fork 0 4
(.fork 1 5
(T 89250 (-9375))
(.fork 1 4
(T 91427 (-8333))
(.fork 0 1
(G (-20276) 92654 31688 100 100 100 100 100 100 (-100) (-100) 100 100 (-100) (-100))
(T 89484 (-9896)))))
(.fork 0 1
(.fork 1 5
(T 86313 (-11458))
(.fork 1 4
(T 87495 (-10938))
(G (-19693) 92644 32082 100 100 100 100 100 100 (-100) (-100) 100 100 (-100) (-100))))
(T 84844 (-11458))))
(.fork 0 2
(G (-44379) 84505 29822 100 100 100 (-100) (-100) 100 (-100) (-100) 100 100 (-100) (-100))
(.fork 0 1
(G (-44718) 84141 30342 100 100 100 (-100) (-100) 100 (-100) (-100) 100 100 (-100) (-100))
(T 83802 (-12500))))))
theorem k1865 : Valid (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (root ![0,3,4,1,2] 0) 2 5) 0 5) 5 1) 1 4) 0 3) 3 5) 5 4) 2 4) 0 4) 3 4) 4 1) 2 1) 1 0) 0 5) 5 3) := sound (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (root ![0,3,4,1,2] 0) 2 5) 0 5) 5 1) 1 4) 0 3) 3 5) 5 4) 2 4) 0 4) 3 4) 4 1) 2 1) 1 0) 0 5) 5 3) w1864 (by decide +kernel)
theorem k1866 : Valid (split (split (split (split (split (split (split (split (split (split (split (split (split (split (root ![0,3,4,1,2] 0) 2 5) 0 5) 5 1) 1 4) 0 3) 3 5) 5 4) 2 4) 0 4) 3 4) 4 1) 2 1) 1 0) 0 5) := glue (split (split (split (split (split (split (split (split (split (split (split (split (split (split (root ![0,3,4,1,2] 0) 2 5) 0 5) 5 1) 1 4) 0 3) 3 5) 5 4) 2 4) 0 4) 3 4) 4 1) 2 1) 1 0) 0 5) 3 5 k1863 k1865 (by decide +kernel)
def w1867 : Proof := (.fork 0 2
(.fork 2 3
(.fork 3 4
(.fork 4 5
(G (-5117) 91936 39008 100 100 100 100 100 100 100 (-100) (-100) (-100) (-100) 100)
(.fork 1 4
(T 91000 (-10417))
(G (-5718) 92039 38681 100 100 100 100 100 100 100 (-100) (-100) (-100) (-100) 100)))
(G (-4563) 92326 38146 100 100 100 100 100 100 100 (-100) (-100) (-100) (-100) 100))
(.fork 2 4
(.fork 4 5
(.fork 1 5
(T 85031 (-12500))
(.fork 1 4
(T 87068 (-11979))
(G (-19578) 92813 31662 100 100 100 100 100 100 (-100) (-100) 100 100 (-100) (-100))))
(.fork 1 4
(T 91000 (-9375))
(.fork 1 5
(T 89057 (-10938))
(G (-20159) 92822 31269 100 100 100 100 100 100 (-100) (-100) 100 100 (-100) (-100)))))
(.fork 2 5
(.fork 1 5
(T 83990 (-13542))
(G (-44911) 84412 29286 100 100 100 (-100) (-100) 100 (-100) (-100) 100 100 (-100) (-100)))
(G (-44561) 84777 28761 100 100 100 (-100) (-100) 100 (-100) (-100) 100 100 (-100) (-100)))))
(.fork 0 4
(.fork 3 4
(.fork 4 5
(G (-5498) 91689 39533 100 100 100 100 100 100 100 (-100) (-100) (-100) (-100) 100)
(.fork 1 4
(T 91188 (-9375))
(G (-6107) 91793 39201 100 100 100 100 100 100 100 (-100) (-100) (-100) (-100) 100)))
(G (-4931) 92092 38662 100 100 100 100 100 100 100 (-100) (-100) (-100) (-100) 100))
(G (-4393) 92122 38656 100 100 100 100 100 100 100 (-100) (-100) (-100) (-100) 100)))
theorem k1868 : Valid (split (split (split (split (split (split (split (split (split (split (split (split (split (split (root ![0,3,4,1,2] 0) 2 5) 0 5) 5 1) 1 4) 0 3) 3 5) 5 4) 2 4) 0 4) 3 4) 4 1) 2 1) 1 0) 5 0) := sound (split (split (split (split (split (split (split (split (split (split (split (split (split (split (root ![0,3,4,1,2] 0) 2 5) 0 5) 5 1) 1 4) 0 3) 3 5) 5 4) 2 4) 0 4) 3 4) 4 1) 2 1) 1 0) 5 0) w1867 (by decide +kernel)
theorem k1869 : Valid (split (split (split (split (split (split (split (split (split (split (split (split (split (root ![0,3,4,1,2] 0) 2 5) 0 5) 5 1) 1 4) 0 3) 3 5) 5 4) 2 4) 0 4) 3 4) 4 1) 2 1) 1 0) := glue (split (split (split (split (split (split (split (split (split (split (split (split (split (root ![0,3,4,1,2] 0) 2 5) 0 5) 5 1) 1 4) 0 3) 3 5) 5 4) 2 4) 0 4) 3 4) 4 1) 2 1) 1 0) 0 5 k1866 k1868 (by decide +kernel)
theorem k1870 : Valid (split (split (split (split (split (split (split (split (split (split (split (split (root ![0,3,4,1,2] 0) 2 5) 0 5) 5 1) 1 4) 0 3) 3 5) 5 4) 2 4) 0 4) 3 4) 4 1) 2 1) := glue (split (split (split (split (split (split (split (split (split (split (split (split (root ![0,3,4,1,2] 0) 2 5) 0 5) 5 1) 1 4) 0 3) 3 5) 5 4) 2 4) 0 4) 3 4) 4 1) 2 1) 0 1 k1861 k1869 (by decide +kernel)
theorem k1871 : Valid (split (split (split (split (split (split (split (split (split (split (split (root ![0,3,4,1,2] 0) 2 5) 0 5) 5 1) 1 4) 0 3) 3 5) 5 4) 2 4) 0 4) 3 4) 4 1) := glue (split (split (split (split (split (split (split (split (split (split (split (root ![0,3,4,1,2] 0) 2 5) 0 5) 5 1) 1 4) 0 3) 3 5) 5 4) 2 4) 0 4) 3 4) 4 1) 1 2 k1853 k1870 (by decide +kernel)
theorem k1872 : Valid (split (split (split (split (split (split (split (split (split (split (root ![0,3,4,1,2] 0) 2 5) 0 5) 5 1) 1 4) 0 3) 3 5) 5 4) 2 4) 0 4) 3 4) := glue (split (split (split (split (split (split (split (split (split (split (root ![0,3,4,1,2] 0) 2 5) 0 5) 5 1) 1 4) 0 3) 3 5) 5 4) 2 4) 0 4) 3 4) 1 4 k1851 k1871 (by decide +kernel)
def w1873 : Proof := (.fork 1 2
(.fork 2 3
(.fork 3 5
(T 79542 (-20833))
(G (-43484) 86087 26422 100 100 100 (-100) (-100) 100 (-100) (-100) 100 100 (-100) (-100)))
(T 79542 (-20833)))
(.fork 3 5
(.fork 0 1
(G (-24194) 89949 36384 (-100) 40 (-40) 100 40 40 (-100) (-100) 100 100 (-100) (-100))
(.fork 0 5
(.fork 4 5
(.fork 1 5
(.fork 3 5
(T 79448 (-9375))
(.fork 2 3
(G (-23982) 90783 34399 100 100 100 (-100) 60 (-60) (-100) (-100) 100 100 (-60) (-60))
(T 80490 (-12500))))
(.fork 2 3
(G (-24272) 91226 32995 100 100 100 (-100) 60 (-60) (-100) (-100) 100 100 (-60) (-60))
(.fork 0 2
(G (-44161) 84500 30159 100 100 100 (-100) (-100) 100 (-100) (-100) 100 100 (-100) (-100))
(.fork 0 1
(G (-44507) 84128 30686 100 100 100 (-100) (-100) 100 (-100) (-100) 100 100 (-100) (-100))
(T 80771 (-12500))))))
(.fork 2 4
(G (-3800) 92111 38744 100 100 100 100 100 100 100 (-100) (-100) (-100) (-100) 100)
(.fork 2 3
(G (-3722) 92014 38981 100 100 100 100 100 100 100 (-100) (-100) (-100) (-100) 100)
(.fork 0 2
(G (-44086) 84784 29464 100 100 100 (-100) (-100) 100 (-100) (-100) 100 100 (-100) (-100))
(.fork 0 1
(G (-44438) 84412 29998 100 100 100 (-100) (-100) 100 (-100) (-100) 100 100 (-100) (-100))
(T 81719 (-14583)))))))
(.fork 0 2
(.fork 2 4
(G (-3734) 92350 38177 100 100 100 100 100 100 100 (-100) (-100) (-100) (-100) 100)
(.fork 2 3
(G (-3652) 92259 38404 100 100 100 100 100 100 100 (-100) (-100) (-100) (-100) 100)
(.fork 2 5
(.fork 1 5
(T 81906 (-15625))
(G (-44619) 84685 28940 100 100 100 (-100) (-100) 100 (-100) (-100) 100 100 (-100) (-100)))
(G (-44257) 85057 28401 100 100 100 (-100) (-100) 100 (-100) (-100) 100 100 (-100) (-100)))))
(G (-3587) 92216 38515 100 100 100 100 100 100 100 (-100) (-100) (-100) (-100) 100))))
(G (-44485) 85730 25912 100 100 100 (-100) (-100) 100 (-100) (-100) 100 100 (-100) (-100))))
theorem k1874 : Valid (split (split (split (split (split (split (split (split (split (split (root ![0,3,4,1,2] 0) 2 5) 0 5) 5 1) 1 4) 0 3) 3 5) 5 4) 2 4) 0 4) 4 3) := sound (split (split (split (split (split (split (split (split (split (split (root ![0,3,4,1,2] 0) 2 5) 0 5) 5 1) 1 4) 0 3) 3 5) 5 4) 2 4) 0 4) 4 3) w1873 (by decide +kernel)
theorem k1875 : Valid (split (split (split (split (split (split (split (split (split (root ![0,3,4,1,2] 0) 2 5) 0 5) 5 1) 1 4) 0 3) 3 5) 5 4) 2 4) 0 4) := glue (split (split (split (split (split (split (split (split (split (root ![0,3,4,1,2] 0) 2 5) 0 5) 5 1) 1 4) 0 3) 3 5) 5 4) 2 4) 0 4) 3 4 k1872 k1874 (by decide +kernel)
def w1876 : Proof := (.fork 2 3
(.fork 3 5
(T 75750 (-22917))
(G (-42990) 86625 25457 100 100 100 (-100) (-100) 100 (-100) (-100) 100 100 (-100) (-100)))
(T 75750 (-22917)))
theorem k1877 : Valid (split (split (split (split (split (split (split (split (split (split (split (root ![0,3,4,1,2] 0) 2 5) 0 5) 5 1) 1 4) 0 3) 3 5) 5 4) 2 4) 4 0) 0 2) 1 2) := sound (split (split (split (split (split (split (split (split (split (split (split (root ![0,3,4,1,2] 0) 2 5) 0 5) 5 1) 1 4) 0 3) 3 5) 5 4) 2 4) 4 0) 0 2) 1 2) w1876 (by decide +kernel)
def w1878 : Proof := (.fork 4 5
(.fork 0 5
(.fork 1 5
(.fork 3 5
(T 77552 (-10417))
(.fork 2 3
(.fork 3 4
(T 76604 (-14583))
(T 76417 (-16667)))
(T 78594 (-13542))))
(.fork 0 1
(.fork 2 3
(G (-24044) 91422 32618 100 100 100 (-100) 60 (-60) (-100) (-100) 100 100 (-60) (-60))
(.fork 2 4
(.fork 1 4
(T 80438 (-13021))
(G (-44694) 84396 29661 100 100 100 (-100) (-100) 100 (-100) (-100) 100 100 (-100) (-100)))
(G (-44334) 84770 29128 100 100 100 (-100) (-100) 100 (-100) (-100) 100 100 (-100) (-100))))
(.fork 2 3
(.fork 3 4
(T 77313 (-15104))
(T 77125 (-17188)))
(T 79302 (-14063)))))
(.fork 0 2
(.fork 1 5
(T 77313 (-18229))
(.fork 2 3
(G (-26177) 88502 38498 100 100 100 100 100 100 (-100) 100 (-100) 100 (-100) (-100))
(.fork 2 4
(.fork 1 4
(T 79490 (-16146))
(G (-44432) 84912 28561 100 100 100 (-100) (-100) 100 (-100) (-100) 100 100 (-100) (-100)))
(G (-44059) 85291 28006 100 100 100 (-100) (-100) 100 (-100) (-100) 100 100 (-100) (-100)))))
(G 28536 95375 9452 (-100) 100 (-100) 100 (-100) (-100) 100 100 100 (-100) 100 (-100))))
(.fork 2 4
(G (-2785) 92366 38220 100 100 100 100 100 100 100 (-100) (-100) (-100) (-100) 100)
(.fork 0 2
(.fork 2 3
(G (-26319) 88529 38339 100 100 100 100 100 100 (-100) 100 (-100) 100 (-100) (-100))
(.fork 2 5
(.fork 1 5
(T 80010 (-16667))
(G (-44442) 84921 28517 100 100 100 (-100) (-100) 100 (-100) (-100) 100 100 (-100) (-100)))
(G (-44072) 85298 27962 100 100 100 (-100) (-100) 100 (-100) (-100) 100 100 (-100) (-100))))
(G (-2539) 92581 37714 100 100 100 100 100 100 100 (-100) (-100) (-100) (-100) 100))))
theorem k1879 : Valid (split (split (split (split (split (split (split (split (split (split (split (split (split (root ![0,3,4,1,2] 0) 2 5) 0 5) 5 1) 1 4) 0 3) 3 5) 5 4) 2 4) 4 0) 0 2) 2 1) 3 5) 1 4) := sound (split (split (split (split (split (split (split (split (split (split (split (split (split (root ![0,3,4,1,2] 0) 2 5) 0 5) 5 1) 1 4) 0 3) 3 5) 5 4) 2 4) 4 0) 0 2) 2 1) 3 5) 1 4) w1878 (by decide +kernel)
def w1880 : Proof := (.fork 0 1
(G (-19213) 91862 34529 100 (-100) (-100) 100 (-100) (-100) (-100) (-100) 100 (-100) 100 (-100))
(.fork 0 5
(G (-38906) 86269 32312 100 (-100) (-100) (-100) (-100) 100 (-100) (-100) 100 (-100) 100 (-100))
(.fork 0 2
(G (-13528) 98170 (-13403) 100 (-100) (-100) 100 100 100 (-100) (-100) 100 (-100) (-100) 100)
(.fork 0 4
(G (-11539) 98480 (-12986) 100 (-100) (-100) 100 100 100 (-100) (-100) 100 (-100) (-100) 100)
(G 29333 95232 8396 (-100) 100 (-100) 100 (-100) (-100) 100 100 100 (-100) 100 (-100))))))
theorem k1881 : Valid (split (split (split (split (split (split (split (split (split (split (split (split (split (root ![0,3,4,1,2] 0) 2 5) 0 5) 5 1) 1 4) 0 3) 3 5) 5 4) 2 4) 4 0) 0 2) 2 1) 3 5) 4 1) := sound (split (split (split (split (split (split (split (split (split (split (split (split (split (root ![0,3,4,1,2] 0) 2 5) 0 5) 5 1) 1 4) 0 3) 3 5) 5 4) 2 4) 4 0) 0 2) 2 1) 3 5) 4 1) w1880 (by decide +kernel)
theorem k1882 : Valid (split (split (split (split (split (split (split (split (split (split (split (split (root ![0,3,4,1,2] 0) 2 5) 0 5) 5 1) 1 4) 0 3) 3 5) 5 4) 2 4) 4 0) 0 2) 2 1) 3 5) := glue (split (split (split (split (split (split (split (split (split (split (split (split (root ![0,3,4,1,2] 0) 2 5) 0 5) 5 1) 1 4) 0 3) 3 5) 5 4) 2 4) 4 0) 0 2) 2 1) 3 5) 1 4 k1879 k1881 (by decide +kernel)
def w1883 : Proof := (G (-44018) 86240 25000 100 100 100 (-100) (-100) 100 (-100) (-100) 100 100 (-100) (-100))
theorem k1884 : Valid (split (split (split (split (split (split (split (split (split (split (split (split (root ![0,3,4,1,2] 0) 2 5) 0 5) 5 1) 1 4) 0 3) 3 5) 5 4) 2 4) 4 0) 0 2) 2 1) 5 3) := sound (split (split (split (split (split (split (split (split (split (split (split (split (root ![0,3,4,1,2] 0) 2 5) 0 5) 5 1) 1 4) 0 3) 3 5) 5 4) 2 4) 4 0) 0 2) 2 1) 5 3) w1883 (by decide +kernel)
theorem k1885 : Valid (split (split (split (split (split (split (split (split (split (split (split (root ![0,3,4,1,2] 0) 2 5) 0 5) 5 1) 1 4) 0 3) 3 5) 5 4) 2 4) 4 0) 0 2) 2 1) := glue (split (split (split (split (split (split (split (split (split (split (split (root ![0,3,4,1,2] 0) 2 5) 0 5) 5 1) 1 4) 0 3) 3 5) 5 4) 2 4) 4 0) 0 2) 2 1) 3 5 k1882 k1884 (by decide +kernel)
theorem k1886 : Valid (split (split (split (split (split (split (split (split (split (split (root ![0,3,4,1,2] 0) 2 5) 0 5) 5 1) 1 4) 0 3) 3 5) 5 4) 2 4) 4 0) 0 2) := glue (split (split (split (split (split (split (split (split (split (split (root ![0,3,4,1,2] 0) 2 5) 0 5) 5 1) 1 4) 0 3) 3 5) 5 4) 2 4) 4 0) 0 2) 1 2 k1877 k1885 (by decide +kernel)
def w1887 : Proof := (.fork 0 5
(.fork 3 5
(.fork 1 4
(.fork 4 5
(.fork 2 5
(.fork 1 5
(.fork 0 5
(.fork 3 5
(T 74615 (-10417))
(.fork 3 4
(T 74708 (-13542))
(G (-16032) 98082 (-11084) 100 (-100) (-100) 100 100 100 (-100) (-100) 100 (-100) (-100) 100)))
(T 72906 (-16667)))
(.fork 1 2
(T 74469 (-17188))
(G (-24168) 91419 32536 100 100 100 (-100) 60 (-60) (-100) (-100) 100 100 (-60) (-60))))
(.fork 1 2
(T 71198 (-23958))
(G 29306 95120 9662 (-100) 100 (-100) 100 (-100) (-100) 100 100 100 (-100) 100 (-100))))
(G (-2310) 92140 38794 100 100 100 100 100 100 100 (-100) (-100) (-100) (-100) 100))
(.fork 1 2
(.fork 2 5
(G (-38440) 86140 33199 100 (-100) (-100) (-100) (-100) 100 (-100) (-100) 100 (-100) 100 (-100))
(G 30102 94975 8579 (-100) 100 (-100) 100 (-100) (-100) 100 100 100 (-100) 100 (-100)))
(G (-18214) 91769 35309 100 (-100) (-100) 100 (-100) (-100) (-100) (-100) 100 (-100) 100 (-100))))
(G (-12575) 93029 34460 100 100 100 100 100 100 (-100) (-100) 100 100 (-100) (-100)))
(G (-11063) 93116 34743 100 100 100 100 100 100 (-100) (-100) 100 100 (-100) (-100)))
theorem k1888 : Valid (split (split (split (split (split (split (split (split (split (split (root ![0,3,4,1,2] 0) 2 5) 0 5) 5 1) 1 4) 0 3) 3 5) 5 4) 2 4) 4 0) 2 0) := sound (split (split (split (split (split (split (split (split (split (split (root ![0,3,4,1,2] 0) 2 5) 0 5) 5 1) 1 4) 0 3) 3 5) 5 4) 2 4) 4 0) 2 0) w1887 (by decide +kernel)
theorem k1889 : Valid (split (split (split (split (split (split (split (split (split (root ![0,3,4,1,2] 0) 2 5) 0 5) 5 1) 1 4) 0 3) 3 5) 5 4) 2 4) 4 0) := glue (split (split (split (split (split (split (split (split (split (root ![0,3,4,1,2] 0) 2 5) 0 5) 5 1) 1 4) 0 3) 3 5) 5 4) 2 4) 4 0) 0 2 k1886 k1888 (by decide +kernel)
theorem k1890 : Valid (split (split (split (split (split (split (split (split (root ![0,3,4,1,2] 0) 2 5) 0 5) 5 1) 1 4) 0 3) 3 5) 5 4) 2 4) := glue (split (split (split (split (split (split (split (split (root ![0,3,4,1,2] 0) 2 5) 0 5) 5 1) 1 4) 0 3) 3 5) 5 4) 2 4) 0 4 k1875 k1889 (by decide +kernel)
def w1891 : Proof := (.fork 0 2
(.fork 2 3
(.fork 3 4
(T 69125 (-31250))
(G (-13381) 92973 34306 100 (-100) (-100) 100 (-100) (-100) (-100) (-100) 100 (-100) 100 (-100)))
(T 64958 (-33333)))
(.fork 0 4
(.fork 3 4
(T 69500 (-29167))
(.fork 3 5
(T 69500 (-29167))
(G 31321 93156 18466 (-100) (-100) 100 100 100 100 100 (-100) (-100) (-100) (-100) 100)))
(.fork 0 5
(.fork 3 5
(T 67792 (-27083))
(G 31886 92806 19244 (-100) (-100) 100 100 100 100 100 (-100) (-100) (-100) (-100) 100))
(G 34297 92254 17692 (-100) (-100) 100 100 100 100 100 (-100) (-100) (-100) (-100) 100))))
theorem k1892 : Valid (split (split (split (split (split (split (split (split (split (root ![0,3,4,1,2] 0) 2 5) 0 5) 5 1) 1 4) 0 3) 3 5) 5 4) 4 2) 1 2) := sound (split (split (split (split (split (split (split (split (split (root ![0,3,4,1,2] 0) 2 5) 0 5) 5 1) 1 4) 0 3) 3 5) 5 4) 4 2) 1 2) w1891 (by decide +kernel)
def w1893 : Proof := (.fork 0 4
(.fork 1 4
(.fork 3 4
(T 75375 (-22917))
(.fork 3 5
(T 75375 (-22917))
(G (-10423) 94768 30173 100 50 50 50 50 100 (-100) (-100) 100 100 (-100) (-100))))
(.fork 3 5
(.fork 0 1
(G (-18246) 91871 35026 100 (-100) (-100) 100 (-100) (-100) (-100) (-100) 100 (-100) 100 (-100))
(.fork 2 5
(.fork 0 5
(G (-37180) 86847 32791 100 (-100) (-100) (-100) (-100) 100 (-100) (-100) 100 (-100) 100 (-100))
(.fork 0 4
(G (-12056) 98238 (-14279) 100 (-100) (-100) 100 100 100 (-100) (-100) 100 (-100) (-100) 100)
(.fork 0 2
(G (-9330) 98540 (-14244) 100 (-100) (-100) 100 100 100 (-100) (-100) 100 (-100) (-100) 100)
(.fork 0 1
(G (-7471) 98783 (-13644) 100 (-100) (-100) 100 100 100 (-100) (-100) 100 (-100) (-100) 100)
(T 71531 (-26563))))))
(G (-13005) 94550 29852 100 40 40 40 40 100 (-100) (-100) 100 100 (-100) (-100))))
(G (-12135) 94524 30298 100 50 50 50 50 100 (-100) (-100) 100 100 (-100) (-100))))
(.fork 0 5
(.fork 3 5
(.fork 1 4
(.fork 2 5
(.fork 4 5
(G (-36635) 86733 33693 100 (-100) (-100) (-100) (-100) 100 (-100) (-100) 100 (-100) 100 (-100))
(.fork 2 4
(.fork 1 4
(T 69635 (-26563))
(G (-6168) 98907 (-13394) 100 (-100) (-100) 100 100 100 (-100) (-100) 100 (-100) (-100) 100))
(G (-8087) 98679 (-14039) 100 (-100) (-100) 100 100 100 (-100) (-100) 100 (-100) (-100) 100)))
(G (-11744) 94336 31030 100 40 40 40 40 100 (-100) (-100) 100 100 (-100) (-100)))
(G (-17212) 91772 35800 100 (-100) (-100) 100 (-100) (-100) (-100) (-100) 100 (-100) 100 (-100)))
(G (-10908) 94318 31387 100 50 50 50 50 100 (-100) (-100) 100 100 (-100) (-100)))
(G (-9440) 94432 31519 100 50 50 50 50 100 (-100) (-100) 100 100 (-100) (-100))))
theorem k1894 : Valid (split (split (split (split (split (split (split (split (split (root ![0,3,4,1,2] 0) 2 5) 0 5) 5 1) 1 4) 0 3) 3 5) 5 4) 4 2) 2 1) := sound (split (split (split (split (split (split (split (split (split (root ![0,3,4,1,2] 0) 2 5) 0 5) 5 1) 1 4) 0 3) 3 5) 5 4) 4 2) 2 1) w1893 (by decide +kernel)
theorem k1895 : Valid (split (split (split (split (split (split (split (split (root ![0,3,4,1,2] 0) 2 5) 0 5) 5 1) 1 4) 0 3) 3 5) 5 4) 4 2) := glue (split (split (split (split (split (split (split (split (root ![0,3,4,1,2] 0) 2 5) 0 5) 5 1) 1 4) 0 3) 3 5) 5 4) 4 2) 1 2 k1892 k1894 (by decide +kernel)
theorem k1896 : Valid (split (split (split (split (split (split (split (root ![0,3,4,1,2] 0) 2 5) 0 5) 5 1) 1 4) 0 3) 3 5) 5 4) := glue (split (split (split (split (split (split (split (root ![0,3,4,1,2] 0) 2 5) 0 5) 5 1) 1 4) 0 3) 3 5) 5 4) 2 4 k1890 k1895 (by decide +kernel)
theorem k1897 : Valid (split (split (split (split (split (split (root ![0,3,4,1,2] 0) 2 5) 0 5) 5 1) 1 4) 0 3) 3 5) := glue (split (split (split (split (split (split (root ![0,3,4,1,2] 0) 2 5) 0 5) 5 1) 1 4) 0 3) 3 5) 4 5 k1849 k1896 (by decide +kernel)
def w1898 : Proof := (.fork 0 4
(.fork 4 5
(G (-15139) 94081 30325 100 100 100 100 100 100 (-100) (-100) 100 100 (-100) (-100))
(.fork 1 4
(T 92042 (-22917))
(.fork 1 3
(T 92042 (-27083))
(.fork 1 2
(T 91000 (-21875))
(.fork 0 1
(.fork 1 5
(.fork 3 4
(.fork 4 5
(G (-5675) 92607 37307 100 100 100 100 100 100 100 (-100) (-100) (-100) (-100) 100)
(.fork 2 4
(.fork 0 4
(.fork 1 4
(T 96969 (-7813))
(G (-7059) 92057 38415 100 100 100 100 100 100 100 (-100) (-100) (-100) (-100) 100))
(G (-6780) 92088 38390 100 100 100 100 100 100 100 (-100) (-100) (-100) (-100) 100))
(G (-6300) 92456 37579 100 100 100 100 100 100 100 (-100) (-100) (-100) (-100) 100)))
(G (-5536) 92913 36558 100 100 100 100 100 100 100 (-100) (-100) (-100) (-100) 100))
(.fork 1 4
(.fork 3 4
(.fork 2 4
(.fork 0 4
(.fork 4 5
(G (-21743) 92537 31049 100 100 100 100 100 100 (-100) (-100) 100 100 (-100) (-100))
(.fork 1 4
(T 98010 (-5729))
(G (-22702) 92422 30706 100 100 100 100 100 100 (-100) (-100) 100 100 (-100) (-100))))
(G (-21133) 92549 31433 100 100 100 100 100 100 (-100) (-100) 100 100 (-100) (-100)))
(G (-20400) 92796 31190 100 100 100 100 100 100 (-100) (-100) 100 100 (-100) (-100)))
(G (-19614) 92964 31194 100 100 100 100 100 100 (-100) (-100) 100 100 (-100) (-100)))
(G (-19303) 92738 32049 100 100 100 100 100 100 (-100) (-100) 100 100 (-100) (-100))))
(.fork 3 4
(.fork 0 4
(.fork 4 5
(G (-5664) 92534 37489 100 100 100 100 100 100 100 (-100) (-100) (-100) (-100) 100)
(.fork 2 4
(.fork 1 4
(T 95594 (-8854))
(G (-6772) 92011 38575 100 100 100 100 100 100 100 (-100) (-100) (-100) (-100) 100))
(G (-6291) 92382 37763 100 100 100 100 100 100 100 (-100) (-100) (-100) (-100) 100)))
(G (-5136) 92570 37475 100 100 100 100 100 100 100 (-100) (-100) (-100) (-100) 100))
(G (-5029) 92941 36561 100 100 100 100 100 100 100 (-100) (-100) (-100) (-100) 100)))))))
(G (-12702) 94068 31462 100 100 100 100 100 100 (-100) (-100) 100 100 (-100) (-100)))
theorem k1899 : Valid (split (split (split (split (split (split (split (split (split (root ![0,3,4,1,2] 0) 2 5) 0 5) 5 1) 1 4) 0 3) 5 3) 2 3) 3 4) 2 4) := sound (split (split (split (split (split (split (split (split (split (root ![0,3,4,1,2] 0) 2 5) 0 5) 5 1) 1 4) 0 3) 5 3) 2 3) 3 4) 2 4) w1898 (by decide +kernel)
def w1900 : Proof := (G (-10110) 94893 29884 100 100 100 100 100 100 (-100) (-100) 100 100 (-100) (-100))
theorem k1901 : Valid (split (split (split (split (split (split (split (split (split (root ![0,3,4,1,2] 0) 2 5) 0 5) 5 1) 1 4) 0 3) 5 3) 2 3) 3 4) 4 2) := sound (split (split (split (split (split (split (split (split (split (root ![0,3,4,1,2] 0) 2 5) 0 5) 5 1) 1 4) 0 3) 5 3) 2 3) 3 4) 4 2) w1900 (by decide +kernel)
theorem k1902 : Valid (split (split (split (split (split (split (split (split (root ![0,3,4,1,2] 0) 2 5) 0 5) 5 1) 1 4) 0 3) 5 3) 2 3) 3 4) := glue (split (split (split (split (split (split (split (split (root ![0,3,4,1,2] 0) 2 5) 0 5) 5 1) 1 4) 0 3) 5 3) 2 3) 3 4) 2 4 k1899 k1901 (by decide +kernel)
def w1903 : Proof := (G (-7225) 95403 29088 100 100 100 100 100 100 (-100) (-100) 100 100 (-100) (-100))
theorem k1904 : Valid (split (split (split (split (split (split (split (split (root ![0,3,4,1,2] 0) 2 5) 0 5) 5 1) 1 4) 0 3) 5 3) 2 3) 4 3) := sound (split (split (split (split (split (split (split (split (root ![0,3,4,1,2] 0) 2 5) 0 5) 5 1) 1 4) 0 3) 5 3) 2 3) 4 3) w1903 (by decide +kernel)
theorem k1905 : Valid (split (split (split (split (split (split (split (root ![0,3,4,1,2] 0) 2 5) 0 5) 5 1) 1 4) 0 3) 5 3) 2 3) := glue (split (split (split (split (split (split (split (root ![0,3,4,1,2] 0) 2 5) 0 5) 5 1) 1 4) 0 3) 5 3) 2 3) 3 4 k1902 k1904 (by decide +kernel)
def w1906 : Proof := (.fork 1 3
(.fork 2 5
(E 2433 (-29654) 95471)
(T 82667 (-28125)))
(.fork 1 2
(.fork 2 5
(G (-43867) 86082 25798 100 100 100 (-100) (-100) 100 (-100) (-100) 100 100 (-100) (-100))
(T 82667 (-23958)))
(G (-44844) 85722 25315 100 100 100 (-100) (-100) 100 (-100) (-100) 100 100 (-100) (-100))))
theorem k1907 : Valid (split (split (split (split (split (split (split (split (split (split (split (root ![0,3,4,1,2] 0) 2 5) 0 5) 5 1) 1 4) 0 3) 5 3) 3 2) 2 4) 3 4) 0 4) 4 5) := sound (split (split (split (split (split (split (split (split (split (split (split (root ![0,3,4,1,2] 0) 2 5) 0 5) 5 1) 1 4) 0 3) 5 3) 3 2) 2 4) 3 4) 0 4) 4 5) w1906 (by decide +kernel)
def w1908 : Proof := (T 87875 (-18750))
theorem k1909 : Valid (split (split (split (split (split (split (split (split (split (split (split (split (root ![0,3,4,1,2] 0) 2 5) 0 5) 5 1) 1 4) 0 3) 5 3) 3 2) 2 4) 3 4) 0 4) 5 4) 1 4) := sound (split (split (split (split (split (split (split (split (split (split (split (split (root ![0,3,4,1,2] 0) 2 5) 0 5) 5 1) 1 4) 0 3) 5 3) 3 2) 2 4) 3 4) 0 4) 5 4) 1 4) w1908 (by decide +kernel)
def w1910 : Proof := (T 86833 (-21875))
theorem k1911 : Valid (split (split (split (split (split (split (split (split (split (split (split (split (split (root ![0,3,4,1,2] 0) 2 5) 0 5) 5 1) 1 4) 0 3) 5 3) 3 2) 2 4) 3 4) 0 4) 5 4) 4 1) 1 3) := sound (split (split (split (split (split (split (split (split (split (split (split (split (split (root ![0,3,4,1,2] 0) 2 5) 0 5) 5 1) 1 4) 0 3) 5 3) 3 2) 2 4) 3 4) 0 4) 5 4) 4 1) 1 3) w1910 (by decide +kernel)
def w1912 : Proof := (T 86833 (-17708))
theorem k1913 : Valid (split (split (split (split (split (split (split (split (split (split (split (split (split (split (root ![0,3,4,1,2] 0) 2 5) 0 5) 5 1) 1 4) 0 3) 5 3) 3 2) 2 4) 3 4) 0 4) 5 4) 4 1) 3 1) 1 2) := sound (split (split (split (split (split (split (split (split (split (split (split (split (split (split (root ![0,3,4,1,2] 0) 2 5) 0 5) 5 1) 1 4) 0 3) 5 3) 3 2) 2 4) 3 4) 0 4) 5 4) 4 1) 3 1) 1 2) w1912 (by decide +kernel)
def w1914 : Proof := (.fork 1 5
(.fork 2 5
(.fork 4 5
(G (-5114) 92693 37174 100 100 100 100 100 100 100 (-100) (-100) (-100) (-100) 100)
(.fork 3 4
(.fork 0 4
(.fork 1 4
(T 94885 (-8854))
(G (-6475) 92155 38283 100 100 100 100 100 100 100 (-100) (-100) (-100) (-100) 100))
(G (-6199) 92183 38260 100 100 100 100 100 100 100 (-100) (-100) (-100) (-100) 100))
(G (-5729) 92548 37444 100 100 100 100 100 100 100 (-100) (-100) (-100) (-100) 100)))
(.fork 2 4
(.fork 3 4
(.fork 0 4
(.fork 1 4
(T 94885 (-7813))
(G (-21088) 92800 30715 100 100 100 100 100 100 (-100) (-100) 100 100 (-100) (-100)))
(G (-20475) 92808 31105 100 100 100 100 100 100 (-100) (-100) 100 100 (-100) (-100)))
(G (-19752) 93048 30853 100 100 100 100 100 100 (-100) (-100) 100 100 (-100) (-100)))
(G (-44990) 85106 27072 100 100 100 (-100) (-100) 100 (-100) (-100) 100 100 (-100) (-100))))
(.fork 1 4
(.fork 2 4
(.fork 3 4
(.fork 0 4
(.fork 4 5
(G (-21861) 92507 31056 100 100 100 100 100 100 (-100) (-100) 100 100 (-100) (-100))
(.fork 1 4
(T 96969 (-4688))
(G (-22820) 92393 30703 100 100 100 100 100 100 (-100) (-100) 100 100 (-100) (-100))))
(G (-21249) 92517 31449 100 100 100 100 100 100 (-100) (-100) 100 100 (-100) (-100)))
(G (-20517) 92764 31206 100 100 100 100 100 100 (-100) (-100) 100 100 (-100) (-100)))
(G (-45450) 84956 26773 100 100 100 (-100) (-100) 100 (-100) (-100) 100 100 (-100) (-100)))
(G (-45749) 85188 25496 100 100 100 (-100) (-100) 100 (-100) (-100) 100 100 (-100) (-100))))
theorem k1915 : Valid (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (root ![0,3,4,1,2] 0) 2 5) 0 5) 5 1) 1 4) 0 3) 5 3) 3 2) 2 4) 3 4) 0 4) 5 4) 4 1) 3 1) 2 1) 0 1) := sound (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (root ![0,3,4,1,2] 0) 2 5) 0 5) 5 1) 1 4) 0 3) 5 3) 3 2) 2 4) 3 4) 0 4) 5 4) 4 1) 3 1) 2 1) 0 1) w1914 (by decide +kernel)
def w1916 : Proof := (.fork 0 2
(.fork 2 5
(.fork 4 5
(G (-4715) 92775 37022 100 100 100 100 100 100 100 (-100) (-100) (-100) (-100) 100)
(.fork 3 4
(.fork 1 4
(T 92469 (-10938))
(G (-5784) 92274 38106 100 100 100 100 100 100 100 (-100) (-100) (-100) (-100) 100))
(G (-5323) 92635 37287 100 100 100 100 100 100 100 (-100) (-100) (-100) (-100) 100)))
(.fork 2 4
(.fork 3 4
(.fork 1 4
(T 92469 (-9896))
(G (-20395) 92932 30783 100 100 100 100 100 100 (-100) (-100) 100 100 (-100) (-100)))
(G (-19675) 93169 30537 100 100 100 100 100 100 (-100) (-100) 100 100 (-100) (-100)))
(G (-44790) 85052 27570 100 100 100 (-100) (-100) 100 (-100) (-100) 100 100 (-100) (-100))))
(.fork 0 4
(.fork 4 5
(G (-5079) 92550 37531 100 100 100 100 100 100 100 (-100) (-100) (-100) (-100) 100)
(.fork 3 4
(.fork 1 4
(T 92656 (-9896))
(G (-6171) 92033 38624 100 100 100 100 100 100 100 (-100) (-100) (-100) (-100) 100))
(G (-5699) 92404 37804 100 100 100 100 100 100 100 (-100) (-100) (-100) (-100) 100)))
(G (-4555) 92581 37524 100 100 100 100 100 100 100 (-100) (-100) (-100) (-100) 100)))
theorem k1917 : Valid (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (root ![0,3,4,1,2] 0) 2 5) 0 5) 5 1) 1 4) 0 3) 5 3) 3 2) 2 4) 3 4) 0 4) 5 4) 4 1) 3 1) 2 1) 1 0) := sound (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (root ![0,3,4,1,2] 0) 2 5) 0 5) 5 1) 1 4) 0 3) 5 3) 3 2) 2 4) 3 4) 0 4) 5 4) 4 1) 3 1) 2 1) 1 0) w1916 (by decide +kernel)
theorem k1918 : Valid (split (split (split (split (split (split (split (split (split (split (split (split (split (split (root ![0,3,4,1,2] 0) 2 5) 0 5) 5 1) 1 4) 0 3) 5 3) 3 2) 2 4) 3 4) 0 4) 5 4) 4 1) 3 1) 2 1) := glue (split (split (split (split (split (split (split (split (split (split (split (split (split (split (root ![0,3,4,1,2] 0) 2 5) 0 5) 5 1) 1 4) 0 3) 5 3) 3 2) 2 4) 3 4) 0 4) 5 4) 4 1) 3 1) 2 1) 0 1 k1915 k1917 (by decide +kernel)
theorem k1919 : Valid (split (split (split (split (split (split (split (split (split (split (split (split (split (root ![0,3,4,1,2] 0) 2 5) 0 5) 5 1) 1 4) 0 3) 5 3) 3 2) 2 4) 3 4) 0 4) 5 4) 4 1) 3 1) := glue (split (split (split (split (split (split (split (split (split (split (split (split (split (root ![0,3,4,1,2] 0) 2 5) 0 5) 5 1) 1 4) 0 3) 5 3) 3 2) 2 4) 3 4) 0 4) 5 4) 4 1) 3 1) 1 2 k1913 k1918 (by decide +kernel)
theorem k1920 : Valid (split (split (split (split (split (split (split (split (split (split (split (split (root ![0,3,4,1,2] 0) 2 5) 0 5) 5 1) 1 4) 0 3) 5 3) 3 2) 2 4) 3 4) 0 4) 5 4) 4 1) := glue (split (split (split (split (split (split (split (split (split (split (split (split (root ![0,3,4,1,2] 0) 2 5) 0 5) 5 1) 1 4) 0 3) 5 3) 3 2) 2 4) 3 4) 0 4) 5 4) 4 1) 1 3 k1911 k1919 (by decide +kernel)
theorem k1921 : Valid (split (split (split (split (split (split (split (split (split (split (split (root ![0,3,4,1,2] 0) 2 5) 0 5) 5 1) 1 4) 0 3) 5 3) 3 2) 2 4) 3 4) 0 4) 5 4) := glue (split (split (split (split (split (split (split (split (split (split (split (root ![0,3,4,1,2] 0) 2 5) 0 5) 5 1) 1 4) 0 3) 5 3) 3 2) 2 4) 3 4) 0 4) 5 4) 1 4 k1909 k1920 (by decide +kernel)
theorem k1922 : Valid (split (split (split (split (split (split (split (split (split (split (root ![0,3,4,1,2] 0) 2 5) 0 5) 5 1) 1 4) 0 3) 5 3) 3 2) 2 4) 3 4) 0 4) := glue (split (split (split (split (split (split (split (split (split (split (root ![0,3,4,1,2] 0) 2 5) 0 5) 5 1) 1 4) 0 3) 5 3) 3 2) 2 4) 3 4) 0 4) 4 5 k1907 k1921 (by decide +kernel)
def w1923 : Proof := (.fork 0 2
(.fork 1 3
(.fork 2 5
(E 1940 (-29495) 95532)
(T 78875 (-30208)))
(.fork 1 2
(.fork 2 5
(G (-43389) 86605 24841 100 100 100 (-100) (-100) 100 (-100) (-100) 100 100 (-100) (-100))
(T 78875 (-26042)))
(G (-44392) 86218 24410 100 100 100 (-100) (-100) 100 (-100) (-100) 100 100 (-100) (-100))))
(G (-11914) 93760 32666 100 100 100 100 100 100 (-100) (-100) 100 100 (-100) (-100)))
theorem k1924 : Valid (split (split (split (split (split (split (split (split (split (split (root ![0,3,4,1,2] 0) 2 5) 0 5) 5 1) 1 4) 0 3) 5 3) 3 2) 2 4) 3 4) 4 0) := sound (split (split (split (split (split (split (split (split (split (split (root ![0,3,4,1,2] 0) 2 5) 0 5) 5 1) 1 4) 0 3) 5 3) 3 2) 2 4) 3 4) 4 0) w1923 (by decide +kernel)
theorem k1925 : Valid (split (split (split (split (split (split (split (split (split (root ![0,3,4,1,2] 0) 2 5) 0 5) 5 1) 1 4) 0 3) 5 3) 3 2) 2 4) 3 4) := glue (split (split (split (split (split (split (split (split (split (root ![0,3,4,1,2] 0) 2 5) 0 5) 5 1) 1 4) 0 3) 5 3) 3 2) 2 4) 3 4) 0 4 k1922 k1924 (by decide +kernel)
def w1926 : Proof := (.fork 1 3
(.fork 0 2
(.fork 2 5
(G 609 95337 30173 100 100 100 100 100 100 100 (-100) (-100) (-100) (-100) 100)
(G (-6069) 95210 29970 100 100 100 (-40) 100 (-40) 40 (-100) (-40) (-100) (-100) 100))
(E 8465 (-26593) 96027))
(.fork 0 2
(.fork 1 4
(.fork 2 5
(G (-807) 94606 32388 100 100 100 100 100 100 100 (-100) (-100) (-100) (-100) 100)
(E (-2067) (-28877) 95717))
(.fork 1 2
(.fork 2 5
(G (-42581) 87663 22405 100 100 100 (-100) (-100) 100 (-100) (-100) 100 100 (-100) (-100))
(.fork 2 3
(G (-42571) 87376 23520 100 100 100 (-100) (-100) 100 (-100) (-100) 100 100 (-100) (-100))
(T 79542 (-27083))))
(G (-43605) 87224 22149 100 100 100 (-100) (-100) 100 (-100) (-100) 100 100 (-100) (-100))))
(G (-10780) 94134 31978 100 100 100 100 100 100 (-100) (-100) 100 100 (-100) (-100))))
theorem k1927 : Valid (split (split (split (split (split (split (split (split (split (root ![0,3,4,1,2] 0) 2 5) 0 5) 5 1) 1 4) 0 3) 5 3) 3 2) 2 4) 4 3) := sound (split (split (split (split (split (split (split (split (split (root ![0,3,4,1,2] 0) 2 5) 0 5) 5 1) 1 4) 0 3) 5 3) 3 2) 2 4) 4 3) w1926 (by decide +kernel)
theorem k1928 : Valid (split (split (split (split (split (split (split (split (root ![0,3,4,1,2] 0) 2 5) 0 5) 5 1) 1 4) 0 3) 5 3) 3 2) 2 4) := glue (split (split (split (split (split (split (split (split (root ![0,3,4,1,2] 0) 2 5) 0 5) 5 1) 1 4) 0 3) 5 3) 3 2) 2 4) 3 4 k1925 k1927 (by decide +kernel)
def w1929 : Proof := (.fork 2 5
(.fork 4 5
(G (-14766) 92166 35881 100 (-100) (-100) 100 (-100) (-100) (-100) (-100) 100 100 100 100)
(.fork 3 4
(.fork 0 4
(.fork 2 4
(.fork 1 4
(T 72063 (-35417))
(.fork 1 3
(T 72063 (-37500))
(T 72063 (-33333))))
(.fork 1 3
(T 69979 (-41667))
(.fork 1 5
(T 69979 (-38542))
(E 94673 (-161) 32201))))
(.fork 1 3
(T 67229 (-43750))
(.fork 1 5
(T 67229 (-40625))
(G (-12880) 98464 11791 100 (-100) (-100) (-100) 100 (-100) 100 100 100 (-100) (-100) 100))))
(.fork 1 3
(T 69125 (-52083))
(.fork 1 4
(T 69125 (-45833))
(G 15086 98815 (-2816) 100 (-100) (-100) 100 100 100 (-100) (-100) 100 100 (-100) (-100))))))
(.fork 2 3
(.fork 3 4
(.fork 2 4
(.fork 0 4
(G (-19933) 87063 44975 (-100) 100 (-100) 100 50 50 50 100 50 100 (-100) (-100))
(.fork 1 3
(T 66188 (-44792))
(G (-11487) 98655 11626 100 (-100) (-100) (-100) 100 (-100) 100 100 100 (-100) (-100) 100)))
(.fork 1 3
(T 66000 (-48958))
(G (-9858) 98825 11681 100 (-100) (-100) (-100) 100 (-100) 100 100 100 (-100) (-100) 100)))
(.fork 1 3
(T 67042 (-56250))
(.fork 1 4
(T 67042 (-50000))
(G 16559 98557 (-3505) 100 (-100) (-100) 100 100 100 (-100) (-100) 100 100 (-100) (-100)))))
(G (-8405) 99004 11292 100 (-100) (-100) (-100) 100 (-100) 100 100 100 (-100) (-100) 100)))
theorem k1930 : Valid (split (split (split (split (split (split (split (split (split (split (root ![0,3,4,1,2] 0) 2 5) 0 5) 5 1) 1 4) 0 3) 5 3) 3 2) 4 2) 1 2) 0 2) := sound (split (split (split (split (split (split (split (split (split (split (root ![0,3,4,1,2] 0) 2 5) 0 5) 5 1) 1 4) 0 3) 5 3) 3 2) 4 2) 1 2) 0 2) w1929 (by decide +kernel)
def w1931 : Proof := (.fork 0 4
(.fork 4 5
(G 32371 93336 15511 (-100) (-100) 100 100 100 100 100 (-100) (-100) (-100) (-100) 100)
(.fork 3 4
(.fork 2 4
(.fork 1 4
(T 71396 (-35417))
(.fork 1 3
(T 71396 (-37500))
(T 71396 (-33333))))
(.fork 1 3
(T 67604 (-41667))
(.fork 0 1
(.fork 1 5
(T 68458 (-37500))
(G (-14441) 98301 11330 100 (-100) (-100) (-100) 100 (-100) 100 100 100 (-100) (-100) 100))
(T 66750 (-38542)))))
(.fork 1 3
(T 69500 (-50000))
(.fork 1 4
(T 69500 (-43750))
(G 29621 93905 17447 (-100) (-100) 100 100 100 100 100 (-100) (-100) (-100) (-100) 100)))))
(G 34716 92638 14595 (-100) (-100) 100 100 100 100 100 (-100) (-100) (-100) (-100) 100))
theorem k1932 : Valid (split (split (split (split (split (split (split (split (split (split (root ![0,3,4,1,2] 0) 2 5) 0 5) 5 1) 1 4) 0 3) 5 3) 3 2) 4 2) 1 2) 2 0) := sound (split (split (split (split (split (split (split (split (split (split (root ![0,3,4,1,2] 0) 2 5) 0 5) 5 1) 1 4) 0 3) 5 3) 3 2) 4 2) 1 2) 2 0) w1931 (by decide +kernel)
theorem k1933 : Valid (split (split (split (split (split (split (split (split (split (root ![0,3,4,1,2] 0) 2 5) 0 5) 5 1) 1 4) 0 3) 5 3) 3 2) 4 2) 1 2) := glue (split (split (split (split (split (split (split (split (split (root ![0,3,4,1,2] 0) 2 5) 0 5) 5 1) 1 4) 0 3) 5 3) 3 2) 4 2) 1 2) 0 2 k1930 k1932 (by decide +kernel)
def w1934 : Proof := (.fork 1 3
(.fork 0 4
(.fork 4 5
(G 31033 93904 14796 (-100) (-100) 100 100 100 100 100 (-100) (-100) (-100) (-100) 100)
(.fork 3 4
(.fork 1 4
(.fork 2 4
(T 74333 (-34375))
(.fork 2 3
(T 74333 (-36458))
(T 74333 (-32292))))
(G (-10411) 95569 27534 100 50 50 50 50 100 (-100) (-100) 100 100 (-100) (-100)))
(G (-8409) 95947 26896 100 50 50 50 50 100 (-100) (-100) 100 100 (-100) (-100))))
(G 33429 93219 13884 (-100) (-100) 100 100 100 100 100 (-100) (-100) (-100) (-100) 100))
(.fork 0 4
(.fork 1 4
(.fork 4 5
(G (-10300) 95158 28964 100 50 50 50 50 100 (-100) (-100) 100 100 (-100) (-100))
(.fork 3 4
(T 76417 (-28125))
(G (-11949) 95217 28124 100 50 50 50 50 100 (-100) (-100) 100 100 (-100) (-100))))
(G (-11975) 94912 29125 100 50 50 50 50 100 (-100) (-100) 100 100 (-100) (-100)))
(G (-9381) 94921 30033 100 50 50 50 50 100 (-100) (-100) 100 100 (-100) (-100))))
theorem k1935 : Valid (split (split (split (split (split (split (split (split (split (root ![0,3,4,1,2] 0) 2 5) 0 5) 5 1) 1 4) 0 3) 5 3) 3 2) 4 2) 2 1) := sound (split (split (split (split (split (split (split (split (split (root ![0,3,4,1,2] 0) 2 5) 0 5) 5 1) 1 4) 0 3) 5 3) 3 2) 4 2) 2 1) w1934 (by decide +kernel)
theorem k1936 : Valid (split (split (split (split (split (split (split (split (root ![0,3,4,1,2] 0) 2 5) 0 5) 5 1) 1 4) 0 3) 5 3) 3 2) 4 2) := glue (split (split (split (split (split (split (split (split (root ![0,3,4,1,2] 0) 2 5) 0 5) 5 1) 1 4) 0 3) 5 3) 3 2) 4 2) 1 2 k1933 k1935 (by decide +kernel)
theorem k1937 : Valid (split (split (split (split (split (split (split (root ![0,3,4,1,2] 0) 2 5) 0 5) 5 1) 1 4) 0 3) 5 3) 3 2) := glue (split (split (split (split (split (split (split (root ![0,3,4,1,2] 0) 2 5) 0 5) 5 1) 1 4) 0 3) 5 3) 3 2) 2 4 k1928 k1936 (by decide +kernel)
theorem k1938 : Valid (split (split (split (split (split (split (root ![0,3,4,1,2] 0) 2 5) 0 5) 5 1) 1 4) 0 3) 5 3) := glue (split (split (split (split (split (split (root ![0,3,4,1,2] 0) 2 5) 0 5) 5 1) 1 4) 0 3) 5 3) 2 3 k1905 k1937 (by decide +kernel)
theorem k1939 : Valid (split (split (split (split (split (root ![0,3,4,1,2] 0) 2 5) 0 5) 5 1) 1 4) 0 3) := glue (split (split (split (split (split (root ![0,3,4,1,2] 0) 2 5) 0 5) 5 1) 1 4) 0 3) 3 5 k1897 k1938 (by decide +kernel)
def w1940 : Proof := (.fork 3 5
(G (-11439) 97416 19476 (-100) (-100) 100 100 100 100 (-100) 100 (-100) 100 (-100) (-100))
(.fork 2 3
(.fork 3 4
(.fork 0 2
(G (-7191) 85200 51858 (-100) (-100) 100 (-100) (-100) 100 100 100 100 100 (-100) (-100))
(.fork 0 1
(G (-10807) 84359 52600 (-100) (-100) 100 (-100) (-100) 100 100 100 100 100 (-100) (-100))
(.fork 0 5
(G (-11217) 83435 53970 (-100) (-100) 100 (-100) (-100) 100 100 100 100 100 (-100) (-100))
(.fork 0 3
(G (-13531) 83053 54029 (-100) (-100) 100 (-100) (-100) 100 100 100 100 100 (-100) (-100))
(G (-18726) 92921 31859 100 100 100 (-100) (-100) 100 100 (-100) (-100) (-100) 100 (-100))))))
(.fork 0 3
(G 34961 91553 19895 (-100) (-100) 100 100 100 100 100 (-100) (-100) (-100) (-100) 100)
(.fork 0 2
(G (-4483) 85537 51607 (-100) (-100) 100 (-100) (-100) 100 100 100 100 100 (-100) (-100))
(.fork 0 1
(G (-8140) 84716 52507 (-100) (-100) 100 (-100) (-100) 100 100 100 100 100 (-100) (-100))
(.fork 0 5
(G (-8517) 83785 53921 (-100) (-100) 100 (-100) (-100) 100 100 100 100 100 (-100) (-100))
(.fork 0 4
(G (-10772) 83411 54098 (-100) (-100) 100 (-100) (-100) 100 100 100 100 100 (-100) (-100))
(G (-18563) 84252 50567 (-100) 100 (-100) (-100) 100 (-100) 100 100 100 100 (-100) (-100))))))))
(G (-8607) 97778 19115 (-100) (-100) 100 100 100 100 (-100) 100 (-100) 100 (-100) (-100))))
theorem k1941 : Valid (split (split (split (split (split (split (split (split (root ![0,3,4,1,2] 0) 2 5) 0 5) 5 1) 1 4) 3 0) 0 4) 4 5) 1 2) := sound (split (split (split (split (split (split (split (split (root ![0,3,4,1,2] 0) 2 5) 0 5) 5 1) 1 4) 3 0) 0 4) 4 5) 1 2) w1940 (by decide +kernel)
def w1942 : Proof := (.fork 3 5
(G (-18347) 95968 21295 (-100) (-100) 100 100 100 100 (-100) 100 (-100) 100 (-100) (-100))
(.fork 3 4
(.fork 0 1
(G (-16181) 90977 38228 100 (-100) (-100) 100 (-100) (-100) (-100) (-100) 100 (-100) 100 (-100))
(.fork 0 2
(G (-36083) 87695 31744 100 (-100) (-100) (-100) (-100) 100 (-100) (-100) 100 (-100) 100 (-100))
(.fork 0 5
(G (-37258) 86649 33225 100 (-100) (-100) (-100) (-100) 100 (-100) (-100) 100 (-100) 100 (-100))
(.fork 0 3
(G (-16217) 82805 53668 (-100) (-100) 100 (-100) (-100) 100 100 100 100 100 (-100) (-100))
(G (-19576) 92406 32831 100 100 100 (-100) (-100) 100 100 (-100) (-100) (-100) 100 (-100))))))
(.fork 0 3
(G (-37584) 87166 31457 100 (-100) (-100) (-100) (-100) 100 (-100) (-100) 100 100 100 100)
(.fork 0 1
(G (-40062) 86191 31083 100 (-100) (-100) (-100) (-100) 100 (-100) (-100) 100 100 100 100)
(.fork 0 2
(G (-10828) 84487 52390 (-100) (-100) 100 (-100) (-100) 100 100 100 100 100 (-100) (-100))
(.fork 0 5
(G (-11246) 83561 53768 (-100) (-100) 100 (-100) (-100) 100 100 100 100 100 (-100) (-100))
(.fork 0 4
(.fork 1 3
(G (-12225) 83270 54007 (-100) (-100) 100 (-100) (-100) 100 100 100 100 100 (-100) (-100))
(G (-14851) 83082 53637 (-100) (-100) 100 (-100) (-100) 100 100 100 100 100 (-100) (-100)))
(.fork 0 3
(.fork 1 3
(G (-19426) 84484 49851 (-100) 100 (-100) (-100) 100 (-100) 100 100 100 100 (-100) (-100))
(G (-21654) 84552 48807 (-100) 100 (-100) (-100) 100 (-100) 100 100 100 100 (-100) (-100)))
(G (-20456) 92129 33073 100 100 100 (-100) (-100) 100 100 (-100) (-100) (-100) 100 (-100))))))))))
theorem k1943 : Valid (split (split (split (split (split (split (split (split (root ![0,3,4,1,2] 0) 2 5) 0 5) 5 1) 1 4) 3 0) 0 4) 4 5) 2 1) := sound (split (split (split (split (split (split (split (split (root ![0,3,4,1,2] 0) 2 5) 0 5) 5 1) 1 4) 3 0) 0 4) 4 5) 2 1) w1942 (by decide +kernel)
theorem k1944 : Valid (split (split (split (split (split (split (split (root ![0,3,4,1,2] 0) 2 5) 0 5) 5 1) 1 4) 3 0) 0 4) 4 5) := glue (split (split (split (split (split (split (split (root ![0,3,4,1,2] 0) 2 5) 0 5) 5 1) 1 4) 3 0) 0 4) 4 5) 1 2 k1941 k1943 (by decide +kernel)
def w1945 : Proof := (.fork 0 4
(T 84083 (-8333))
(.fork 0 1
(T 80292 (-8333))
(G (-15852) 85741 48962 (-66) 100 (-66) (-66) 66 (-100) 100 (-100) (-100) 100 100 100)))
theorem k1946 : Valid (split (split (split (split (split (split (split (split (split (split (root ![0,3,4,1,2] 0) 2 5) 0 5) 5 1) 1 4) 3 0) 0 4) 5 4) 2 4) 3 4) 1 4) := sound (split (split (split (split (split (split (split (split (split (split (root ![0,3,4,1,2] 0) 2 5) 0 5) 5 1) 1 4) 3 0) 0 4) 5 4) 2 4) 3 4) 1 4) w1945 (by decide +kernel)
def w1947 : Proof := (.fork 0 2
(T 79917 (-12500))
(.fork 0 4
(T 80292 (-8333))
(.fork 0 1
(T 75458 (-9375))
(G (-15540) 85588 49327 (-66) 100 (-66) (-66) 66 (-100) 100 (-100) (-100) 100 100 100))))
theorem k1948 : Valid (split (split (split (split (split (split (split (split (split (split (split (root ![0,3,4,1,2] 0) 2 5) 0 5) 5 1) 1 4) 3 0) 0 4) 5 4) 2 4) 3 4) 4 1) 1 2) := sound (split (split (split (split (split (split (split (split (split (split (split (root ![0,3,4,1,2] 0) 2 5) 0 5) 5 1) 1 4) 3 0) 0 4) 5 4) 2 4) 3 4) 4 1) 1 2) w1947 (by decide +kernel)
def w1949 : Proof := (.fork 1 5
(T 82948 (-7292))
(.fork 2 4
(.fork 3 4
(.fork 0 4
(.fork 1 4
(T 91094 (-5208))
(.fork 1 3
(T 89151 (-6771))
(G (-21097) 92291 32207 100 100 100 100 100 100 (-100) (-100) 100 100 (-100) (-100))))
(.fork 1 3
(T 86307 (-7813))
(G (-20494) 92240 32739 100 100 100 100 100 100 (-100) (-100) 100 100 (-100) (-100))))
(.fork 1 3
(T 83229 (-9375))
(.fork 1 4
(T 85266 (-8854))
(G (-19889) 92255 33066 100 100 100 100 100 100 (-100) (-100) 100 100 (-100) (-100)))))
(.fork 2 3
(.fork 1 3
(T 82188 (-10417))
(G (-45208) 83920 30226 100 100 100 (-100) (-100) 100 (-100) (-100) 100 100 (-100) (-100)))
(G (-44863) 84287 29715 100 100 100 (-100) (-100) 100 (-100) (-100) 100 100 (-100) (-100)))))
theorem k1950 : Valid (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (root ![0,3,4,1,2] 0) 2 5) 0 5) 5 1) 1 4) 3 0) 0 4) 5 4) 2 4) 3 4) 4 1) 2 1) 0 1) 1 3) 0 3) 3 5) := sound (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (root ![0,3,4,1,2] 0) 2 5) 0 5) 5 1) 1 4) 3 0) 0 4) 5 4) 2 4) 3 4) 4 1) 2 1) 0 1) 1 3) 0 3) 3 5) w1949 (by decide +kernel)
def w1951 : Proof := (.fork 2 3
(.fork 3 4
(.fork 4 5
(G (-5275) 91449 40116 100 100 100 100 100 100 100 (-100) (-100) (-100) (-100) 100)
(.fork 0 4
(.fork 1 4
(T 90333 (-8333))
(G (-6257) 91576 39681 100 100 100 100 100 100 100 (-100) (-100) (-100) (-100) 100))
(G (-5791) 91477 39979 100 100 100 100 100 100 100 (-100) (-100) (-100) (-100) 100)))
(G (-4652) 91707 39601 100 100 100 100 100 100 100 (-100) (-100) (-100) (-100) 100))
(.fork 2 4
(.fork 4 5
(.fork 1 5
(T 83323 (-11458))
(.fork 1 4
(T 85359 (-10938))
(G (-19662) 92546 32382 100 100 100 100 100 100 (-100) (-100) 100 100 (-100) (-100))))
(.fork 0 4
(.fork 1 4
(T 91188 (-7292))
(.fork 1 5
(T 89245 (-8854))
(G (-20864) 92575 31538 100 100 100 100 100 100 (-100) (-100) 100 100 (-100) (-100))))
(.fork 1 5
(T 86401 (-9896))
(G (-20266) 92529 32058 100 100 100 100 100 100 (-100) (-100) 100 100 (-100) (-100)))))
(.fork 2 5
(.fork 1 5
(T 82281 (-12500))
(G (-45244) 84134 29570 100 100 100 (-100) (-100) 100 (-100) (-100) 100 100 (-100) (-100)))
(G (-44894) 84501 29052 100 100 100 (-100) (-100) 100 (-100) (-100) 100 100 (-100) (-100)))))
theorem k1952 : Valid (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (root ![0,3,4,1,2] 0) 2 5) 0 5) 5 1) 1 4) 3 0) 0 4) 5 4) 2 4) 3 4) 4 1) 2 1) 0 1) 1 3) 0 3) 5 3) := sound (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (root ![0,3,4,1,2] 0) 2 5) 0 5) 5 1) 1 4) 3 0) 0 4) 5 4) 2 4) 3 4) 4 1) 2 1) 0 1) 1 3) 0 3) 5 3) w1951 (by decide +kernel)
theorem k1953 : Valid (split (split (split (split (split (split (split (split (split (split (split (split (split (split (root ![0,3,4,1,2] 0) 2 5) 0 5) 5 1) 1 4) 3 0) 0 4) 5 4) 2 4) 3 4) 4 1) 2 1) 0 1) 1 3) 0 3) := glue (split (split (split (split (split (split (split (split (split (split (split (split (split (split (root ![0,3,4,1,2] 0) 2 5) 0 5) 5 1) 1 4) 3 0) 0 4) 5 4) 2 4) 3 4) 4 1) 2 1) 0 1) 1 3) 0 3) 3 5 k1950 k1952 (by decide +kernel)
def w1954 : Proof := (.fork 1 5
(.fork 4 5
(G (-29359) 85674 42404 (-100) 100 (-100) (-100) 100 (-100) 100 100 100 100 (-100) (-100))
(.fork 0 4
(T 87115 (-5208))
(G (-30051) 85945 41357 (-100) 100 (-100) (-100) 100 (-100) 100 100 100 100 (-100) (-100))))
(.fork 0 4
(.fork 2 4
(.fork 3 4
(.fork 1 4
(T 91188 (-4167))
(G (-45837) 83623 30103 100 100 100 (-100) (-100) 100 (-100) (-100) 100 100 (-100) (-100)))
(G (-45751) 83570 30379 100 100 100 (-100) (-100) 100 (-100) (-100) 100 100 (-100) (-100)))
(G (-45283) 84058 29727 100 100 100 (-100) (-100) 100 (-100) (-100) 100 100 (-100) (-100)))
(G (-45483) 83908 29845 100 100 100 (-100) (-100) 100 (-100) (-100) 100 100 (-100) (-100))))
theorem k1955 : Valid (split (split (split (split (split (split (split (split (split (split (split (split (split (split (root ![0,3,4,1,2] 0) 2 5) 0 5) 5 1) 1 4) 3 0) 0 4) 5 4) 2 4) 3 4) 4 1) 2 1) 0 1) 1 3) 3 0) := sound (split (split (split (split (split (split (split (split (split (split (split (split (split (split (root ![0,3,4,1,2] 0) 2 5) 0 5) 5 1) 1 4) 3 0) 0 4) 5 4) 2 4) 3 4) 4 1) 2 1) 0 1) 1 3) 3 0) w1954 (by decide +kernel)
theorem k1956 : Valid (split (split (split (split (split (split (split (split (split (split (split (split (split (root ![0,3,4,1,2] 0) 2 5) 0 5) 5 1) 1 4) 3 0) 0 4) 5 4) 2 4) 3 4) 4 1) 2 1) 0 1) 1 3) := glue (split (split (split (split (split (split (split (split (split (split (split (split (split (root ![0,3,4,1,2] 0) 2 5) 0 5) 5 1) 1 4) 3 0) 0 4) 5 4) 2 4) 3 4) 4 1) 2 1) 0 1) 1 3) 0 3 k1953 k1955 (by decide +kernel)
def w1957 : Proof := (.fork 1 5
(.fork 3 5
(.fork 4 5
(G (-20469) 90979 36108 100 (-100) (-100) 100 (-100) (-100) (-100) (-100) 100 (-100) 100 (-100))
(.fork 0 4
(.fork 1 4
(T 89865 (-3125))
(G (-21654) 91420 34257 100 (-100) (-100) 100 (-100) (-100) (-100) (-100) 100 (-100) 100 (-100)))
(G (-21068) 91197 35202 100 (-100) (-100) 100 (-100) (-100) (-100) (-100) 100 (-100) 100 (-100))))
(.fork 0 4
(.fork 1 4
(.fork 2 4
(.fork 3 4
(T 92042 (-3125))
(G (-45738) 83681 30092 100 100 100 (-100) (-100) 100 (-100) (-100) 100 100 (-100) (-100)))
(G (-45214) 84048 29860 100 100 100 (-100) (-100) 100 (-100) (-100) 100 100 (-100) (-100)))
(G (-45206) 84023 29943 100 100 100 (-100) (-100) 100 (-100) (-100) 100 100 (-100) (-100)))
(G (-45280) 84027 29818 100 100 100 (-100) (-100) 100 (-100) (-100) 100 100 (-100) (-100))))
(.fork 1 4
(.fork 0 4
(.fork 4 5
(G (-45602) 84170 28913 100 100 100 (-100) (-100) 100 (-100) (-100) 100 100 (-100) (-100))
(.fork 2 4
(.fork 3 4
(.fork 1 4
(T 95073 (-2083))
(G (-46111) 83629 29664 100 100 100 (-100) (-100) 100 (-100) (-100) 100 100 (-100) (-100)))
(G (-46134) 83825 29069 100 100 100 (-100) (-100) 100 (-100) (-100) 100 100 (-100) (-100)))
(G (-45609) 84195 28827 100 100 100 (-100) (-100) 100 (-100) (-100) 100 100 (-100) (-100))))
(G (-45679) 84174 28778 100 100 100 (-100) (-100) 100 (-100) (-100) 100 100 (-100) (-100)))
(G (-45805) 84653 27126 100 100 100 (-100) (-100) 100 (-100) (-100) 100 100 (-100) (-100))))
theorem k1958 : Valid (split (split (split (split (split (split (split (split (split (split (split (split (split (root ![0,3,4,1,2] 0) 2 5) 0 5) 5 1) 1 4) 3 0) 0 4) 5 4) 2 4) 3 4) 4 1) 2 1) 0 1) 3 1) := sound (split (split (split (split (split (split (split (split (split (split (split (split (split (root ![0,3,4,1,2] 0) 2 5) 0 5) 5 1) 1 4) 3 0) 0 4) 5 4) 2 4) 3 4) 4 1) 2 1) 0 1) 3 1) w1957 (by decide +kernel)
theorem k1959 : Valid (split (split (split (split (split (split (split (split (split (split (split (split (root ![0,3,4,1,2] 0) 2 5) 0 5) 5 1) 1 4) 3 0) 0 4) 5 4) 2 4) 3 4) 4 1) 2 1) 0 1) := glue (split (split (split (split (split (split (split (split (split (split (split (split (root ![0,3,4,1,2] 0) 2 5) 0 5) 5 1) 1 4) 3 0) 0 4) 5 4) 2 4) 3 4) 4 1) 2 1) 0 1) 1 3 k1956 k1958 (by decide +kernel)
def w1960 : Proof := (.fork 0 4
(.fork 1 3
(T 82375 (-8333))
(.fork 4 5
(G (-29257) 85552 42718 (-100) 100 (-100) (-100) 100 (-100) 100 100 100 100 (-100) (-100))
(.fork 1 4
(T 86354 (-4167))
(G (-29953) 85830 41665 (-100) 100 (-100) (-100) 100 (-100) 100 100 100 100 (-100) (-100)))))
(.fork 0 2
(.fork 1 3
(T 77542 (-9375))
(G (-28107) 85526 43536 (-100) 100 (-100) (-100) 100 (-100) 100 100 100 100 (-100) (-100)))
(.fork 0 3
(.fork 1 3
(G (-15576) 86016 48565 (-66) 100 (-66) (-66) 66 (-100) 100 (-100) (-100) 100 100 100)
(G (-26966) 85078 45107 (-100) 100 (-100) (-100) 100 (-100) 100 100 100 100 (-100) (-100)))
(G (-23738) 90642 34937 100 100 100 (-100) (-100) 100 100 (-100) (-100) (-100) 100 (-100)))))
theorem k1961 : Valid (split (split (split (split (split (split (split (split (split (split (split (split (root ![0,3,4,1,2] 0) 2 5) 0 5) 5 1) 1 4) 3 0) 0 4) 5 4) 2 4) 3 4) 4 1) 2 1) 1 0) := sound (split (split (split (split (split (split (split (split (split (split (split (split (root ![0,3,4,1,2] 0) 2 5) 0 5) 5 1) 1 4) 3 0) 0 4) 5 4) 2 4) 3 4) 4 1) 2 1) 1 0) w1960 (by decide +kernel)
theorem k1962 : Valid (split (split (split (split (split (split (split (split (split (split (split (root ![0,3,4,1,2] 0) 2 5) 0 5) 5 1) 1 4) 3 0) 0 4) 5 4) 2 4) 3 4) 4 1) 2 1) := glue (split (split (split (split (split (split (split (split (split (split (split (root ![0,3,4,1,2] 0) 2 5) 0 5) 5 1) 1 4) 3 0) 0 4) 5 4) 2 4) 3 4) 4 1) 2 1) 0 1 k1959 k1961 (by decide +kernel)
theorem k1963 : Valid (split (split (split (split (split (split (split (split (split (split (root ![0,3,4,1,2] 0) 2 5) 0 5) 5 1) 1 4) 3 0) 0 4) 5 4) 2 4) 3 4) 4 1) := glue (split (split (split (split (split (split (split (split (split (split (root ![0,3,4,1,2] 0) 2 5) 0 5) 5 1) 1 4) 3 0) 0 4) 5 4) 2 4) 3 4) 4 1) 1 2 k1948 k1962 (by decide +kernel)
theorem k1964 : Valid (split (split (split (split (split (split (split (split (split (root ![0,3,4,1,2] 0) 2 5) 0 5) 5 1) 1 4) 3 0) 0 4) 5 4) 2 4) 3 4) := glue (split (split (split (split (split (split (split (split (split (root ![0,3,4,1,2] 0) 2 5) 0 5) 5 1) 1 4) 3 0) 0 4) 5 4) 2 4) 3 4) 1 4 k1946 k1963 (by decide +kernel)
def w1965 : Proof := (.fork 1 4
(.fork 0 4
(.fork 4 5
(.fork 2 5
(.fork 1 5
(.fork 3 5
(T 74990 (-10417))
(.fork 1 3
(.fork 3 4
(T 72807 (-15104))
(T 70911 (-17188)))
(T 74703 (-13021))))
(.fork 1 2
(.fork 3 5
(T 76266 (-13542))
(T 73422 (-16667)))
(G (-25030) 91372 32011 100 100 100 (-100) 60 (-60) (-100) (-100) 100 100 (-60) (-60))))
(.fork 1 2
(T 71573 (-21875))
(G 28263 95463 9379 (-100) 100 (-100) 100 (-100) (-100) 100 100 100 (-100) 100 (-100))))
(G (-2885) 91896 39330 100 100 100 100 100 100 100 (-100) (-100) (-100) (-100) 100))
(.fork 0 2
(.fork 2 5
(.fork 1 5
(.fork 3 5
(T 74135 (-11458))
(G (-8868) 93119 35358 40 40 100 (-100) 100 (-100) 40 (-40) (-100) (-100) (-100) 100))
(G (-9125) 93343 34697 40 40 100 (-100) 100 (-100) 40 (-40) (-100) (-100) (-100) 100))
(G 29647 94964 10142 (-100) 100 (-100) 100 (-100) (-100) 100 100 100 (-100) 100 (-100)))
(.fork 1 5
(.fork 3 5
(G (-26970) 85442 44410 (-100) 100 (-100) (-100) 100 (-100) 100 100 100 100 (-100) (-100))
(G (-44767) 83860 31040 100 100 100 (-100) (-100) 100 (-100) (-100) 100 100 (-100) (-100)))
(G (-45376) 84097 29474 100 100 100 (-100) (-100) 100 (-100) (-100) 100 100 (-100) (-100)))))
(.fork 1 2
(.fork 0 2
(.fork 2 5
(G (-38930) 86024 32928 100 (-100) (-100) (-100) (-100) 100 (-100) (-100) 100 (-100) 100 (-100))
(G 29557 95166 8352 (-100) 100 (-100) 100 (-100) (-100) 100 100 100 (-100) 100 (-100)))
(G (-18528) 91437 36000 100 (-100) (-100) 100 (-100) (-100) (-100) (-100) 100 (-100) 100 (-100)))
(G (-18920) 91410 35865 100 (-100) (-100) 100 (-100) (-100) (-100) (-100) 100 (-100) 100 (-100))))
theorem k1966 : Valid (split (split (split (split (split (split (split (split (split (split (split (split (root ![0,3,4,1,2] 0) 2 5) 0 5) 5 1) 1 4) 3 0) 0 4) 5 4) 2 4) 4 3) 2 3) 3 5) 0 1) := sound (split (split (split (split (split (split (split (split (split (split (split (split (root ![0,3,4,1,2] 0) 2 5) 0 5) 5 1) 1 4) 3 0) 0 4) 5 4) 2 4) 4 3) 2 3) 3 5) 0 1) w1965 (by decide +kernel)
def w1967 : Proof := (.fork 1 4
(.fork 4 5
(.fork 2 5
(.fork 3 5
(G (-24946) 85348 45754 (-100) 100 (-100) (-100) 100 (-100) 100 100 100 100 (-100) (-100))
(.fork 3 4
(G (-24141) 85606 45703 (-100) 100 (-100) (-100) 100 (-100) 100 100 100 100 (-100) (-100))
(.fork 1 3
(.fork 0 3
(T 68021 (-19271))
(G (-22309) 85587 46660 (-100) 100 (-100) (-100) 100 (-100) 100 100 100 100 (-100) (-100)))
(G (-23587) 85678 45859 (-100) 100 (-100) (-100) 100 (-100) 100 100 100 100 (-100) (-100)))))
(G (-48421) 85316 19405 100 (-100) (-100) (-100) 100 (-100) (-100) 100 (-100) 100 100 100))
(G (-22640) 88177 41378 100 100 100 100 100 100 (-100) 100 (-100) 100 (-100) (-100)))
(.fork 1 2
(.fork 2 5
(.fork 3 5
(G (-24355) 85490 45807 (-100) 100 (-100) (-100) 100 (-100) 100 100 100 100 (-100) (-100))
(.fork 3 4
(G (-23556) 85790 45663 (-100) 100 (-100) (-100) 100 (-100) 100 100 100 100 (-100) (-100))
(.fork 0 3
(T 68115 (-19271))
(G (-22282) 85699 46467 (-100) 100 (-100) (-100) 100 (-100) 100 100 100 100 (-100) (-100)))))
(G (-48060) 85669 18737 100 (-100) (-100) (-100) 100 (-100) (-100) 100 (-100) 100 100 100))
(.fork 3 5
(G (-25277) 85367 45536 (-100) 100 (-100) (-100) 100 (-100) 100 100 100 100 (-100) (-100))
(.fork 1 3
(.fork 3 4
(G (-23779) 85732 45658 (-100) 100 (-100) (-100) 100 (-100) 100 100 100 100 (-100) (-100))
(.fork 0 1
(G (-44469) 84246 30416 100 100 100 (-100) (-100) 100 (-100) (-100) 100 100 (-100) (-100))
(.fork 0 3
(T 67354 (-18750))
(G (-22062) 85601 46751 (-100) 100 (-100) (-100) 100 (-100) 100 100 100 100 (-100) (-100)))))
(G (-24636) 85599 45453 (-100) 100 (-100) (-100) 100 (-100) 100 100 100 100 (-100) (-100))))))
theorem k1968 : Valid (split (split (split (split (split (split (split (split (split (split (split (split (split (root ![0,3,4,1,2] 0) 2 5) 0 5) 5 1) 1 4) 3 0) 0 4) 5 4) 2 4) 4 3) 2 3) 3 5) 1 0) 0 2) := sound (split (split (split (split (split (split (split (split (split (split (split (split (split (root ![0,3,4,1,2] 0) 2 5) 0 5) 5 1) 1 4) 3 0) 0 4) 5 4) 2 4) 4 3) 2 3) 3 5) 1 0) 0 2) w1967 (by decide +kernel)
def w1969 : Proof := (.fork 1 4
(.fork 4 5
(.fork 3 5
(G (-24914) 85169 46103 (-100) 100 (-100) (-100) 100 (-100) 100 100 100 100 (-100) (-100))
(.fork 0 3
(.fork 3 4
(G (-23879) 85516 46009 (-100) 100 (-100) (-100) 100 (-100) 100 100 100 100 (-100) (-100))
(.fork 1 3
(.fork 2 3
(T 67260 (-19271))
(G (-22037) 85491 46965 (-100) 100 (-100) (-100) 100 (-100) 100 100 100 100 (-100) (-100)))
(G (-23322) 85586 46164 (-100) 100 (-100) (-100) 100 (-100) 100 100 100 100 (-100) (-100))))
(G (-23787) 85362 46340 (-100) 100 (-100) (-100) 100 (-100) 100 100 100 100 (-100) (-100))))
(G (-23353) 87661 42074 100 100 100 100 100 100 (-100) 100 (-100) 100 (-100) (-100)))
(.fork 3 5
(G (-25215) 85102 46064 (-100) 100 (-100) (-100) 100 (-100) 100 100 100 100 (-100) (-100))
(.fork 0 1
(.fork 1 3
(.fork 0 3
(.fork 3 4
(G (-23726) 85571 45985 (-100) 100 (-100) (-100) 100 (-100) 100 100 100 100 (-100) (-100))
(.fork 1 2
(.fork 2 3
(T 66880 (-18229))
(G (-22004) 85438 47077 (-100) 100 (-100) (-100) 100 (-100) 100 100 100 100 (-100) (-100)))
(G (-44572) 84008 30918 100 100 100 (-100) (-100) 100 (-100) (-100) 100 100 (-100) (-100))))
(G (-24106) 85405 46096 (-100) 100 (-100) (-100) 100 (-100) 100 100 100 100 (-100) (-100)))
(G (-25052) 85361 45672 (-100) 100 (-100) (-100) 100 (-100) 100 100 100 100 (-100) (-100)))
(.fork 0 3
(.fork 1 3
(.fork 3 4
(G (-23236) 85538 46295 (-100) 100 (-100) (-100) 100 (-100) 100 100 100 100 (-100) (-100))
(.fork 2 3
(T 66880 (-18750))
(G (-21952) 85440 47097 (-100) 100 (-100) (-100) 100 (-100) 100 100 100 100 (-100) (-100))))
(G (-23621) 85372 46407 (-100) 100 (-100) (-100) 100 (-100) 100 100 100 100 (-100) (-100)))
(G (-23614) 85264 46609 (-100) 100 (-100) (-100) 100 (-100) 100 100 100 100 (-100) (-100))))))
theorem k1970 : Valid (split (split (split (split (split (split (split (split (split (split (split (split (split (split (root ![0,3,4,1,2] 0) 2 5) 0 5) 5 1) 1 4) 3 0) 0 4) 5 4) 2 4) 4 3) 2 3) 3 5) 1 0) 2 0) 0 4) := sound (split (split (split (split (split (split (split (split (split (split (split (split (split (split (root ![0,3,4,1,2] 0) 2 5) 0 5) 5 1) 1 4) 3 0) 0 4) 5 4) 2 4) 4 3) 2 3) 3 5) 1 0) 2 0) 0 4) w1969 (by decide +kernel)
def w1971 : Proof := (.fork 0 3
(.fork 3 5
(G (-24104) 84785 47229 (-100) 100 (-100) (-100) 100 (-100) 100 100 100 100 (-100) (-100))
(.fork 1 4
(.fork 3 4
(G (-22463) 84939 47758 (-100) 100 (-100) (-100) 100 (-100) 100 100 100 100 (-100) (-100))
(.fork 1 3
(.fork 0 3
(.fork 2 3
(T 65411 (-18750))
(G (-21358) 85278 47660 (-100) 100 (-100) (-100) 100 (-100) 100 100 100 100 (-100) (-100)))
(G (-21482) 85059 47995 (-100) 100 (-100) (-100) 100 (-100) 100 100 100 100 (-100) (-100)))
(G (-22470) 85052 47552 (-100) 100 (-100) (-100) 100 (-100) 100 100 100 100 (-100) (-100))))
(.fork 1 3
(.fork 3 4
(G (-22968) 85090 47246 (-100) 100 (-100) (-100) 100 (-100) 100 100 100 100 (-100) (-100))
(.fork 0 3
(.fork 1 2
(.fork 2 3
(T 65411 (-18229))
(G (-21412) 85275 47642 (-100) 100 (-100) (-100) 100 (-100) 100 100 100 100 (-100) (-100)))
(G (-44427) 83941 31306 100 100 100 (-100) (-100) 100 (-100) (-100) 100 100 (-100) (-100)))
(G (-21991) 85098 47693 (-100) 100 (-100) (-100) 100 (-100) 100 100 100 100 (-100) (-100))))
(G (-23940) 85049 46836 (-100) 100 (-100) (-100) 100 (-100) 100 100 100 100 (-100) (-100)))))
(G (-23002) 91042 34383 100 100 100 (-100) (-100) 100 100 (-100) (-100) (-100) 100 (-100)))
theorem k1972 : Valid (split (split (split (split (split (split (split (split (split (split (split (split (split (split (root ![0,3,4,1,2] 0) 2 5) 0 5) 5 1) 1 4) 3 0) 0 4) 5 4) 2 4) 4 3) 2 3) 3 5) 1 0) 2 0) 4 0) := sound (split (split (split (split (split (split (split (split (split (split (split (split (split (split (root ![0,3,4,1,2] 0) 2 5) 0 5) 5 1) 1 4) 3 0) 0 4) 5 4) 2 4) 4 3) 2 3) 3 5) 1 0) 2 0) 4 0) w1971 (by decide +kernel)
theorem k1973 : Valid (split (split (split (split (split (split (split (split (split (split (split (split (split (root ![0,3,4,1,2] 0) 2 5) 0 5) 5 1) 1 4) 3 0) 0 4) 5 4) 2 4) 4 3) 2 3) 3 5) 1 0) 2 0) := glue (split (split (split (split (split (split (split (split (split (split (split (split (split (root ![0,3,4,1,2] 0) 2 5) 0 5) 5 1) 1 4) 3 0) 0 4) 5 4) 2 4) 4 3) 2 3) 3 5) 1 0) 2 0) 0 4 k1970 k1972 (by decide +kernel)
theorem k1974 : Valid (split (split (split (split (split (split (split (split (split (split (split (split (root ![0,3,4,1,2] 0) 2 5) 0 5) 5 1) 1 4) 3 0) 0 4) 5 4) 2 4) 4 3) 2 3) 3 5) 1 0) := glue (split (split (split (split (split (split (split (split (split (split (split (split (root ![0,3,4,1,2] 0) 2 5) 0 5) 5 1) 1 4) 3 0) 0 4) 5 4) 2 4) 4 3) 2 3) 3 5) 1 0) 0 2 k1968 k1973 (by decide +kernel)
theorem k1975 : Valid (split (split (split (split (split (split (split (split (split (split (split (root ![0,3,4,1,2] 0) 2 5) 0 5) 5 1) 1 4) 3 0) 0 4) 5 4) 2 4) 4 3) 2 3) 3 5) := glue (split (split (split (split (split (split (split (split (split (split (split (root ![0,3,4,1,2] 0) 2 5) 0 5) 5 1) 1 4) 3 0) 0 4) 5 4) 2 4) 4 3) 2 3) 3 5) 0 1 k1966 k1974 (by decide +kernel)
def w1976 : Proof := (.fork 0 3
(G (-12246) 92587 35744 100 100 100 100 100 100 (-100) (-100) 100 100 (-100) (-100))
(.fork 0 1
(G (-45363) 84775 27485 100 100 100 (-100) (-100) 100 (-100) (-100) 100 100 (-100) (-100))
(.fork 0 2
(.fork 1 4
(G (-20987) 88185 42224 100 100 100 100 100 100 (-100) 100 (-100) 100 (-100) (-100))
(.fork 1 2
(G (-20651) 88244 42268 100 100 100 100 100 100 (-100) 100 (-100) 100 (-100) (-100))
(.fork 1 3
(G (-21273) 87791 42898 100 100 100 100 100 100 (-100) 100 (-100) 100 (-100) (-100))
(.fork 1 5
(G (-22535) 87808 42212 100 100 100 100 100 100 (-100) 100 (-100) 100 (-100) (-100))
(G (-24345) 85622 45565 (-100) 100 (-100) (-100) 100 (-100) 100 100 100 100 (-100) (-100))))))
(.fork 0 4
(.fork 1 4
(G (-21705) 87660 42949 100 100 100 100 100 100 (-100) 100 (-100) 100 (-100) (-100))
(.fork 1 3
(G (-21191) 87499 43531 100 100 100 100 100 100 (-100) 100 (-100) 100 (-100) (-100))
(.fork 0 1
(.fork 1 5
(G (-22893) 87535 42586 100 100 100 100 100 100 (-100) 100 (-100) 100 (-100) (-100))
(G (-24761) 85383 45788 (-100) 100 (-100) (-100) 100 (-100) 100 100 100 100 (-100) (-100)))
(G (-22680) 87382 43011 100 100 100 100 100 100 (-100) 100 (-100) 100 (-100) (-100)))))
(.fork 0 5
(.fork 1 3
(G (-20098) 87356 44329 100 100 100 100 100 100 (-100) 100 (-100) 100 (-100) (-100))
(.fork 1 4
(G (-21591) 87260 43812 100 100 100 100 100 100 (-100) 100 (-100) 100 (-100) (-100))
(.fork 1 5
(G (-21809) 87424 43376 100 100 100 100 100 100 (-100) 100 (-100) 100 (-100) (-100))
(G (-23645) 85064 46957 (-100) 100 (-100) (-100) 100 (-100) 100 100 100 100 (-100) (-100)))))
(G (-21400) 84454 49087 (-100) 100 (-100) (-100) 100 (-100) 100 100 100 100 (-100) (-100)))))))
theorem k1977 : Valid (split (split (split (split (split (split (split (split (split (split (split (root ![0,3,4,1,2] 0) 2 5) 0 5) 5 1) 1 4) 3 0) 0 4) 5 4) 2 4) 4 3) 2 3) 5 3) := sound (split (split (split (split (split (split (split (split (split (split (split (root ![0,3,4,1,2] 0) 2 5) 0 5) 5 1) 1 4) 3 0) 0 4) 5 4) 2 4) 4 3) 2 3) 5 3) w1976 (by decide +kernel)
theorem k1978 : Valid (split (split (split (split (split (split (split (split (split (split (root ![0,3,4,1,2] 0) 2 5) 0 5) 5 1) 1 4) 3 0) 0 4) 5 4) 2 4) 4 3) 2 3) := glue (split (split (split (split (split (split (split (split (split (split (root ![0,3,4,1,2] 0) 2 5) 0 5) 5 1) 1 4) 3 0) 0 4) 5 4) 2 4) 4 3) 2 3) 3 5 k1975 k1977 (by decide +kernel)
def w1979 : Proof := (.fork 0 2
(T 74042 (-18750))
(.fork 0 3
(.fork 4 5
(.fork 3 5
(G (-20415) 92845 31033 100 100 100 (-100) (-100) 100 100 (-100) (-100) (-100) 100 (-100))
(.fork 2 3
(.fork 1 3
(G 29484 94461 14415 (-100) 100 (-100) 100 (-100) (-100) 100 100 100 (-100) 100 (-100))
(.fork 0 1
(T 74656 (-18229))
(G (-23174) 86196 45091 (-100) 100 (-100) (-100) 100 (-100) 100 100 100 100 (-100) (-100))))
(G (-20654) 93070 30188 100 100 100 (-100) (-100) 100 100 (-100) (-100) (-100) 100 (-100))))
(.fork 1 4
(G (-2711) 86371 50326 100 100 100 100 100 100 100 (-100) (-100) (-100) 100 (-100))
(.fork 2 3
(.fork 1 3
(G (-47525) 86225 17509 100 (-100) (-100) (-100) 100 (-100) (-100) 100 (-100) 100 100 100)
(.fork 0 1
(T 76740 (-18229))
(G (-48140) 85876 17543 100 (-100) (-100) (-100) 100 (-100) (-100) 100 (-100) 100 100 100)))
(.fork 1 2
(G (-3622) 85948 50989 100 100 100 100 100 100 100 (-100) (-100) (-100) 100 (-100))
(.fork 0 1
(T 76740 (-16146))
(G (-3497) 86210 50553 100 100 100 100 100 100 100 (-100) (-100) (-100) 100 (-100)))))))
(.fork 0 1
(.fork 4 5
(G (-20922) 92566 31525 100 100 100 (-100) (-100) 100 100 (-100) (-100) (-100) 100 (-100))
(.fork 1 4
(G (-4565) 85527 51617 100 100 100 100 100 100 100 (-100) (-100) (-100) 100 (-100))
(.fork 1 2
(G (-4753) 85459 51712 100 100 100 100 100 100 100 (-100) (-100) (-100) 100 (-100))
(.fork 1 3
(G (-4650) 85721 51286 100 100 100 100 100 100 100 (-100) (-100) (-100) 100 (-100))
(T 77781 (-13021))))))
(G (-14083) 85962 49114 (-66) 100 (-66) (-66) 66 (-100) 100 (-100) (-100) 100 100 100))))
theorem k1980 : Valid (split (split (split (split (split (split (split (split (split (split (split (root ![0,3,4,1,2] 0) 2 5) 0 5) 5 1) 1 4) 3 0) 0 4) 5 4) 2 4) 4 3) 3 2) 1 2) := sound (split (split (split (split (split (split (split (split (split (split (split (root ![0,3,4,1,2] 0) 2 5) 0 5) 5 1) 1 4) 3 0) 0 4) 5 4) 2 4) 4 3) 3 2) 1 2) w1979 (by decide +kernel)
def w1981 : Proof := (.fork 0 4
(.fork 4 5
(.fork 3 5
(.fork 1 5
(T 77927 (-10417))
(.fork 1 3
(T 78635 (-13021))
(.fork 2 4
(.fork 1 4
(T 79771 (-11979))
(G (-45170) 83979 30120 100 100 100 (-100) (-100) 100 (-100) (-100) 100 100 (-100) (-100)))
(G (-44817) 84351 29602 100 100 100 (-100) (-100) 100 (-100) (-100) 100 100 (-100) (-100)))))
(.fork 2 3
(G 27483 95713 9147 (-100) 100 (-100) 100 (-100) (-100) 100 100 100 (-100) 100 (-100))
(.fork 1 5
(T 77688 (-16146))
(.fork 2 4
(.fork 1 4
(T 78823 (-15104))
(G (-44931) 84488 29035 100 100 100 (-100) (-100) 100 (-100) (-100) 100 100 (-100) (-100)))
(G (-44565) 84865 28495 100 100 100 (-100) (-100) 100 (-100) (-100) 100 100 (-100) (-100))))))
(.fork 2 4
(G (-3367) 92125 38752 100 100 100 100 100 100 100 (-100) (-100) (-100) (-100) 100)
(.fork 2 3
(G (-2101) 90561 42360 100 (-100) (-100) 100 (-100) (-100) 100 100 100 (-100) (-100) 100)
(.fork 2 5
(.fork 1 5
(T 79344 (-15625))
(G (-44939) 84499 28990 100 100 100 (-100) (-100) 100 (-100) (-100) 100 100 (-100) (-100)))
(G (-44575) 84874 28450 100 100 100 (-100) (-100) 100 (-100) (-100) 100 100 (-100) (-100))))))
(.fork 0 3
(.fork 3 5
(.fork 1 5
(T 77073 (-11458))
(G (-9375) 93846 33243 40 40 100 (-100) 100 (-100) 40 (-40) (-100) (-100) (-100) 100))
(.fork 2 3
(G (-5325) 95715 28465 (-30) (-30) 100 30 (-30) (-100) (-100) 100 (-100) 100 100 100)
(.fork 1 5
(T 76833 (-17188))
(G (-44669) 84999 27925 100 100 100 (-100) (-100) 100 (-100) (-100) 100 100 (-100) (-100)))))
(.fork 1 5
(G (-27891) 85851 43031 (-100) 100 (-100) (-100) 100 (-100) 100 100 100 100 (-100) (-100))
(G (-45186) 84268 29275 100 100 100 (-100) (-100) 100 (-100) (-100) 100 100 (-100) (-100)))))
theorem k1982 : Valid (split (split (split (split (split (split (split (split (split (split (split (split (split (root ![0,3,4,1,2] 0) 2 5) 0 5) 5 1) 1 4) 3 0) 0 4) 5 4) 2 4) 4 3) 3 2) 2 1) 0 1) 1 4) := sound (split (split (split (split (split (split (split (split (split (split (split (split (split (root ![0,3,4,1,2] 0) 2 5) 0 5) 5 1) 1 4) 3 0) 0 4) 5 4) 2 4) 4 3) 3 2) 2 1) 0 1) 1 4) w1981 (by decide +kernel)
def w1983 : Proof := (.fork 1 3
(.fork 0 3
(.fork 3 5
(G (-39383) 86156 32032 100 (-100) (-100) (-100) (-100) 100 (-100) (-100) 100 (-100) 100 (-100))
(.fork 2 3
(.fork 3 4
(G (-13816) 98097 (-13640) 100 (-100) (-100) 100 100 100 (-100) (-100) 100 (-100) (-100) 100)
(G 28784 95420 8158 (-100) 100 (-100) 100 (-100) (-100) 100 100 100 (-100) 100 (-100)))
(G (-15723) 97758 (-14005) 100 (-100) (-100) 100 100 100 (-100) (-100) 100 (-100) (-100) 100)))
(G (-19554) 91552 35155 100 (-100) (-100) 100 (-100) (-100) (-100) (-100) 100 (-100) 100 (-100)))
(G (-19894) 91515 35061 100 (-100) (-100) 100 (-100) (-100) (-100) (-100) 100 (-100) 100 (-100)))
theorem k1984 : Valid (split (split (split (split (split (split (split (split (split (split (split (split (split (root ![0,3,4,1,2] 0) 2 5) 0 5) 5 1) 1 4) 3 0) 0 4) 5 4) 2 4) 4 3) 3 2) 2 1) 0 1) 4 1) := sound (split (split (split (split (split (split (split (split (split (split (split (split (split (root ![0,3,4,1,2] 0) 2 5) 0 5) 5 1) 1 4) 3 0) 0 4) 5 4) 2 4) 4 3) 3 2) 2 1) 0 1) 4 1) w1983 (by decide +kernel)
theorem k1985 : Valid (split (split (split (split (split (split (split (split (split (split (split (split (root ![0,3,4,1,2] 0) 2 5) 0 5) 5 1) 1 4) 3 0) 0 4) 5 4) 2 4) 4 3) 3 2) 2 1) 0 1) := glue (split (split (split (split (split (split (split (split (split (split (split (split (root ![0,3,4,1,2] 0) 2 5) 0 5) 5 1) 1 4) 3 0) 0 4) 5 4) 2 4) 4 3) 3 2) 2 1) 0 1) 1 4 k1982 k1984 (by decide +kernel)
def w1986 : Proof := (.fork 0 3
(.fork 1 4
(.fork 4 5
(.fork 3 5
(.fork 0 2
(T 76552 (-11979))
(G (-25033) 85575 45279 (-100) 100 (-100) (-100) 100 (-100) 100 100 100 100 (-100) (-100)))
(.fork 2 3
(G 29029 94810 12977 (-100) 100 (-100) 100 (-100) (-100) 100 100 100 (-100) 100 (-100))
(.fork 0 2
(T 76740 (-16146))
(G 27672 95406 11488 (-100) 100 (-100) 100 (-100) (-100) 100 100 100 (-100) 100 (-100)))))
(.fork 2 4
(G (-3052) 86418 50226 100 100 100 100 100 100 100 (-100) (-100) (-100) 100 (-100))
(.fork 2 3
(G (-23705) 88434 40219 100 100 100 100 100 100 (-100) 100 (-100) 100 (-100) (-100))
(.fork 0 2
(T 78823 (-16146))
(G 26709 95850 9973 (-100) 100 (-100) 100 (-100) (-100) 100 100 100 (-100) 100 (-100))))))
(.fork 1 3
(.fork 3 5
(.fork 0 2
(T 75698 (-13021))
(G (-24446) 85719 45329 (-100) 100 (-100) (-100) 100 (-100) 100 100 100 100 (-100) (-100)))
(.fork 2 3
(G (-47745) 86078 17636 100 (-100) (-100) (-100) 100 (-100) (-100) 100 (-100) 100 100 100)
(.fork 0 2
(T 75885 (-17188))
(G 28165 95362 10621 (-100) 100 (-100) 100 (-100) (-100) 100 100 100 (-100) 100 (-100)))))
(.fork 0 2
(G (-28456) 84283 45680 (-100) 100 (-100) (-100) (-20) 20 100 100 100 100 (-20) (-20))
(G (-25360) 85600 45051 (-100) 100 (-100) (-100) 100 (-100) 100 100 100 100 (-100) (-100)))))
(.fork 0 2
(.fork 1 4
(.fork 4 5
(.fork 2 3
(G (-25405) 85457 45294 (-100) 100 (-100) (-100) 100 (-100) 100 100 100 100 (-100) (-100))
(T 76740 (-9896)))
(.fork 2 4
(G (-4956) 85569 51511 100 100 100 100 100 100 100 (-100) (-100) (-100) 100 (-100))
(.fork 2 3
(G (-4923) 85557 51534 100 100 100 100 100 100 100 (-100) (-100) (-100) 100 (-100))
(T 77969 (-13021)))))
(G (-28706) 83702 46583 (-100) 100 (-100) (-100) (-20) 20 100 100 100 100 (-20) (-20)))
(G (-28702) 81486 50360 (-100) 100 (-100) (-100) (-30) 30 100 100 100 100 (-30) (-30))))
theorem k1987 : Valid (split (split (split (split (split (split (split (split (split (split (split (split (root ![0,3,4,1,2] 0) 2 5) 0 5) 5 1) 1 4) 3 0) 0 4) 5 4) 2 4) 4 3) 3 2) 2 1) 1 0) := sound (split (split (split (split (split (split (split (split (split (split (split (split (root ![0,3,4,1,2] 0) 2 5) 0 5) 5 1) 1 4) 3 0) 0 4) 5 4) 2 4) 4 3) 3 2) 2 1) 1 0) w1986 (by decide +kernel)
theorem k1988 : Valid (split (split (split (split (split (split (split (split (split (split (split (root ![0,3,4,1,2] 0) 2 5) 0 5) 5 1) 1 4) 3 0) 0 4) 5 4) 2 4) 4 3) 3 2) 2 1) := glue (split (split (split (split (split (split (split (split (split (split (split (root ![0,3,4,1,2] 0) 2 5) 0 5) 5 1) 1 4) 3 0) 0 4) 5 4) 2 4) 4 3) 3 2) 2 1) 0 1 k1985 k1987 (by decide +kernel)
theorem k1989 : Valid (split (split (split (split (split (split (split (split (split (split (root ![0,3,4,1,2] 0) 2 5) 0 5) 5 1) 1 4) 3 0) 0 4) 5 4) 2 4) 4 3) 3 2) := glue (split (split (split (split (split (split (split (split (split (split (root ![0,3,4,1,2] 0) 2 5) 0 5) 5 1) 1 4) 3 0) 0 4) 5 4) 2 4) 4 3) 3 2) 1 2 k1980 k1988 (by decide +kernel)
theorem k1990 : Valid (split (split (split (split (split (split (split (split (split (root ![0,3,4,1,2] 0) 2 5) 0 5) 5 1) 1 4) 3 0) 0 4) 5 4) 2 4) 4 3) := glue (split (split (split (split (split (split (split (split (split (root ![0,3,4,1,2] 0) 2 5) 0 5) 5 1) 1 4) 3 0) 0 4) 5 4) 2 4) 4 3) 2 3 k1978 k1989 (by decide +kernel)
theorem k1991 : Valid (split (split (split (split (split (split (split (split (root ![0,3,4,1,2] 0) 2 5) 0 5) 5 1) 1 4) 3 0) 0 4) 5 4) 2 4) := glue (split (split (split (split (split (split (split (split (root ![0,3,4,1,2] 0) 2 5) 0 5) 5 1) 1 4) 3 0) 0 4) 5 4) 2 4) 3 4 k1964 k1990 (by decide +kernel)
def w1992 : Proof := (G (-20707) 86486 45731 (-100) 100 (-100) (-100) 100 (-100) 100 100 100 100 (-100) (-100))
theorem k1993 : Valid (split (split (split (split (split (split (split (split (split (split (split (root ![0,3,4,1,2] 0) 2 5) 0 5) 5 1) 1 4) 3 0) 0 4) 5 4) 4 2) 1 2) 2 3) 3 4) := sound (split (split (split (split (split (split (split (split (split (split (split (root ![0,3,4,1,2] 0) 2 5) 0 5) 5 1) 1 4) 3 0) 0 4) 5 4) 4 2) 1 2) 2 3) 3 4) w1992 (by decide +kernel)
def w1994 : Proof := (.fork 0 2
(T 64188 (-27083))
(.fork 0 1
(T 66271 (-20833))
(.fork 0 4
(.fork 4 5
(.fork 3 5
(G (-24427) 95842 14753 100 (-100) (-100) (-100) 100 (-100) 100 100 100 (-100) (-100) 100)
(.fork 1 3
(.fork 2 3
(.fork 0 3
(T 65083 (-20313))
(G (-20835) 85516 47465 (-100) 100 (-100) (-100) 100 (-100) 100 100 100 100 (-100) (-100)))
(G (-24557) 96893 2960 (-100) 100 (-100) 100 (-100) (-100) (-100) (-100) 100 (-100) (-100) 100))
(G (-30730) 94385 12128 (-100) 100 (-100) 100 (-100) (-100) 100 (-100) (-100) (-100) (-100) 100)))
(.fork 1 4
(G (-46439) 86421 19363 100 (-100) (-100) (-100) 100 (-100) (-100) 100 (-100) 100 100 100)
(.fork 1 3
(G 32134 93313 16127 (-100) 100 (-100) 100 (-100) (-100) 100 100 100 (-100) 100 (-100))
(G (-16944) 94475 28060 100 100 100 (-100) (-100) 100 100 (-100) (-100) (-100) 100 (-100)))))
(.fork 0 3
(.fork 3 5
(G (-24785) 95678 15211 100 (-100) (-100) (-100) 100 (-100) 100 100 100 (-100) (-100) 100)
(.fork 1 3
(.fork 2 3
(.fork 0 3
(.fork 3 4
(G (-20316) 85366 47958 (-100) 100 (-100) (-100) 100 (-100) 100 100 100 100 (-100) (-100))
(T 63802 (-20313)))
(G (-20446) 85142 48298 (-100) 100 (-100) (-100) 100 (-100) 100 100 100 100 (-100) (-100)))
(G (-24479) 96917 2810 (-100) 100 (-100) 100 (-100) (-100) (-100) (-100) 100 (-100) (-100) 100))
(G (-23487) 95991 15300 100 (-100) (-100) (-100) 100 (-100) 100 100 100 (-100) (-100) 100)))
(G (-26318) 95812 11290 100 100 100 100 (-100) (-100) 100 (-100) (-100) (-100) 100 (-100))))))
theorem k1995 : Valid (split (split (split (split (split (split (split (split (split (split (split (split (root ![0,3,4,1,2] 0) 2 5) 0 5) 5 1) 1 4) 3 0) 0 4) 5 4) 4 2) 1 2) 2 3) 4 3) 3 5) := sound (split (split (split (split (split (split (split (split (split (split (split (split (root ![0,3,4,1,2] 0) 2 5) 0 5) 5 1) 1 4) 3 0) 0 4) 5 4) 4 2) 1 2) 2 3) 4 3) 3 5) w1994 (by decide +kernel)
def w1996 : Proof := (.fork 0 3
(G 33751 91629 21563 (-100) (-100) 100 100 100 100 100 (-100) (-100) (-100) (-100) 100)
(.fork 0 2
(.fork 1 3
(G 13978 94995 27938 (-100) 100 (-100) (-100) (-100) 100 100 100 100 (-100) 100 (-100))
(T 62479 (-31250)))
(.fork 0 1
(.fork 1 3
(.fork 0 4
(G 10364 95172 28893 (-100) 100 (-100) (-100) (-100) 100 100 100 100 (-100) 100 (-100))
(G (-9387) 84510 52631 (-100) (-100) 100 (-100) (-100) 100 100 100 100 100 (-100) (-100)))
(T 64563 (-25000)))
(.fork 0 4
(.fork 1 4
(G (-46690) 86278 19395 100 (-100) (-100) (-100) 100 (-100) (-100) 100 (-100) 100 100 100)
(.fork 1 3
(G (-47319) 85807 19950 100 (-100) (-100) (-100) 100 (-100) (-100) 100 (-100) 100 100 100)
(.fork 1 5
(G 32833 93026 16378 (-100) 100 (-100) 100 (-100) (-100) 100 100 100 (-100) 100 (-100))
(G (-16881) 94498 28021 100 100 100 (-100) (-100) 100 100 (-100) (-100) (-100) 100 (-100)))))
(.fork 0 5
(.fork 1 3
(G (-48086) 85161 20865 100 (-100) (-100) (-100) 100 (-100) (-100) 100 (-100) 100 100 100)
(.fork 1 5
(G 33303 92612 17718 (-100) 100 (-100) 100 (-100) (-100) 100 100 100 (-100) 100 (-100))
(G (-22438) 96276 15081 100 (-100) (-100) (-100) 100 (-100) 100 100 100 (-100) (-100) 100)))
(G (-8894) 88629 45451 100 100 100 100 100 100 (-100) (-100) 100 (-100) 100 (-100)))))))
theorem k1997 : Valid (split (split (split (split (split (split (split (split (split (split (split (split (root ![0,3,4,1,2] 0) 2 5) 0 5) 5 1) 1 4) 3 0) 0 4) 5 4) 4 2) 1 2) 2 3) 4 3) 5 3) := sound (split (split (split (split (split (split (split (split (split (split (split (split (root ![0,3,4,1,2] 0) 2 5) 0 5) 5 1) 1 4) 3 0) 0 4) 5 4) 4 2) 1 2) 2 3) 4 3) 5 3) w1996 (by decide +kernel)
theorem k1998 : Valid (split (split (split (split (split (split (split (split (split (split (split (root ![0,3,4,1,2] 0) 2 5) 0 5) 5 1) 1 4) 3 0) 0 4) 5 4) 4 2) 1 2) 2 3) 4 3) := glue (split (split (split (split (split (split (split (split (split (split (split (root ![0,3,4,1,2] 0) 2 5) 0 5) 5 1) 1 4) 3 0) 0 4) 5 4) 4 2) 1 2) 2 3) 4 3) 3 5 k1995 k1997 (by decide +kernel)
theorem k1999 : Valid (split (split (split (split (split (split (split (split (split (split (root ![0,3,4,1,2] 0) 2 5) 0 5) 5 1) 1 4) 3 0) 0 4) 5 4) 4 2) 1 2) 2 3) := glue (split (split (split (split (split (split (split (split (split (split (root ![0,3,4,1,2] 0) 2 5) 0 5) 5 1) 1 4) 3 0) 0 4) 5 4) 4 2) 1 2) 2 3) 3 4 k1993 k1998 (by decide +kernel)
def w2000 : Proof := (G (-11641) 96616 23016 100 100 100 (-100) (-100) 100 100 (-100) (-100) (-100) 100 (-100))
theorem k2001 : Valid (split (split (split (split (split (split (split (split (split (split (root ![0,3,4,1,2] 0) 2 5) 0 5) 5 1) 1 4) 3 0) 0 4) 5 4) 4 2) 1 2) 3 2) := sound (split (split (split (split (split (split (split (split (split (split (root ![0,3,4,1,2] 0) 2 5) 0 5) 5 1) 1 4) 3 0) 0 4) 5 4) 4 2) 1 2) 3 2) w2000 (by decide +kernel)
theorem k2002 : Valid (split (split (split (split (split (split (split (split (split (root ![0,3,4,1,2] 0) 2 5) 0 5) 5 1) 1 4) 3 0) 0 4) 5 4) 4 2) 1 2) := glue (split (split (split (split (split (split (split (split (split (root ![0,3,4,1,2] 0) 2 5) 0 5) 5 1) 1 4) 3 0) 0 4) 5 4) 4 2) 1 2) 2 3 k1999 k2001 (by decide +kernel)
def w2003 : Proof := (.fork 0 2
(T 73667 (-18750))
(.fork 0 4
(T 71958 (-16667))
(.fork 0 3
(.fork 3 5
(G (-18820) 93516 30009 100 100 100 (-100) (-100) 100 100 (-100) (-100) (-100) 100 (-100))
(.fork 3 4
(G (-19048) 93738 29162 100 100 100 (-100) (-100) 100 100 (-100) (-100) (-100) 100 (-100))
(.fork 1 3
(G (-21096) 86384 45746 (-100) 100 (-100) (-100) 100 (-100) 100 100 100 100 (-100) (-100))
(.fork 0 1
(T 72760 (-18229))
(G (-22304) 86195 45530 (-100) 100 (-100) (-100) 100 (-100) 100 100 100 100 (-100) (-100))))))
(G (-20121) 92734 31553 100 100 100 (-100) (-100) 100 100 (-100) (-100) (-100) 100 (-100)))))
theorem k2004 : Valid (split (split (split (split (split (split (split (split (split (split (split (root ![0,3,4,1,2] 0) 2 5) 0 5) 5 1) 1 4) 3 0) 0 4) 5 4) 4 2) 2 1) 3 4) 1 4) := sound (split (split (split (split (split (split (split (split (split (split (split (root ![0,3,4,1,2] 0) 2 5) 0 5) 5 1) 1 4) 3 0) 0 4) 5 4) 4 2) 2 1) 3 4) 1 4) w2003 (by decide +kernel)
def w2005 : Proof := (.fork 0 1
(.fork 1 3
(.fork 2 5
(.fork 0 3
(.fork 3 5
(G (-19552) 97997 (-3790) 100 (-100) (-100) (-100) 100 (-100) (-100) (-100) 100 (-100) (-100) 100)
(.fork 3 4
(G (-14230) 97853 (-14910) 100 (-100) (-100) 100 100 100 (-100) (-100) 100 (-100) (-100) 100)
(.fork 2 3
(.fork 1 3
(T 70865 (-25521))
(G (-9745) 98479 (-14385) 100 (-100) (-100) 100 100 100 (-100) (-100) 100 (-100) (-100) 100))
(G (-11565) 98199 (-14943) 100 (-100) (-100) 100 100 100 (-100) (-100) 100 (-100) (-100) 100))))
(G (-18910) 91345 36035 100 (-100) (-100) 100 (-100) (-100) (-100) (-100) 100 (-100) 100 (-100)))
(G (-14393) 94342 29872 100 40 40 40 40 100 (-100) (-100) 100 100 (-100) (-100)))
(G (-18951) 91516 35577 100 (-100) (-100) 100 (-100) (-100) (-100) (-100) 100 (-100) 100 (-100)))
(.fork 0 2
(.fork 2 5
(.fork 1 3
(T 73000 (-15625))
(G (-38528) 86510 32119 100 (-100) (-100) (-100) (-100) 100 (-100) (-100) 100 (-100) 100 (-100)))
(.fork 1 3
(T 73000 (-19792))
(G (-37043) 87803 30305 100 (-100) (-100) (-100) (-100) 100 (-100) (-100) 100 (-100) 100 (-100))))
(.fork 0 3
(.fork 1 3
(.fork 3 5
(.fork 0 4
(T 73615 (-13021))
(G (-23553) 85628 45969 (-100) 100 (-100) (-100) 100 (-100) 100 100 100 100 (-100) (-100)))
(.fork 3 4
(.fork 0 4
(T 73802 (-17188))
(G (-22851) 86206 45237 (-100) 100 (-100) (-100) 100 (-100) 100 100 100 100 (-100) (-100)))
(G (-21654) 86399 45456 (-100) 100 (-100) (-100) 100 (-100) 100 100 100 100 (-100) (-100))))
(.fork 0 4
(G (-39047) 86191 32350 100 (-100) (-100) (-100) (-100) 100 (-100) (-100) 100 (-100) 100 (-100))
(G (-24484) 85510 45701 (-100) 100 (-100) (-100) 100 (-100) 100 100 100 100 (-100) (-100))))
(G (-19742) 92808 31575 100 100 100 (-100) (-100) 100 100 (-100) (-100) (-100) 100 (-100)))))
theorem k2006 : Valid (split (split (split (split (split (split (split (split (split (split (split (root ![0,3,4,1,2] 0) 2 5) 0 5) 5 1) 1 4) 3 0) 0 4) 5 4) 4 2) 2 1) 3 4) 4 1) := sound (split (split (split (split (split (split (split (split (split (split (split (root ![0,3,4,1,2] 0) 2 5) 0 5) 5 1) 1 4) 3 0) 0 4) 5 4) 4 2) 2 1) 3 4) 4 1) w2005 (by decide +kernel)
theorem k2007 : Valid (split (split (split (split (split (split (split (split (split (split (root ![0,3,4,1,2] 0) 2 5) 0 5) 5 1) 1 4) 3 0) 0 4) 5 4) 4 2) 2 1) 3 4) := glue (split (split (split (split (split (split (split (split (split (split (root ![0,3,4,1,2] 0) 2 5) 0 5) 5 1) 1 4) 3 0) 0 4) 5 4) 4 2) 2 1) 3 4) 1 4 k2004 k2006 (by decide +kernel)
def w2008 : Proof := (.fork 1 4
(.fork 2 5
(.fork 0 4
(.fork 4 5
(G (-37141) 86612 33449 100 (-100) (-100) (-100) (-100) 100 (-100) (-100) 100 (-100) 100 (-100))
(.fork 2 4
(.fork 1 4
(T 68969 (-25521))
(G (-8470) 98630 (-14155) 100 (-100) (-100) 100 100 100 (-100) (-100) 100 (-100) (-100) 100))
(G (-10354) 98361 (-14759) 100 (-100) (-100) 100 100 100 (-100) (-100) 100 (-100) (-100) 100)))
(G (-17859) 91215 36891 100 (-100) (-100) 100 (-100) (-100) (-100) (-100) 100 (-100) 100 (-100)))
(G (-13129) 94133 31090 100 40 40 40 40 100 (-100) (-100) 100 100 (-100) (-100)))
(G (-17943) 91404 36377 100 (-100) (-100) 100 (-100) (-100) (-100) (-100) 100 (-100) 100 (-100)))
theorem k2009 : Valid (split (split (split (split (split (split (split (split (split (split (split (split (root ![0,3,4,1,2] 0) 2 5) 0 5) 5 1) 1 4) 3 0) 0 4) 5 4) 4 2) 2 1) 4 3) 3 5) 0 1) := sound (split (split (split (split (split (split (split (split (split (split (split (split (root ![0,3,4,1,2] 0) 2 5) 0 5) 5 1) 1 4) 3 0) 0 4) 5 4) 4 2) 2 1) 4 3) 3 5) 0 1) w2008 (by decide +kernel)
def w2010 : Proof := (.fork 2 5
(.fork 1 4
(T 69208 (-17708))
(G (-38030) 86384 33039 100 (-100) (-100) (-100) (-100) 100 (-100) (-100) 100 (-100) 100 (-100)))
(.fork 1 4
(T 69208 (-21875))
(G (-36479) 87739 31163 100 (-100) (-100) (-100) (-100) 100 (-100) (-100) 100 (-100) 100 (-100))))
theorem k2011 : Valid (split (split (split (split (split (split (split (split (split (split (split (split (split (root ![0,3,4,1,2] 0) 2 5) 0 5) 5 1) 1 4) 3 0) 0 4) 5 4) 4 2) 2 1) 4 3) 3 5) 1 0) 0 2) := sound (split (split (split (split (split (split (split (split (split (split (split (split (split (root ![0,3,4,1,2] 0) 2 5) 0 5) 5 1) 1 4) 3 0) 0 4) 5 4) 4 2) 2 1) 4 3) 3 5) 1 0) 0 2) w2010 (by decide +kernel)
def w2012 : Proof := (.fork 0 4
(.fork 1 4
(.fork 4 5
(.fork 3 5
(G (-23455) 85394 46450 (-100) 100 (-100) (-100) 100 (-100) 100 100 100 100 (-100) (-100))
(.fork 2 3
(.fork 0 3
(T 67073 (-19271))
(G (-21818) 85649 46779 (-100) 100 (-100) (-100) 100 (-100) 100 100 100 100 (-100) (-100)))
(G (-22185) 85648 46608 (-100) 100 (-100) (-100) 100 (-100) 100 100 100 100 (-100) (-100))))
(.fork 2 4
(G (-47020) 86236 18775 100 (-100) (-100) (-100) 100 (-100) (-100) 100 (-100) 100 100 100)
(.fork 2 3
(G 31352 93901 14128 (-100) 100 (-100) 100 (-100) (-100) 100 100 100 (-100) 100 (-100))
(G (-21427) 85899 46501 (-100) 100 (-100) (-100) 100 (-100) 100 100 100 100 (-100) (-100)))))
(.fork 3 5
(G (-24396) 85272 46190 (-100) 100 (-100) (-100) 100 (-100) 100 100 100 100 (-100) (-100))
(.fork 1 3
(.fork 2 3
(.fork 0 1
(G (-44137) 84386 30511 100 100 100 (-100) (-100) 100 (-100) (-100) 100 100 (-100) (-100))
(.fork 0 3
(T 66313 (-18750))
(G (-21597) 85548 47065 (-100) 100 (-100) (-100) 100 (-100) 100 100 100 100 (-100) (-100))))
(G (-22413) 85588 46608 (-100) 100 (-100) (-100) 100 (-100) 100 100 100 100 (-100) (-100)))
(G (-23745) 85505 46098 (-100) 100 (-100) (-100) 100 (-100) 100 100 100 100 (-100) (-100)))))
(.fork 0 3
(.fork 3 5
(G (-27922) 94888 14720 100 (-100) (-100) (-100) 100 (-100) 100 100 100 (-100) (-100) 100)
(.fork 1 3
(.fork 2 3
(.fork 0 3
(.fork 1 4
(.fork 3 4
(G (-21046) 85313 47736 (-100) 100 (-100) (-100) 100 (-100) 100 100 100 100 (-100) (-100))
(T 64844 (-18750)))
(G (-44127) 84149 31173 100 100 100 (-100) (-100) 100 (-100) (-100) 100 100 (-100) (-100)))
(G (-21629) 85137 47790 (-100) 100 (-100) (-100) 100 (-100) 100 100 100 100 (-100) (-100)))
(G (-21901) 85206 47542 (-100) 100 (-100) (-100) 100 (-100) 100 100 100 100 (-100) (-100)))
(G (-23245) 85129 47040 (-100) 100 (-100) (-100) 100 (-100) 100 100 100 100 (-100) (-100))))
(G (-20674) 92133 32925 100 100 100 (-100) (-100) 100 100 (-100) (-100) (-100) 100 (-100))))
theorem k2013 : Valid (split (split (split (split (split (split (split (split (split (split (split (split (split (root ![0,3,4,1,2] 0) 2 5) 0 5) 5 1) 1 4) 3 0) 0 4) 5 4) 4 2) 2 1) 4 3) 3 5) 1 0) 2 0) := sound (split (split (split (split (split (split (split (split (split (split (split (split (split (root ![0,3,4,1,2] 0) 2 5) 0 5) 5 1) 1 4) 3 0) 0 4) 5 4) 4 2) 2 1) 4 3) 3 5) 1 0) 2 0) w2012 (by decide +kernel)
theorem k2014 : Valid (split (split (split (split (split (split (split (split (split (split (split (split (root ![0,3,4,1,2] 0) 2 5) 0 5) 5 1) 1 4) 3 0) 0 4) 5 4) 4 2) 2 1) 4 3) 3 5) 1 0) := glue (split (split (split (split (split (split (split (split (split (split (split (split (root ![0,3,4,1,2] 0) 2 5) 0 5) 5 1) 1 4) 3 0) 0 4) 5 4) 4 2) 2 1) 4 3) 3 5) 1 0) 0 2 k2011 k2013 (by decide +kernel)
theorem k2015 : Valid (split (split (split (split (split (split (split (split (split (split (split (root ![0,3,4,1,2] 0) 2 5) 0 5) 5 1) 1 4) 3 0) 0 4) 5 4) 4 2) 2 1) 4 3) 3 5) := glue (split (split (split (split (split (split (split (split (split (split (split (root ![0,3,4,1,2] 0) 2 5) 0 5) 5 1) 1 4) 3 0) 0 4) 5 4) 4 2) 2 1) 4 3) 3 5) 0 1 k2009 k2014 (by decide +kernel)
def w2016 : Proof := (.fork 0 3
(G (-10572) 93963 32546 100 50 50 50 50 100 (-100) (-100) 100 100 (-100) (-100))
(.fork 0 1
(G (-13442) 93623 32466 100 50 50 50 50 100 (-100) (-100) 100 100 (-100) (-100))
(.fork 0 2
(.fork 2 3
(.fork 1 4
(.fork 0 4
(G 9343 95460 28287 (-100) 100 (-100) (-100) (-100) 100 100 100 100 (-100) 100 (-100))
(G (-10595) 84615 52230 (-100) (-100) 100 (-100) (-100) 100 100 100 100 100 (-100) (-100)))
(G (-12884) 84196 52394 (-100) (-100) 100 (-100) (-100) 100 100 100 100 100 (-100) (-100)))
(.fork 1 4
(T 67500 (-23958))
(G (-36297) 87873 30997 100 (-100) (-100) (-100) (-100) 100 (-100) (-100) 100 (-100) 100 (-100))))
(.fork 0 4
(.fork 1 4
(.fork 2 4
(G (-47289) 86081 18809 100 (-100) (-100) (-100) 100 (-100) (-100) 100 (-100) 100 100 100)
(.fork 2 3
(G (-47919) 85611 19353 100 (-100) (-100) (-100) 100 (-100) (-100) 100 (-100) 100 100 100)
(.fork 2 5
(G 32079 93612 14412 (-100) 100 (-100) 100 (-100) (-100) 100 100 100 (-100) 100 (-100))
(G (-20710) 85785 47032 (-100) 100 (-100) (-100) 100 (-100) 100 100 100 100 (-100) (-100)))))
(.fork 1 3
(.fork 2 3
(G (-20016) 87838 43403 100 100 100 100 100 100 (-100) 100 (-100) 100 (-100) (-100))
(.fork 2 5
(G 32402 93529 14228 (-100) 100 (-100) 100 (-100) (-100) 100 100 100 (-100) 100 (-100))
(G (-21177) 85547 47258 (-100) 100 (-100) (-100) 100 (-100) 100 100 100 100 (-100) (-100))))
(.fork 1 5
(.fork 2 5
(G 31958 93858 13011 (-100) 100 (-100) 100 (-100) (-100) 100 100 100 (-100) 100 (-100))
(G (-22119) 85604 46720 (-100) 100 (-100) (-100) 100 (-100) 100 100 100 100 (-100) (-100)))
(G (-23453) 85525 46211 (-100) 100 (-100) (-100) 100 (-100) 100 100 100 100 (-100) (-100)))))
(.fork 0 5
(.fork 1 3
(.fork 2 3
(G (-19492) 87542 44232 100 100 100 100 100 100 (-100) 100 (-100) 100 (-100) (-100))
(.fork 2 5
(G 33049 92971 16253 (-100) 100 (-100) 100 (-100) (-100) 100 100 100 (-100) 100 (-100))
(G (-20652) 85150 48197 (-100) 100 (-100) (-100) 100 (-100) 100 100 100 100 (-100) (-100))))
(.fork 1 5
(.fork 2 5
(G 32631 93326 15019 (-100) 100 (-100) 100 (-100) (-100) 100 100 100 (-100) 100 (-100))
(G (-21603) 85217 47659 (-100) 100 (-100) (-100) 100 (-100) 100 100 100 100 (-100) (-100)))
(G (-22950) 85143 47159 (-100) 100 (-100) (-100) 100 (-100) 100 100 100 100 (-100) (-100))))
(G (-21200) 84562 48988 (-100) 100 (-100) (-100) 100 (-100) 100 100 100 100 (-100) (-100)))))))
theorem k2017 : Valid (split (split (split (split (split (split (split (split (split (split (split (root ![0,3,4,1,2] 0) 2 5) 0 5) 5 1) 1 4) 3 0) 0 4) 5 4) 4 2) 2 1) 4 3) 5 3) := sound (split (split (split (split (split (split (split (split (split (split (split (root ![0,3,4,1,2] 0) 2 5) 0 5) 5 1) 1 4) 3 0) 0 4) 5 4) 4 2) 2 1) 4 3) 5 3) w2016 (by decide +kernel)
theorem k2018 : Valid (split (split (split (split (split (split (split (split (split (split (root ![0,3,4,1,2] 0) 2 5) 0 5) 5 1) 1 4) 3 0) 0 4) 5 4) 4 2) 2 1) 4 3) := glue (split (split (split (split (split (split (split (split (split (split (root ![0,3,4,1,2] 0) 2 5) 0 5) 5 1) 1 4) 3 0) 0 4) 5 4) 4 2) 2 1) 4 3) 3 5 k2015 k2017 (by decide +kernel)
theorem k2019 : Valid (split (split (split (split (split (split (split (split (split (root ![0,3,4,1,2] 0) 2 5) 0 5) 5 1) 1 4) 3 0) 0 4) 5 4) 4 2) 2 1) := glue (split (split (split (split (split (split (split (split (split (root ![0,3,4,1,2] 0) 2 5) 0 5) 5 1) 1 4) 3 0) 0 4) 5 4) 4 2) 2 1) 3 4 k2007 k2018 (by decide +kernel)
theorem k2020 : Valid (split (split (split (split (split (split (split (split (root ![0,3,4,1,2] 0) 2 5) 0 5) 5 1) 1 4) 3 0) 0 4) 5 4) 4 2) := glue (split (split (split (split (split (split (split (split (root ![0,3,4,1,2] 0) 2 5) 0 5) 5 1) 1 4) 3 0) 0 4) 5 4) 4 2) 1 2 k2002 k2019 (by decide +kernel)
theorem k2021 : Valid (split (split (split (split (split (split (split (root ![0,3,4,1,2] 0) 2 5) 0 5) 5 1) 1 4) 3 0) 0 4) 5 4) := glue (split (split (split (split (split (split (split (root ![0,3,4,1,2] 0) 2 5) 0 5) 5 1) 1 4) 3 0) 0 4) 5 4) 2 4 k1991 k2020 (by decide +kernel)
theorem k2022 : Valid (split (split (split (split (split (split (root ![0,3,4,1,2] 0) 2 5) 0 5) 5 1) 1 4) 3 0) 0 4) := glue (split (split (split (split (split (split (root ![0,3,4,1,2] 0) 2 5) 0 5) 5 1) 1 4) 3 0) 0 4) 4 5 k1944 k2021 (by decide +kernel)
def w2023 : Proof := (.fork 1 2
(.fork 3 5
(G (-11143) 97661 18389 (-100) (-100) 100 100 100 100 (-100) 100 (-100) 100 (-100) (-100))
(.fork 2 3
(.fork 3 4
(.fork 2 4
(.fork 1 4
(.fork 4 5
(G (-9474) 83172 54705 (-100) (-100) 100 (-100) (-100) 100 100 100 100 100 (-100) (-100))
(G (-18453) 84035 50967 (-100) 100 (-100) (-100) 100 (-100) 100 100 100 100 (-100) (-100)))
(G (-9118) 84138 53269 (-100) (-100) 100 (-100) (-100) 100 100 100 100 100 (-100) (-100)))
(G (-5578) 84979 52416 (-100) (-100) 100 (-100) (-100) 100 100 100 100 100 (-100) (-100)))
(G (-29118) 88975 35151 100 (-100) (-100) (-60) (-100) 60 (-100) (-100) 100 100 86 86))
(G (-8216) 98016 18040 (-100) (-100) 100 100 100 100 (-100) 100 (-100) 100 (-100) (-100))))
(.fork 3 5
(G (-15981) 95920 23322 (-60) (-60) 100 100 100 100 (-100) 100 (-100) 60 (-60) (-100))
(.fork 3 4
(.fork 1 4
(.fork 2 4
(.fork 4 5
(G (-12108) 82961 54506 (-100) (-100) 100 (-100) (-100) 100 100 100 100 100 (-100) (-100))
(.fork 0 4
(.fork 3 4
(G (-19864) 92217 33188 100 100 100 (-100) (-100) 100 100 (-100) (-100) (-100) 100 (-100))
(.fork 1 3
(G (-19396) 84214 50316 (-100) 100 (-100) (-100) 100 (-100) 100 100 100 100 (-100) (-100))
(G (-21614) 84289 49276 (-100) 100 (-100) (-100) 100 (-100) 100 100 100 100 (-100) (-100))))
(.fork 0 3
(.fork 1 3
(G (-19314) 84277 50243 (-100) 100 (-100) (-100) 100 (-100) 100 100 100 100 (-100) (-100))
(G (-40021) 85939 31823 100 (-100) (-100) (-100) (-100) 100 (-100) (-100) 100 (-100) 100 (-100)))
(G (-27244) 94961 15496 100 (-100) (-100) (-100) 100 (-100) 100 100 100 (-100) (-100) 100))))
(G (-11716) 83919 53107 (-100) (-100) 100 (-100) (-100) 100 100 100 100 100 (-100) (-100)))
(G (-41404) 85987 29867 100 (-100) (-100) (-100) (-100) 100 (-100) (-100) 100 100 100 100))
(G (-39029) 86983 30177 100 (-100) (-100) (-100) (-100) 100 (-100) (-100) 100 100 100 100))))
theorem k2024 : Valid (split (split (split (split (split (split (split (root ![0,3,4,1,2] 0) 2 5) 0 5) 5 1) 1 4) 3 0) 4 0) 0 1) := sound (split (split (split (split (split (split (split (root ![0,3,4,1,2] 0) 2 5) 0 5) 5 1) 1 4) 3 0) 4 0) 0 1) w2023 (by decide +kernel)
def w2025 : Proof := (.fork 0 2
(.fork 3 5
(G (-8383) 97869 18745 (-100) (-100) 100 100 100 100 (-100) 100 (-100) 100 (-100) (-100))
(.fork 2 3
(.fork 0 3
(.fork 3 4
(.fork 2 4
(.fork 4 5
(G (-6402) 83465 54705 (-100) (-100) 100 (-100) (-100) 100 100 100 100 100 (-100) (-100))
(G (-16018) 83996 51846 (-100) 100 (-100) (-100) 100 (-100) 100 100 100 100 (-100) (-100)))
(G (-3433) 84582 53237 (-100) (-100) 100 (-100) (-100) 100 100 100 100 100 (-100) (-100)))
(G (-42685) 87382 23290 100 100 100 (-100) (-100) 100 (-100) (-100) 100 100 (-100) (-100)))
(G (-5777) 97775 20164 (-100) (-100) 100 100 100 100 (-100) 100 (-100) 100 (-100) (-100)))
(G (-5310) 98143 18432 (-100) (-100) 100 100 100 100 (-100) 100 (-100) 100 (-100) (-100))))
(.fork 0 3
(.fork 3 5
(G (-10956) 95900 26138 (-100) (-100) 100 60 60 100 (-100) 100 (-100) 60 (-60) (-100))
(.fork 2 3
(.fork 3 4
(.fork 4 5
(G (-43913) 85419 27842 100 100 100 (-100) (-100) 100 (-100) (-100) 100 100 (-100) (-100))
(G (-14421) 83456 53171 (-100) 100 (-100) (-100) 100 (-100) 100 100 100 100 (-100) (-100)))
(G (-44120) 86268 24724 100 100 100 (-100) (-100) 100 (-100) (-100) 100 100 (-100) (-100)))
(G (-7305) 85107 51994 (-100) (-100) 100 (-100) (-100) 100 100 (-100) (-100) (-100) 100 (-100))))
(G (-13105) 77094 62328 (-80) 100 (-80) (-80) 80 (-100) 100 100 100 100 (-100) (-100))))
theorem k2026 : Valid (split (split (split (split (split (split (split (root ![0,3,4,1,2] 0) 2 5) 0 5) 5 1) 1 4) 3 0) 4 0) 1 0) := sound (split (split (split (split (split (split (split (root ![0,3,4,1,2] 0) 2 5) 0 5) 5 1) 1 4) 3 0) 4 0) 1 0) w2025 (by decide +kernel)
theorem k2027 : Valid (split (split (split (split (split (split (root ![0,3,4,1,2] 0) 2 5) 0 5) 5 1) 1 4) 3 0) 4 0) := glue (split (split (split (split (split (split (root ![0,3,4,1,2] 0) 2 5) 0 5) 5 1) 1 4) 3 0) 4 0) 0 1 k2024 k2026 (by decide +kernel)
theorem k2028 : Valid (split (split (split (split (split (root ![0,3,4,1,2] 0) 2 5) 0 5) 5 1) 1 4) 3 0) := glue (split (split (split (split (split (root ![0,3,4,1,2] 0) 2 5) 0 5) 5 1) 1 4) 3 0) 0 4 k2022 k2027 (by decide +kernel)
theorem k2029 : Valid (split (split (split (split (root ![0,3,4,1,2] 0) 2 5) 0 5) 5 1) 1 4) := glue (split (split (split (split (root ![0,3,4,1,2] 0) 2 5) 0 5) 5 1) 1 4) 0 3 k1939 k2028 (by decide +kernel)
def w2030 : Proof := (.fork 0 3
(.fork 1 3
(.fork 3 5
(G (-11698) 88003 46028 (-100) (-100) 100 (-100) (-100) 100 100 (-100) (-100) 100 100 100)
(.fork 2 3
(G (-5198) 95399 29529 100 100 100 100 100 100 (-100) (-100) 100 100 (-100) (-100))
(.fork 1 2
(.fork 2 4
(G (-15079) 91883 36472 100 (-100) (-100) 100 (-100) (-100) (-100) (-100) 100 100 100 100)
(.fork 0 2
(G 78 96897 24718 20 20 100 (-100) 100 (-100) 20 (-20) (-100) (-100) (-100) 100)
(G (-13497) 91853 37160 100 (-100) (-100) 100 (-100) (-100) (-100) (-100) 100 100 100 100)))
(G (-5996) 95029 30553 100 100 100 100 100 100 (-100) (-100) 100 100 (-100) (-100)))))
(.fork 1 2
(G (-11348) 88066 45996 (-100) (-100) 100 (-100) (-100) 100 100 (-100) (-100) 100 100 100)
(.fork 0 1
(G (-2199) 96837 24854 (-40) 40 (-100) 100 100 100 (-40) (-40) 100 100 (-100) (-100))
(G (-12405) 90598 40473 100 (-100) (-100) 100 (-100) (-100) (-100) (-100) 100 100 100 100))))
(.fork 1 2
(G (-9709) 85312 51260 (-100) (-100) 100 (-100) (-100) 100 100 (-100) (-100) 100 100 100)
(.fork 0 1
(.fork 1 3
(G (-42297) 88680 18622 100 100 100 (-100) (-100) 100 (-100) (-100) 100 100 (-100) (-100))
(G (-2752) 96818 24874 (-40) 40 (-100) 100 100 100 (-40) (-40) 100 100 (-100) (-100)))
(G (-34747) 90909 22981 100 (-100) (-100) (-100) (-100) 100 (-100) (-100) 100 (-100) 100 (-100)))))
theorem k2031 : Valid (split (split (split (split (root ![0,3,4,1,2] 0) 2 5) 0 5) 5 1) 4 1) := sound (split (split (split (split (root ![0,3,4,1,2] 0) 2 5) 0 5) 5 1) 4 1) w2030 (by decide +kernel)
theorem k2032 : Valid (split (split (split (root ![0,3,4,1,2] 0) 2 5) 0 5) 5 1) := glue (split (split (split (root ![0,3,4,1,2] 0) 2 5) 0 5) 5 1) 1 4 k2029 k2031 (by decide +kernel)
end Tetra.Far.Fast
