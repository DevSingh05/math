import KernelTree
namespace Tetra.Far.Fast
set_option maxHeartbeats 5000000
set_option maxRecDepth 8192
-- 1252 terminal cells.
def w40879 : Proof := (G 0 181934 (-23217) 69399 68152 (-1000) (-1000) 1000 (-1000) (-1000) 1000 1000 1000 1000 1000 (-1000) (-1000))
theorem k40880 : Valid (split (split (split (split (root ![1,2,3,4,0] 2) 0 5) 1 5) 2 5) 3 5) := sound (split (split (split (split (root ![1,2,3,4,0] 2) 0 5) 1 5) 2 5) 3 5) w40879 (by decide +kernel)
def w40881 : Proof := (G 0 181934 (-29022) 66756 68566 (-1000) (-1000) 1000 (-1000) (-1000) 1000 1000 1000 1000 1000 (-1000) (-1000))
theorem k40882 : Valid (split (split (split (split (split (split (split (split (root ![1,2,3,4,0] 2) 0 5) 1 5) 2 5) 5 3) 0 3) 1 3) 2 3) 3 4) := sound (split (split (split (split (split (split (split (split (root ![1,2,3,4,0] 2) 0 5) 1 5) 2 5) 5 3) 0 3) 1 3) 2 3) 3 4) w40881 (by decide +kernel)
def w40883 : Proof := (G 0 181934 (-40069) 69981 59136 (-1000) (-1000) 1000 (-1000) (-1000) 1000 1000 1000 1000 1000 (-1000) (-1000))
theorem k40884 : Valid (split (split (split (split (split (split (split (split (split (root ![1,2,3,4,0] 2) 0 5) 1 5) 2 5) 5 3) 0 3) 1 3) 2 3) 4 3) 3 5) := sound (split (split (split (split (split (split (split (split (split (root ![1,2,3,4,0] 2) 0 5) 1 5) 2 5) 5 3) 0 3) 1 3) 2 3) 4 3) 3 5) w40883 (by decide +kernel)
def w40885 : Proof := (G 0 181934 (-40728) 69329 59454 (-1000) (-1000) 1000 (-1000) (-1000) 1000 1000 1000 1000 1000 (-1000) (-1000))
theorem k40886 : Valid (split (split (split (split (split (split (split (split (split (split (split (root ![1,2,3,4,0] 2) 0 5) 1 5) 2 5) 5 3) 0 3) 1 3) 2 3) 4 3) 5 3) 1 3) 3 4) := sound (split (split (split (split (split (split (split (split (split (split (split (root ![1,2,3,4,0] 2) 0 5) 1 5) 2 5) 5 3) 0 3) 1 3) 2 3) 4 3) 5 3) 1 3) 3 4) w40885 (by decide +kernel)
def w40887 : Proof := (.fork 0 4
(G 0 181934 (-41762) 70487 57337 (-1000) (-1000) 1000 (-1000) (-1000) 1000 (-1000) 1000 (-1000) 1000 (-1000) (-1000))
(G 0 181934 (-52238) 56404 63951 (-1000) 1000 (-1000) (-500) 500 (-1000) 1000 1000 1000 1000 100 100))
theorem k40888 : Valid (split (split (split (split (split (split (split (split (split (split (split (split (split (split (root ![1,2,3,4,0] 2) 0 5) 1 5) 2 5) 5 3) 0 3) 1 3) 2 3) 4 3) 5 3) 1 3) 4 3) 2 3) 0 3) 3 5) := sound (split (split (split (split (split (split (split (split (split (split (split (split (split (split (root ![1,2,3,4,0] 2) 0 5) 1 5) 2 5) 5 3) 0 3) 1 3) 2 3) 4 3) 5 3) 1 3) 4 3) 2 3) 0 3) 3 5) w40887 (by decide +kernel)
def w40889 : Proof := (.fork 1 4
(.fork 2 4
(.fork 3 4
(G 0 181934 (-46489) 69022 55450 (-1000) (-1000) 1000 (-1000) (-1000) 1000 1000 1000 1000 1000 (-1000) (-1000))
(.fork 0 3
(.fork 1 3
(T 87562 93791)
(G 0 181934 (-51719) 78997 32933 1000 860 860 1000 (-1000) (-1000) (-600) (-1000) 600 (-1000) (-1000) 1000))
(G 0 181934 (-51338) 78888 33779 1000 860 860 1000 (-1000) (-1000) (-600) (-1000) 600 (-1000) (-1000) 1000)))
(.fork 2 3
(.fork 0 3
(.fork 1 3
(T 87603 91749)
(G 0 181934 (-52864) 78359 32639 1000 860 860 1000 (-1000) (-1000) (-600) (-1000) 600 (-1000) (-1000) 1000))
(G 0 181934 (-52969) 77093 35368 1000 860 860 1000 (-1000) (-1000) (-600) (-1000) 600 (-1000) (-1000) 1000))
(.fork 2 5
(G 0 181934 (-53017) 77070 35348 1000 860 860 1000 (-1000) (-1000) (-600) (-1000) 600 (-1000) (-1000) 1000)
(G 2450 177635 (-49099) 82927 26692 1000 860 860 1000 (-1000) (-1000) (-600) (-1000) 600 (-1000) (-1000) 1000))))
(.fork 1 3
(.fork 2 3
(.fork 0 3
(.fork 3 4
(G 0 181934 (-52980) 79681 29053 1000 860 860 1000 (-1000) (-1000) (-600) (-1000) 600 (-1000) (-1000) 1000)
(.fork 1 3
(T 90708 92750)
(G 0 181934 (-53999) 24338 80571 1000 860 860 1000 (-1000) (-1000) (-1000) (-1000) 1000 (-600) (-1000) 600)))
(G 0 181934 (-52981) 77087 35363 1000 860 860 1000 (-1000) (-1000) (-600) (-1000) 600 (-1000) (-1000) 1000))
(.fork 2 5
(G 0 181934 (-53009) 77073 35351 1000 860 860 1000 (-1000) (-1000) (-600) (-1000) 600 (-1000) (-1000) 1000)
(G 2450 177635 (-50391) 82706 24908 1000 860 860 1000 (-1000) (-1000) (-600) (-1000) 600 (-1000) (-1000) 1000)))
(G 0 181934 (-55639) 40248 72694 (-1000) (-1000) 1000 500 (-1000) (-500) 1000 1000 1000 1000 400 400)))
theorem k40890 : Valid (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (root ![1,2,3,4,0] 2) 0 5) 1 5) 2 5) 5 3) 0 3) 1 3) 2 3) 4 3) 5 3) 1 3) 4 3) 2 3) 0 3) 5 3) 0 4) := sound (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (root ![1,2,3,4,0] 2) 0 5) 1 5) 2 5) 5 3) 0 3) 1 3) 2 3) 4 3) 5 3) 1 3) 4 3) 2 3) 0 3) 5 3) 0 4) w40889 (by decide +kernel)
def w40891 : Proof := (.fork 0 3
(.fork 1 3
(.fork 2 3
(.fork 3 4
(.fork 0 5
(G 0 181934 (-53002) 77077 35354 1000 860 860 1000 (-1000) (-1000) (-600) (-1000) 600 (-1000) (-1000) 1000)
(G 1732 178890 (-51995) 80613 28249 1000 860 860 1000 (-1000) (-1000) (-600) (-1000) 600 (-1000) (-1000) 1000))
(.fork 3 5
(.fork 0 5
(G 0 181934 (-54694) 79179 27189 1000 860 860 1000 (-1000) (-1000) (-600) (-1000) 600 (-1000) (-1000) 1000)
(.fork 0 3
(.fork 1 3
(T 89645 90666)
(G 1732 178890 (-54489) 80070 24896 1000 860 860 1000 (-1000) (-1000) (-600) (-1000) 600 (-1000) (-1000) 1000))
(G 1732 178890 (-54286) 80307 24575 1000 860 860 1000 (-1000) (-1000) (-600) (-1000) 600 (-1000) (-1000) 1000)))
(.fork 0 3
(.fork 1 3
(T 92770 93791)
(.fork 0 1
(G 0 181934 (-54921) 24818 79798 1000 860 860 1000 (-1000) (-1000) (-1000) (-1000) 1000 (-600) (-1000) 600)
(T 91228 92229)))
(G 0 181934 (-51658) 25743 81662 (-970) (-1000) 970 1000 (-1000) (-1000) 1000 1000 1000 1000 710 710))))
(.fork 2 5
(.fork 0 5
(G 0 181934 (-52994) 77080 35360 1000 860 860 1000 (-1000) (-1000) (-600) (-1000) 600 (-1000) (-1000) 1000)
(G 1732 178890 (-51666) 80841 28203 1000 860 860 1000 (-1000) (-1000) (-600) (-1000) 600 (-1000) (-1000) 1000))
(G 2450 177635 (-50338) 82647 25211 1000 860 860 1000 (-1000) (-1000) (-600) (-1000) 600 (-1000) (-1000) 1000)))
(.fork 1 5
(.fork 2 5
(.fork 0 5
(G 0 181934 (-52312) 77879 34617 1000 860 860 1000 (-1000) (-1000) (-600) (-1000) 600 (-1000) (-1000) 1000)
(G 1732 178890 (-51766) 80829 28052 1000 860 860 1000 (-1000) (-1000) (-600) (-1000) 600 (-1000) (-1000) 1000))
(G 2450 177635 (-50301) 82772 24872 1000 860 860 1000 (-1000) (-1000) (-600) (-1000) 600 (-1000) (-1000) 1000))
(G 2450 177635 (-50169) 82949 24548 1000 860 860 1000 (-1000) (-1000) (-600) (-1000) 600 (-1000) (-1000) 1000)))
(.fork 0 5
(.fork 1 5
(.fork 2 5
(.fork 3 5
(G 0 181934 (-52371) 77859 34573 1000 860 860 1000 (-1000) (-1000) (-600) (-1000) 600 (-1000) (-1000) 1000)
(G 1732 178890 (-51745) 80850 28031 1000 860 860 1000 (-1000) (-1000) (-600) (-1000) 600 (-1000) (-1000) 1000))
(G 2450 177635 (-50255) 82896 24552 1000 860 860 1000 (-1000) (-1000) (-600) (-1000) 600 (-1000) (-1000) 1000))
(G 2450 177635 (-50253) 82941 24402 1000 860 860 1000 (-1000) (-1000) (-600) (-1000) 600 (-1000) (-1000) 1000))
(G 2450 177635 (-50291) 82891 24493 1000 860 860 1000 (-1000) (-1000) (-600) (-1000) 600 (-1000) (-1000) 1000)))
theorem k40892 : Valid (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (root ![1,2,3,4,0] 2) 0 5) 1 5) 2 5) 5 3) 0 3) 1 3) 2 3) 4 3) 5 3) 1 3) 4 3) 2 3) 0 3) 5 3) 4 0) := sound (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (root ![1,2,3,4,0] 2) 0 5) 1 5) 2 5) 5 3) 0 3) 1 3) 2 3) 4 3) 5 3) 1 3) 4 3) 2 3) 0 3) 5 3) 4 0) w40891 (by decide +kernel)
theorem k40893 : Valid (split (split (split (split (split (split (split (split (split (split (split (split (split (split (root ![1,2,3,4,0] 2) 0 5) 1 5) 2 5) 5 3) 0 3) 1 3) 2 3) 4 3) 5 3) 1 3) 4 3) 2 3) 0 3) 5 3) := glue (split (split (split (split (split (split (split (split (split (split (split (split (split (split (root ![1,2,3,4,0] 2) 0 5) 1 5) 2 5) 5 3) 0 3) 1 3) 2 3) 4 3) 5 3) 1 3) 4 3) 2 3) 0 3) 5 3) 0 4 k40890 k40892 (by decide +kernel)
theorem k40894 : Valid (split (split (split (split (split (split (split (split (split (split (split (split (split (root ![1,2,3,4,0] 2) 0 5) 1 5) 2 5) 5 3) 0 3) 1 3) 2 3) 4 3) 5 3) 1 3) 4 3) 2 3) 0 3) := glue (split (split (split (split (split (split (split (split (split (split (split (split (split (root ![1,2,3,4,0] 2) 0 5) 1 5) 2 5) 5 3) 0 3) 1 3) 2 3) 4 3) 5 3) 1 3) 4 3) 2 3) 0 3) 3 5 k40888 k40893 (by decide +kernel)
def w40895 : Proof := (.fork 0 4
(G 0 181934 (-52466) 47020 70968 (-1000) (-1000) 1000 0 (-1000) 0 1000 1000 1000 1000 0 0)
(.fork 0 5
(G 0 181934 (-51585) 69476 50121 (-1000) (-1000) 1000 0 (-1000) 0 1000 0 0 1000 1000 1000)
(G 3464 175871 (-40716) 70632 57908 (-1000) 1000 (-1000) (-1000) 1000 (-1000) 1000 1000 1000 1000 (-1000) (-1000))))
theorem k40896 : Valid (split (split (split (split (split (split (split (split (split (split (split (split (split (root ![1,2,3,4,0] 2) 0 5) 1 5) 2 5) 5 3) 0 3) 1 3) 2 3) 4 3) 5 3) 1 3) 4 3) 2 3) 3 0) := sound (split (split (split (split (split (split (split (split (split (split (split (split (split (root ![1,2,3,4,0] 2) 0 5) 1 5) 2 5) 5 3) 0 3) 1 3) 2 3) 4 3) 5 3) 1 3) 4 3) 2 3) 3 0) w40895 (by decide +kernel)
theorem k40897 : Valid (split (split (split (split (split (split (split (split (split (split (split (split (root ![1,2,3,4,0] 2) 0 5) 1 5) 2 5) 5 3) 0 3) 1 3) 2 3) 4 3) 5 3) 1 3) 4 3) 2 3) := glue (split (split (split (split (split (split (split (split (split (split (split (split (root ![1,2,3,4,0] 2) 0 5) 1 5) 2 5) 5 3) 0 3) 1 3) 2 3) 4 3) 5 3) 1 3) 4 3) 2 3) 0 3 k40894 k40896 (by decide +kernel)
def w40898 : Proof := (G 0 181934 (-39625) 71437 57678 (-1000) (-1000) 1000 (-1000) (-1000) 1000 (-1000) 1000 (-1000) 1000 (-1000) (-1000))
theorem k40899 : Valid (split (split (split (split (split (split (split (split (split (split (split (split (root ![1,2,3,4,0] 2) 0 5) 1 5) 2 5) 5 3) 0 3) 1 3) 2 3) 4 3) 5 3) 1 3) 4 3) 3 2) := sound (split (split (split (split (split (split (split (split (split (split (split (split (root ![1,2,3,4,0] 2) 0 5) 1 5) 2 5) 5 3) 0 3) 1 3) 2 3) 4 3) 5 3) 1 3) 4 3) 3 2) w40898 (by decide +kernel)
theorem k40900 : Valid (split (split (split (split (split (split (split (split (split (split (split (root ![1,2,3,4,0] 2) 0 5) 1 5) 2 5) 5 3) 0 3) 1 3) 2 3) 4 3) 5 3) 1 3) 4 3) := glue (split (split (split (split (split (split (split (split (split (split (split (root ![1,2,3,4,0] 2) 0 5) 1 5) 2 5) 5 3) 0 3) 1 3) 2 3) 4 3) 5 3) 1 3) 4 3) 2 3 k40897 k40899 (by decide +kernel)
theorem k40901 : Valid (split (split (split (split (split (split (split (split (split (split (root ![1,2,3,4,0] 2) 0 5) 1 5) 2 5) 5 3) 0 3) 1 3) 2 3) 4 3) 5 3) 1 3) := glue (split (split (split (split (split (split (split (split (split (split (root ![1,2,3,4,0] 2) 0 5) 1 5) 2 5) 5 3) 0 3) 1 3) 2 3) 4 3) 5 3) 1 3) 3 4 k40886 k40900 (by decide +kernel)
def w40902 : Proof := (G 0 181934 (-40212) 70170 58814 (-1000) (-1000) 1000 (-1000) (-1000) 1000 1000 1000 1000 1000 (-1000) (-1000))
theorem k40903 : Valid (split (split (split (split (split (split (split (split (split (split (root ![1,2,3,4,0] 2) 0 5) 1 5) 2 5) 5 3) 0 3) 1 3) 2 3) 4 3) 5 3) 3 1) := sound (split (split (split (split (split (split (split (split (split (split (root ![1,2,3,4,0] 2) 0 5) 1 5) 2 5) 5 3) 0 3) 1 3) 2 3) 4 3) 5 3) 3 1) w40902 (by decide +kernel)
theorem k40904 : Valid (split (split (split (split (split (split (split (split (split (root ![1,2,3,4,0] 2) 0 5) 1 5) 2 5) 5 3) 0 3) 1 3) 2 3) 4 3) 5 3) := glue (split (split (split (split (split (split (split (split (split (root ![1,2,3,4,0] 2) 0 5) 1 5) 2 5) 5 3) 0 3) 1 3) 2 3) 4 3) 5 3) 1 3 k40901 k40903 (by decide +kernel)
theorem k40905 : Valid (split (split (split (split (split (split (split (split (root ![1,2,3,4,0] 2) 0 5) 1 5) 2 5) 5 3) 0 3) 1 3) 2 3) 4 3) := glue (split (split (split (split (split (split (split (split (root ![1,2,3,4,0] 2) 0 5) 1 5) 2 5) 5 3) 0 3) 1 3) 2 3) 4 3) 3 5 k40884 k40904 (by decide +kernel)
theorem k40906 : Valid (split (split (split (split (split (split (split (root ![1,2,3,4,0] 2) 0 5) 1 5) 2 5) 5 3) 0 3) 1 3) 2 3) := glue (split (split (split (split (split (split (split (root ![1,2,3,4,0] 2) 0 5) 1 5) 2 5) 5 3) 0 3) 1 3) 2 3) 3 4 k40882 k40905 (by decide +kernel)
def w40907 : Proof := (G 0 181934 (-23769) 67887 69472 (-1000) (-1000) 1000 (-1000) (-1000) 1000 1000 1000 1000 1000 (-1000) (-1000))
theorem k40908 : Valid (split (split (split (split (split (split (split (root ![1,2,3,4,0] 2) 0 5) 1 5) 2 5) 5 3) 0 3) 1 3) 3 2) := sound (split (split (split (split (split (split (split (root ![1,2,3,4,0] 2) 0 5) 1 5) 2 5) 5 3) 0 3) 1 3) 3 2) w40907 (by decide +kernel)
theorem k40909 : Valid (split (split (split (split (split (split (root ![1,2,3,4,0] 2) 0 5) 1 5) 2 5) 5 3) 0 3) 1 3) := glue (split (split (split (split (split (split (root ![1,2,3,4,0] 2) 0 5) 1 5) 2 5) 5 3) 0 3) 1 3) 2 3 k40906 k40908 (by decide +kernel)
def w40910 : Proof := (G 0 181934 (-24454) 68172 68954 (-1000) (-1000) 1000 (-1000) (-1000) 1000 1000 1000 1000 1000 (-1000) (-1000))
theorem k40911 : Valid (split (split (split (split (split (split (root ![1,2,3,4,0] 2) 0 5) 1 5) 2 5) 5 3) 0 3) 3 1) := sound (split (split (split (split (split (split (root ![1,2,3,4,0] 2) 0 5) 1 5) 2 5) 5 3) 0 3) 3 1) w40910 (by decide +kernel)
theorem k40912 : Valid (split (split (split (split (split (root ![1,2,3,4,0] 2) 0 5) 1 5) 2 5) 5 3) 0 3) := glue (split (split (split (split (split (root ![1,2,3,4,0] 2) 0 5) 1 5) 2 5) 5 3) 0 3) 1 3 k40909 k40911 (by decide +kernel)
def w40913 : Proof := (G 0 181934 (-25012) 68514 68412 (-1000) (-1000) 1000 (-1000) (-1000) 1000 1000 1000 1000 1000 (-1000) (-1000))
theorem k40914 : Valid (split (split (split (split (split (root ![1,2,3,4,0] 2) 0 5) 1 5) 2 5) 5 3) 3 0) := sound (split (split (split (split (split (root ![1,2,3,4,0] 2) 0 5) 1 5) 2 5) 5 3) 3 0) w40913 (by decide +kernel)
theorem k40915 : Valid (split (split (split (split (root ![1,2,3,4,0] 2) 0 5) 1 5) 2 5) 5 3) := glue (split (split (split (split (root ![1,2,3,4,0] 2) 0 5) 1 5) 2 5) 5 3) 0 3 k40912 k40914 (by decide +kernel)
theorem k40916 : Valid (split (split (split (root ![1,2,3,4,0] 2) 0 5) 1 5) 2 5) := glue (split (split (split (root ![1,2,3,4,0] 2) 0 5) 1 5) 2 5) 3 5 k40880 k40915 (by decide +kernel)
def w40917 : Proof := (G 0 181934 (-20287) 65957 72375 (-1000) (-1000) 1000 (-1000) (-1000) 1000 1000 1000 1000 1000 (-1000) (-1000))
theorem k40918 : Valid (split (split (split (split (split (split (split (root ![1,2,3,4,0] 2) 0 5) 1 5) 5 2) 2 4) 0 3) 1 3) 3 5) := sound (split (split (split (split (split (split (split (root ![1,2,3,4,0] 2) 0 5) 1 5) 5 2) 2 4) 0 3) 1 3) 3 5) w40917 (by decide +kernel)
def w40919 : Proof := (G 0 181934 (-25482) 64964 71626 (-1000) (-1000) 1000 (-1000) (-1000) 1000 1000 1000 1000 1000 (-1000) (-1000))
theorem k40920 : Valid (split (split (split (split (split (split (split (split (root ![1,2,3,4,0] 2) 0 5) 1 5) 5 2) 2 4) 0 3) 1 3) 5 3) 3 4) := sound (split (split (split (split (split (split (split (split (root ![1,2,3,4,0] 2) 0 5) 1 5) 5 2) 2 4) 0 3) 1 3) 5 3) 3 4) w40919 (by decide +kernel)
def w40921 : Proof := (G 0 181934 (-40953) 69016 59663 (-1000) (-1000) 1000 (-1000) (-1000) 1000 1000 1000 1000 1000 (-1000) (-1000))
theorem k40922 : Valid (split (split (split (split (split (split (split (split (split (split (split (root ![1,2,3,4,0] 2) 0 5) 1 5) 5 2) 2 4) 0 3) 1 3) 5 3) 4 3) 2 3) 1 3) 3 4) := sound (split (split (split (split (split (split (split (split (split (split (split (root ![1,2,3,4,0] 2) 0 5) 1 5) 5 2) 2 4) 0 3) 1 3) 5 3) 4 3) 2 3) 1 3) 3 4) w40921 (by decide +kernel)
def w40923 : Proof := (.fork 4 5
(G 3464 175871 (-40118) 70505 58477 (-1000) (-1000) 1000 (-1000) (-1000) 1000 1000 1000 1000 1000 (-1000) (-1000))
(.fork 4 5
(G 2450 177635 (-44211) 65072 61734 (-1000) (-1000) 1000 (-1000) (-900) 900 1000 1000 1000 1000 (-300) (-300))
(G 0 181934 (-52406) 9998 84579 (-1000) (-1000) 1000 1000 (-1000) (-1000) 1000 1000 1000 1000 400 400)))
theorem k40924 : Valid (split (split (split (split (split (split (split (split (split (split (split (split (split (split (root ![1,2,3,4,0] 2) 0 5) 1 5) 5 2) 2 4) 0 3) 1 3) 5 3) 4 3) 2 3) 1 3) 4 3) 2 3) 0 3) 3 5) := sound (split (split (split (split (split (split (split (split (split (split (split (split (split (split (root ![1,2,3,4,0] 2) 0 5) 1 5) 5 2) 2 4) 0 3) 1 3) 5 3) 4 3) 2 3) 1 3) 4 3) 2 3) 0 3) 3 5) w40923 (by decide +kernel)
def w40925 : Proof := (.fork 0 4
(.fork 1 4
(.fork 4 5
(.fork 3 5
(G 2450 177635 (-55671) 8124 82672 (-1000) (-1000) 1000 1000 (-1000) (-1000) 1000 1000 1000 1000 400 400)
(.fork 2 3
(.fork 0 3
(.fork 1 3
(.fork 3 4
(G 1732 178890 (-52732) 80204 28047 1000 860 860 1000 (-1000) (-1000) (-600) (-1000) 600 (-1000) (-1000) 1000)
(.fork 2 3
(T 90728 94353)
(G 1732 178890 (-54240) 79618 26815 1000 860 860 1000 (-1000) (-1000) (-600) (-1000) 600 (-1000) (-1000) 1000)))
(G 1732 178890 (-51625) 80661 28787 1000 860 860 1000 (-1000) (-1000) (-600) (-1000) 600 (-1000) (-1000) 1000))
(G 1732 178890 (-50489) 81093 29577 1000 860 860 1000 (-1000) (-1000) (-600) (-1000) 600 (-1000) (-1000) 1000))
(G 2450 177635 (-16330) 79190 58841 (-600) (-1000) 600 1000 (-1000) (-1000) (-860) 860 (-1000) (-1000) (-1000) 1000)))
(.fork 3 4
(G 0 181934 (-42859) 69261 58018 1000 1000 1000 1000 1000 1000 (-1000) (-1000) 1000 1000 (-1000) (-1000))
(.fork 0 3
(.fork 1 3
(.fork 3 5
(G 0 181934 (-54379) 14949 82580 1000 900 900 1000 (-1000) (-1000) (-1000) (-1000) 1000 (-500) (-1000) 500)
(.fork 2 3
(.fork 2 3
(T 90687 96395)
(.fork 3 4
(G 0 181934 (-52090) 19057 83208 (-880) (-1000) 880 1000 (-1000) (-1000) 1000 1000 1000 1000 560 560)
(G 1225 179779 (-55334) 78369 28220 1000 860 860 1000 (-1000) (-1000) (-600) (-1000) 600 (-1000) (-1000) 1000)))
(G 0 181934 (-53854) 16155 82697 (-890) (-1000) 890 1000 (-1000) (-1000) 1000 1000 1000 1000 540 540)))
(G 0 181934 (-53276) 14222 83423 1000 900 900 1000 (-1000) (-1000) (-1000) (-1000) 1000 (-500) (-1000) 500))
(G 0 181934 (-53683) 13155 83337 1000 900 900 1000 (-1000) (-1000) (-1000) (-1000) 1000 (-500) (-1000) 500))))
(.fork 1 3
(.fork 3 5
(G 2450 177635 (-55299) 9141 82816 (-1000) (-1000) 1000 1000 (-1000) (-1000) 1000 1000 1000 1000 400 400)
(.fork 2 3
(.fork 0 3
(.fork 3 4
(G 1732 178890 (-52799) 80530 26966 1000 860 860 1000 (-1000) (-1000) (-600) (-1000) 600 (-1000) (-1000) 1000)
(.fork 1 3
(.fork 2 3
(T 91770 94333)
(G 1732 178890 (-54735) 79545 26012 1000 860 860 1000 (-1000) (-1000) (-600) (-1000) 600 (-1000) (-1000) 1000))
(G 1732 178890 (-54319) 79982 25540 1000 860 860 1000 (-1000) (-1000) (-600) (-1000) 600 (-1000) (-1000) 1000)))
(G 1732 178890 (-51522) 81031 27920 1000 860 860 1000 (-1000) (-1000) (-600) (-1000) 600 (-1000) (-1000) 1000))
(G 2450 177635 (-16562) 79100 58897 (-600) (-1000) 600 1000 (-1000) (-1000) (-860) 860 (-1000) (-1000) (-1000) 1000)))
(G 2450 177635 (-53043) 8882 84306 (-1000) (-1000) 1000 1000 (-1000) (-1000) 1000 1000 1000 1000 400 400)))
(.fork 0 3
(.fork 1 3
(.fork 3 5
(G 2450 177635 (-55816) 10115 82355 (-1000) (-1000) 1000 1000 (-1000) (-1000) 1000 1000 1000 1000 400 400)
(.fork 3 4
(G 1732 178890 (-57762) 10706 80926 (-1000) (-1000) 1000 1000 (-1000) (-1000) 1000 1000 1000 1000 400 400)
(.fork 2 3
(.fork 1 3
(.fork 3 5
(G 1732 178890 (-54843) 79865 24777 1000 860 860 1000 (-1000) (-1000) (-600) (-1000) 600 (-1000) (-1000) 1000)
(.fork 2 3
(.fork 0 3
(T 93812 95354)
(G 1732 178890 (-56906) 31042 76145 (-970) (-1000) 970 1000 (-1000) (-1000) 1000 1000 1000 1000 720 720))
(G 1732 178890 (-55233) 79449 25242 1000 860 860 1000 (-1000) (-1000) (-600) (-1000) 600 (-1000) (-1000) 1000)))
(G 1732 178890 (-54395) 80235 24567 1000 860 860 1000 (-1000) (-1000) (-600) (-1000) 600 (-1000) (-1000) 1000))
(G 1732 178890 (-50729) 14683 84917 (-950) (-1000) 950 1000 (-1000) (-1000) 1000 1000 1000 1000 630 630))))
(G 2450 177635 (-56420) 9490 82017 (-1000) (-1000) 1000 1000 (-1000) (-1000) 1000 1000 1000 1000 400 400))
(G 2450 177635 (-55702) 9787 82471 (-1000) (-1000) 1000 1000 (-1000) (-1000) 1000 1000 1000 1000 400 400)))
theorem k40926 : Valid (split (split (split (split (split (split (split (split (split (split (split (split (split (split (root ![1,2,3,4,0] 2) 0 5) 1 5) 5 2) 2 4) 0 3) 1 3) 5 3) 4 3) 2 3) 1 3) 4 3) 2 3) 0 3) 5 3) := sound (split (split (split (split (split (split (split (split (split (split (split (split (split (split (root ![1,2,3,4,0] 2) 0 5) 1 5) 5 2) 2 4) 0 3) 1 3) 5 3) 4 3) 2 3) 1 3) 4 3) 2 3) 0 3) 5 3) w40925 (by decide +kernel)
theorem k40927 : Valid (split (split (split (split (split (split (split (split (split (split (split (split (split (root ![1,2,3,4,0] 2) 0 5) 1 5) 5 2) 2 4) 0 3) 1 3) 5 3) 4 3) 2 3) 1 3) 4 3) 2 3) 0 3) := glue (split (split (split (split (split (split (split (split (split (split (split (split (split (root ![1,2,3,4,0] 2) 0 5) 1 5) 5 2) 2 4) 0 3) 1 3) 5 3) 4 3) 2 3) 1 3) 4 3) 2 3) 0 3) 3 5 k40924 k40926 (by decide +kernel)
def w40928 : Proof := (.fork 0 4
(.fork 4 5
(G 3464 175871 (-40479) 70332 58437 (-1000) (-1000) 1000 (-1000) (-1000) 1000 1000 1000 1000 1000 (-1000) (-1000))
(.fork 3 4
(G 0 181934 (-41098) 69108 59456 (-1000) (-1000) 1000 (-1000) (-1000) 1000 1000 1000 1000 1000 (-1000) (-1000))
(G 2450 177635 (-43848) 64871 62202 (-1000) (-1000) 1000 (-1000) (-900) 900 1000 1000 1000 1000 (-300) (-300))))
(G 3464 175871 (-40282) 70736 58085 (-1000) (-1000) 1000 (-1000) (-1000) 1000 1000 1000 1000 1000 (-1000) (-1000)))
theorem k40929 : Valid (split (split (split (split (split (split (split (split (split (split (split (split (split (root ![1,2,3,4,0] 2) 0 5) 1 5) 5 2) 2 4) 0 3) 1 3) 5 3) 4 3) 2 3) 1 3) 4 3) 2 3) 3 0) := sound (split (split (split (split (split (split (split (split (split (split (split (split (split (root ![1,2,3,4,0] 2) 0 5) 1 5) 5 2) 2 4) 0 3) 1 3) 5 3) 4 3) 2 3) 1 3) 4 3) 2 3) 3 0) w40928 (by decide +kernel)
theorem k40930 : Valid (split (split (split (split (split (split (split (split (split (split (split (split (root ![1,2,3,4,0] 2) 0 5) 1 5) 5 2) 2 4) 0 3) 1 3) 5 3) 4 3) 2 3) 1 3) 4 3) 2 3) := glue (split (split (split (split (split (split (split (split (split (split (split (split (root ![1,2,3,4,0] 2) 0 5) 1 5) 5 2) 2 4) 0 3) 1 3) 5 3) 4 3) 2 3) 1 3) 4 3) 2 3) 0 3 k40927 k40929 (by decide +kernel)
def w40931 : Proof := (G 0 181934 (-40676) 69990 58710 (-1000) (-1000) 1000 (-1000) (-1000) 1000 1000 1000 1000 1000 (-1000) (-1000))
theorem k40932 : Valid (split (split (split (split (split (split (split (split (split (split (split (split (root ![1,2,3,4,0] 2) 0 5) 1 5) 5 2) 2 4) 0 3) 1 3) 5 3) 4 3) 2 3) 1 3) 4 3) 3 2) := sound (split (split (split (split (split (split (split (split (split (split (split (split (root ![1,2,3,4,0] 2) 0 5) 1 5) 5 2) 2 4) 0 3) 1 3) 5 3) 4 3) 2 3) 1 3) 4 3) 3 2) w40931 (by decide +kernel)
theorem k40933 : Valid (split (split (split (split (split (split (split (split (split (split (split (root ![1,2,3,4,0] 2) 0 5) 1 5) 5 2) 2 4) 0 3) 1 3) 5 3) 4 3) 2 3) 1 3) 4 3) := glue (split (split (split (split (split (split (split (split (split (split (split (root ![1,2,3,4,0] 2) 0 5) 1 5) 5 2) 2 4) 0 3) 1 3) 5 3) 4 3) 2 3) 1 3) 4 3) 2 3 k40930 k40932 (by decide +kernel)
theorem k40934 : Valid (split (split (split (split (split (split (split (split (split (split (root ![1,2,3,4,0] 2) 0 5) 1 5) 5 2) 2 4) 0 3) 1 3) 5 3) 4 3) 2 3) 1 3) := glue (split (split (split (split (split (split (split (split (split (split (root ![1,2,3,4,0] 2) 0 5) 1 5) 5 2) 2 4) 0 3) 1 3) 5 3) 4 3) 2 3) 1 3) 3 4 k40922 k40933 (by decide +kernel)
def w40935 : Proof := (G 0 181934 (-40302) 69853 59130 (-1000) (-1000) 1000 (-1000) (-1000) 1000 1000 1000 1000 1000 (-1000) (-1000))
theorem k40936 : Valid (split (split (split (split (split (split (split (split (split (split (root ![1,2,3,4,0] 2) 0 5) 1 5) 5 2) 2 4) 0 3) 1 3) 5 3) 4 3) 2 3) 3 1) := sound (split (split (split (split (split (split (split (split (split (split (root ![1,2,3,4,0] 2) 0 5) 1 5) 5 2) 2 4) 0 3) 1 3) 5 3) 4 3) 2 3) 3 1) w40935 (by decide +kernel)
theorem k40937 : Valid (split (split (split (split (split (split (split (split (split (root ![1,2,3,4,0] 2) 0 5) 1 5) 5 2) 2 4) 0 3) 1 3) 5 3) 4 3) 2 3) := glue (split (split (split (split (split (split (split (split (split (root ![1,2,3,4,0] 2) 0 5) 1 5) 5 2) 2 4) 0 3) 1 3) 5 3) 4 3) 2 3) 1 3 k40934 k40936 (by decide +kernel)
def w40938 : Proof := (G 0 181934 (-28278) 67458 68189 (-1000) (-1000) 1000 (-1000) (-1000) 1000 1000 1000 1000 1000 (-1000) (-1000))
theorem k40939 : Valid (split (split (split (split (split (split (split (split (split (root ![1,2,3,4,0] 2) 0 5) 1 5) 5 2) 2 4) 0 3) 1 3) 5 3) 4 3) 3 2) := sound (split (split (split (split (split (split (split (split (split (root ![1,2,3,4,0] 2) 0 5) 1 5) 5 2) 2 4) 0 3) 1 3) 5 3) 4 3) 3 2) w40938 (by decide +kernel)
theorem k40940 : Valid (split (split (split (split (split (split (split (split (root ![1,2,3,4,0] 2) 0 5) 1 5) 5 2) 2 4) 0 3) 1 3) 5 3) 4 3) := glue (split (split (split (split (split (split (split (split (root ![1,2,3,4,0] 2) 0 5) 1 5) 5 2) 2 4) 0 3) 1 3) 5 3) 4 3) 2 3 k40937 k40939 (by decide +kernel)
theorem k40941 : Valid (split (split (split (split (split (split (split (root ![1,2,3,4,0] 2) 0 5) 1 5) 5 2) 2 4) 0 3) 1 3) 5 3) := glue (split (split (split (split (split (split (split (root ![1,2,3,4,0] 2) 0 5) 1 5) 5 2) 2 4) 0 3) 1 3) 5 3) 3 4 k40920 k40940 (by decide +kernel)
theorem k40942 : Valid (split (split (split (split (split (split (root ![1,2,3,4,0] 2) 0 5) 1 5) 5 2) 2 4) 0 3) 1 3) := glue (split (split (split (split (split (split (root ![1,2,3,4,0] 2) 0 5) 1 5) 5 2) 2 4) 0 3) 1 3) 3 5 k40918 k40941 (by decide +kernel)
def w40943 : Proof := (G 0 181934 (-20379) 66644 71717 (-1000) (-1000) 1000 (-1000) (-1000) 1000 1000 1000 1000 1000 (-1000) (-1000))
theorem k40944 : Valid (split (split (split (split (split (split (root ![1,2,3,4,0] 2) 0 5) 1 5) 5 2) 2 4) 0 3) 3 1) := sound (split (split (split (split (split (split (root ![1,2,3,4,0] 2) 0 5) 1 5) 5 2) 2 4) 0 3) 3 1) w40943 (by decide +kernel)
theorem k40945 : Valid (split (split (split (split (split (root ![1,2,3,4,0] 2) 0 5) 1 5) 5 2) 2 4) 0 3) := glue (split (split (split (split (split (root ![1,2,3,4,0] 2) 0 5) 1 5) 5 2) 2 4) 0 3) 1 3 k40942 k40944 (by decide +kernel)
def w40946 : Proof := (G 0 181934 (-21104) 67514 70686 (-1000) (-1000) 1000 (-1000) (-1000) 1000 1000 1000 1000 1000 (-1000) (-1000))
theorem k40947 : Valid (split (split (split (split (split (root ![1,2,3,4,0] 2) 0 5) 1 5) 5 2) 2 4) 3 0) := sound (split (split (split (split (split (root ![1,2,3,4,0] 2) 0 5) 1 5) 5 2) 2 4) 3 0) w40946 (by decide +kernel)
theorem k40948 : Valid (split (split (split (split (root ![1,2,3,4,0] 2) 0 5) 1 5) 5 2) 2 4) := glue (split (split (split (split (root ![1,2,3,4,0] 2) 0 5) 1 5) 5 2) 2 4) 0 3 k40945 k40947 (by decide +kernel)
def w40949 : Proof := (G 4900 173388 (-21860) 69636 68359 (-1000) (-1000) 1000 (-1000) (-1000) 1000 1000 1000 1000 1000 (-1000) (-1000))
theorem k40950 : Valid (split (split (split (split (split (split (split (split (root ![1,2,3,4,0] 2) 0 5) 1 5) 5 2) 4 2) 2 3) 0 3) 1 3) 3 5) := sound (split (split (split (split (split (split (split (split (root ![1,2,3,4,0] 2) 0 5) 1 5) 5 2) 4 2) 2 3) 0 3) 1 3) 3 5) w40949 (by decide +kernel)
def w40951 : Proof := (G 4900 173388 (-24180) 70216 66970 1000 1000 1000 1000 1000 1000 (-1000) (-1000) 1000 1000 (-1000) (-1000))
theorem k40952 : Valid (split (split (split (split (split (split (split (split (split (root ![1,2,3,4,0] 2) 0 5) 1 5) 5 2) 4 2) 2 3) 0 3) 1 3) 5 3) 3 4) := sound (split (split (split (split (split (split (split (split (split (root ![1,2,3,4,0] 2) 0 5) 1 5) 5 2) 4 2) 2 3) 0 3) 1 3) 5 3) 3 4) w40951 (by decide +kernel)
def w40953 : Proof := (G 3464 175871 (-40753) 70570 57958 (-1000) 1000 (-1000) (-1000) 1000 (-1000) 1000 1000 1000 1000 (-1000) (-1000))
theorem k40954 : Valid (split (split (split (split (split (split (split (split (split (split (split (split (root ![1,2,3,4,0] 2) 0 5) 1 5) 5 2) 4 2) 2 3) 0 3) 1 3) 5 3) 4 3) 0 3) 1 3) 3 5) := sound (split (split (split (split (split (split (split (split (split (split (split (split (root ![1,2,3,4,0] 2) 0 5) 1 5) 5 2) 4 2) 2 3) 0 3) 1 3) 5 3) 4 3) 0 3) 1 3) 3 5) w40953 (by decide +kernel)
def w40955 : Proof := (G 3464 175871 (-40470) 70097 58725 (-1000) (-1000) 1000 (-1000) (-1000) 1000 1000 1000 1000 1000 (-1000) (-1000))
theorem k40956 : Valid (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (root ![1,2,3,4,0] 2) 0 5) 1 5) 5 2) 4 2) 2 3) 0 3) 1 3) 5 3) 4 3) 0 3) 1 3) 5 3) 2 3) 3 4) 2 4) := sound (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (root ![1,2,3,4,0] 2) 0 5) 1 5) 5 2) 4 2) 2 3) 0 3) 1 3) 5 3) 4 3) 0 3) 1 3) 5 3) 2 3) 3 4) 2 4) w40955 (by decide +kernel)
def w40957 : Proof := (G 3464 175871 (-50704) 5045 86044 (-1000) (-1000) 1000 1000 (-1000) (-1000) 1000 1000 1000 1000 400 400)
theorem k40958 : Valid (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (root ![1,2,3,4,0] 2) 0 5) 1 5) 5 2) 4 2) 2 3) 0 3) 1 3) 5 3) 4 3) 0 3) 1 3) 5 3) 2 3) 3 4) 4 2) 2 5) := sound (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (root ![1,2,3,4,0] 2) 0 5) 1 5) 5 2) 4 2) 2 3) 0 3) 1 3) 5 3) 4 3) 0 3) 1 3) 5 3) 2 3) 3 4) 4 2) 2 5) w40957 (by decide +kernel)
def w40959 : Proof := (G 3464 175871 (-2447) 50792 86106 1000 500 500 1000 (-1000) (-1000) 1000 1000 1000 (-900) (-1000) 900)
theorem k40960 : Valid (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (root ![1,2,3,4,0] 2) 0 5) 1 5) 5 2) 4 2) 2 3) 0 3) 1 3) 5 3) 4 3) 0 3) 1 3) 5 3) 2 3) 3 4) 4 2) 5 2) 1 2) 0 2) 2 3) := sound (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (root ![1,2,3,4,0] 2) 0 5) 1 5) 5 2) 4 2) 2 3) 0 3) 1 3) 5 3) 4 3) 0 3) 1 3) 5 3) 2 3) 3 4) 4 2) 5 2) 1 2) 0 2) 2 3) w40959 (by decide +kernel)
def w40961 : Proof := (.fork 2 5
(G 4243 174522 (-1632) 51885 85471 1000 500 500 1000 (-1000) (-1000) 1000 1000 1000 (-900) (-1000) 900)
(.fork 1 2
(.fork 0 2
(.fork 2 3
(G 4243 174522 (-49264) 3315 86960 (-900) (-1000) 900 1000 (-1000) (-1000) 1000 1000 1000 1000 500 500)
(.fork 2 4
(G 4583 173934 (-48744) 2599 87277 (-900) (-1000) 900 1000 (-1000) (-1000) 1000 1000 1000 1000 500 500)
(.fork 2 5
(G 4583 173934 (-50279) 5306 86278 (-870) (-1000) 870 1000 (-1000) (-1000) 1000 1000 1000 1000 450 450)
(.fork 1 2
(.fork 0 2
(.fork 2 3
(G 4583 173934 (-51370) 4319 85688 (-870) (-1000) 870 1000 (-1000) (-1000) 1000 1000 1000 1000 450 450)
(.fork 2 4
(G 4744 173657 (-51147) 4002 85837 (-870) (-1000) 870 1000 (-1000) (-1000) 1000 1000 1000 1000 450 450)
(.fork 2 5
(G 4744 173657 (-51659) 4126 85524 (-870) (-1000) 870 1000 (-1000) (-1000) 1000 1000 1000 1000 450 450)
(.fork 1 2
(.fork 0 2
(G 4744 173657 (-50563) 4854 86138 (-850) (-1000) 850 1000 (-1000) (-1000) 1000 1000 1000 1000 460 460)
(G 4744 173657 (-51941) 3865 85365 (-870) (-1000) 870 1000 (-1000) (-1000) 1000 1000 1000 1000 450 450))
(G 4744 173657 (-51805) 3995 85442 (-870) (-1000) 870 1000 (-1000) (-1000) 1000 1000 1000 1000 450 450)))))
(G 4583 173934 (-50867) 4759 85964 (-870) (-1000) 870 1000 (-1000) (-1000) 1000 1000 1000 1000 450 450))
(G 4583 173934 (-50583) 5029 86116 (-870) (-1000) 870 1000 (-1000) (-1000) 1000 1000 1000 1000 450 450)))))
(G 4243 174522 (-1435) 51844 85499 1000 500 500 1000 (-1000) (-1000) 1000 1000 1000 (-900) (-1000) 900))
(G 4243 174522 (-1539) 51884 85473 1000 500 500 1000 (-1000) (-1000) 1000 1000 1000 (-900) (-1000) 900)))
theorem k40962 : Valid (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (root ![1,2,3,4,0] 2) 0 5) 1 5) 5 2) 4 2) 2 3) 0 3) 1 3) 5 3) 4 3) 0 3) 1 3) 5 3) 2 3) 3 4) 4 2) 5 2) 1 2) 0 2) 3 2) 4 5) := sound (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (root ![1,2,3,4,0] 2) 0 5) 1 5) 5 2) 4 2) 2 3) 0 3) 1 3) 5 3) 4 3) 0 3) 1 3) 5 3) 2 3) 3 4) 4 2) 5 2) 1 2) 0 2) 3 2) 4 5) w40961 (by decide +kernel)
def w40963 : Proof := (.fork 1 4
(.fork 2 4
(G 4243 174522 490 48890 87233 1000 500 500 1000 (-1000) (-1000) 1000 1000 1000 (-900) (-1000) 900)
(.fork 0 2
(.fork 2 3
(G 4243 174522 (-48378) 1778 87501 (-900) (-1000) 900 1000 (-1000) (-1000) 1000 1000 1000 1000 500 500)
(.fork 2 5
(G 4583 173934 (-47864) 1062 87795 (-900) (-1000) 900 1000 (-1000) (-1000) 1000 1000 1000 1000 500 500)
(.fork 1 2
(.fork 2 4
(G 4583 173934 (-49996) 3254 86543 (-870) (-1000) 870 1000 (-1000) (-1000) 1000 1000 1000 1000 450 450)
(.fork 0 2
(.fork 2 3
(G 4583 173934 (-50926) 3563 85987 (-870) (-1000) 870 1000 (-1000) (-1000) 1000 1000 1000 1000 450 450)
(.fork 2 5
(G 4744 173657 (-50702) 3244 86132 (-870) (-1000) 870 1000 (-1000) (-1000) 1000 1000 1000 1000 450 450)
(.fork 1 2
(.fork 2 4
(G 4744 173657 (-51484) 3101 85673 (-870) (-1000) 870 1000 (-1000) (-1000) 1000 1000 1000 1000 450 450)
(.fork 0 2
(G 4744 173657 (-50348) 4449 86286 (-850) (-1000) 850 1000 (-1000) (-1000) 1000 1000 1000 1000 460 460)
(G 4744 173657 (-51712) 3479 85521 (-870) (-1000) 870 1000 (-1000) (-1000) 1000 1000 1000 1000 450 450)))
(G 4744 173657 (-51028) 3234 85940 (-870) (-1000) 870 1000 (-1000) (-1000) 1000 1000 1000 1000 450 450))))
(G 4583 173934 (-50429) 3993 86261 (-870) (-1000) 870 1000 (-1000) (-1000) 1000 1000 1000 1000 450 450)))
(G 4583 173934 (-48535) 999 87426 (-900) (-1000) 900 1000 (-1000) (-1000) 1000 1000 1000 1000 500 500))))
(G 4243 174522 (-431) 50341 86404 1000 500 500 1000 (-1000) (-1000) 1000 1000 1000 (-900) (-1000) 900)))
(.fork 1 2
(.fork 0 2
(.fork 2 3
(G 4243 174522 (-48521) 2820 87394 (-900) (-1000) 900 1000 (-1000) (-1000) 1000 1000 1000 1000 500 500)
(.fork 2 5
(G 4583 173934 (-48005) 2108 87699 (-900) (-1000) 900 1000 (-1000) (-1000) 1000 1000 1000 1000 500 500)
(.fork 2 4
(G 4583 173934 (-48692) 2051 87320 (-900) (-1000) 900 1000 (-1000) (-1000) 1000 1000 1000 1000 500 500)
(.fork 1 2
(.fork 0 2
(.fork 2 3
(G 4583 173934 (-51010) 4068 85915 (-870) (-1000) 870 1000 (-1000) (-1000) 1000 1000 1000 1000 450 450)
(.fork 2 5
(G 4744 173657 (-50787) 3750 86062 (-870) (-1000) 870 1000 (-1000) (-1000) 1000 1000 1000 1000 450 450)
(.fork 2 4
(G 4744 173657 (-51115) 3742 85868 (-870) (-1000) 870 1000 (-1000) (-1000) 1000 1000 1000 1000 450 450)
(.fork 1 2
(.fork 0 2
(G 4744 173657 (-50470) 4656 86204 (-850) (-1000) 850 1000 (-1000) (-1000) 1000 1000 1000 1000 460 460)
(G 4744 173657 (-51759) 3735 85481 (-870) (-1000) 870 1000 (-1000) (-1000) 1000 1000 1000 1000 450 450))
(G 4744 173657 (-51622) 3865 85558 (-870) (-1000) 870 1000 (-1000) (-1000) 1000 1000 1000 1000 450 450)))))
(G 4583 173934 (-50507) 4506 86190 (-870) (-1000) 870 1000 (-1000) (-1000) 1000 1000 1000 1000 450 450))
(G 4583 173934 (-50223) 4777 86341 (-870) (-1000) 870 1000 (-1000) (-1000) 1000 1000 1000 1000 450 450)))))
(G 4243 174522 (-972) 51107 85948 1000 500 500 1000 (-1000) (-1000) 1000 1000 1000 (-900) (-1000) 900))
(G 4243 174522 (-1083) 51150 85922 1000 500 500 1000 (-1000) (-1000) 1000 1000 1000 (-900) (-1000) 900)))
theorem k40964 : Valid (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (root ![1,2,3,4,0] 2) 0 5) 1 5) 5 2) 4 2) 2 3) 0 3) 1 3) 5 3) 4 3) 0 3) 1 3) 5 3) 2 3) 3 4) 4 2) 5 2) 1 2) 0 2) 3 2) 5 4) := sound (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (root ![1,2,3,4,0] 2) 0 5) 1 5) 5 2) 4 2) 2 3) 0 3) 1 3) 5 3) 4 3) 0 3) 1 3) 5 3) 2 3) 3 4) 4 2) 5 2) 1 2) 0 2) 3 2) 5 4) w40963 (by decide +kernel)
theorem k40965 : Valid (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (root ![1,2,3,4,0] 2) 0 5) 1 5) 5 2) 4 2) 2 3) 0 3) 1 3) 5 3) 4 3) 0 3) 1 3) 5 3) 2 3) 3 4) 4 2) 5 2) 1 2) 0 2) 3 2) := glue (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (root ![1,2,3,4,0] 2) 0 5) 1 5) 5 2) 4 2) 2 3) 0 3) 1 3) 5 3) 4 3) 0 3) 1 3) 5 3) 2 3) 3 4) 4 2) 5 2) 1 2) 0 2) 3 2) 4 5 k40962 k40964 (by decide +kernel)
theorem k40966 : Valid (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (root ![1,2,3,4,0] 2) 0 5) 1 5) 5 2) 4 2) 2 3) 0 3) 1 3) 5 3) 4 3) 0 3) 1 3) 5 3) 2 3) 3 4) 4 2) 5 2) 1 2) 0 2) := glue (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (root ![1,2,3,4,0] 2) 0 5) 1 5) 5 2) 4 2) 2 3) 0 3) 1 3) 5 3) 4 3) 0 3) 1 3) 5 3) 2 3) 3 4) 4 2) 5 2) 1 2) 0 2) 2 3 k40960 k40965 (by decide +kernel)
def w40967 : Proof := (G 3464 175871 (-53111) 3149 84672 (-1000) (-1000) 1000 1000 (-1000) (-1000) 1000 1000 1000 1000 400 400)
theorem k40968 : Valid (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (root ![1,2,3,4,0] 2) 0 5) 1 5) 5 2) 4 2) 2 3) 0 3) 1 3) 5 3) 4 3) 0 3) 1 3) 5 3) 2 3) 3 4) 4 2) 5 2) 1 2) 2 0) := sound (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (root ![1,2,3,4,0] 2) 0 5) 1 5) 5 2) 4 2) 2 3) 0 3) 1 3) 5 3) 4 3) 0 3) 1 3) 5 3) 2 3) 3 4) 4 2) 5 2) 1 2) 2 0) w40967 (by decide +kernel)
theorem k40969 : Valid (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (root ![1,2,3,4,0] 2) 0 5) 1 5) 5 2) 4 2) 2 3) 0 3) 1 3) 5 3) 4 3) 0 3) 1 3) 5 3) 2 3) 3 4) 4 2) 5 2) 1 2) := glue (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (root ![1,2,3,4,0] 2) 0 5) 1 5) 5 2) 4 2) 2 3) 0 3) 1 3) 5 3) 4 3) 0 3) 1 3) 5 3) 2 3) 3 4) 4 2) 5 2) 1 2) 0 2 k40966 k40968 (by decide +kernel)
def w40970 : Proof := (G 3464 175871 (-51967) 4066 85340 (-1000) (-1000) 1000 1000 (-1000) (-1000) 1000 1000 1000 1000 400 400)
theorem k40971 : Valid (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (root ![1,2,3,4,0] 2) 0 5) 1 5) 5 2) 4 2) 2 3) 0 3) 1 3) 5 3) 4 3) 0 3) 1 3) 5 3) 2 3) 3 4) 4 2) 5 2) 2 1) := sound (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (root ![1,2,3,4,0] 2) 0 5) 1 5) 5 2) 4 2) 2 3) 0 3) 1 3) 5 3) 4 3) 0 3) 1 3) 5 3) 2 3) 3 4) 4 2) 5 2) 2 1) w40970 (by decide +kernel)
theorem k40972 : Valid (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (root ![1,2,3,4,0] 2) 0 5) 1 5) 5 2) 4 2) 2 3) 0 3) 1 3) 5 3) 4 3) 0 3) 1 3) 5 3) 2 3) 3 4) 4 2) 5 2) := glue (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (root ![1,2,3,4,0] 2) 0 5) 1 5) 5 2) 4 2) 2 3) 0 3) 1 3) 5 3) 4 3) 0 3) 1 3) 5 3) 2 3) 3 4) 4 2) 5 2) 1 2 k40969 k40971 (by decide +kernel)
theorem k40973 : Valid (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (root ![1,2,3,4,0] 2) 0 5) 1 5) 5 2) 4 2) 2 3) 0 3) 1 3) 5 3) 4 3) 0 3) 1 3) 5 3) 2 3) 3 4) 4 2) := glue (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (root ![1,2,3,4,0] 2) 0 5) 1 5) 5 2) 4 2) 2 3) 0 3) 1 3) 5 3) 4 3) 0 3) 1 3) 5 3) 2 3) 3 4) 4 2) 2 5 k40958 k40972 (by decide +kernel)
theorem k40974 : Valid (split (split (split (split (split (split (split (split (split (split (split (split (split (split (root ![1,2,3,4,0] 2) 0 5) 1 5) 5 2) 4 2) 2 3) 0 3) 1 3) 5 3) 4 3) 0 3) 1 3) 5 3) 2 3) 3 4) := glue (split (split (split (split (split (split (split (split (split (split (split (split (split (split (root ![1,2,3,4,0] 2) 0 5) 1 5) 5 2) 4 2) 2 3) 0 3) 1 3) 5 3) 4 3) 0 3) 1 3) 5 3) 2 3) 3 4) 2 4 k40956 k40973 (by decide +kernel)
def w40975 : Proof := (.fork 0 3
(.fork 1 3
(.fork 3 5
(.fork 2 5
(G 2450 177635 (-56538) 10488 81813 (-1000) (-1000) 1000 1000 (-1000) (-1000) 1000 1000 1000 1000 400 400)
(.fork 2 4
(G 2450 177635 (-49650) 15482 85412 (-900) (-1000) 900 1000 (-1000) (-1000) 1000 1000 1000 1000 500 500)
(G 2450 177635 (-52501) 18889 82987 1000 860 860 1000 (-1000) (-1000) (-1000) (-1000) 1000 (-600) (-1000) 600)))
(.fork 3 4
(.fork 0 4
(G 2450 177635 (-16880) 80051 57506 (-600) (-1000) 600 1000 (-1000) (-1000) (-860) 860 (-1000) (-1000) (-1000) 1000)
(G 2450 177635 (-53345) 81664 22031 1000 860 860 1000 (-1000) (-1000) (-600) (-1000) 600 (-1000) (-1000) 1000))
(.fork 2 3
(.fork 1 3
(.fork 3 5
(G 1732 178890 (-55281) 79905 23647 1000 860 860 1000 (-1000) (-1000) (-600) (-1000) 600 (-1000) (-1000) 1000)
(.fork 3 4
(G 1732 178890 (-55667) 79499 24107 1000 860 860 1000 (-1000) (-1000) (-600) (-1000) 600 (-1000) (-1000) 1000)
(.fork 0 3
(.fork 2 3
(T 95395 95895)
(G 1732 178890 (-52662) 80311 27873 (-920) 920 (-1000) 1000 (-1000) (-1000) 1000 750 750 1000 1000 1000))
(.fork 0 4
(G 1732 178890 (-55037) 78378 28773 (-920) 920 (-1000) 1000 (-1000) (-1000) 1000 690 690 1000 1000 1000)
(.fork 0 5
(G 1732 178890 (-27016) 57586 77162 (-720) (-1000) 720 1000 (-1000) (-1000) (-1000) (-1000) 1000 1000 870 870)
(G 1732 178890 78583 (-23926) (-57029) 1000 1000 1000 1000 (-1000) (-1000) (-860) (-1000) 860 1000 600 600))))))
(G 1732 178890 (-54843) 80271 23427 1000 860 860 1000 (-1000) (-1000) (-600) (-1000) 600 (-1000) (-1000) 1000))
(G 2450 177635 (-54263) 81166 21626 1000 860 860 1000 (-1000) (-1000) (-600) (-1000) 600 (-1000) (-1000) 1000))))
(.fork 1 2
(.fork 2 5
(G 2450 177635 (-56152) 9858 82157 (-1000) (-1000) 1000 1000 (-1000) (-1000) 1000 1000 1000 1000 400 400)
(.fork 2 4
(G 2450 177635 (-49319) 14747 85733 (-900) (-1000) 900 1000 (-1000) (-1000) 1000 1000 1000 1000 500 500)
(G 2450 177635 (-52044) 18093 83451 1000 860 860 1000 (-1000) (-1000) (-1000) (-1000) 1000 (-600) (-1000) 600)))
(G 2450 177635 (-56187) 9937 82124 (-1000) (-1000) 1000 1000 (-1000) (-1000) 1000 1000 1000 1000 400 400)))
(.fork 0 2
(.fork 1 2
(.fork 2 5
(G 2450 177635 (-55729) 9213 82519 (-1000) (-1000) 1000 1000 (-1000) (-1000) 1000 1000 1000 1000 400 400)
(.fork 3 4
(G 3000 176677 (-13674) 81800 55873 (-600) (-1000) 600 1000 (-1000) (-1000) (-860) 860 (-1000) (-1000) (-1000) 1000)
(G 2450 177635 (-51968) 83261 19155 1000 860 860 1000 (-1000) (-1000) (-600) (-1000) 600 (-1000) (-1000) 1000)))
(G 2450 177635 (-56274) 9222 82147 (-1000) (-1000) 1000 1000 (-1000) (-1000) 1000 1000 1000 1000 400 400))
(G 2450 177635 (-55728) 9983 82430 (-1000) (-1000) 1000 1000 (-1000) (-1000) 1000 1000 1000 1000 400 400)))
theorem k40976 : Valid (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (root ![1,2,3,4,0] 2) 0 5) 1 5) 5 2) 4 2) 2 3) 0 3) 1 3) 5 3) 4 3) 0 3) 1 3) 5 3) 2 3) 4 3) 2 3) := sound (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (root ![1,2,3,4,0] 2) 0 5) 1 5) 5 2) 4 2) 2 3) 0 3) 1 3) 5 3) 4 3) 0 3) 1 3) 5 3) 2 3) 4 3) 2 3) w40975 (by decide +kernel)
def w40977 : Proof := (.fork 0 3
(.fork 1 3
(.fork 3 5
(G 3464 175871 (-54732) 7088 83392 (-1000) (-1000) 1000 1000 (-1000) (-1000) 1000 1000 1000 1000 400 400)
(.fork 2 4
(G 3464 175871 (-12273) 54456 82970 (-600) 600 (-1000) 1000 (-1000) (-1000) (-1000) 1000 (-1000) (-860) (-1000) 860)
(.fork 2 3
(G 3464 175871 (-12149) 54321 83076 (-600) 600 (-1000) 1000 (-1000) (-1000) (-1000) 1000 (-1000) (-860) (-1000) 860)
(G 3464 175871 (-53086) 13874 83603 (-900) (-1000) 900 1000 (-1000) (-1000) (-1000) 1000 (-1000) (-500) 500 (-1000)))))
(G 3464 175871 (-53080) 7337 84432 (-1000) (-1000) 1000 1000 (-1000) (-1000) 1000 1000 1000 1000 400 400))
(G 3464 175871 (-51331) 7637 85480 (-1000) (-1000) 1000 1000 (-1000) (-1000) 1000 1000 1000 1000 400 400))
theorem k40978 : Valid (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (root ![1,2,3,4,0] 2) 0 5) 1 5) 5 2) 4 2) 2 3) 0 3) 1 3) 5 3) 4 3) 0 3) 1 3) 5 3) 2 3) 4 3) 3 2) 2 5) := sound (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (root ![1,2,3,4,0] 2) 0 5) 1 5) 5 2) 4 2) 2 3) 0 3) 1 3) 5 3) 4 3) 0 3) 1 3) 5 3) 2 3) 4 3) 3 2) 2 5) w40977 (by decide +kernel)
def w40979 : Proof := (.fork 0 4
(.fork 4 5
(.fork 3 5
(G 3873 175162 (-8418) 52321 84804 (-600) 600 (-1000) 1000 (-1000) (-1000) (-1000) 1000 (-1000) (-860) (-1000) 860)
(G 3464 175871 (-9368) 51807 85019 (-600) 600 (-1000) 1000 (-1000) (-1000) (-1000) 1000 (-1000) (-860) (-1000) 860))
(G 3464 175871 (-9147) 52211 84796 (-600) 600 (-1000) 1000 (-1000) (-1000) (-1000) 1000 (-1000) (-860) (-1000) 860))
(.fork 0 3
(.fork 3 5
(G 3873 175162 (-8599) 52275 84814 (-600) 600 (-1000) 1000 (-1000) (-1000) (-1000) 1000 (-1000) (-860) (-1000) 860)
(G 3464 175871 (-9507) 51686 85077 (-600) 600 (-1000) 1000 (-1000) (-1000) (-1000) 1000 (-1000) (-860) (-1000) 860))
(G 3873 175162 (-7855) 52181 84944 (-600) 600 (-1000) 1000 (-1000) (-1000) (-1000) 1000 (-1000) (-860) (-1000) 860)))
theorem k40980 : Valid (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (root ![1,2,3,4,0] 2) 0 5) 1 5) 5 2) 4 2) 2 3) 0 3) 1 3) 5 3) 4 3) 0 3) 1 3) 5 3) 2 3) 4 3) 3 2) 5 2) 1 2) 0 2) 2 4) := sound (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (root ![1,2,3,4,0] 2) 0 5) 1 5) 5 2) 4 2) 2 3) 0 3) 1 3) 5 3) 4 3) 0 3) 1 3) 5 3) 2 3) 4 3) 3 2) 5 2) 1 2) 0 2) 2 4) w40979 (by decide +kernel)
def w40981 : Proof := (.fork 0 3
(.fork 1 3
(.fork 3 5
(.fork 2 5
(G 3873 175162 (-52498) 10242 84493 (-900) 900 (-1000) 1000 (-1000) (-1000) (-1000) (-1000) 1000 (-500) (-1000) 500)
(.fork 2 4
(G 3873 175162 (-52166) 9714 84760 (-870) (-1000) 870 1000 (-1000) (-1000) 1000 1000 1000 1000 450 450)
(.fork 2 3
(G 3873 175162 (-52604) 10522 84392 (-870) (-1000) 870 1000 (-1000) (-1000) 1000 1000 1000 1000 450 450)
(.fork 1 2
(.fork 0 2
(.fork 2 5
(G 4062 174835 (-53397) 9380 84028 (-870) (-1000) 870 1000 (-1000) (-1000) 1000 1000 1000 1000 450 450)
(G 4062 174835 (-53373) 9097 84075 (-870) (-1000) 870 1000 (-1000) (-1000) 1000 1000 1000 1000 510 510))
(G 3873 175162 (-53233) 9991 84062 (-870) (-1000) 870 1000 (-1000) (-1000) 1000 1000 1000 1000 450 450))
(G 3873 175162 (-52928) 10254 84223 (-870) (-1000) 870 1000 (-1000) (-1000) 1000 1000 1000 1000 450 450)))))
(.fork 3 4
(G 3873 175162 (-51972) 11475 84660 (-870) (-1000) 870 1000 (-1000) (-1000) 1000 1000 1000 1000 520 520)
(.fork 2 3
(G 3464 175871 (-12293) 52642 84129 (-600) 600 (-1000) 1000 (-1000) (-1000) (-1000) 1000 (-1000) (-860) (-1000) 860)
(.fork 2 5
(G 3873 175162 (-51209) 10643 85231 (-880) (-1000) 880 1000 (-1000) (-1000) 1000 1000 1000 1000 550 550)
(.fork 1 2
(.fork 0 2
(G 3873 175162 (-53055) 84075 10795 (-870) 870 (-1000) 1000 (-1000) (-1000) 1000 520 520 1000 1000 1000)
(G 3873 175162 (-51653) 9990 85042 (-880) (-1000) 880 1000 (-1000) (-1000) 1000 1000 1000 1000 550 550))
(G 3873 175162 (-51304) 10310 85215 (-880) (-1000) 880 1000 (-1000) (-1000) 1000 1000 1000 1000 550 550))))))
(.fork 1 2
(.fork 2 5
(G 3873 175162 (-52282) 9815 84678 (-900) 900 (-1000) 1000 (-1000) (-1000) (-1000) (-1000) 1000 (-500) (-1000) 500)
(.fork 2 4
(G 3873 175162 (-51975) 9330 84921 (-870) (-1000) 870 1000 (-1000) (-1000) 1000 1000 1000 1000 450 450)
(.fork 2 3
(G 3873 175162 (-52419) 10138 84555 (-870) (-1000) 870 1000 (-1000) (-1000) 1000 1000 1000 1000 450 450)
(.fork 0 2
(.fork 1 2
(.fork 2 5
(G 4062 174835 (-53299) 9186 84112 (-870) (-1000) 870 1000 (-1000) (-1000) 1000 1000 1000 1000 450 450)
(G 4062 174835 (-53390) 8884 84087 (-870) (-1000) 870 1000 (-1000) (-1000) 1000 1000 1000 1000 510 510))
(G 4062 174835 (-52897) 9251 84358 (-870) (-1000) 870 1000 (-1000) (-1000) 1000 1000 1000 1000 450 450))
(G 3873 175162 (-52726) 9870 84395 (-870) (-1000) 870 1000 (-1000) (-1000) 1000 1000 1000 1000 450 450)))))
(G 3873 175162 (-51809) 10171 84926 (-900) 900 (-1000) 1000 (-1000) (-1000) (-1000) (-1000) 1000 (-500) (-1000) 500)))
(.fork 0 2
(.fork 1 2
(.fork 2 5
(G 3873 175162 (-52041) 9387 84874 (-900) 900 (-1000) 1000 (-1000) (-1000) (-1000) (-1000) 1000 (-500) (-1000) 500)
(.fork 2 4
(G 3873 175162 (-51764) 8942 85091 (-870) (-1000) 870 1000 (-1000) (-1000) 1000 1000 1000 1000 450 450)
(.fork 2 3
(G 3873 175162 (-52204) 9748 84733 (-870) (-1000) 870 1000 (-1000) (-1000) 1000 1000 1000 1000 450 450)
(.fork 0 2
(.fork 1 2
(.fork 2 5
(G 4062 174835 (-53191) 8990 84201 (-870) (-1000) 870 1000 (-1000) (-1000) 1000 1000 1000 1000 450 450)
(G 4062 174835 (-53404) 8670 84100 (-870) (-1000) 870 1000 (-1000) (-1000) 1000 1000 1000 1000 510 510))
(G 4062 174835 (-52790) 9055 84447 (-870) (-1000) 870 1000 (-1000) (-1000) 1000 1000 1000 1000 450 450))
(G 4062 174835 (-52373) 9122 84698 (-870) (-1000) 870 1000 (-1000) (-1000) 1000 1000 1000 1000 450 450)))))
(G 3873 175162 (-51570) 9742 85121 (-900) 900 (-1000) 1000 (-1000) (-1000) (-1000) (-1000) 1000 (-500) (-1000) 500))
(G 3873 175162 (-51065) 10107 85383 (-900) 900 (-1000) 1000 (-1000) (-1000) (-1000) (-1000) 1000 (-500) (-1000) 500)))
theorem k40982 : Valid (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (root ![1,2,3,4,0] 2) 0 5) 1 5) 5 2) 4 2) 2 3) 0 3) 1 3) 5 3) 4 3) 0 3) 1 3) 5 3) 2 3) 4 3) 3 2) 5 2) 1 2) 0 2) 4 2) 2 3) := sound (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (root ![1,2,3,4,0] 2) 0 5) 1 5) 5 2) 4 2) 2 3) 0 3) 1 3) 5 3) 4 3) 0 3) 1 3) 5 3) 2 3) 4 3) 3 2) 5 2) 1 2) 0 2) 4 2) 2 3) w40981 (by decide +kernel)
def w40983 : Proof := (.fork 0 3
(.fork 1 3
(.fork 3 5
(G 4243 174522 (-51474) 8176 85344 (-900) 900 (-1000) 1000 (-1000) (-1000) (-1000) (-1000) 1000 (-500) (-1000) 500)
(.fork 2 3
(.fork 3 4
(G 4243 174522 (-51784) 7971 85176 (-870) (-1000) 870 1000 (-1000) (-1000) 1000 1000 1000 1000 450 450)
(.fork 0 3
(.fork 1 3
(.fork 3 5
(G 4243 174522 (-52941) 8442 84416 (-870) (-1000) 870 1000 (-1000) (-1000) 1000 1000 1000 1000 450 450)
(G 4243 174522 (-51721) 7997 85211 (-870) (-1000) 870 1000 (-1000) (-1000) 1000 1000 1000 1000 510 510))
(G 4243 174522 (-52539) 8505 84660 (-870) (-1000) 870 1000 (-1000) (-1000) 1000 1000 1000 1000 450 450))
(G 4243 174522 (-52123) 8571 84910 (-870) (-1000) 870 1000 (-1000) (-1000) 1000 1000 1000 1000 450 450)))
(G 4243 174522 (-51120) 7973 85575 (-870) (-1000) 870 1000 (-1000) (-1000) 1000 1000 1000 1000 450 450)))
(G 4243 174522 (-51008) 8527 85589 (-900) 900 (-1000) 1000 (-1000) (-1000) (-1000) (-1000) 1000 (-500) (-1000) 500))
(G 4243 174522 (-50507) 8890 85849 (-900) 900 (-1000) 1000 (-1000) (-1000) (-1000) (-1000) 1000 (-500) (-1000) 500))
theorem k40984 : Valid (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (root ![1,2,3,4,0] 2) 0 5) 1 5) 5 2) 4 2) 2 3) 0 3) 1 3) 5 3) 4 3) 0 3) 1 3) 5 3) 2 3) 4 3) 3 2) 5 2) 1 2) 0 2) 4 2) 3 2) 2 5) := sound (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (root ![1,2,3,4,0] 2) 0 5) 1 5) 5 2) 4 2) 2 3) 0 3) 1 3) 5 3) 4 3) 0 3) 1 3) 5 3) 2 3) 4 3) 3 2) 5 2) 1 2) 0 2) 4 2) 3 2) 2 5) w40983 (by decide +kernel)
def w40985 : Proof := (.fork 0 3
(.fork 1 3
(.fork 3 5
(G 4243 174522 (-51959) 6639 85183 (-870) (-1000) 870 1000 (-1000) (-1000) 1000 1000 1000 1000 450 450)
(G 4243 174522 (-51926) 6480 85216 (-870) (-1000) 870 1000 (-1000) (-1000) 1000 1000 1000 1000 510 510))
(G 4243 174522 (-51458) 6491 85498 (-870) (-1000) 870 1000 (-1000) (-1000) 1000 1000 1000 1000 450 450))
(G 4243 174522 (-50600) 4010 86160 (-900) (-1000) 900 1000 (-1000) (-1000) 1000 1000 1000 1000 500 500))
theorem k40986 : Valid (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (root ![1,2,3,4,0] 2) 0 5) 1 5) 5 2) 4 2) 2 3) 0 3) 1 3) 5 3) 4 3) 0 3) 1 3) 5 3) 2 3) 4 3) 3 2) 5 2) 1 2) 0 2) 4 2) 3 2) 5 2) 1 2) 0 2) 2 4) := sound (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (root ![1,2,3,4,0] 2) 0 5) 1 5) 5 2) 4 2) 2 3) 0 3) 1 3) 5 3) 4 3) 0 3) 1 3) 5 3) 2 3) 4 3) 3 2) 5 2) 1 2) 0 2) 4 2) 3 2) 5 2) 1 2) 0 2) 2 4) w40985 (by decide +kernel)
def w40987 : Proof := (.fork 0 3
(.fork 1 3
(.fork 3 5
(.fork 2 5
(G 4416 174223 (-52044) 6662 85129 (-870) (-1000) 870 1000 (-1000) (-1000) 1000 1000 1000 1000 450 450)
(G 4416 174223 (-50947) 6784 85781 (-860) (-1000) 860 1000 (-1000) (-1000) 1000 1000 1000 1000 490 490))
(G 4243 174522 (-52982) 7214 84504 (-860) (-1000) 860 1000 (-1000) (-1000) 1000 1000 1000 1000 490 490))
(.fork 1 2
(.fork 2 5
(G 4416 174223 (-51941) 6451 85209 (-870) (-1000) 870 1000 (-1000) (-1000) 1000 1000 1000 1000 450 450)
(G 4416 174223 (-50837) 6558 85864 (-860) (-1000) 860 1000 (-1000) (-1000) 1000 1000 1000 1000 490 490))
(G 4416 174223 (-51544) 6507 85445 (-870) (-1000) 870 1000 (-1000) (-1000) 1000 1000 1000 1000 450 450)))
(.fork 0 2
(.fork 1 2
(.fork 2 5
(G 4416 174223 (-51828) 6240 85293 (-870) (-1000) 870 1000 (-1000) (-1000) 1000 1000 1000 1000 450 450)
(G 4416 174223 (-50717) 6330 85952 (-860) (-1000) 860 1000 (-1000) (-1000) 1000 1000 1000 1000 490 490))
(G 4416 174223 (-51432) 6295 85529 (-870) (-1000) 870 1000 (-1000) (-1000) 1000 1000 1000 1000 450 450))
(G 4416 174223 (-51020) 6353 85771 (-870) (-1000) 870 1000 (-1000) (-1000) 1000 1000 1000 1000 450 450)))
theorem k40988 : Valid (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (root ![1,2,3,4,0] 2) 0 5) 1 5) 5 2) 4 2) 2 3) 0 3) 1 3) 5 3) 4 3) 0 3) 1 3) 5 3) 2 3) 4 3) 3 2) 5 2) 1 2) 0 2) 4 2) 3 2) 5 2) 1 2) 0 2) 4 2) 2 3) := sound (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (root ![1,2,3,4,0] 2) 0 5) 1 5) 5 2) 4 2) 2 3) 0 3) 1 3) 5 3) 4 3) 0 3) 1 3) 5 3) 2 3) 4 3) 3 2) 5 2) 1 2) 0 2) 4 2) 3 2) 5 2) 1 2) 0 2) 4 2) 2 3) w40987 (by decide +kernel)
def w40989 : Proof := (.fork 2 5
(.fork 0 3
(.fork 1 3
(.fork 3 5
(G 4583 173934 (-51566) 5668 85492 (-870) (-1000) 870 1000 (-1000) (-1000) 1000 1000 1000 1000 450 450)
(.fork 2 3
(G 4583 173934 (-51083) 5897 85766 (-860) (-1000) 860 1000 (-1000) (-1000) 1000 1000 1000 1000 480 480)
(G 4583 173934 (-52118) 5484 85168 (-870) (-1000) 870 1000 (-1000) (-1000) 1000 1000 1000 1000 450 450)))
(G 4583 173934 (-51171) 5721 85725 (-870) (-1000) 870 1000 (-1000) (-1000) 1000 1000 1000 1000 450 450))
(G 4583 173934 (-50760) 5778 85965 (-870) (-1000) 870 1000 (-1000) (-1000) 1000 1000 1000 1000 450 450))
(.fork 1 2
(.fork 0 2
(.fork 2 4
(.fork 0 3
(.fork 1 3
(.fork 3 5
(G 4583 173934 (-52504) 4836 84970 (-870) (-1000) 870 1000 (-1000) (-1000) 1000 1000 1000 1000 450 450)
(G 4583 173934 (-51489) 5201 85568 (-860) (-1000) 860 1000 (-1000) (-1000) 1000 1000 1000 1000 480 480))
(G 4583 173934 (-52254) 4748 85129 (-870) (-1000) 870 1000 (-1000) (-1000) 1000 1000 1000 1000 450 450))
(G 4583 173934 (-51997) 4661 85291 (-870) (-1000) 870 1000 (-1000) (-1000) 1000 1000 1000 1000 450 450))
(.fork 2 3
(.fork 0 3
(.fork 1 3
(.fork 3 5
(.fork 2 5
(G 4664 173795 (-52546) 4835 84944 (-870) (-1000) 870 1000 (-1000) (-1000) 1000 1000 1000 1000 450 450)
(G 4664 173795 (-51407) 4973 85630 (-860) (-1000) 860 1000 (-1000) (-1000) 1000 1000 1000 1000 480 480))
(G 4583 173934 (-51755) 5254 85404 (-860) (-1000) 860 1000 (-1000) (-1000) 1000 1000 1000 1000 480 480))
(.fork 1 2
(.fork 2 5
(G 4664 173795 (-52492) 4726 84984 (-870) (-1000) 870 1000 (-1000) (-1000) 1000 1000 1000 1000 450 450)
(G 4664 173795 (-51351) 4858 85671 (-860) (-1000) 860 1000 (-1000) (-1000) 1000 1000 1000 1000 480 480))
(G 4664 173795 (-52298) 4745 85102 (-870) (-1000) 870 1000 (-1000) (-1000) 1000 1000 1000 1000 450 450)))
(.fork 0 2
(.fork 1 2
(.fork 2 5
(G 4664 173795 (-52433) 4617 85026 (-870) (-1000) 870 1000 (-1000) (-1000) 1000 1000 1000 1000 450 450)
(G 4664 173795 (-51290) 4742 85714 (-860) (-1000) 860 1000 (-1000) (-1000) 1000 1000 1000 1000 480 480))
(G 4664 173795 (-52239) 4636 85144 (-870) (-1000) 870 1000 (-1000) (-1000) 1000 1000 1000 1000 450 450))
(G 4664 173795 (-52038) 4656 85266 (-870) (-1000) 870 1000 (-1000) (-1000) 1000 1000 1000 1000 450 450)))
(.fork 2 5
(G 4744 173657 (-52204) 4760 85159 (-860) (-1000) 860 1000 (-1000) (-1000) 1000 1000 1000 1000 470 470)
(.fork 1 2
(.fork 0 2
(G 4744 173657 (-51378) 4803 85658 (-850) (-1000) 850 1000 (-1000) (-1000) 1000 1000 1000 1000 460 460)
(G 4744 173657 (-52260) 4461 85141 (-860) (-1000) 860 1000 (-1000) (-1000) 1000 1000 1000 1000 470 470))
(G 4744 173657 (-52233) 4608 85150 (-860) (-1000) 860 1000 (-1000) (-1000) 1000 1000 1000 1000 470 470)))))
(.fork 0 3
(.fork 2 3
(.fork 1 3
(.fork 3 5
(G 4583 173934 (-52406) 5224 85008 (-870) (-1000) 870 1000 (-1000) (-1000) 1000 1000 1000 1000 450 450)
(G 4583 173934 (-51384) 5616 85605 (-860) (-1000) 860 1000 (-1000) (-1000) 1000 1000 1000 1000 480 480))
(G 4583 173934 (-52155) 5138 85167 (-870) (-1000) 870 1000 (-1000) (-1000) 1000 1000 1000 1000 450 450))
(G 4583 173934 (-51897) 5052 85330 (-870) (-1000) 870 1000 (-1000) (-1000) 1000 1000 1000 1000 450 450))
(G 4583 173934 (-51351) 5232 85649 (-870) (-1000) 870 1000 (-1000) (-1000) 1000 1000 1000 1000 450 450)))
(.fork 0 3
(.fork 1 3
(.fork 2 3
(.fork 3 5
(G 4583 173934 (-52266) 5353 85086 (-870) (-1000) 870 1000 (-1000) (-1000) 1000 1000 1000 1000 450 450)
(G 4583 173934 (-51238) 5756 85683 (-860) (-1000) 860 1000 (-1000) (-1000) 1000 1000 1000 1000 480 480))
(G 4583 173934 (-52015) 5268 85245 (-870) (-1000) 870 1000 (-1000) (-1000) 1000 1000 1000 1000 450 450))
(G 4583 173934 (-51473) 5450 85562 (-870) (-1000) 870 1000 (-1000) (-1000) 1000 1000 1000 1000 450 450))
(G 4583 173934 (-51065) 5502 85803 (-870) (-1000) 870 1000 (-1000) (-1000) 1000 1000 1000 1000 450 450))))
theorem k40990 : Valid (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (root ![1,2,3,4,0] 2) 0 5) 1 5) 5 2) 4 2) 2 3) 0 3) 1 3) 5 3) 4 3) 0 3) 1 3) 5 3) 2 3) 4 3) 3 2) 5 2) 1 2) 0 2) 4 2) 3 2) 5 2) 1 2) 0 2) 4 2) 3 2) := sound (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (root ![1,2,3,4,0] 2) 0 5) 1 5) 5 2) 4 2) 2 3) 0 3) 1 3) 5 3) 4 3) 0 3) 1 3) 5 3) 2 3) 4 3) 3 2) 5 2) 1 2) 0 2) 4 2) 3 2) 5 2) 1 2) 0 2) 4 2) 3 2) w40989 (by decide +kernel)
theorem k40991 : Valid (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (root ![1,2,3,4,0] 2) 0 5) 1 5) 5 2) 4 2) 2 3) 0 3) 1 3) 5 3) 4 3) 0 3) 1 3) 5 3) 2 3) 4 3) 3 2) 5 2) 1 2) 0 2) 4 2) 3 2) 5 2) 1 2) 0 2) 4 2) := glue (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (root ![1,2,3,4,0] 2) 0 5) 1 5) 5 2) 4 2) 2 3) 0 3) 1 3) 5 3) 4 3) 0 3) 1 3) 5 3) 2 3) 4 3) 3 2) 5 2) 1 2) 0 2) 4 2) 3 2) 5 2) 1 2) 0 2) 4 2) 2 3 k40988 k40990 (by decide +kernel)
theorem k40992 : Valid (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (root ![1,2,3,4,0] 2) 0 5) 1 5) 5 2) 4 2) 2 3) 0 3) 1 3) 5 3) 4 3) 0 3) 1 3) 5 3) 2 3) 4 3) 3 2) 5 2) 1 2) 0 2) 4 2) 3 2) 5 2) 1 2) 0 2) := glue (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (root ![1,2,3,4,0] 2) 0 5) 1 5) 5 2) 4 2) 2 3) 0 3) 1 3) 5 3) 4 3) 0 3) 1 3) 5 3) 2 3) 4 3) 3 2) 5 2) 1 2) 0 2) 4 2) 3 2) 5 2) 1 2) 0 2) 2 4 k40986 k40991 (by decide +kernel)
def w40993 : Proof := (.fork 0 3
(.fork 2 3
(.fork 1 3
(.fork 3 5
(G 4243 174522 (-51733) 7429 85255 (-870) (-1000) 870 1000 (-1000) (-1000) 1000 1000 1000 1000 450 450)
(.fork 3 4
(G 4243 174522 (-52389) 7443 84853 (-870) (-1000) 870 1000 (-1000) (-1000) 1000 1000 1000 1000 450 450)
(.fork 0 3
(G 4243 174522 (-51541) 7548 85362 (-870) (-1000) 870 1000 (-1000) (-1000) 1000 1000 1000 1000 510 510)
(G 4243 174522 (-52735) 8038 84584 (-870) (-1000) 870 1000 (-1000) (-1000) 1000 1000 1000 1000 450 450))))
(G 4243 174522 (-51227) 7288 85573 (-870) (-1000) 870 1000 (-1000) (-1000) 1000 1000 1000 1000 450 450))
(G 4243 174522 (-50370) 4861 86251 (-900) (-1000) 900 1000 (-1000) (-1000) 1000 1000 1000 1000 500 500))
(G 4243 174522 (-2344) 52858 84856 1000 500 500 1000 (-1000) (-1000) 1000 1000 1000 (-900) (-1000) 900))
theorem k40994 : Valid (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (root ![1,2,3,4,0] 2) 0 5) 1 5) 5 2) 4 2) 2 3) 0 3) 1 3) 5 3) 4 3) 0 3) 1 3) 5 3) 2 3) 4 3) 3 2) 5 2) 1 2) 0 2) 4 2) 3 2) 5 2) 1 2) 2 0) := sound (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (root ![1,2,3,4,0] 2) 0 5) 1 5) 5 2) 4 2) 2 3) 0 3) 1 3) 5 3) 4 3) 0 3) 1 3) 5 3) 2 3) 4 3) 3 2) 5 2) 1 2) 0 2) 4 2) 3 2) 5 2) 1 2) 2 0) w40993 (by decide +kernel)
theorem k40995 : Valid (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (root ![1,2,3,4,0] 2) 0 5) 1 5) 5 2) 4 2) 2 3) 0 3) 1 3) 5 3) 4 3) 0 3) 1 3) 5 3) 2 3) 4 3) 3 2) 5 2) 1 2) 0 2) 4 2) 3 2) 5 2) 1 2) := glue (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (root ![1,2,3,4,0] 2) 0 5) 1 5) 5 2) 4 2) 2 3) 0 3) 1 3) 5 3) 4 3) 0 3) 1 3) 5 3) 2 3) 4 3) 3 2) 5 2) 1 2) 0 2) 4 2) 3 2) 5 2) 1 2) 0 2 k40992 k40994 (by decide +kernel)
def w40996 : Proof := (.fork 0 3
(.fork 1 3
(.fork 2 3
(.fork 3 5
(G 4243 174522 (-51436) 7699 85411 (-870) (-1000) 870 1000 (-1000) (-1000) 1000 1000 1000 1000 450 450)
(.fork 3 4
(G 4243 174522 (-52096) 7705 85010 (-870) (-1000) 870 1000 (-1000) (-1000) 1000 1000 1000 1000 450 450)
(.fork 0 3
(.fork 1 3
(G 4243 174522 (-51608) 7772 85301 (-870) (-1000) 870 1000 (-1000) (-1000) 1000 1000 1000 1000 510 510)
(G 4243 174522 (-52852) 8240 84491 (-870) (-1000) 870 1000 (-1000) (-1000) 1000 1000 1000 1000 450 450))
(G 4243 174522 (-52438) 8302 84742 (-870) (-1000) 870 1000 (-1000) (-1000) 1000 1000 1000 1000 450 450))))
(G 4243 174522 (-50929) 7562 85727 (-870) (-1000) 870 1000 (-1000) (-1000) 1000 1000 1000 1000 450 450))
(G 4243 174522 (-51278) 7707 85505 (-900) 900 (-1000) 1000 (-1000) (-1000) (-1000) (-1000) 1000 (-500) (-1000) 500))
(G 4243 174522 (-50783) 8061 85768 (-900) 900 (-1000) 1000 (-1000) (-1000) (-1000) (-1000) 1000 (-500) (-1000) 500))
theorem k40997 : Valid (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (root ![1,2,3,4,0] 2) 0 5) 1 5) 5 2) 4 2) 2 3) 0 3) 1 3) 5 3) 4 3) 0 3) 1 3) 5 3) 2 3) 4 3) 3 2) 5 2) 1 2) 0 2) 4 2) 3 2) 5 2) 2 1) := sound (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (root ![1,2,3,4,0] 2) 0 5) 1 5) 5 2) 4 2) 2 3) 0 3) 1 3) 5 3) 4 3) 0 3) 1 3) 5 3) 2 3) 4 3) 3 2) 5 2) 1 2) 0 2) 4 2) 3 2) 5 2) 2 1) w40996 (by decide +kernel)
theorem k40998 : Valid (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (root ![1,2,3,4,0] 2) 0 5) 1 5) 5 2) 4 2) 2 3) 0 3) 1 3) 5 3) 4 3) 0 3) 1 3) 5 3) 2 3) 4 3) 3 2) 5 2) 1 2) 0 2) 4 2) 3 2) 5 2) := glue (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (root ![1,2,3,4,0] 2) 0 5) 1 5) 5 2) 4 2) 2 3) 0 3) 1 3) 5 3) 4 3) 0 3) 1 3) 5 3) 2 3) 4 3) 3 2) 5 2) 1 2) 0 2) 4 2) 3 2) 5 2) 1 2 k40995 k40997 (by decide +kernel)
theorem k40999 : Valid (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (root ![1,2,3,4,0] 2) 0 5) 1 5) 5 2) 4 2) 2 3) 0 3) 1 3) 5 3) 4 3) 0 3) 1 3) 5 3) 2 3) 4 3) 3 2) 5 2) 1 2) 0 2) 4 2) 3 2) := glue (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (root ![1,2,3,4,0] 2) 0 5) 1 5) 5 2) 4 2) 2 3) 0 3) 1 3) 5 3) 4 3) 0 3) 1 3) 5 3) 2 3) 4 3) 3 2) 5 2) 1 2) 0 2) 4 2) 3 2) 2 5 k40984 k40998 (by decide +kernel)
theorem k41000 : Valid (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (root ![1,2,3,4,0] 2) 0 5) 1 5) 5 2) 4 2) 2 3) 0 3) 1 3) 5 3) 4 3) 0 3) 1 3) 5 3) 2 3) 4 3) 3 2) 5 2) 1 2) 0 2) 4 2) := glue (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (root ![1,2,3,4,0] 2) 0 5) 1 5) 5 2) 4 2) 2 3) 0 3) 1 3) 5 3) 4 3) 0 3) 1 3) 5 3) 2 3) 4 3) 3 2) 5 2) 1 2) 0 2) 4 2) 2 3 k40982 k40999 (by decide +kernel)
theorem k41001 : Valid (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (root ![1,2,3,4,0] 2) 0 5) 1 5) 5 2) 4 2) 2 3) 0 3) 1 3) 5 3) 4 3) 0 3) 1 3) 5 3) 2 3) 4 3) 3 2) 5 2) 1 2) 0 2) := glue (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (root ![1,2,3,4,0] 2) 0 5) 1 5) 5 2) 4 2) 2 3) 0 3) 1 3) 5 3) 4 3) 0 3) 1 3) 5 3) 2 3) 4 3) 3 2) 5 2) 1 2) 0 2) 2 4 k40980 k41000 (by decide +kernel)
def w41002 : Proof := (.fork 0 3
(.fork 2 4
(.fork 4 5
(.fork 3 5
(G 3464 175871 (-4729) 54279 83854 1000 500 500 1000 (-1000) (-1000) 1000 1000 1000 (-900) (-1000) 900)
(G 3464 175871 (-9247) 51881 84987 (-600) 600 (-1000) 1000 (-1000) (-1000) (-1000) 1000 (-1000) (-860) (-1000) 860))
(G 3464 175871 (-9155) 52266 84761 (-600) 600 (-1000) 1000 (-1000) (-1000) (-1000) 1000 (-1000) (-860) (-1000) 860))
(.fork 2 3
(.fork 3 5
(G 3464 175871 (-5283) 54279 83821 1000 500 500 1000 (-1000) (-1000) 1000 1000 1000 (-900) (-1000) 900)
(G 3464 175871 (-9399) 51772 85037 (-600) 600 (-1000) 1000 (-1000) (-1000) (-1000) 1000 (-1000) (-860) (-1000) 860))
(G 3464 175871 (-4497) 53799 84175 1000 500 500 1000 (-1000) (-1000) 1000 1000 1000 (-900) (-1000) 900)))
(G 3464 175871 (-53885) 5666 84049 (-1000) (-1000) 1000 1000 (-1000) (-1000) 1000 1000 1000 1000 400 400))
theorem k41003 : Valid (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (root ![1,2,3,4,0] 2) 0 5) 1 5) 5 2) 4 2) 2 3) 0 3) 1 3) 5 3) 4 3) 0 3) 1 3) 5 3) 2 3) 4 3) 3 2) 5 2) 1 2) 2 0) := sound (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (root ![1,2,3,4,0] 2) 0 5) 1 5) 5 2) 4 2) 2 3) 0 3) 1 3) 5 3) 4 3) 0 3) 1 3) 5 3) 2 3) 4 3) 3 2) 5 2) 1 2) 2 0) w41002 (by decide +kernel)
theorem k41004 : Valid (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (root ![1,2,3,4,0] 2) 0 5) 1 5) 5 2) 4 2) 2 3) 0 3) 1 3) 5 3) 4 3) 0 3) 1 3) 5 3) 2 3) 4 3) 3 2) 5 2) 1 2) := glue (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (root ![1,2,3,4,0] 2) 0 5) 1 5) 5 2) 4 2) 2 3) 0 3) 1 3) 5 3) 4 3) 0 3) 1 3) 5 3) 2 3) 4 3) 3 2) 5 2) 1 2) 0 2 k41001 k41003 (by decide +kernel)
def w41005 : Proof := (.fork 0 3
(.fork 1 3
(.fork 4 5
(.fork 3 5
(G 3464 175871 (-52673) 13079 83991 (-900) (-1000) 900 1000 (-1000) (-1000) (-1000) 1000 (-1000) (-500) 500 (-1000))
(G 3464 175871 (-9298) 51894 84974 (-600) 600 (-1000) 1000 (-1000) (-1000) (-1000) 1000 (-1000) (-860) (-1000) 860))
(G 3464 175871 (-9179) 52228 84782 (-600) 600 (-1000) 1000 (-1000) (-1000) (-1000) 1000 (-1000) (-860) (-1000) 860))
(G 3464 175871 (-54365) 6382 83688 (-1000) (-1000) 1000 1000 (-1000) (-1000) 1000 1000 1000 1000 400 400))
(G 3464 175871 (-52670) 6621 84747 (-1000) (-1000) 1000 1000 (-1000) (-1000) 1000 1000 1000 1000 400 400))
theorem k41006 : Valid (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (root ![1,2,3,4,0] 2) 0 5) 1 5) 5 2) 4 2) 2 3) 0 3) 1 3) 5 3) 4 3) 0 3) 1 3) 5 3) 2 3) 4 3) 3 2) 5 2) 2 1) := sound (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (root ![1,2,3,4,0] 2) 0 5) 1 5) 5 2) 4 2) 2 3) 0 3) 1 3) 5 3) 4 3) 0 3) 1 3) 5 3) 2 3) 4 3) 3 2) 5 2) 2 1) w41005 (by decide +kernel)
theorem k41007 : Valid (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (root ![1,2,3,4,0] 2) 0 5) 1 5) 5 2) 4 2) 2 3) 0 3) 1 3) 5 3) 4 3) 0 3) 1 3) 5 3) 2 3) 4 3) 3 2) 5 2) := glue (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (root ![1,2,3,4,0] 2) 0 5) 1 5) 5 2) 4 2) 2 3) 0 3) 1 3) 5 3) 4 3) 0 3) 1 3) 5 3) 2 3) 4 3) 3 2) 5 2) 1 2 k41004 k41006 (by decide +kernel)
theorem k41008 : Valid (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (root ![1,2,3,4,0] 2) 0 5) 1 5) 5 2) 4 2) 2 3) 0 3) 1 3) 5 3) 4 3) 0 3) 1 3) 5 3) 2 3) 4 3) 3 2) := glue (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (root ![1,2,3,4,0] 2) 0 5) 1 5) 5 2) 4 2) 2 3) 0 3) 1 3) 5 3) 4 3) 0 3) 1 3) 5 3) 2 3) 4 3) 3 2) 2 5 k40978 k41007 (by decide +kernel)
theorem k41009 : Valid (split (split (split (split (split (split (split (split (split (split (split (split (split (split (root ![1,2,3,4,0] 2) 0 5) 1 5) 5 2) 4 2) 2 3) 0 3) 1 3) 5 3) 4 3) 0 3) 1 3) 5 3) 2 3) 4 3) := glue (split (split (split (split (split (split (split (split (split (split (split (split (split (split (root ![1,2,3,4,0] 2) 0 5) 1 5) 5 2) 4 2) 2 3) 0 3) 1 3) 5 3) 4 3) 0 3) 1 3) 5 3) 2 3) 4 3) 2 3 k40976 k41008 (by decide +kernel)
theorem k41010 : Valid (split (split (split (split (split (split (split (split (split (split (split (split (split (root ![1,2,3,4,0] 2) 0 5) 1 5) 5 2) 4 2) 2 3) 0 3) 1 3) 5 3) 4 3) 0 3) 1 3) 5 3) 2 3) := glue (split (split (split (split (split (split (split (split (split (split (split (split (split (root ![1,2,3,4,0] 2) 0 5) 1 5) 5 2) 4 2) 2 3) 0 3) 1 3) 5 3) 4 3) 0 3) 1 3) 5 3) 2 3) 3 4 k40974 k41009 (by decide +kernel)
def w41011 : Proof := (G 3464 175871 (-41238) 69810 58532 (-1000) 1000 (-1000) (-1000) 1000 (-1000) 1000 1000 1000 1000 (-1000) (-1000))
theorem k41012 : Valid (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (root ![1,2,3,4,0] 2) 0 5) 1 5) 5 2) 4 2) 2 3) 0 3) 1 3) 5 3) 4 3) 0 3) 1 3) 5 3) 3 2) 2 5) 3 4) := sound (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (root ![1,2,3,4,0] 2) 0 5) 1 5) 5 2) 4 2) 2 3) 0 3) 1 3) 5 3) 4 3) 0 3) 1 3) 5 3) 3 2) 2 5) 3 4) w41011 (by decide +kernel)
def w41013 : Proof := (G 3464 175871 (-49199) 3911 86972 (-1000) (-1000) 1000 1000 (-1000) (-1000) 1000 1000 1000 1000 400 400)
theorem k41014 : Valid (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (root ![1,2,3,4,0] 2) 0 5) 1 5) 5 2) 4 2) 2 3) 0 3) 1 3) 5 3) 4 3) 0 3) 1 3) 5 3) 3 2) 2 5) 4 3) 3 5) := sound (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (root ![1,2,3,4,0] 2) 0 5) 1 5) 5 2) 4 2) 2 3) 0 3) 1 3) 5 3) 4 3) 0 3) 1 3) 5 3) 3 2) 2 5) 4 3) 3 5) w41013 (by decide +kernel)
def w41015 : Proof := (.fork 3 5
(G 4243 174522 (-769) 85008 52660 1000 500 500 1000 (-1000) (-1000) (-900) 900 (-1000) 1000 1000 1000)
(.fork 1 3
(.fork 0 3
(.fork 2 3
(.fork 3 4
(G 4583 173934 (-49518) 3878 86793 (-890) (-1000) 890 1000 (-1000) (-1000) 1000 1000 1000 1000 450 450)
(.fork 3 5
(G 4583 173934 (-50553) 4096 86184 (-890) (-1000) 890 1000 (-1000) (-1000) 1000 1000 1000 1000 450 450)
(.fork 1 3
(.fork 0 3
(.fork 3 4
(G 4744 173657 (-51335) 2892 85769 (-890) (-1000) 890 1000 (-1000) (-1000) 1000 1000 1000 1000 450 450)
(.fork 2 3
(.fork 3 5
(G 4744 173657 (-51330) 4078 85724 (-870) (-1000) 870 1000 (-1000) (-1000) 1000 1000 1000 1000 450 450)
(.fork 1 3
(.fork 0 3
(.fork 3 4
(G 4822 173522 (-51711) 3483 85521 (-870) (-1000) 870 1000 (-1000) (-1000) 1000 1000 1000 1000 450 450)
(.fork 2 3
(G 4822 173522 (-50950) 4437 85932 (-850) (-1000) 850 1000 (-1000) (-1000) 1000 1000 1000 1000 460 460)
(G 4822 173522 (-51839) 3501 85443 (-870) (-1000) 870 1000 (-1000) (-1000) 1000 1000 1000 1000 450 450)))
(G 4744 173657 (-51614) 3813 85566 (-870) (-1000) 870 1000 (-1000) (-1000) 1000 1000 1000 1000 450 450))
(G 4744 173657 (-51476) 3944 85642 (-870) (-1000) 870 1000 (-1000) (-1000) 1000 1000 1000 1000 450 450)))
(G 4744 173657 (-51590) 2922 85615 (-890) (-1000) 890 1000 (-1000) (-1000) 1000 1000 1000 1000 450 450)))
(G 4583 173934 (-51135) 3554 85864 (-890) (-1000) 890 1000 (-1000) (-1000) 1000 1000 1000 1000 450 450))
(G 4583 173934 (-50853) 3822 86019 (-890) (-1000) 890 1000 (-1000) (-1000) 1000 1000 1000 1000 450 450))))
(G 4583 173934 262 85257 52261 1000 500 500 1000 (-1000) (-1000) (-900) 900 (-1000) 1000 1000 1000))
(G 4243 174522 (-572) 85023 52637 1000 500 500 1000 (-1000) (-1000) (-900) 900 (-1000) 1000 1000 1000))
(G 4243 174522 (-658) 85028 52628 1000 500 500 1000 (-1000) (-1000) (-900) 900 (-1000) 1000 1000 1000)))
theorem k41016 : Valid (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (root ![1,2,3,4,0] 2) 0 5) 1 5) 5 2) 4 2) 2 3) 0 3) 1 3) 5 3) 4 3) 0 3) 1 3) 5 3) 3 2) 2 5) 4 3) 5 3) 1 3) 0 3) 2 5) 4 5) := sound (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (root ![1,2,3,4,0] 2) 0 5) 1 5) 5 2) 4 2) 2 3) 0 3) 1 3) 5 3) 4 3) 0 3) 1 3) 5 3) 3 2) 2 5) 4 3) 5 3) 1 3) 0 3) 2 5) 4 5) w41015 (by decide +kernel)
def w41017 : Proof := (.fork 1 4
(.fork 3 4
(G 4243 174522 1574 48684 87335 1000 500 500 1000 (-1000) (-1000) 1000 1000 1000 (-900) (-1000) 900)
(.fork 0 3
(.fork 3 5
(G 4583 173934 1319 49634 86803 1000 500 500 1000 (-1000) (-1000) 1000 1000 1000 (-900) (-1000) 900)
(.fork 1 3
(.fork 2 3
(.fork 3 4
(G 4583 173934 (-50239) 2059 86440 (-890) (-1000) 890 1000 (-1000) (-1000) 1000 1000 1000 1000 450 450)
(.fork 0 3
(.fork 3 5
(G 4744 173657 (-50880) 2143 86062 (-890) (-1000) 890 1000 (-1000) (-1000) 1000 1000 1000 1000 450 450)
(.fork 1 3
(.fork 2 3
(.fork 3 4
(G 4744 173657 (-51158) 3043 85870 (-870) (-1000) 870 1000 (-1000) (-1000) 1000 1000 1000 1000 450 450)
(.fork 0 3
(.fork 3 5
(G 4822 173522 (-51482) 3098 85674 (-870) (-1000) 870 1000 (-1000) (-1000) 1000 1000 1000 1000 450 450)
(.fork 1 3
(.fork 2 3
(G 4822 173522 (-50887) 4033 85990 (-850) (-1000) 850 1000 (-1000) (-1000) 1000 1000 1000 1000 460 460)
(G 4822 173522 (-51769) 3113 85500 (-870) (-1000) 870 1000 (-1000) (-1000) 1000 1000 1000 1000 450 450))
(G 4822 173522 (-51645) 3096 85576 (-870) (-1000) 870 1000 (-1000) (-1000) 1000 1000 1000 1000 450 450)))
(G 4744 173657 (-51385) 3424 85719 (-870) (-1000) 870 1000 (-1000) (-1000) 1000 1000 1000 1000 450 450)))
(G 4744 173657 (-51450) 2157 85722 (-890) (-1000) 890 1000 (-1000) (-1000) 1000 1000 1000 1000 450 450))
(G 4744 173657 (-51206) 2134 85868 (-890) (-1000) 890 1000 (-1000) (-1000) 1000 1000 1000 1000 450 450)))
(G 4583 173934 (-50683) 2792 86159 (-890) (-1000) 890 1000 (-1000) (-1000) 1000 1000 1000 1000 450 450)))
(G 4583 173934 1197 50446 86335 1000 500 500 1000 (-1000) (-1000) 1000 1000 1000 (-900) (-1000) 900))
(G 4583 173934 1177 49986 86603 1000 500 500 1000 (-1000) (-1000) 1000 1000 1000 (-900) (-1000) 900)))
(G 4243 174522 665 50127 86527 1000 500 500 1000 (-1000) (-1000) 1000 1000 1000 (-900) (-1000) 900)))
(.fork 1 3
(.fork 0 3
(.fork 2 3
(.fork 3 5
(G 4583 173934 (-48809) 3405 87213 (-890) (-1000) 890 1000 (-1000) (-1000) 1000 1000 1000 1000 450 450)
(.fork 3 4
(G 4583 173934 (-49471) 3358 86841 (-890) (-1000) 890 1000 (-1000) (-1000) 1000 1000 1000 1000 450 450)
(.fork 1 3
(.fork 0 3
(.fork 3 5
(G 4744 173657 (-50971) 2643 85994 (-890) (-1000) 890 1000 (-1000) (-1000) 1000 1000 1000 1000 450 450)
(.fork 3 4
(G 4744 173657 (-51300) 2635 85798 (-890) (-1000) 890 1000 (-1000) (-1000) 1000 1000 1000 1000 450 450)
(.fork 2 3
(.fork 1 3
(.fork 0 3
(.fork 3 5
(G 4822 173522 (-51529) 3354 85636 (-870) (-1000) 870 1000 (-1000) (-1000) 1000 1000 1000 1000 450 450)
(.fork 3 4
(G 4822 173522 (-51693) 3353 85537 (-870) (-1000) 870 1000 (-1000) (-1000) 1000 1000 1000 1000 450 450)
(.fork 2 3
(G 4822 173522 (-50931) 4301 85951 (-850) (-1000) 850 1000 (-1000) (-1000) 1000 1000 1000 1000 460 460)
(G 4822 173522 (-51817) 3371 85461 (-870) (-1000) 870 1000 (-1000) (-1000) 1000 1000 1000 1000 450 450))))
(G 4744 173657 (-51431) 3682 85681 (-870) (-1000) 870 1000 (-1000) (-1000) 1000 1000 1000 1000 450 450))
(G 4744 173657 (-51294) 3814 85758 (-870) (-1000) 870 1000 (-1000) (-1000) 1000 1000 1000 1000 450 450))
(G 4744 173657 (-51547) 2664 85649 (-890) (-1000) 890 1000 (-1000) (-1000) 1000 1000 1000 1000 450 450))))
(G 4583 173934 (-50770) 3302 86090 (-890) (-1000) 890 1000 (-1000) (-1000) 1000 1000 1000 1000 450 450))
(G 4583 173934 (-50489) 3570 86245 (-890) (-1000) 890 1000 (-1000) (-1000) 1000 1000 1000 1000 450 450))))
(G 4583 173934 501 85091 52528 1000 500 500 1000 (-1000) (-1000) (-900) 900 (-1000) 1000 1000 1000))
(G 4243 174522 (-333) 84857 52907 1000 500 500 1000 (-1000) (-1000) (-900) 900 (-1000) 1000 1000 1000))
(G 4243 174522 (-421) 84862 52899 1000 500 500 1000 (-1000) (-1000) (-900) 900 (-1000) 1000 1000 1000)))
theorem k41018 : Valid (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (root ![1,2,3,4,0] 2) 0 5) 1 5) 5 2) 4 2) 2 3) 0 3) 1 3) 5 3) 4 3) 0 3) 1 3) 5 3) 3 2) 2 5) 4 3) 5 3) 1 3) 0 3) 2 5) 5 4) := sound (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (root ![1,2,3,4,0] 2) 0 5) 1 5) 5 2) 4 2) 2 3) 0 3) 1 3) 5 3) 4 3) 0 3) 1 3) 5 3) 3 2) 2 5) 4 3) 5 3) 1 3) 0 3) 2 5) 5 4) w41017 (by decide +kernel)
theorem k41019 : Valid (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (root ![1,2,3,4,0] 2) 0 5) 1 5) 5 2) 4 2) 2 3) 0 3) 1 3) 5 3) 4 3) 0 3) 1 3) 5 3) 3 2) 2 5) 4 3) 5 3) 1 3) 0 3) 2 5) := glue (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (root ![1,2,3,4,0] 2) 0 5) 1 5) 5 2) 4 2) 2 3) 0 3) 1 3) 5 3) 4 3) 0 3) 1 3) 5 3) 3 2) 2 5) 4 3) 5 3) 1 3) 0 3) 2 5) 4 5 k41016 k41018 (by decide +kernel)
def w41020 : Proof := (.fork 2 3
(.fork 3 4
(G 4900 173388 (-38918) 70715 59032 (-1000) 1000 (-1000) (-1000) 1000 (-1000) 1000 1000 1000 1000 (-1000) (-1000))
(.fork 1 3
(.fork 0 3
(.fork 3 5
(G 4900 173388 2781 50063 86522 1000 500 500 1000 (-1000) (-1000) 1000 1000 1000 (-900) (-1000) 900)
(.fork 2 4
(.fork 3 4
(G 4900 173388 (-49540) 945 86861 (-890) (-1000) 890 1000 (-1000) (-1000) 1000 1000 1000 1000 450 450)
(.fork 2 3
(.fork 0 3
(.fork 1 3
(.fork 3 5
(G 4900 173388 (-49596) (-58) 86834 (-900) (-1000) 900 1000 (-1000) (-1000) 1000 1000 1000 1000 500 500)
(.fork 3 4
(G 4900 173388 (-50814) 2491 86091 (-870) (-1000) 870 1000 (-1000) (-1000) 1000 1000 1000 1000 450 450)
(.fork 2 3
(.fork 0 3
(.fork 1 3
(.fork 3 5
(G 4900 173388 (-51596) 2835 85615 (-870) (-1000) 870 1000 (-1000) (-1000) 1000 1000 1000 1000 450 450)
(G 4900 173388 (-51084) 3905 85879 (-850) (-1000) 850 1000 (-1000) (-1000) 1000 1000 1000 1000 450 450))
(G 4900 173388 (-51401) 2852 85731 (-870) (-1000) 870 1000 (-1000) (-1000) 1000 1000 1000 1000 450 450))
(G 4900 173388 (-51202) 2869 85849 (-870) (-1000) 870 1000 (-1000) (-1000) 1000 1000 1000 1000 450 450))
(G 4900 173388 (-50960) 2630 86001 (-870) (-1000) 870 1000 (-1000) (-1000) 1000 1000 1000 1000 450 450))))
(G 4900 173388 (-50703) 1626 86177 (-890) (-1000) 890 1000 (-1000) (-1000) 1000 1000 1000 1000 450 450))
(G 4900 173388 (-50303) 1661 86411 (-890) (-1000) 890 1000 (-1000) (-1000) 1000 1000 1000 1000 450 450))
(G 4900 173388 (-49820) 1196 86698 (-890) (-1000) 890 1000 (-1000) (-1000) 1000 1000 1000 1000 450 450)))
(.fork 2 3
(.fork 3 4
(G 4900 173388 (-49664) 1240 86787 (-890) (-1000) 890 1000 (-1000) (-1000) 1000 1000 1000 1000 450 450)
(.fork 0 3
(.fork 1 3
(.fork 3 5
(G 4900 173388 (-50946) 1644 86034 (-890) (-1000) 890 1000 (-1000) (-1000) 1000 1000 1000 1000 450 450)
(.fork 2 3
(.fork 3 4
(G 4900 173388 (-50887) 2661 86043 (-870) (-1000) 870 1000 (-1000) (-1000) 1000 1000 1000 1000 450 450)
(.fork 0 3
(.fork 1 3
(.fork 3 5
(G 4900 173388 (-51524) 2867 85657 (-870) (-1000) 870 1000 (-1000) (-1000) 1000 1000 1000 1000 450 450)
(G 4900 173388 (-51108) 3938 85863 (-850) (-1000) 850 1000 (-1000) (-1000) 1000 1000 1000 1000 450 450))
(G 4900 173388 (-51329) 2884 85773 (-870) (-1000) 870 1000 (-1000) (-1000) 1000 1000 1000 1000 450 450))
(G 4900 173388 (-51130) 2902 85891 (-870) (-1000) 870 1000 (-1000) (-1000) 1000 1000 1000 1000 450 450)))
(G 4900 173388 (-50593) 2580 86219 (-870) (-1000) 870 1000 (-1000) (-1000) 1000 1000 1000 1000 450 450)))
(G 4900 173388 (-50551) 1676 86266 (-890) (-1000) 890 1000 (-1000) (-1000) 1000 1000 1000 1000 450 450))
(G 4900 173388 (-50149) 1712 86499 (-890) (-1000) 890 1000 (-1000) (-1000) 1000 1000 1000 1000 450 450)))
(G 4900 173388 (-50144) 2413 86486 (-880) (-1000) 880 1000 (-1000) (-1000) 1000 1000 1000 1000 410 410))))
(G 4900 173388 3127 49834 86642 1000 500 500 1000 (-1000) (-1000) 1000 1000 1000 (-900) (-1000) 900))
(G 4900 173388 (-38978) 71341 58234 (-1000) (-1000) 1000 (-1000) (-1000) 1000 1000 1000 1000 1000 (-1000) (-1000))))
(G 4900 173388 (-38232) 70994 59146 (-1000) 1000 (-1000) (-1000) 1000 (-1000) 1000 1000 1000 1000 (-1000) (-1000)))
theorem k41021 : Valid (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (root ![1,2,3,4,0] 2) 0 5) 1 5) 5 2) 4 2) 2 3) 0 3) 1 3) 5 3) 4 3) 0 3) 1 3) 5 3) 3 2) 2 5) 4 3) 5 3) 1 3) 0 3) 5 2) 1 2) 0 2) := sound (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (root ![1,2,3,4,0] 2) 0 5) 1 5) 5 2) 4 2) 2 3) 0 3) 1 3) 5 3) 4 3) 0 3) 1 3) 5 3) 3 2) 2 5) 4 3) 5 3) 1 3) 0 3) 5 2) 1 2) 0 2) w41020 (by decide +kernel)
def w41022 : Proof := (.fork 3 4
(G 4243 174522 2320 49163 87050 1000 500 500 1000 (-1000) (-1000) 1000 1000 1000 (-900) (-1000) 900)
(.fork 0 3
(.fork 2 3
(.fork 1 3
(.fork 3 5
(G 4583 173934 1563 50690 86187 1000 500 500 1000 (-1000) (-1000) 1000 1000 1000 (-900) (-1000) 900)
(.fork 3 4
(G 4583 173934 (-49935) 2168 86613 (-890) (-1000) 890 1000 (-1000) (-1000) 1000 1000 1000 1000 450 450)
(.fork 0 3
(.fork 2 3
(.fork 1 3
(.fork 3 5
(G 4744 173657 (-51304) 2213 85808 (-890) (-1000) 890 1000 (-1000) (-1000) 1000 1000 1000 1000 450 450)
(.fork 3 4
(G 4744 173657 (-51014) 3109 85953 (-870) (-1000) 870 1000 (-1000) (-1000) 1000 1000 1000 1000 450 450)
(.fork 0 3
(.fork 2 3
(.fork 1 3
(.fork 3 5
(G 4822 173522 (-51698) 3146 85542 (-870) (-1000) 870 1000 (-1000) (-1000) 1000 1000 1000 1000 450 450)
(G 4822 173522 (-50815) 4073 86031 (-850) (-1000) 850 1000 (-1000) (-1000) 1000 1000 1000 1000 460 460))
(G 4822 173522 (-51503) 3163 85659 (-870) (-1000) 870 1000 (-1000) (-1000) 1000 1000 1000 1000 450 450))
(G 4822 173522 (-51304) 3181 85778 (-870) (-1000) 870 1000 (-1000) (-1000) 1000 1000 1000 1000 450 450))
(G 4744 173657 (-51242) 3495 85802 (-870) (-1000) 870 1000 (-1000) (-1000) 1000 1000 1000 1000 450 450))))
(G 4744 173657 (-50909) 2247 86042 (-890) (-1000) 890 1000 (-1000) (-1000) 1000 1000 1000 1000 450 450))
(G 4744 173657 (-50506) 2284 86278 (-890) (-1000) 890 1000 (-1000) (-1000) 1000 1000 1000 1000 450 450))
(G 4583 173934 (-50382) 2924 86332 (-890) (-1000) 890 1000 (-1000) (-1000) 1000 1000 1000 1000 450 450))))
(G 4583 173934 1902 50471 86308 1000 500 500 1000 (-1000) (-1000) 1000 1000 1000 (-900) (-1000) 900))
(G 4583 173934 2248 50236 86437 1000 500 500 1000 (-1000) (-1000) 1000 1000 1000 (-900) (-1000) 900))
(G 4243 174522 1383 50624 86228 1000 500 500 1000 (-1000) (-1000) 1000 1000 1000 (-900) (-1000) 900)))
theorem k41023 : Valid (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (root ![1,2,3,4,0] 2) 0 5) 1 5) 5 2) 4 2) 2 3) 0 3) 1 3) 5 3) 4 3) 0 3) 1 3) 5 3) 3 2) 2 5) 4 3) 5 3) 1 3) 0 3) 5 2) 1 2) 2 0) := sound (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (root ![1,2,3,4,0] 2) 0 5) 1 5) 5 2) 4 2) 2 3) 0 3) 1 3) 5 3) 4 3) 0 3) 1 3) 5 3) 3 2) 2 5) 4 3) 5 3) 1 3) 0 3) 5 2) 1 2) 2 0) w41022 (by decide +kernel)
theorem k41024 : Valid (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (root ![1,2,3,4,0] 2) 0 5) 1 5) 5 2) 4 2) 2 3) 0 3) 1 3) 5 3) 4 3) 0 3) 1 3) 5 3) 3 2) 2 5) 4 3) 5 3) 1 3) 0 3) 5 2) 1 2) := glue (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (root ![1,2,3,4,0] 2) 0 5) 1 5) 5 2) 4 2) 2 3) 0 3) 1 3) 5 3) 4 3) 0 3) 1 3) 5 3) 3 2) 2 5) 4 3) 5 3) 1 3) 0 3) 5 2) 1 2) 0 2 k41021 k41023 (by decide +kernel)
def w41025 : Proof := (.fork 1 4
(.fork 3 4
(G 4243 174522 1939 48938 87186 1000 500 500 1000 (-1000) (-1000) 1000 1000 1000 (-900) (-1000) 900)
(.fork 0 3
(.fork 1 3
(.fork 2 3
(.fork 3 5
(G 4583 173934 1376 50575 86257 1000 500 500 1000 (-1000) (-1000) 1000 1000 1000 (-900) (-1000) 900)
(.fork 3 4
(G 4583 173934 (-50092) 2112 86523 (-890) (-1000) 890 1000 (-1000) (-1000) 1000 1000 1000 1000 450 450)
(.fork 0 3
(.fork 1 3
(.fork 2 3
(.fork 3 5
(G 4744 173657 (-51380) 2185 85763 (-890) (-1000) 890 1000 (-1000) (-1000) 1000 1000 1000 1000 450 450)
(.fork 3 4
(G 4744 173657 (-51089) 3075 85910 (-870) (-1000) 870 1000 (-1000) (-1000) 1000 1000 1000 1000 450 450)
(.fork 0 3
(.fork 1 3
(.fork 2 3
(.fork 3 5
(G 4822 173522 (-51735) 3129 85520 (-870) (-1000) 870 1000 (-1000) (-1000) 1000 1000 1000 1000 450 450)
(G 4822 173522 (-50852) 4053 86010 (-850) (-1000) 850 1000 (-1000) (-1000) 1000 1000 1000 1000 460 460))
(G 4822 173522 (-51540) 3146 85637 (-870) (-1000) 870 1000 (-1000) (-1000) 1000 1000 1000 1000 450 450))
(G 4822 173522 (-51415) 3130 85713 (-870) (-1000) 870 1000 (-1000) (-1000) 1000 1000 1000 1000 450 450))
(G 4744 173657 (-51316) 3459 85759 (-870) (-1000) 870 1000 (-1000) (-1000) 1000 1000 1000 1000 450 450))))
(G 4744 173657 (-50986) 2218 85997 (-890) (-1000) 890 1000 (-1000) (-1000) 1000 1000 1000 1000 450 450))
(G 4744 173657 (-50740) 2198 86143 (-890) (-1000) 890 1000 (-1000) (-1000) 1000 1000 1000 1000 450 450))
(G 4583 173934 (-50538) 2857 86242 (-890) (-1000) 890 1000 (-1000) (-1000) 1000 1000 1000 1000 450 450))))
(G 4583 173934 1713 50358 86378 1000 500 500 1000 (-1000) (-1000) 1000 1000 1000 (-900) (-1000) 900))
(G 4583 173934 1680 49896 86646 1000 500 500 1000 (-1000) (-1000) 1000 1000 1000 (-900) (-1000) 900))
(G 4243 174522 1015 50390 86370 1000 500 500 1000 (-1000) (-1000) 1000 1000 1000 (-900) (-1000) 900)))
(.fork 1 3
(.fork 0 3
(.fork 2 3
(.fork 3 5
(G 4583 173934 753 85430 51973 1000 500 500 1000 (-1000) (-1000) (-900) 900 (-1000) 1000 1000 1000)
(.fork 3 4
(G 4583 173934 (-49320) 3432 86924 (-890) (-1000) 890 1000 (-1000) (-1000) 1000 1000 1000 1000 450 450)
(.fork 1 3
(.fork 0 3
(.fork 3 4
(G 4744 173657 (-50830) 2705 86076 (-890) (-1000) 890 1000 (-1000) (-1000) 1000 1000 1000 1000 450 450)
(.fork 2 3
(.fork 3 5
(G 4744 173657 (-51477) 2695 85691 (-890) (-1000) 890 1000 (-1000) (-1000) 1000 1000 1000 1000 450 450)
(.fork 1 3
(.fork 0 3
(.fork 3 4
(G 4822 173522 (-51462) 3389 85675 (-870) (-1000) 870 1000 (-1000) (-1000) 1000 1000 1000 1000 450 450)
(.fork 2 3
(.fork 3 5
(G 4822 173522 (-51783) 3388 85481 (-870) (-1000) 870 1000 (-1000) (-1000) 1000 1000 1000 1000 450 450)
(G 4822 173522 (-50896) 4322 85970 (-850) (-1000) 850 1000 (-1000) (-1000) 1000 1000 1000 1000 460 460))
(G 4822 173522 (-51588) 3406 85599 (-870) (-1000) 870 1000 (-1000) (-1000) 1000 1000 1000 1000 450 450)))
(G 4744 173657 (-51363) 3720 85721 (-870) (-1000) 870 1000 (-1000) (-1000) 1000 1000 1000 1000 450 450))
(G 4744 173657 (-51225) 3853 85797 (-870) (-1000) 870 1000 (-1000) (-1000) 1000 1000 1000 1000 450 450)))
(G 4744 173657 (-51080) 2731 85927 (-890) (-1000) 890 1000 (-1000) (-1000) 1000 1000 1000 1000 450 450)))
(G 4583 173934 (-50624) 3374 86173 (-890) (-1000) 890 1000 (-1000) (-1000) 1000 1000 1000 1000 450 450))
(G 4583 173934 (-50342) 3646 86327 (-890) (-1000) 890 1000 (-1000) (-1000) 1000 1000 1000 1000 450 450))))
(G 4583 173934 1116 85580 51719 1000 500 500 1000 (-1000) (-1000) (-900) 900 (-1000) 1000 1000 1000))
(G 4243 174522 266 85349 52109 1000 500 500 1000 (-1000) (-1000) (-900) 900 (-1000) 1000 1000 1000))
(G 4243 174522 168 85352 52105 1000 500 500 1000 (-1000) (-1000) (-900) 900 (-1000) 1000 1000 1000)))
theorem k41026 : Valid (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (root ![1,2,3,4,0] 2) 0 5) 1 5) 5 2) 4 2) 2 3) 0 3) 1 3) 5 3) 4 3) 0 3) 1 3) 5 3) 3 2) 2 5) 4 3) 5 3) 1 3) 0 3) 5 2) 2 1) := sound (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (root ![1,2,3,4,0] 2) 0 5) 1 5) 5 2) 4 2) 2 3) 0 3) 1 3) 5 3) 4 3) 0 3) 1 3) 5 3) 3 2) 2 5) 4 3) 5 3) 1 3) 0 3) 5 2) 2 1) w41025 (by decide +kernel)
theorem k41027 : Valid (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (root ![1,2,3,4,0] 2) 0 5) 1 5) 5 2) 4 2) 2 3) 0 3) 1 3) 5 3) 4 3) 0 3) 1 3) 5 3) 3 2) 2 5) 4 3) 5 3) 1 3) 0 3) 5 2) := glue (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (root ![1,2,3,4,0] 2) 0 5) 1 5) 5 2) 4 2) 2 3) 0 3) 1 3) 5 3) 4 3) 0 3) 1 3) 5 3) 3 2) 2 5) 4 3) 5 3) 1 3) 0 3) 5 2) 1 2 k41024 k41026 (by decide +kernel)
theorem k41028 : Valid (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (root ![1,2,3,4,0] 2) 0 5) 1 5) 5 2) 4 2) 2 3) 0 3) 1 3) 5 3) 4 3) 0 3) 1 3) 5 3) 3 2) 2 5) 4 3) 5 3) 1 3) 0 3) := glue (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (root ![1,2,3,4,0] 2) 0 5) 1 5) 5 2) 4 2) 2 3) 0 3) 1 3) 5 3) 4 3) 0 3) 1 3) 5 3) 3 2) 2 5) 4 3) 5 3) 1 3) 0 3) 2 5 k41019 k41027 (by decide +kernel)
def w41029 : Proof := (G 3464 175871 (-51614) 1879 85630 (-1000) (-1000) 1000 1000 (-1000) (-1000) 1000 1000 1000 1000 400 400)
theorem k41030 : Valid (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (root ![1,2,3,4,0] 2) 0 5) 1 5) 5 2) 4 2) 2 3) 0 3) 1 3) 5 3) 4 3) 0 3) 1 3) 5 3) 3 2) 2 5) 4 3) 5 3) 1 3) 3 0) := sound (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (root ![1,2,3,4,0] 2) 0 5) 1 5) 5 2) 4 2) 2 3) 0 3) 1 3) 5 3) 4 3) 0 3) 1 3) 5 3) 3 2) 2 5) 4 3) 5 3) 1 3) 3 0) w41029 (by decide +kernel)
theorem k41031 : Valid (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (root ![1,2,3,4,0] 2) 0 5) 1 5) 5 2) 4 2) 2 3) 0 3) 1 3) 5 3) 4 3) 0 3) 1 3) 5 3) 3 2) 2 5) 4 3) 5 3) 1 3) := glue (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (root ![1,2,3,4,0] 2) 0 5) 1 5) 5 2) 4 2) 2 3) 0 3) 1 3) 5 3) 4 3) 0 3) 1 3) 5 3) 3 2) 2 5) 4 3) 5 3) 1 3) 0 3 k41028 k41030 (by decide +kernel)
def w41032 : Proof := (G 3464 175871 (-50469) 2860 86283 (-1000) (-1000) 1000 1000 (-1000) (-1000) 1000 1000 1000 1000 400 400)
theorem k41033 : Valid (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (root ![1,2,3,4,0] 2) 0 5) 1 5) 5 2) 4 2) 2 3) 0 3) 1 3) 5 3) 4 3) 0 3) 1 3) 5 3) 3 2) 2 5) 4 3) 5 3) 3 1) := sound (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (root ![1,2,3,4,0] 2) 0 5) 1 5) 5 2) 4 2) 2 3) 0 3) 1 3) 5 3) 4 3) 0 3) 1 3) 5 3) 3 2) 2 5) 4 3) 5 3) 3 1) w41032 (by decide +kernel)
theorem k41034 : Valid (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (root ![1,2,3,4,0] 2) 0 5) 1 5) 5 2) 4 2) 2 3) 0 3) 1 3) 5 3) 4 3) 0 3) 1 3) 5 3) 3 2) 2 5) 4 3) 5 3) := glue (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (root ![1,2,3,4,0] 2) 0 5) 1 5) 5 2) 4 2) 2 3) 0 3) 1 3) 5 3) 4 3) 0 3) 1 3) 5 3) 3 2) 2 5) 4 3) 5 3) 1 3 k41031 k41033 (by decide +kernel)
theorem k41035 : Valid (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (root ![1,2,3,4,0] 2) 0 5) 1 5) 5 2) 4 2) 2 3) 0 3) 1 3) 5 3) 4 3) 0 3) 1 3) 5 3) 3 2) 2 5) 4 3) := glue (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (root ![1,2,3,4,0] 2) 0 5) 1 5) 5 2) 4 2) 2 3) 0 3) 1 3) 5 3) 4 3) 0 3) 1 3) 5 3) 3 2) 2 5) 4 3) 3 5 k41014 k41034 (by decide +kernel)
theorem k41036 : Valid (split (split (split (split (split (split (split (split (split (split (split (split (split (split (root ![1,2,3,4,0] 2) 0 5) 1 5) 5 2) 4 2) 2 3) 0 3) 1 3) 5 3) 4 3) 0 3) 1 3) 5 3) 3 2) 2 5) := glue (split (split (split (split (split (split (split (split (split (split (split (split (split (split (root ![1,2,3,4,0] 2) 0 5) 1 5) 5 2) 4 2) 2 3) 0 3) 1 3) 5 3) 4 3) 0 3) 1 3) 5 3) 3 2) 2 5) 3 4 k41012 k41035 (by decide +kernel)
def w41037 : Proof := (G 4900 173388 (-36255) 70013 61513 (-1000) 1000 (-1000) (-1000) 1000 (-1000) 1000 1000 1000 1000 (-1000) (-1000))
theorem k41038 : Valid (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (root ![1,2,3,4,0] 2) 0 5) 1 5) 5 2) 4 2) 2 3) 0 3) 1 3) 5 3) 4 3) 0 3) 1 3) 5 3) 3 2) 5 2) 1 2) 0 2) 2 3) 3 4) := sound (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (root ![1,2,3,4,0] 2) 0 5) 1 5) 5 2) 4 2) 2 3) 0 3) 1 3) 5 3) 4 3) 0 3) 1 3) 5 3) 3 2) 5 2) 1 2) 0 2) 2 3) 3 4) w41037 (by decide +kernel)
def w41039 : Proof := (G 4900 173388 (-37902) 70810 59577 (-1000) 1000 (-1000) (-1000) 1000 (-1000) 1000 1000 1000 1000 (-1000) (-1000))
theorem k41040 : Valid (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (root ![1,2,3,4,0] 2) 0 5) 1 5) 5 2) 4 2) 2 3) 0 3) 1 3) 5 3) 4 3) 0 3) 1 3) 5 3) 3 2) 5 2) 1 2) 0 2) 2 3) 4 3) 2 4) 0 3) 1 3) 3 5) := sound (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (root ![1,2,3,4,0] 2) 0 5) 1 5) 5 2) 4 2) 2 3) 0 3) 1 3) 5 3) 4 3) 0 3) 1 3) 5 3) 3 2) 5 2) 1 2) 0 2) 2 3) 4 3) 2 4) 0 3) 1 3) 3 5) w41039 (by decide +kernel)
def w41041 : Proof := (G 4900 173388 (-38592) 70532 59464 (-1000) 1000 (-1000) (-1000) 1000 (-1000) 1000 1000 1000 1000 (-1000) (-1000))
theorem k41042 : Valid (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (root ![1,2,3,4,0] 2) 0 5) 1 5) 5 2) 4 2) 2 3) 0 3) 1 3) 5 3) 4 3) 0 3) 1 3) 5 3) 3 2) 5 2) 1 2) 0 2) 2 3) 4 3) 2 4) 0 3) 1 3) 5 3) 3 4) := sound (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (root ![1,2,3,4,0] 2) 0 5) 1 5) 5 2) 4 2) 2 3) 0 3) 1 3) 5 3) 4 3) 0 3) 1 3) 5 3) 3 2) 5 2) 1 2) 0 2) 2 3) 4 3) 2 4) 0 3) 1 3) 5 3) 3 4) w41041 (by decide +kernel)
def w41043 : Proof := (.fork 1 4
(.fork 4 5
(.fork 3 5
(G 5050 173129 (-49065) (-824) 87132 (-890) (-1000) 890 1000 (-1000) (-1000) 1000 1000 1000 1000 450 450)
(.fork 2 3
(.fork 0 3
(.fork 1 3
(.fork 3 4
(G 4975 173259 (-49970) 1276 86610 (-870) (-1000) 870 1000 (-1000) (-1000) 1000 1000 1000 1000 450 450)
(.fork 3 5
(G 4975 173259 (-50583) 1612 86248 (-870) (-1000) 870 1000 (-1000) (-1000) 1000 1000 1000 1000 450 450)
(.fork 2 3
(.fork 0 3
(.fork 1 3
(.fork 3 4
(G 4938 173322 (-50339) 1549 86392 (-870) (-1000) 870 1000 (-1000) (-1000) 1000 1000 1000 1000 480 480)
(G 4900 173388 (-51089) 3478 85894 (-850) (-1000) 850 1000 (-1000) (-1000) 1000 1000 1000 1000 450 450))
(G 4938 173322 (-50116) 1432 86524 (-870) (-1000) 870 1000 (-1000) (-1000) 1000 1000 1000 1000 480 480))
(G 4938 173322 (-49890) 1317 86656 (-870) (-1000) 870 1000 (-1000) (-1000) 1000 1000 1000 1000 480 480))
(G 4975 173259 (-49794) 1030 86715 (-870) (-1000) 870 1000 (-1000) (-1000) 1000 1000 1000 1000 480 480))))
(G 4975 173259 (-49546) 1063 86856 (-870) (-1000) 870 1000 (-1000) (-1000) 1000 1000 1000 1000 450 450))
(G 4975 173259 (-49117) 854 87102 (-870) (-1000) 870 1000 (-1000) (-1000) 1000 1000 1000 1000 450 450))
(G 5050 173129 (-48944) 314 87203 (-870) (-1000) 870 1000 (-1000) (-1000) 1000 1000 1000 1000 450 450)))
(.fork 3 4
(G 4900 173388 (-48734) 317 87321 (-870) (-1000) 870 1000 (-1000) (-1000) 1000 1000 1000 1000 450 450)
(.fork 2 3
(G 4900 173388 (-1036) 49782 86722 (-470) (-1000) 470 1000 (-1000) (-1000) (-1000) (-1000) 1000 1000 850 850)
(G 4900 173388 (-49137) 415 87094 (-870) (-1000) 870 1000 (-1000) (-1000) 1000 1000 1000 1000 450 450))))
(.fork 1 3
(.fork 3 5
(G 5050 173129 (-49423) (-607) 86931 (-890) (-1000) 890 1000 (-1000) (-1000) 1000 1000 1000 1000 450 450)
(.fork 2 3
(.fork 0 3
(.fork 3 4
(G 4975 173259 (-49907) 1294 86646 (-870) (-1000) 870 1000 (-1000) (-1000) 1000 1000 1000 1000 450 450)
(.fork 1 3
(.fork 3 5
(G 4975 173259 (-50767) 1733 86138 (-870) (-1000) 870 1000 (-1000) (-1000) 1000 1000 1000 1000 450 450)
(.fork 2 3
(.fork 0 3
(.fork 3 4
(G 4938 173322 (-50305) 1560 86411 (-870) (-1000) 870 1000 (-1000) (-1000) 1000 1000 1000 1000 480 480)
(G 4900 173388 (-51108) 3492 85882 (-850) (-1000) 850 1000 (-1000) (-1000) 1000 1000 1000 1000 450 450))
(G 4938 173322 (-50079) 1443 86545 (-870) (-1000) 870 1000 (-1000) (-1000) 1000 1000 1000 1000 480 480))
(G 4975 173259 (-49982) 1155 86605 (-870) (-1000) 870 1000 (-1000) (-1000) 1000 1000 1000 1000 480 480)))
(G 4975 173259 (-50518) 1633 86286 (-870) (-1000) 870 1000 (-1000) (-1000) 1000 1000 1000 1000 450 450)))
(G 4975 173259 (-49475) 1080 86897 (-870) (-1000) 870 1000 (-1000) (-1000) 1000 1000 1000 1000 450 450))
(G 5050 173129 (-49299) 536 87002 (-870) (-1000) 870 1000 (-1000) (-1000) 1000 1000 1000 1000 450 450)))
(G 5050 173129 (-51178) (-116) 85912 (-900) (-1000) 900 1000 (-1000) (-1000) 1000 1000 1000 1000 400 400)))
theorem k41044 : Valid (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (root ![1,2,3,4,0] 2) 0 5) 1 5) 5 2) 4 2) 2 3) 0 3) 1 3) 5 3) 4 3) 0 3) 1 3) 5 3) 3 2) 5 2) 1 2) 0 2) 2 3) 4 3) 2 4) 0 3) 1 3) 5 3) 4 3) 2 3) 0 4) := sound (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (root ![1,2,3,4,0] 2) 0 5) 1 5) 5 2) 4 2) 2 3) 0 3) 1 3) 5 3) 4 3) 0 3) 1 3) 5 3) 3 2) 5 2) 1 2) 0 2) 2 3) 4 3) 2 4) 0 3) 1 3) 5 3) 4 3) 2 3) 0 4) w41043 (by decide +kernel)
def w41045 : Proof := (.fork 0 3
(.fork 1 3
(.fork 3 5
(G 5050 173129 (-49774) (-382) 86732 (-890) (-1000) 890 1000 (-1000) (-1000) 1000 1000 1000 1000 450 450)
(.fork 2 3
(.fork 3 4
(G 4975 173259 (-49827) 1314 86692 (-870) (-1000) 870 1000 (-1000) (-1000) 1000 1000 1000 1000 450 450)
(.fork 0 3
(.fork 1 3
(.fork 3 5
(G 4975 173259 (-50947) 1856 86029 (-870) (-1000) 870 1000 (-1000) (-1000) 1000 1000 1000 1000 450 450)
(.fork 2 3
(.fork 3 4
(G 4938 173322 (-50263) 1571 86436 (-870) (-1000) 870 1000 (-1000) (-1000) 1000 1000 1000 1000 480 480)
(G 4900 173388 (-51127) 3507 85870 (-850) (-1000) 850 1000 (-1000) (-1000) 1000 1000 1000 1000 450 450))
(G 4975 173259 (-50166) 1282 86497 (-870) (-1000) 870 1000 (-1000) (-1000) 1000 1000 1000 1000 480 480)))
(G 4975 173259 (-50698) 1755 86178 (-870) (-1000) 870 1000 (-1000) (-1000) 1000 1000 1000 1000 450 450))
(G 4975 173259 (-50441) 1655 86331 (-870) (-1000) 870 1000 (-1000) (-1000) 1000 1000 1000 1000 450 450)))
(G 5050 173129 (-49648) 765 86802 (-870) (-1000) 870 1000 (-1000) (-1000) 1000 1000 1000 1000 450 450)))
(G 5050 173129 (-50366) 854 86386 (-880) (-1000) 880 1000 (-1000) (-1000) 1000 1000 1000 1000 410 410))
(G 5050 173129 (-49879) 664 86670 (-880) (-1000) 880 1000 (-1000) (-1000) 1000 1000 1000 1000 410 410))
theorem k41046 : Valid (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (root ![1,2,3,4,0] 2) 0 5) 1 5) 5 2) 4 2) 2 3) 0 3) 1 3) 5 3) 4 3) 0 3) 1 3) 5 3) 3 2) 5 2) 1 2) 0 2) 2 3) 4 3) 2 4) 0 3) 1 3) 5 3) 4 3) 2 3) 4 0) := sound (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (root ![1,2,3,4,0] 2) 0 5) 1 5) 5 2) 4 2) 2 3) 0 3) 1 3) 5 3) 4 3) 0 3) 1 3) 5 3) 3 2) 5 2) 1 2) 0 2) 2 3) 4 3) 2 4) 0 3) 1 3) 5 3) 4 3) 2 3) 4 0) w41045 (by decide +kernel)
theorem k41047 : Valid (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (root ![1,2,3,4,0] 2) 0 5) 1 5) 5 2) 4 2) 2 3) 0 3) 1 3) 5 3) 4 3) 0 3) 1 3) 5 3) 3 2) 5 2) 1 2) 0 2) 2 3) 4 3) 2 4) 0 3) 1 3) 5 3) 4 3) 2 3) := glue (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (root ![1,2,3,4,0] 2) 0 5) 1 5) 5 2) 4 2) 2 3) 0 3) 1 3) 5 3) 4 3) 0 3) 1 3) 5 3) 3 2) 5 2) 1 2) 0 2) 2 3) 4 3) 2 4) 0 3) 1 3) 5 3) 4 3) 2 3) 0 4 k41044 k41046 (by decide +kernel)
def w41048 : Proof := (G 4900 173388 (-38680) 70942 58916 (-1000) 1000 (-1000) (-1000) 1000 (-1000) 1000 1000 1000 1000 (-1000) (-1000))
theorem k41049 : Valid (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (root ![1,2,3,4,0] 2) 0 5) 1 5) 5 2) 4 2) 2 3) 0 3) 1 3) 5 3) 4 3) 0 3) 1 3) 5 3) 3 2) 5 2) 1 2) 0 2) 2 3) 4 3) 2 4) 0 3) 1 3) 5 3) 4 3) 3 2) := sound (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (root ![1,2,3,4,0] 2) 0 5) 1 5) 5 2) 4 2) 2 3) 0 3) 1 3) 5 3) 4 3) 0 3) 1 3) 5 3) 3 2) 5 2) 1 2) 0 2) 2 3) 4 3) 2 4) 0 3) 1 3) 5 3) 4 3) 3 2) w41048 (by decide +kernel)
theorem k41050 : Valid (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (root ![1,2,3,4,0] 2) 0 5) 1 5) 5 2) 4 2) 2 3) 0 3) 1 3) 5 3) 4 3) 0 3) 1 3) 5 3) 3 2) 5 2) 1 2) 0 2) 2 3) 4 3) 2 4) 0 3) 1 3) 5 3) 4 3) := glue (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (root ![1,2,3,4,0] 2) 0 5) 1 5) 5 2) 4 2) 2 3) 0 3) 1 3) 5 3) 4 3) 0 3) 1 3) 5 3) 3 2) 5 2) 1 2) 0 2) 2 3) 4 3) 2 4) 0 3) 1 3) 5 3) 4 3) 2 3 k41047 k41049 (by decide +kernel)
theorem k41051 : Valid (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (root ![1,2,3,4,0] 2) 0 5) 1 5) 5 2) 4 2) 2 3) 0 3) 1 3) 5 3) 4 3) 0 3) 1 3) 5 3) 3 2) 5 2) 1 2) 0 2) 2 3) 4 3) 2 4) 0 3) 1 3) 5 3) := glue (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (root ![1,2,3,4,0] 2) 0 5) 1 5) 5 2) 4 2) 2 3) 0 3) 1 3) 5 3) 4 3) 0 3) 1 3) 5 3) 3 2) 5 2) 1 2) 0 2) 2 3) 4 3) 2 4) 0 3) 1 3) 5 3) 3 4 k41042 k41050 (by decide +kernel)
theorem k41052 : Valid (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (root ![1,2,3,4,0] 2) 0 5) 1 5) 5 2) 4 2) 2 3) 0 3) 1 3) 5 3) 4 3) 0 3) 1 3) 5 3) 3 2) 5 2) 1 2) 0 2) 2 3) 4 3) 2 4) 0 3) 1 3) := glue (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (root ![1,2,3,4,0] 2) 0 5) 1 5) 5 2) 4 2) 2 3) 0 3) 1 3) 5 3) 4 3) 0 3) 1 3) 5 3) 3 2) 5 2) 1 2) 0 2) 2 3) 4 3) 2 4) 0 3) 1 3) 3 5 k41040 k41051 (by decide +kernel)
def w41053 : Proof := (G 4900 173388 (-37439) 70820 59857 (-1000) 1000 (-1000) (-1000) 1000 (-1000) 1000 1000 1000 1000 (-1000) (-1000))
theorem k41054 : Valid (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (root ![1,2,3,4,0] 2) 0 5) 1 5) 5 2) 4 2) 2 3) 0 3) 1 3) 5 3) 4 3) 0 3) 1 3) 5 3) 3 2) 5 2) 1 2) 0 2) 2 3) 4 3) 2 4) 0 3) 3 1) := sound (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (root ![1,2,3,4,0] 2) 0 5) 1 5) 5 2) 4 2) 2 3) 0 3) 1 3) 5 3) 4 3) 0 3) 1 3) 5 3) 3 2) 5 2) 1 2) 0 2) 2 3) 4 3) 2 4) 0 3) 3 1) w41053 (by decide +kernel)
theorem k41055 : Valid (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (root ![1,2,3,4,0] 2) 0 5) 1 5) 5 2) 4 2) 2 3) 0 3) 1 3) 5 3) 4 3) 0 3) 1 3) 5 3) 3 2) 5 2) 1 2) 0 2) 2 3) 4 3) 2 4) 0 3) := glue (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (root ![1,2,3,4,0] 2) 0 5) 1 5) 5 2) 4 2) 2 3) 0 3) 1 3) 5 3) 4 3) 0 3) 1 3) 5 3) 3 2) 5 2) 1 2) 0 2) 2 3) 4 3) 2 4) 0 3) 1 3 k41052 k41054 (by decide +kernel)
def w41056 : Proof := (G 4900 173388 (-36957) 70820 60155 (-1000) 1000 (-1000) (-1000) 1000 (-1000) 1000 1000 1000 1000 (-1000) (-1000))
theorem k41057 : Valid (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (root ![1,2,3,4,0] 2) 0 5) 1 5) 5 2) 4 2) 2 3) 0 3) 1 3) 5 3) 4 3) 0 3) 1 3) 5 3) 3 2) 5 2) 1 2) 0 2) 2 3) 4 3) 2 4) 3 0) := sound (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (root ![1,2,3,4,0] 2) 0 5) 1 5) 5 2) 4 2) 2 3) 0 3) 1 3) 5 3) 4 3) 0 3) 1 3) 5 3) 3 2) 5 2) 1 2) 0 2) 2 3) 4 3) 2 4) 3 0) w41056 (by decide +kernel)
theorem k41058 : Valid (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (root ![1,2,3,4,0] 2) 0 5) 1 5) 5 2) 4 2) 2 3) 0 3) 1 3) 5 3) 4 3) 0 3) 1 3) 5 3) 3 2) 5 2) 1 2) 0 2) 2 3) 4 3) 2 4) := glue (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (root ![1,2,3,4,0] 2) 0 5) 1 5) 5 2) 4 2) 2 3) 0 3) 1 3) 5 3) 4 3) 0 3) 1 3) 5 3) 3 2) 5 2) 1 2) 0 2) 2 3) 4 3) 2 4) 0 3 k41055 k41057 (by decide +kernel)
def w41059 : Proof := (G 5197 172876 (-38505) 59148 70844 1000 1000 1000 1000 1000 1000 1000 (-800) (-800) (-1000) (-1000) 1000)
theorem k41060 : Valid (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (root ![1,2,3,4,0] 2) 0 5) 1 5) 5 2) 4 2) 2 3) 0 3) 1 3) 5 3) 4 3) 0 3) 1 3) 5 3) 3 2) 5 2) 1 2) 0 2) 2 3) 4 3) 4 2) 2 3) 0 3) 1 3) 3 5) := sound (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (root ![1,2,3,4,0] 2) 0 5) 1 5) 5 2) 4 2) 2 3) 0 3) 1 3) 5 3) 4 3) 0 3) 1 3) 5 3) 3 2) 5 2) 1 2) 0 2) 2 3) 4 3) 4 2) 2 3) 0 3) 1 3) 3 5) w41059 (by decide +kernel)
def w41061 : Proof := (.fork 2 4
(G 5197 172876 (-38276) 71118 58968 (-1000) 1000 (-1000) (-1000) 1000 (-1000) 1000 1000 1000 1000 (-1000) (-1000))
(.fork 2 5
(G 5197 172876 (-38512) 71370 58508 (-1000) 1000 (-1000) (-1000) 1000 (-1000) 1000 1000 1000 1000 (-1000) (-1000))
(.fork 1 2
(.fork 0 2
(.fork 2 3
(G 5197 172876 (-38526) 71339 58537 (-1000) 1000 (-1000) (-1000) 1000 (-1000) 1000 1000 1000 1000 (-1000) (-1000))
(G 5339 172632 (-38381) 71492 58445 (-1000) 1000 (-1000) (-1000) 1000 (-1000) 1000 1000 1000 1000 (-1000) (-1000)))
(G 5197 172876 (-38481) 71390 58504 (-1000) 1000 (-1000) (-1000) 1000 (-1000) 1000 1000 1000 1000 (-1000) (-1000)))
(G 5197 172876 (-38498) 71382 58503 (-1000) 1000 (-1000) (-1000) 1000 (-1000) 1000 1000 1000 1000 (-1000) (-1000)))))
theorem k41062 : Valid (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (root ![1,2,3,4,0] 2) 0 5) 1 5) 5 2) 4 2) 2 3) 0 3) 1 3) 5 3) 4 3) 0 3) 1 3) 5 3) 3 2) 5 2) 1 2) 0 2) 2 3) 4 3) 4 2) 2 3) 0 3) 1 3) 5 3) 3 4) := sound (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (root ![1,2,3,4,0] 2) 0 5) 1 5) 5 2) 4 2) 2 3) 0 3) 1 3) 5 3) 4 3) 0 3) 1 3) 5 3) 3 2) 5 2) 1 2) 0 2) 2 3) 4 3) 4 2) 2 3) 0 3) 1 3) 5 3) 3 4) w41061 (by decide +kernel)
def w41063 : Proof := (.fork 2 5
(G 5050 173129 (-50008) (-386) 86597 (-890) (-1000) 890 1000 (-1000) (-1000) 1000 1000 1000 1000 450 450)
(.fork 2 4
(G 5050 173129 (-49765) 532 86736 (-870) (-1000) 870 1000 (-1000) (-1000) 1000 1000 1000 1000 450 450)
(.fork 2 3
(G 5050 173129 (-49987) 905 86605 (-870) (-1000) 870 1000 (-1000) (-1000) 1000 1000 1000 1000 450 450)
(.fork 1 2
(.fork 0 2
(.fork 2 5
(G 5124 173002 (-50308) 322 86423 (-870) (-1000) 870 1000 (-1000) (-1000) 1000 1000 1000 1000 450 450)
(.fork 3 4
(.fork 1 4
(.fork 2 4
(G 5124 173002 (-50136) 532 86522 (-860) (-1000) 860 1000 (-1000) (-1000) 1000 1000 1000 1000 450 450)
(.fork 0 2
(.fork 2 3
(G 5161 172938 (-50292) 556 86431 (-860) (-1000) 860 1000 (-1000) (-1000) 1000 1000 1000 1000 450 450)
(.fork 1 2
(.fork 2 5
(G 5161 172938 (-51177) 994 85907 (-860) (-1000) 860 1000 (-1000) (-1000) 1000 1000 1000 1000 430 430)
(G 5161 172938 (-50564) 1526 86261 (-847) (-1000) 847 1000 (-1000) (-1000) 1000 1000 1000 1000 437 437))
(G 5161 172938 (-50371) 553 86386 (-860) (-1000) 860 1000 (-1000) (-1000) 1000 1000 1000 1000 450 450)))
(G 5124 173002 (-50248) 718 86456 (-860) (-1000) 860 1000 (-1000) (-1000) 1000 1000 1000 1000 450 450)))
(.fork 1 2
(.fork 0 2
(.fork 2 3
(G 5161 172938 (-50317) 682 86416 (-860) (-1000) 860 1000 (-1000) (-1000) 1000 1000 1000 1000 450 450)
(.fork 2 4
(G 5161 172938 (-50396) 679 86370 (-860) (-1000) 860 1000 (-1000) (-1000) 1000 1000 1000 1000 450 450)
(.fork 2 5
(G 5161 172938 (-51202) 1117 85890 (-860) (-1000) 860 1000 (-1000) (-1000) 1000 1000 1000 1000 430 430)
(G 5161 172938 (-50588) 1652 86245 (-847) (-1000) 847 1000 (-1000) (-1000) 1000 1000 1000 1000 437 437))))
(G 5124 173002 (-50272) 844 86441 (-860) (-1000) 860 1000 (-1000) (-1000) 1000 1000 1000 1000 450 450))
(G 5124 173002 (-50208) 911 86478 (-860) (-1000) 860 1000 (-1000) (-1000) 1000 1000 1000 1000 450 450)))
(.fork 2 3
(G 5124 173002 (-50227) 1039 86465 (-860) (-1000) 860 1000 (-1000) (-1000) 1000 1000 1000 1000 450 450)
(.fork 1 2
(.fork 0 2
(.fork 2 4
(G 5161 172938 (-50405) 743 86364 (-860) (-1000) 860 1000 (-1000) (-1000) 1000 1000 1000 1000 450 450)
(.fork 2 5
(G 5161 172938 (-51213) 1179 85883 (-860) (-1000) 860 1000 (-1000) (-1000) 1000 1000 1000 1000 430 430)
(G 5161 172938 (-50598) 1716 86238 (-847) (-1000) 847 1000 (-1000) (-1000) 1000 1000 1000 1000 437 437)))
(G 5124 173002 (-50361) 906 86389 (-860) (-1000) 860 1000 (-1000) (-1000) 1000 1000 1000 1000 450 450))
(G 5124 173002 (-50296) 972 86426 (-860) (-1000) 860 1000 (-1000) (-1000) 1000 1000 1000 1000 450 450)))))
(G 5050 173129 (-50256) 638 86452 (-870) (-1000) 870 1000 (-1000) (-1000) 1000 1000 1000 1000 450 450))
(G 5050 173129 (-50126) 770 86526 (-870) (-1000) 870 1000 (-1000) (-1000) 1000 1000 1000 1000 450 450)))))
theorem k41064 : Valid (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (root ![1,2,3,4,0] 2) 0 5) 1 5) 5 2) 4 2) 2 3) 0 3) 1 3) 5 3) 4 3) 0 3) 1 3) 5 3) 3 2) 5 2) 1 2) 0 2) 2 3) 4 3) 4 2) 2 3) 0 3) 1 3) 5 3) 4 3) 2 3) 0 3) 1 3) 3 5) := sound (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (root ![1,2,3,4,0] 2) 0 5) 1 5) 5 2) 4 2) 2 3) 0 3) 1 3) 5 3) 4 3) 0 3) 1 3) 5 3) 3 2) 5 2) 1 2) 0 2) 2 3) 4 3) 4 2) 2 3) 0 3) 1 3) 5 3) 4 3) 2 3) 0 3) 1 3) 3 5) w41063 (by decide +kernel)
def w41065 : Proof := (.fork 2 4
(G 5050 173129 (-50094) 618 86546 (-870) (-1000) 870 1000 (-1000) (-1000) 1000 1000 1000 1000 450 450)
(.fork 2 5
(G 5050 173129 (-50318) 989 86413 (-870) (-1000) 870 1000 (-1000) (-1000) 1000 1000 1000 1000 450 450)
(.fork 1 2
(.fork 0 2
(.fork 2 3
(G 5050 173129 (-50395) 1068 86367 (-860) (-1000) 860 1000 (-1000) (-1000) 1000 1000 1000 1000 450 450)
(.fork 4 5
(.fork 2 5
(G 5124 173002 (-50391) 1082 86369 (-860) (-1000) 860 1000 (-1000) (-1000) 1000 1000 1000 1000 450 450)
(.fork 1 2
(.fork 0 2
(G 5124 173002 (-50486) 1663 86304 (-848) (-1000) 848 1000 (-1000) (-1000) 1000 1000 1000 1000 441 441)
(G 5124 173002 (-50524) 950 86293 (-860) (-1000) 860 1000 (-1000) (-1000) 1000 1000 1000 1000 450 450))
(G 5124 173002 (-50460) 1016 86330 (-860) (-1000) 860 1000 (-1000) (-1000) 1000 1000 1000 1000 450 450)))
(.fork 1 4
(.fork 2 4
(G 5124 173002 (-50299) 577 86427 (-860) (-1000) 860 1000 (-1000) (-1000) 1000 1000 1000 1000 450 450)
(.fork 0 2
(G 5124 173002 (-50376) 1476 86372 (-848) (-1000) 848 1000 (-1000) (-1000) 1000 1000 1000 1000 441 441)
(G 5124 173002 (-50411) 762 86360 (-860) (-1000) 860 1000 (-1000) (-1000) 1000 1000 1000 1000 450 450)))
(.fork 1 2
(.fork 0 2
(G 5124 173002 (-50399) 1602 86356 (-848) (-1000) 848 1000 (-1000) (-1000) 1000 1000 1000 1000 441 441)
(G 5124 173002 (-50436) 888 86345 (-860) (-1000) 860 1000 (-1000) (-1000) 1000 1000 1000 1000 450 450))
(G 5124 173002 (-50371) 954 86382 (-860) (-1000) 860 1000 (-1000) (-1000) 1000 1000 1000 1000 450 450)))))
(G 5050 173129 (-50586) 726 86258 (-870) (-1000) 870 1000 (-1000) (-1000) 1000 1000 1000 1000 450 450))
(G 5050 173129 (-50456) 857 86333 (-870) (-1000) 870 1000 (-1000) (-1000) 1000 1000 1000 1000 450 450))))
theorem k41066 : Valid (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (root ![1,2,3,4,0] 2) 0 5) 1 5) 5 2) 4 2) 2 3) 0 3) 1 3) 5 3) 4 3) 0 3) 1 3) 5 3) 3 2) 5 2) 1 2) 0 2) 2 3) 4 3) 4 2) 2 3) 0 3) 1 3) 5 3) 4 3) 2 3) 0 3) 1 3) 5 3) 3 4) := sound (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (root ![1,2,3,4,0] 2) 0 5) 1 5) 5 2) 4 2) 2 3) 0 3) 1 3) 5 3) 4 3) 0 3) 1 3) 5 3) 3 2) 5 2) 1 2) 0 2) 2 3) 4 3) 4 2) 2 3) 0 3) 1 3) 5 3) 4 3) 2 3) 0 3) 1 3) 5 3) 3 4) w41065 (by decide +kernel)
def w41067 : Proof := (.fork 0 3
(.fork 1 3
(.fork 3 5
(.fork 2 5
(G 4975 173259 (-51069) 1867 85956 (-870) (-1000) 870 1000 (-1000) (-1000) 1000 1000 1000 1000 450 450)
(.fork 2 4
(G 4975 173259 (-50618) 1372 86232 (-870) (-1000) 870 1000 (-1000) (-1000) 1000 1000 1000 1000 470 470)
(.fork 2 3
(G 4975 173259 (-51043) 2515 85955 (-860) (-1000) 860 1000 (-1000) (-1000) 1000 1000 1000 1000 450 450)
(.fork 1 2
(.fork 0 2
(.fork 2 5
(G 5013 173193 (-51208) 2226 85865 (-860) (-1000) 860 1000 (-1000) (-1000) 1000 1000 1000 1000 450 450)
(G 5013 173193 (-50961) 2763 85996 (-850) (-1000) 850 1000 (-1000) (-1000) 1000 1000 1000 1000 450 450))
(G 4975 173259 (-51180) 2383 85877 (-860) (-1000) 860 1000 (-1000) (-1000) 1000 1000 1000 1000 450 450))
(G 4975 173259 (-51114) 2448 85915 (-860) (-1000) 860 1000 (-1000) (-1000) 1000 1000 1000 1000 450 450)))))
(G 4900 173388 (-51140) 3209 85875 (-850) (-1000) 850 1000 (-1000) (-1000) 1000 1000 1000 1000 450 450))
(.fork 1 2
(.fork 2 5
(G 4975 173259 (-51013) 1750 85992 (-870) (-1000) 870 1000 (-1000) (-1000) 1000 1000 1000 1000 450 450)
(.fork 2 4
(G 4975 173259 (-50559) 1251 86268 (-870) (-1000) 870 1000 (-1000) (-1000) 1000 1000 1000 1000 470 470)
(.fork 2 3
(G 4975 173259 (-50989) 2398 85990 (-860) (-1000) 860 1000 (-1000) (-1000) 1000 1000 1000 1000 450 450)
(.fork 0 2
(.fork 1 2
(.fork 2 5
(G 5013 173193 (-51180) 2167 85883 (-860) (-1000) 860 1000 (-1000) (-1000) 1000 1000 1000 1000 450 450)
(G 5013 173193 (-50934) 2705 86014 (-850) (-1000) 850 1000 (-1000) (-1000) 1000 1000 1000 1000 450 450))
(G 5013 173193 (-51085) 2174 85939 (-860) (-1000) 860 1000 (-1000) (-1000) 1000 1000 1000 1000 450 450))
(G 4975 173259 (-51056) 2332 85953 (-860) (-1000) 860 1000 (-1000) (-1000) 1000 1000 1000 1000 450 450)))))
(G 4975 173259 (-50823) 1764 86104 (-870) (-1000) 870 1000 (-1000) (-1000) 1000 1000 1000 1000 450 450)))
(.fork 0 2
(.fork 1 2
(.fork 2 5
(G 4975 173259 (-50951) 1634 86031 (-870) (-1000) 870 1000 (-1000) (-1000) 1000 1000 1000 1000 450 450)
(.fork 2 4
(G 4975 173259 (-50495) 1131 86308 (-870) (-1000) 870 1000 (-1000) (-1000) 1000 1000 1000 1000 470 470)
(.fork 2 3
(G 4975 173259 (-50928) 2282 86030 (-860) (-1000) 860 1000 (-1000) (-1000) 1000 1000 1000 1000 450 450)
(.fork 0 2
(.fork 1 2
(.fork 2 5
(G 5013 173193 (-51149) 2109 85903 (-860) (-1000) 860 1000 (-1000) (-1000) 1000 1000 1000 1000 450 450)
(G 5013 173193 (-50904) 2647 86034 (-850) (-1000) 850 1000 (-1000) (-1000) 1000 1000 1000 1000 450 450))
(G 5013 173193 (-51055) 2116 85959 (-860) (-1000) 860 1000 (-1000) (-1000) 1000 1000 1000 1000 450 450))
(G 5013 173193 (-50956) 2124 86017 (-860) (-1000) 860 1000 (-1000) (-1000) 1000 1000 1000 1000 450 450)))))
(G 4975 173259 (-50761) 1647 86143 (-870) (-1000) 870 1000 (-1000) (-1000) 1000 1000 1000 1000 450 450))
(G 4975 173259 (-50563) 1662 86259 (-870) (-1000) 870 1000 (-1000) (-1000) 1000 1000 1000 1000 450 450)))
theorem k41068 : Valid (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (root ![1,2,3,4,0] 2) 0 5) 1 5) 5 2) 4 2) 2 3) 0 3) 1 3) 5 3) 4 3) 0 3) 1 3) 5 3) 3 2) 5 2) 1 2) 0 2) 2 3) 4 3) 4 2) 2 3) 0 3) 1 3) 5 3) 4 3) 2 3) 0 3) 1 3) 5 3) 4 3) 2 3) := sound (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (root ![1,2,3,4,0] 2) 0 5) 1 5) 5 2) 4 2) 2 3) 0 3) 1 3) 5 3) 4 3) 0 3) 1 3) 5 3) 3 2) 5 2) 1 2) 0 2) 2 3) 4 3) 4 2) 2 3) 0 3) 1 3) 5 3) 4 3) 2 3) 0 3) 1 3) 5 3) 4 3) 2 3) w41067 (by decide +kernel)
def w41069 : Proof := (.fork 0 3
(.fork 1 3
(.fork 3 5
(G 5050 173129 (-50810) 1333 86119 (-870) (-1000) 870 1000 (-1000) (-1000) 1000 1000 1000 1000 450 450)
(.fork 3 4
(G 5050 173129 (-51110) 1244 85943 (-870) (-1000) 870 1000 (-1000) (-1000) 1000 1000 1000 1000 450 450)
(.fork 2 3
(.fork 0 3
(.fork 1 3
(.fork 3 5
(G 5050 173129 (-51080) 1960 85948 (-860) (-1000) 860 1000 (-1000) (-1000) 1000 1000 1000 1000 450 450)
(G 5050 173129 (-50835) 2498 86079 (-850) (-1000) 850 1000 (-1000) (-1000) 1000 1000 1000 1000 450 450))
(G 5050 173129 (-50985) 1967 86004 (-860) (-1000) 860 1000 (-1000) (-1000) 1000 1000 1000 1000 450 450))
(G 5050 173129 (-50887) 1974 86062 (-860) (-1000) 860 1000 (-1000) (-1000) 1000 1000 1000 1000 450 450))
(G 5050 173129 (-50730) 1865 86157 (-860) (-1000) 860 1000 (-1000) (-1000) 1000 1000 1000 1000 450 450))))
(G 5050 173129 (-50620) 1346 86231 (-870) (-1000) 870 1000 (-1000) (-1000) 1000 1000 1000 1000 450 450))
(G 5050 173129 (-50423) 1361 86346 (-870) (-1000) 870 1000 (-1000) (-1000) 1000 1000 1000 1000 450 450))
theorem k41070 : Valid (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (root ![1,2,3,4,0] 2) 0 5) 1 5) 5 2) 4 2) 2 3) 0 3) 1 3) 5 3) 4 3) 0 3) 1 3) 5 3) 3 2) 5 2) 1 2) 0 2) 2 3) 4 3) 4 2) 2 3) 0 3) 1 3) 5 3) 4 3) 2 3) 0 3) 1 3) 5 3) 4 3) 3 2) 2 5) := sound (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (root ![1,2,3,4,0] 2) 0 5) 1 5) 5 2) 4 2) 2 3) 0 3) 1 3) 5 3) 4 3) 0 3) 1 3) 5 3) 3 2) 5 2) 1 2) 0 2) 2 3) 4 3) 4 2) 2 3) 0 3) 1 3) 5 3) 4 3) 2 3) 0 3) 1 3) 5 3) 4 3) 3 2) 2 5) w41069 (by decide +kernel)
def w41071 : Proof := (.fork 2 4
(.fork 0 4
(.fork 1 4
(.fork 4 5
(.fork 3 5
(G 5087 173066 (-50591) 1332 86248 (-860) (-1000) 860 1000 (-1000) (-1000) 1000 1000 1000 1000 450 450)
(G 5050 173129 (-50420) 2019 86335 (-850) (-1000) 850 1000 (-1000) (-1000) 1000 1000 1000 1000 450 450))
(G 5050 173129 (-50367) 1945 86368 (-850) (-1000) 850 1000 (-1000) (-1000) 1000 1000 1000 1000 450 450))
(.fork 1 3
(.fork 3 5
(G 5087 173066 (-50683) 1393 86194 (-860) (-1000) 860 1000 (-1000) (-1000) 1000 1000 1000 1000 450 450)
(G 5050 173129 (-50511) 2081 86280 (-850) (-1000) 850 1000 (-1000) (-1000) 1000 1000 1000 1000 450 450))
(G 5087 173066 (-50559) 1341 86267 (-860) (-1000) 860 1000 (-1000) (-1000) 1000 1000 1000 1000 450 450)))
(.fork 0 3
(.fork 1 3
(.fork 3 5
(G 5087 173066 (-50772) 1455 86140 (-860) (-1000) 860 1000 (-1000) (-1000) 1000 1000 1000 1000 450 450)
(G 5050 173129 (-50600) 2143 86226 (-850) (-1000) 850 1000 (-1000) (-1000) 1000 1000 1000 1000 450 450))
(G 5087 173066 (-50648) 1403 86214 (-860) (-1000) 860 1000 (-1000) (-1000) 1000 1000 1000 1000 450 450))
(G 5087 173066 (-50521) 1351 86289 (-860) (-1000) 860 1000 (-1000) (-1000) 1000 1000 1000 1000 450 450)))
(.fork 2 3
(.fork 0 3
(.fork 1 3
(.fork 3 5
(.fork 2 5
(G 5087 173066 (-50833) 1459 86104 (-860) (-1000) 860 1000 (-1000) (-1000) 1000 1000 1000 1000 450 450)
(G 5087 173066 (-50593) 1998 86234 (-850) (-1000) 850 1000 (-1000) (-1000) 1000 1000 1000 1000 450 450))
(G 5050 173129 (-50758) 2140 86134 (-850) (-1000) 850 1000 (-1000) (-1000) 1000 1000 1000 1000 450 450))
(.fork 1 2
(.fork 2 5
(G 5087 173066 (-50804) 1400 86122 (-860) (-1000) 860 1000 (-1000) (-1000) 1000 1000 1000 1000 450 450)
(G 5087 173066 (-50565) 1939 86252 (-850) (-1000) 850 1000 (-1000) (-1000) 1000 1000 1000 1000 450 450))
(G 5087 173066 (-50710) 1406 86177 (-860) (-1000) 860 1000 (-1000) (-1000) 1000 1000 1000 1000 450 450)))
(.fork 0 2
(.fork 1 2
(.fork 2 5
(G 5087 173066 (-50773) 1341 86141 (-860) (-1000) 860 1000 (-1000) (-1000) 1000 1000 1000 1000 450 450)
(G 5087 173066 (-50535) 1880 86271 (-850) (-1000) 850 1000 (-1000) (-1000) 1000 1000 1000 1000 450 450))
(G 5087 173066 (-50679) 1347 86196 (-860) (-1000) 860 1000 (-1000) (-1000) 1000 1000 1000 1000 450 450))
(G 5087 173066 (-50581) 1354 86254 (-860) (-1000) 860 1000 (-1000) (-1000) 1000 1000 1000 1000 450 450)))
(.fork 2 5
(.fork 0 3
(.fork 1 3
(G 5124 173002 (-50711) 2074 86163 (-850) (-1000) 850 1000 (-1000) (-1000) 1000 1000 1000 1000 440 440)
(G 5124 173002 (-50609) 1196 86240 (-860) (-1000) 860 1000 (-1000) (-1000) 1000 1000 1000 1000 450 450))
(G 5124 173002 (-50511) 1203 86297 (-860) (-1000) 860 1000 (-1000) (-1000) 1000 1000 1000 1000 450 450))
(.fork 1 2
(.fork 0 2
(G 5124 173002 (-50806) 1909 86111 (-847) (-1000) 847 1000 (-1000) (-1000) 1000 1000 1000 1000 437 437)
(.fork 0 3
(G 5124 173002 (-50768) 2031 86131 (-847) (-1000) 847 1000 (-1000) (-1000) 1000 1000 1000 1000 437 437)
(G 5124 173002 (-50645) 1070 86220 (-860) (-1000) 860 1000 (-1000) (-1000) 1000 1000 1000 1000 450 450)))
(.fork 0 3
(.fork 1 3
(G 5124 173002 (-50797) 2089 86112 (-847) (-1000) 847 1000 (-1000) (-1000) 1000 1000 1000 1000 437 437)
(G 5124 173002 (-50678) 1130 86200 (-860) (-1000) 860 1000 (-1000) (-1000) 1000 1000 1000 1000 450 450))
(G 5124 173002 (-50580) 1136 86257 (-860) (-1000) 860 1000 (-1000) (-1000) 1000 1000 1000 1000 450 450))))))
theorem k41072 : Valid (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (root ![1,2,3,4,0] 2) 0 5) 1 5) 5 2) 4 2) 2 3) 0 3) 1 3) 5 3) 4 3) 0 3) 1 3) 5 3) 3 2) 5 2) 1 2) 0 2) 2 3) 4 3) 4 2) 2 3) 0 3) 1 3) 5 3) 4 3) 2 3) 0 3) 1 3) 5 3) 4 3) 3 2) 5 2) 1 2) 0 2) := sound (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (root ![1,2,3,4,0] 2) 0 5) 1 5) 5 2) 4 2) 2 3) 0 3) 1 3) 5 3) 4 3) 0 3) 1 3) 5 3) 3 2) 5 2) 1 2) 0 2) 2 3) 4 3) 4 2) 2 3) 0 3) 1 3) 5 3) 4 3) 2 3) 0 3) 1 3) 5 3) 4 3) 3 2) 5 2) 1 2) 0 2) w41071 (by decide +kernel)
def w41073 : Proof := (.fork 0 3
(.fork 3 4
(G 5050 173129 (-51114) 1035 85943 (-870) (-1000) 870 1000 (-1000) (-1000) 1000 1000 1000 1000 450 450)
(.fork 2 3
(.fork 1 3
(.fork 3 5
(G 5050 173129 (-50865) 1733 86080 (-860) (-1000) 860 1000 (-1000) (-1000) 1000 1000 1000 1000 450 450)
(.fork 0 3
(G 5050 173129 (-50778) 2382 86116 (-850) (-1000) 850 1000 (-1000) (-1000) 1000 1000 1000 1000 450 450)
(G 5050 173129 (-51022) 1842 85985 (-860) (-1000) 860 1000 (-1000) (-1000) 1000 1000 1000 1000 450 450)))
(G 5050 173129 (-50741) 1681 86154 (-860) (-1000) 860 1000 (-1000) (-1000) 1000 1000 1000 1000 450 450))
(G 5050 173129 (-50613) 1630 86230 (-860) (-1000) 860 1000 (-1000) (-1000) 1000 1000 1000 1000 450 450)))
(G 5050 173129 (-50694) 1096 86191 (-870) (-1000) 870 1000 (-1000) (-1000) 1000 1000 1000 1000 450 450))
theorem k41074 : Valid (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (root ![1,2,3,4,0] 2) 0 5) 1 5) 5 2) 4 2) 2 3) 0 3) 1 3) 5 3) 4 3) 0 3) 1 3) 5 3) 3 2) 5 2) 1 2) 0 2) 2 3) 4 3) 4 2) 2 3) 0 3) 1 3) 5 3) 4 3) 2 3) 0 3) 1 3) 5 3) 4 3) 3 2) 5 2) 1 2) 2 0) := sound (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (root ![1,2,3,4,0] 2) 0 5) 1 5) 5 2) 4 2) 2 3) 0 3) 1 3) 5 3) 4 3) 0 3) 1 3) 5 3) 3 2) 5 2) 1 2) 0 2) 2 3) 4 3) 4 2) 2 3) 0 3) 1 3) 5 3) 4 3) 2 3) 0 3) 1 3) 5 3) 4 3) 3 2) 5 2) 1 2) 2 0) w41073 (by decide +kernel)
theorem k41075 : Valid (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (root ![1,2,3,4,0] 2) 0 5) 1 5) 5 2) 4 2) 2 3) 0 3) 1 3) 5 3) 4 3) 0 3) 1 3) 5 3) 3 2) 5 2) 1 2) 0 2) 2 3) 4 3) 4 2) 2 3) 0 3) 1 3) 5 3) 4 3) 2 3) 0 3) 1 3) 5 3) 4 3) 3 2) 5 2) 1 2) := glue (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (root ![1,2,3,4,0] 2) 0 5) 1 5) 5 2) 4 2) 2 3) 0 3) 1 3) 5 3) 4 3) 0 3) 1 3) 5 3) 3 2) 5 2) 1 2) 0 2) 2 3) 4 3) 4 2) 2 3) 0 3) 1 3) 5 3) 4 3) 2 3) 0 3) 1 3) 5 3) 4 3) 3 2) 5 2) 1 2) 0 2 k41072 k41074 (by decide +kernel)
def w41076 : Proof := (.fork 0 3
(.fork 1 3
(.fork 3 4
(G 5050 173129 (-51055) 1127 85978 (-870) (-1000) 870 1000 (-1000) (-1000) 1000 1000 1000 1000 450 450)
(.fork 2 3
(.fork 3 5
(G 5050 173129 (-50799) 1799 86117 (-860) (-1000) 860 1000 (-1000) (-1000) 1000 1000 1000 1000 450 450)
(.fork 0 3
(.fork 1 3
(G 5050 173129 (-50808) 2440 86096 (-850) (-1000) 850 1000 (-1000) (-1000) 1000 1000 1000 1000 450 450)
(G 5050 173129 (-51055) 1901 85964 (-860) (-1000) 860 1000 (-1000) (-1000) 1000 1000 1000 1000 450 450))
(G 5050 173129 (-50957) 1908 86022 (-860) (-1000) 860 1000 (-1000) (-1000) 1000 1000 1000 1000 450 450)))
(G 5050 173129 (-50675) 1747 86192 (-860) (-1000) 860 1000 (-1000) (-1000) 1000 1000 1000 1000 450 450)))
(G 5050 173129 (-50760) 1214 86151 (-870) (-1000) 870 1000 (-1000) (-1000) 1000 1000 1000 1000 450 450))
(G 5050 173129 (-50563) 1227 86266 (-870) (-1000) 870 1000 (-1000) (-1000) 1000 1000 1000 1000 450 450))
theorem k41077 : Valid (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (root ![1,2,3,4,0] 2) 0 5) 1 5) 5 2) 4 2) 2 3) 0 3) 1 3) 5 3) 4 3) 0 3) 1 3) 5 3) 3 2) 5 2) 1 2) 0 2) 2 3) 4 3) 4 2) 2 3) 0 3) 1 3) 5 3) 4 3) 2 3) 0 3) 1 3) 5 3) 4 3) 3 2) 5 2) 2 1) := sound (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (root ![1,2,3,4,0] 2) 0 5) 1 5) 5 2) 4 2) 2 3) 0 3) 1 3) 5 3) 4 3) 0 3) 1 3) 5 3) 3 2) 5 2) 1 2) 0 2) 2 3) 4 3) 4 2) 2 3) 0 3) 1 3) 5 3) 4 3) 2 3) 0 3) 1 3) 5 3) 4 3) 3 2) 5 2) 2 1) w41076 (by decide +kernel)
theorem k41078 : Valid (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (root ![1,2,3,4,0] 2) 0 5) 1 5) 5 2) 4 2) 2 3) 0 3) 1 3) 5 3) 4 3) 0 3) 1 3) 5 3) 3 2) 5 2) 1 2) 0 2) 2 3) 4 3) 4 2) 2 3) 0 3) 1 3) 5 3) 4 3) 2 3) 0 3) 1 3) 5 3) 4 3) 3 2) 5 2) := glue (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (root ![1,2,3,4,0] 2) 0 5) 1 5) 5 2) 4 2) 2 3) 0 3) 1 3) 5 3) 4 3) 0 3) 1 3) 5 3) 3 2) 5 2) 1 2) 0 2) 2 3) 4 3) 4 2) 2 3) 0 3) 1 3) 5 3) 4 3) 2 3) 0 3) 1 3) 5 3) 4 3) 3 2) 5 2) 1 2 k41075 k41077 (by decide +kernel)
theorem k41079 : Valid (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (root ![1,2,3,4,0] 2) 0 5) 1 5) 5 2) 4 2) 2 3) 0 3) 1 3) 5 3) 4 3) 0 3) 1 3) 5 3) 3 2) 5 2) 1 2) 0 2) 2 3) 4 3) 4 2) 2 3) 0 3) 1 3) 5 3) 4 3) 2 3) 0 3) 1 3) 5 3) 4 3) 3 2) := glue (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (root ![1,2,3,4,0] 2) 0 5) 1 5) 5 2) 4 2) 2 3) 0 3) 1 3) 5 3) 4 3) 0 3) 1 3) 5 3) 3 2) 5 2) 1 2) 0 2) 2 3) 4 3) 4 2) 2 3) 0 3) 1 3) 5 3) 4 3) 2 3) 0 3) 1 3) 5 3) 4 3) 3 2) 2 5 k41070 k41078 (by decide +kernel)
theorem k41080 : Valid (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (root ![1,2,3,4,0] 2) 0 5) 1 5) 5 2) 4 2) 2 3) 0 3) 1 3) 5 3) 4 3) 0 3) 1 3) 5 3) 3 2) 5 2) 1 2) 0 2) 2 3) 4 3) 4 2) 2 3) 0 3) 1 3) 5 3) 4 3) 2 3) 0 3) 1 3) 5 3) 4 3) := glue (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (root ![1,2,3,4,0] 2) 0 5) 1 5) 5 2) 4 2) 2 3) 0 3) 1 3) 5 3) 4 3) 0 3) 1 3) 5 3) 3 2) 5 2) 1 2) 0 2) 2 3) 4 3) 4 2) 2 3) 0 3) 1 3) 5 3) 4 3) 2 3) 0 3) 1 3) 5 3) 4 3) 2 3 k41068 k41079 (by decide +kernel)
theorem k41081 : Valid (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (root ![1,2,3,4,0] 2) 0 5) 1 5) 5 2) 4 2) 2 3) 0 3) 1 3) 5 3) 4 3) 0 3) 1 3) 5 3) 3 2) 5 2) 1 2) 0 2) 2 3) 4 3) 4 2) 2 3) 0 3) 1 3) 5 3) 4 3) 2 3) 0 3) 1 3) 5 3) := glue (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (root ![1,2,3,4,0] 2) 0 5) 1 5) 5 2) 4 2) 2 3) 0 3) 1 3) 5 3) 4 3) 0 3) 1 3) 5 3) 3 2) 5 2) 1 2) 0 2) 2 3) 4 3) 4 2) 2 3) 0 3) 1 3) 5 3) 4 3) 2 3) 0 3) 1 3) 5 3) 3 4 k41066 k41080 (by decide +kernel)
theorem k41082 : Valid (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (root ![1,2,3,4,0] 2) 0 5) 1 5) 5 2) 4 2) 2 3) 0 3) 1 3) 5 3) 4 3) 0 3) 1 3) 5 3) 3 2) 5 2) 1 2) 0 2) 2 3) 4 3) 4 2) 2 3) 0 3) 1 3) 5 3) 4 3) 2 3) 0 3) 1 3) := glue (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (root ![1,2,3,4,0] 2) 0 5) 1 5) 5 2) 4 2) 2 3) 0 3) 1 3) 5 3) 4 3) 0 3) 1 3) 5 3) 3 2) 5 2) 1 2) 0 2) 2 3) 4 3) 4 2) 2 3) 0 3) 1 3) 5 3) 4 3) 2 3) 0 3) 1 3) 3 5 k41064 k41081 (by decide +kernel)
def w41083 : Proof := (.fork 1 2
(.fork 2 5
(G 5050 173129 (-49890) (-627) 86663 (-890) (-1000) 890 1000 (-1000) (-1000) 1000 1000 1000 1000 450 450)
(.fork 2 4
(G 5050 173129 (-49652) 294 86802 (-870) (-1000) 870 1000 (-1000) (-1000) 1000 1000 1000 1000 450 450)
(.fork 2 3
(G 5050 173129 (-49877) 665 86671 (-870) (-1000) 870 1000 (-1000) (-1000) 1000 1000 1000 1000 450 450)
(.fork 0 2
(.fork 1 2
(.fork 2 5
(G 5124 173002 (-50250) 202 86457 (-870) (-1000) 870 1000 (-1000) (-1000) 1000 1000 1000 1000 450 450)
(.fork 3 4
(.fork 2 4
(G 5124 173002 (-50102) 538 86542 (-860) (-1000) 860 1000 (-1000) (-1000) 1000 1000 1000 1000 450 450)
(.fork 0 2
(.fork 2 3
(G 5161 172938 (-50259) 562 86451 (-860) (-1000) 860 1000 (-1000) (-1000) 1000 1000 1000 1000 450 450)
(.fork 1 2
(.fork 2 5
(G 5161 172938 (-51161) 998 85916 (-860) (-1000) 860 1000 (-1000) (-1000) 1000 1000 1000 1000 430 430)
(G 5161 172938 (-50548) 1531 86270 (-847) (-1000) 847 1000 (-1000) (-1000) 1000 1000 1000 1000 437 437))
(G 5161 172938 (-50319) 564 86416 (-860) (-1000) 860 1000 (-1000) (-1000) 1000 1000 1000 1000 450 450)))
(G 5124 173002 (-50214) 725 86476 (-860) (-1000) 860 1000 (-1000) (-1000) 1000 1000 1000 1000 450 450)))
(.fork 2 3
(G 5124 173002 (-50173) 919 86497 (-860) (-1000) 860 1000 (-1000) (-1000) 1000 1000 1000 1000 450 450)
(.fork 0 2
(.fork 2 4
(G 5161 172938 (-50283) 689 86436 (-860) (-1000) 860 1000 (-1000) (-1000) 1000 1000 1000 1000 450 450)
(.fork 1 2
(.fork 2 5
(G 5161 172938 (-51186) 1121 85900 (-860) (-1000) 860 1000 (-1000) (-1000) 1000 1000 1000 1000 430 430)
(G 5161 172938 (-50572) 1657 86254 (-847) (-1000) 847 1000 (-1000) (-1000) 1000 1000 1000 1000 437 437))
(G 5161 172938 (-50343) 690 86401 (-860) (-1000) 860 1000 (-1000) (-1000) 1000 1000 1000 1000 450 450)))
(G 5124 173002 (-50238) 852 86460 (-860) (-1000) 860 1000 (-1000) (-1000) 1000 1000 1000 1000 450 450)))))
(G 5124 173002 (-50062) 213 86566 (-870) (-1000) 870 1000 (-1000) (-1000) 1000 1000 1000 1000 450 450))
(G 5050 173129 (-50007) 531 86597 (-870) (-1000) 870 1000 (-1000) (-1000) 1000 1000 1000 1000 450 450)))))
(G 5050 173129 (-50606) 857 86246 (-880) (-1000) 880 1000 (-1000) (-1000) 1000 1000 1000 1000 410 410))
theorem k41084 : Valid (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (root ![1,2,3,4,0] 2) 0 5) 1 5) 5 2) 4 2) 2 3) 0 3) 1 3) 5 3) 4 3) 0 3) 1 3) 5 3) 3 2) 5 2) 1 2) 0 2) 2 3) 4 3) 4 2) 2 3) 0 3) 1 3) 5 3) 4 3) 2 3) 0 3) 3 1) := sound (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (root ![1,2,3,4,0] 2) 0 5) 1 5) 5 2) 4 2) 2 3) 0 3) 1 3) 5 3) 4 3) 0 3) 1 3) 5 3) 3 2) 5 2) 1 2) 0 2) 2 3) 4 3) 4 2) 2 3) 0 3) 1 3) 5 3) 4 3) 2 3) 0 3) 3 1) w41083 (by decide +kernel)
theorem k41085 : Valid (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (root ![1,2,3,4,0] 2) 0 5) 1 5) 5 2) 4 2) 2 3) 0 3) 1 3) 5 3) 4 3) 0 3) 1 3) 5 3) 3 2) 5 2) 1 2) 0 2) 2 3) 4 3) 4 2) 2 3) 0 3) 1 3) 5 3) 4 3) 2 3) 0 3) := glue (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (root ![1,2,3,4,0] 2) 0 5) 1 5) 5 2) 4 2) 2 3) 0 3) 1 3) 5 3) 4 3) 0 3) 1 3) 5 3) 3 2) 5 2) 1 2) 0 2) 2 3) 4 3) 4 2) 2 3) 0 3) 1 3) 5 3) 4 3) 2 3) 0 3) 1 3 k41082 k41084 (by decide +kernel)
def w41086 : Proof := (.fork 0 2
(.fork 1 2
(.fork 2 5
(G 5050 173129 (-49762) (-866) 86735 (-890) (-1000) 890 1000 (-1000) (-1000) 1000 1000 1000 1000 450 450)
(.fork 2 4
(G 5050 173129 (-49528) 56 86873 (-870) (-1000) 870 1000 (-1000) (-1000) 1000 1000 1000 1000 450 450)
(.fork 2 3
(G 5050 173129 (-49751) 425 86745 (-870) (-1000) 870 1000 (-1000) (-1000) 1000 1000 1000 1000 450 450)
(.fork 0 2
(.fork 1 2
(.fork 2 5
(G 5124 173002 (-50187) 82 86494 (-870) (-1000) 870 1000 (-1000) (-1000) 1000 1000 1000 1000 450 450)
(.fork 2 4
(G 5124 173002 (-50064) 545 86564 (-860) (-1000) 860 1000 (-1000) (-1000) 1000 1000 1000 1000 450 450)
(.fork 2 3
(G 5124 173002 (-50176) 733 86497 (-860) (-1000) 860 1000 (-1000) (-1000) 1000 1000 1000 1000 450 450)
(.fork 0 2
(.fork 1 2
(.fork 2 5
(G 5161 172938 (-51144) 1002 85926 (-860) (-1000) 860 1000 (-1000) (-1000) 1000 1000 1000 1000 430 430)
(G 5161 172938 (-50568) 1556 86258 (-847) (-1000) 847 1000 (-1000) (-1000) 1000 1000 1000 1000 436 436))
(G 5161 172938 (-51052) 1007 85981 (-860) (-1000) 860 1000 (-1000) (-1000) 1000 1000 1000 1000 430 430))
(G 5161 172938 (-50957) 1012 86037 (-860) (-1000) 860 1000 (-1000) (-1000) 1000 1000 1000 1000 430 430)))))
(G 5124 173002 (-49999) 93 86603 (-870) (-1000) 870 1000 (-1000) (-1000) 1000 1000 1000 1000 450 450))
(G 5124 173002 (-49804) 105 86715 (-870) (-1000) 870 1000 (-1000) (-1000) 1000 1000 1000 1000 450 450)))))
(G 5050 173129 (-50490) 635 86315 (-880) (-1000) 880 1000 (-1000) (-1000) 1000 1000 1000 1000 410 410))
(G 5050 173129 (-50113) 663 86535 (-880) (-1000) 880 1000 (-1000) (-1000) 1000 1000 1000 1000 410 410))
theorem k41087 : Valid (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (root ![1,2,3,4,0] 2) 0 5) 1 5) 5 2) 4 2) 2 3) 0 3) 1 3) 5 3) 4 3) 0 3) 1 3) 5 3) 3 2) 5 2) 1 2) 0 2) 2 3) 4 3) 4 2) 2 3) 0 3) 1 3) 5 3) 4 3) 2 3) 3 0) := sound (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (root ![1,2,3,4,0] 2) 0 5) 1 5) 5 2) 4 2) 2 3) 0 3) 1 3) 5 3) 4 3) 0 3) 1 3) 5 3) 3 2) 5 2) 1 2) 0 2) 2 3) 4 3) 4 2) 2 3) 0 3) 1 3) 5 3) 4 3) 2 3) 3 0) w41086 (by decide +kernel)
theorem k41088 : Valid (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (root ![1,2,3,4,0] 2) 0 5) 1 5) 5 2) 4 2) 2 3) 0 3) 1 3) 5 3) 4 3) 0 3) 1 3) 5 3) 3 2) 5 2) 1 2) 0 2) 2 3) 4 3) 4 2) 2 3) 0 3) 1 3) 5 3) 4 3) 2 3) := glue (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (root ![1,2,3,4,0] 2) 0 5) 1 5) 5 2) 4 2) 2 3) 0 3) 1 3) 5 3) 4 3) 0 3) 1 3) 5 3) 3 2) 5 2) 1 2) 0 2) 2 3) 4 3) 4 2) 2 3) 0 3) 1 3) 5 3) 4 3) 2 3) 0 3 k41085 k41087 (by decide +kernel)
def w41089 : Proof := (.fork 0 3
(.fork 1 3
(.fork 3 5
(G 5197 172876 (-38969) 71485 58063 (-1000) 1000 (-1000) (-1000) 1000 (-1000) 1000 1000 1000 1000 (-1000) (-1000))
(.fork 3 4
(G 5197 172876 (-39122) 71426 58032 (-1000) 1000 (-1000) (-1000) 1000 (-1000) 1000 1000 1000 1000 (-1000) (-1000))
(.fork 2 3
(.fork 0 3
(.fork 1 3
(.fork 3 5
(G 5197 172876 (-51123) 1208 85936 (-860) (-1000) 860 1000 (-1000) (-1000) 1000 1000 1000 1000 410 410)
(.fork 2 4
(.fork 3 4
(G 5197 172876 (-49960) 235 86625 (-860) (-1000) 860 1000 (-1000) (-1000) 1000 1000 1000 1000 450 450)
(.fork 2 3
(.fork 0 3
(.fork 1 3
(.fork 3 5
(G 5197 172876 (-50341) 406 86404 (-860) (-1000) 860 1000 (-1000) (-1000) 1000 1000 1000 1000 450 450)
(G 5197 172876 (-50481) 1383 86312 (-847) (-1000) 847 1000 (-1000) (-1000) 1000 1000 1000 1000 437 437))
(G 5197 172876 (-50248) 412 86458 (-860) (-1000) 860 1000 (-1000) (-1000) 1000 1000 1000 1000 450 450))
(G 5197 172876 (-50151) 417 86514 (-860) (-1000) 860 1000 (-1000) (-1000) 1000 1000 1000 1000 450 450))
(G 5197 172876 (-50031) 298 86584 (-860) (-1000) 860 1000 (-1000) (-1000) 1000 1000 1000 1000 450 450)))
(.fork 2 3
(.fork 3 4
(G 5197 172876 (-50754) 754 86160 (-860) (-1000) 860 1000 (-1000) (-1000) 1000 1000 1000 1000 430 430)
(.fork 0 3
(.fork 1 3
(.fork 3 5
(G 5197 172876 (-51058) 860 85979 (-860) (-1000) 860 1000 (-1000) (-1000) 1000 1000 1000 1000 430 430)
(G 5197 172876 (-50595) 1475 86244 (-847) (-1000) 847 1000 (-1000) (-1000) 1000 1000 1000 1000 433 433))
(G 5197 172876 (-50967) 865 86033 (-860) (-1000) 860 1000 (-1000) (-1000) 1000 1000 1000 1000 430 430))
(G 5197 172876 (-50872) 870 86089 (-860) (-1000) 860 1000 (-1000) (-1000) 1000 1000 1000 1000 430 430)))
(G 5197 172876 (-50613) 706 86243 (-860) (-1000) 860 1000 (-1000) (-1000) 1000 1000 1000 1000 430 430))))
(G 5197 172876 (-50944) 1220 86042 (-860) (-1000) 860 1000 (-1000) (-1000) 1000 1000 1000 1000 410 410))
(G 5197 172876 (-50758) 1232 86152 (-860) (-1000) 860 1000 (-1000) (-1000) 1000 1000 1000 1000 410 410))
(G 5197 172876 (-50461) 1023 86329 (-860) (-1000) 860 1000 (-1000) (-1000) 1000 1000 1000 1000 410 410))))
(G 5197 172876 (-38863) 71485 58134 (-1000) 1000 (-1000) (-1000) 1000 (-1000) 1000 1000 1000 1000 (-1000) (-1000)))
(G 5197 172876 (-38751) 71481 58214 (-1000) 1000 (-1000) (-1000) 1000 (-1000) 1000 1000 1000 1000 (-1000) (-1000)))
theorem k41090 : Valid (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (root ![1,2,3,4,0] 2) 0 5) 1 5) 5 2) 4 2) 2 3) 0 3) 1 3) 5 3) 4 3) 0 3) 1 3) 5 3) 3 2) 5 2) 1 2) 0 2) 2 3) 4 3) 4 2) 2 3) 0 3) 1 3) 5 3) 4 3) 3 2) 2 5) := sound (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (root ![1,2,3,4,0] 2) 0 5) 1 5) 5 2) 4 2) 2 3) 0 3) 1 3) 5 3) 4 3) 0 3) 1 3) 5 3) 3 2) 5 2) 1 2) 0 2) 2 3) 4 3) 4 2) 2 3) 0 3) 1 3) 5 3) 4 3) 3 2) 2 5) w41089 (by decide +kernel)
def w41091 : Proof := (.fork 3 4
(G 5197 172876 (-38818) 71389 58282 (-1000) 1000 (-1000) (-1000) 1000 (-1000) 1000 1000 1000 1000 (-1000) (-1000))
(.fork 0 3
(.fork 1 3
(.fork 3 5
(G 5197 172876 (-50801) 412 86134 (-860) (-1000) 860 1000 (-1000) (-1000) 1000 1000 1000 1000 410 410)
(.fork 2 3
(.fork 0 4
(.fork 1 4
(.fork 4 5
(.fork 3 5
(G 5233 172814 (-50599) 245 86254 (-860) (-1000) 860 1000 (-1000) (-1000) 1000 1000 1000 1000 430 430)
(.fork 2 3
(.fork 0 3
(.fork 1 3
(.fork 3 4
(G 5215 172845 (-50239) 817 86460 (-850) (-1000) 850 1000 (-1000) (-1000) 1000 1000 1000 1000 440 440)
(G 5197 172876 (-50594) 1255 86248 (-847) (-1000) 847 1000 (-1000) (-1000) 1000 1000 1000 1000 433 433))
(G 5215 172845 (-50135) 761 86521 (-850) (-1000) 850 1000 (-1000) (-1000) 1000 1000 1000 1000 440 440))
(G 5215 172845 (-50029) 705 86583 (-850) (-1000) 850 1000 (-1000) (-1000) 1000 1000 1000 1000 440 440))
(G 5233 172814 (-49984) 569 86610 (-850) (-1000) 850 1000 (-1000) (-1000) 1000 1000 1000 1000 440 440)))
(G 5197 172876 (-484) 50227 86470 (-443) (-1000) 443 1000 (-1000) (-1000) (-1000) (-1000) 1000 1000 848 848))
(.fork 1 3
(.fork 3 5
(G 5233 172814 (-50688) 302 86201 (-860) (-1000) 860 1000 (-1000) (-1000) 1000 1000 1000 1000 430 430)
(.fork 2 3
(.fork 0 3
(.fork 3 4
(G 5215 172845 (-50600) 1035 86247 (-850) (-1000) 850 1000 (-1000) (-1000) 1000 1000 1000 1000 430 430)
(G 5197 172876 (-51020) 1294 85996 (-847) (-1000) 847 1000 (-1000) (-1000) 1000 1000 1000 1000 432 432))
(G 5215 172845 (-50495) 980 86309 (-850) (-1000) 850 1000 (-1000) (-1000) 1000 1000 1000 1000 430 430))
(G 5233 172814 (-50073) 627 86558 (-850) (-1000) 850 1000 (-1000) (-1000) 1000 1000 1000 1000 440 440)))
(G 5233 172814 (-50568) 249 86272 (-860) (-1000) 860 1000 (-1000) (-1000) 1000 1000 1000 1000 430 430)))
(.fork 0 3
(.fork 1 3
(.fork 3 5
(G 5233 172814 (-50775) 361 86150 (-860) (-1000) 860 1000 (-1000) (-1000) 1000 1000 1000 1000 430 430)
(.fork 2 3
(.fork 3 4
(G 5215 172845 (-50582) 1039 86258 (-850) (-1000) 850 1000 (-1000) (-1000) 1000 1000 1000 1000 430 430)
(G 5197 172876 (-51018) 1298 85997 (-847) (-1000) 847 1000 (-1000) (-1000) 1000 1000 1000 1000 432 432))
(G 5233 172814 (-50160) 687 86507 (-850) (-1000) 850 1000 (-1000) (-1000) 1000 1000 1000 1000 440 440)))
(G 5233 172814 (-50655) 308 86221 (-860) (-1000) 860 1000 (-1000) (-1000) 1000 1000 1000 1000 430 430))
(G 5233 172814 (-50531) 254 86293 (-860) (-1000) 860 1000 (-1000) (-1000) 1000 1000 1000 1000 430 430)))
(G 5197 172876 (-50407) (-15) 86366 (-860) (-1000) 860 1000 (-1000) (-1000) 1000 1000 1000 1000 430 430)))
(G 5197 172876 (-50568) 309 86272 (-860) (-1000) 860 1000 (-1000) (-1000) 1000 1000 1000 1000 410 410))
(G 5197 172876 (-50328) 207 86412 (-860) (-1000) 860 1000 (-1000) (-1000) 1000 1000 1000 1000 410 410)))
theorem k41092 : Valid (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (root ![1,2,3,4,0] 2) 0 5) 1 5) 5 2) 4 2) 2 3) 0 3) 1 3) 5 3) 4 3) 0 3) 1 3) 5 3) 3 2) 5 2) 1 2) 0 2) 2 3) 4 3) 4 2) 2 3) 0 3) 1 3) 5 3) 4 3) 3 2) 5 2) 1 2) 0 2) 2 4) := sound (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (root ![1,2,3,4,0] 2) 0 5) 1 5) 5 2) 4 2) 2 3) 0 3) 1 3) 5 3) 4 3) 0 3) 1 3) 5 3) 3 2) 5 2) 1 2) 0 2) 2 3) 4 3) 4 2) 2 3) 0 3) 1 3) 5 3) 4 3) 3 2) 5 2) 1 2) 0 2) 2 4) w41091 (by decide +kernel)
def w41093 : Proof := (.fork 2 5
(G 5268 172754 (-50660) 252 86218 (-860) (-1000) 860 1000 (-1000) (-1000) 1000 1000 1000 1000 410 410)
(.fork 3 4
(.fork 1 4
(.fork 2 4
(G 5268 172754 (-50153) (-540) 86512 (-860) (-1000) 860 1000 (-1000) (-1000) 1000 1000 1000 1000 430 430)
(.fork 0 2
(.fork 2 3
(G 5304 172692 (-50305) (-517) 86424 (-860) (-1000) 860 1000 (-1000) (-1000) 1000 1000 1000 1000 430 430)
(.fork 1 2
(L 1)
(G 5304 172692 (-50382) (-521) 86380 (-860) (-1000) 860 1000 (-1000) (-1000) 1000 1000 1000 1000 430 430)))
(.fork 0 4
(G 5304 172692 (-50274) (-486) 86442 (-860) (-1000) 860 1000 (-1000) (-1000) 1000 1000 1000 1000 430 430)
(.fork 0 5
(G 5304 172692 (-50204) (-361) 86484 (-860) (-1000) 860 1000 (-1000) (-1000) 1000 1000 1000 1000 430 430)
(.fork 2 3
(G 5268 172754 (-50968) 230 86036 (-860) (-1000) 860 1000 (-1000) (-1000) 1000 1000 1000 1000 410 410)
(.fork 1 2
(.fork 0 2
(G 5286 172723 (-50387) (-203) 86378 (-860) (-1000) 860 1000 (-1000) (-1000) 1000 1000 1000 1000 430 430)
(G 5268 172754 (-51067) 346 85977 (-860) (-1000) 860 1000 (-1000) (-1000) 1000 1000 1000 1000 410 410))
(G 5268 172754 (-51013) 258 86010 (-860) (-1000) 860 1000 (-1000) (-1000) 1000 1000 1000 1000 410 410)))))))
(.fork 1 2
(.fork 0 2
(.fork 2 3
(G 5304 172692 (-50330) (-397) 86410 (-860) (-1000) 860 1000 (-1000) (-1000) 1000 1000 1000 1000 430 430)
(.fork 2 4
(G 5304 172692 (-50406) (-400) 86366 (-860) (-1000) 860 1000 (-1000) (-1000) 1000 1000 1000 1000 430 430)
(L 1)))
(.fork 0 5
(G 5304 172692 (-50248) (-332) 86458 (-860) (-1000) 860 1000 (-1000) (-1000) 1000 1000 1000 1000 430 430)
(.fork 1 3
(.fork 2 3
(G 5268 172754 (-50969) 230 86036 (-860) (-1000) 860 1000 (-1000) (-1000) 1000 1000 1000 1000 410 410)
(.fork 2 4
(G 5268 172754 (-51013) 258 86009 (-860) (-1000) 860 1000 (-1000) (-1000) 1000 1000 1000 1000 410 410)
(.fork 0 2
(G 5286 172723 (-50387) (-203) 86377 (-860) (-1000) 860 1000 (-1000) (-1000) 1000 1000 1000 1000 430 430)
(G 5268 172754 (-51067) 346 85977 (-860) (-1000) 860 1000 (-1000) (-1000) 1000 1000 1000 1000 410 410))))
(.fork 1 4
(.fork 2 4
(G 5268 172754 (-51014) 258 86009 (-860) (-1000) 860 1000 (-1000) (-1000) 1000 1000 1000 1000 410 410)
(.fork 0 2
(G 5286 172723 (-50389) (-203) 86377 (-860) (-1000) 860 1000 (-1000) (-1000) 1000 1000 1000 1000 430 430)
(G 5268 172754 (-51068) 346 85976 (-860) (-1000) 860 1000 (-1000) (-1000) 1000 1000 1000 1000 410 410)))
(.fork 0 2
(G 5286 172723 (-50433) (-174) 86351 (-860) (-1000) 860 1000 (-1000) (-1000) 1000 1000 1000 1000 430 430)
(G 5268 172754 (-50374) (-95) 86386 (-860) (-1000) 860 1000 (-1000) (-1000) 1000 1000 1000 1000 430 430))))))
(G 5268 172754 (-50226) (-179) 86472 (-860) (-1000) 860 1000 (-1000) (-1000) 1000 1000 1000 1000 430 430)))
(.fork 2 3
(G 5268 172754 (-50588) 920 86256 (-850) (-1000) 850 1000 (-1000) (-1000) 1000 1000 1000 1000 410 410)
(.fork 1 2
(.fork 0 2
(.fork 2 4
(G 5304 172692 (-50416) (-339) 86361 (-860) (-1000) 860 1000 (-1000) (-1000) 1000 1000 1000 1000 430 430)
(L 1))
(.fork 0 5
(G 5304 172692 (-50334) (-274) 86408 (-860) (-1000) 860 1000 (-1000) (-1000) 1000 1000 1000 1000 430 430)
(.fork 1 4
(.fork 2 4
(G 5268 172754 (-50656) 794 86217 (-850) (-1000) 850 1000 (-1000) (-1000) 1000 1000 1000 1000 410 410)
(.fork 0 2
(G 5286 172723 (-50430) (-173) 86353 (-860) (-1000) 860 1000 (-1000) (-1000) 1000 1000 1000 1000 430 430)
(G 5268 172754 (-50711) 882 86184 (-850) (-1000) 850 1000 (-1000) (-1000) 1000 1000 1000 1000 410 410)))
(.fork 0 2
(G 5286 172723 (-50475) (-144) 86326 (-860) (-1000) 860 1000 (-1000) (-1000) 1000 1000 1000 1000 430 430)
(G 5268 172754 (-50755) 911 86157 (-850) (-1000) 850 1000 (-1000) (-1000) 1000 1000 1000 1000 410 410)))))
(G 5268 172754 (-50653) 857 86218 (-850) (-1000) 850 1000 (-1000) (-1000) 1000 1000 1000 1000 410 410)))))
theorem k41094 : Valid (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (root ![1,2,3,4,0] 2) 0 5) 1 5) 5 2) 4 2) 2 3) 0 3) 1 3) 5 3) 4 3) 0 3) 1 3) 5 3) 3 2) 5 2) 1 2) 0 2) 2 3) 4 3) 4 2) 2 3) 0 3) 1 3) 5 3) 4 3) 3 2) 5 2) 1 2) 0 2) 4 2) 1 3) 2 3) 0 3) 3 5) := sound (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (root ![1,2,3,4,0] 2) 0 5) 1 5) 5 2) 4 2) 2 3) 0 3) 1 3) 5 3) 4 3) 0 3) 1 3) 5 3) 3 2) 5 2) 1 2) 0 2) 2 3) 4 3) 4 2) 2 3) 0 3) 1 3) 5 3) 4 3) 3 2) 5 2) 1 2) 0 2) 4 2) 1 3) 2 3) 0 3) 3 5) w41093 (by decide +kernel)
def w41095 : Proof := (.fork 4 5
(.fork 2 5
(G 5268 172754 (-50374) 744 86382 (-850) (-1000) 850 1000 (-1000) (-1000) 1000 1000 1000 1000 420 420)
(.fork 1 2
(.fork 0 2
(.fork 2 3
(G 5268 172754 (-50241) 293 86462 (-850) (-1000) 850 1000 (-1000) (-1000) 1000 1000 1000 1000 430 430)
(.fork 2 4
(G 5304 172692 (-50185) 207 86495 (-850) (-1000) 850 1000 (-1000) (-1000) 1000 1000 1000 1000 430 430)
(L 1)))
(G 5268 172754 (-50502) 617 86308 (-850) (-1000) 850 1000 (-1000) (-1000) 1000 1000 1000 1000 420 420))
(G 5268 172754 (-50440) 680 86344 (-850) (-1000) 850 1000 (-1000) (-1000) 1000 1000 1000 1000 420 420)))
(.fork 1 4
(.fork 2 4
(G 5268 172754 (-50311) (-490) 86421 (-860) (-1000) 860 1000 (-1000) (-1000) 1000 1000 1000 1000 430 430)
(.fork 0 2
(.fork 2 3
(G 5268 172754 (-50132) 114 86526 (-850) (-1000) 850 1000 (-1000) (-1000) 1000 1000 1000 1000 430 430)
(.fork 2 5
(G 5304 172692 (-50077) 27 86558 (-850) (-1000) 850 1000 (-1000) (-1000) 1000 1000 1000 1000 430 430)
(.fork 1 2
(L 1)
(G 5304 172692 (-50153) 23 86514 (-850) (-1000) 850 1000 (-1000) (-1000) 1000 1000 1000 1000 430 430))))
(G 5268 172754 (-50394) 439 86373 (-850) (-1000) 850 1000 (-1000) (-1000) 1000 1000 1000 1000 420 420)))
(.fork 1 2
(.fork 0 2
(.fork 2 3
(G 5268 172754 (-50156) 235 86512 (-850) (-1000) 850 1000 (-1000) (-1000) 1000 1000 1000 1000 430 430)
(.fork 2 5
(G 5304 172692 (-50100) 148 86545 (-850) (-1000) 850 1000 (-1000) (-1000) 1000 1000 1000 1000 430 430)
(.fork 2 4
(G 5304 172692 (-50176) 145 86500 (-850) (-1000) 850 1000 (-1000) (-1000) 1000 1000 1000 1000 430 430)
(L 1))))
(G 5268 172754 (-50417) 559 86358 (-850) (-1000) 850 1000 (-1000) (-1000) 1000 1000 1000 1000 420 420))
(G 5268 172754 (-50384) (-130) 86379 (-860) (-1000) 860 1000 (-1000) (-1000) 1000 1000 1000 1000 430 430))))
theorem k41096 : Valid (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (root ![1,2,3,4,0] 2) 0 5) 1 5) 5 2) 4 2) 2 3) 0 3) 1 3) 5 3) 4 3) 0 3) 1 3) 5 3) 3 2) 5 2) 1 2) 0 2) 2 3) 4 3) 4 2) 2 3) 0 3) 1 3) 5 3) 4 3) 3 2) 5 2) 1 2) 0 2) 4 2) 1 3) 2 3) 0 3) 5 3) 3 4) := sound (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (root ![1,2,3,4,0] 2) 0 5) 1 5) 5 2) 4 2) 2 3) 0 3) 1 3) 5 3) 4 3) 0 3) 1 3) 5 3) 3 2) 5 2) 1 2) 0 2) 2 3) 4 3) 4 2) 2 3) 0 3) 1 3) 5 3) 4 3) 3 2) 5 2) 1 2) 0 2) 4 2) 1 3) 2 3) 0 3) 5 3) 3 4) w41095 (by decide +kernel)
def w41097 : Proof := (.fork 2 5
(G 5233 172814 (-50833) 363 86115 (-860) (-1000) 860 1000 (-1000) (-1000) 1000 1000 1000 1000 430 430)
(.fork 3 4
(.fork 1 4
(.fork 2 4
(G 5233 172814 (-50544) 725 86283 (-850) (-1000) 850 1000 (-1000) (-1000) 1000 1000 1000 1000 430 430)
(.fork 0 2
(.fork 2 3
(G 5251 172783 (-50621) 738 86238 (-850) (-1000) 850 1000 (-1000) (-1000) 1000 1000 1000 1000 430 430)
(.fork 1 2
(.fork 2 5
(G 5251 172783 (-50688) 738 86198 (-850) (-1000) 850 1000 (-1000) (-1000) 1000 1000 1000 1000 430 430)
(G 5251 172783 (-50577) 997 86261 (-845) (-1000) 845 1000 (-1000) (-1000) 1000 1000 1000 1000 430 430))
(G 5251 172783 (-50660) 737 86215 (-850) (-1000) 850 1000 (-1000) (-1000) 1000 1000 1000 1000 430 430)))
(G 5233 172814 (-50599) 816 86250 (-850) (-1000) 850 1000 (-1000) (-1000) 1000 1000 1000 1000 430 430)))
(.fork 1 2
(.fork 0 2
(.fork 2 3
(G 5251 172783 (-50633) 800 86230 (-850) (-1000) 850 1000 (-1000) (-1000) 1000 1000 1000 1000 430 430)
(.fork 2 4
(G 5251 172783 (-50672) 798 86208 (-850) (-1000) 850 1000 (-1000) (-1000) 1000 1000 1000 1000 430 430)
(.fork 2 5
(G 5251 172783 (-50700) 799 86191 (-850) (-1000) 850 1000 (-1000) (-1000) 1000 1000 1000 1000 430 430)
(G 5251 172783 (-1004) 50702 86188 (-432) (-1000) 432 1000 (-1000) (-1000) (-1000) (-1000) 1000 1000 843 843))))
(G 5233 172814 (-50611) 878 86242 (-850) (-1000) 850 1000 (-1000) (-1000) 1000 1000 1000 1000 430 430))
(G 5233 172814 (-50580) 910 86260 (-850) (-1000) 850 1000 (-1000) (-1000) 1000 1000 1000 1000 430 430)))
(.fork 2 3
(G 5233 172814 (-50590) 972 86254 (-850) (-1000) 850 1000 (-1000) (-1000) 1000 1000 1000 1000 430 430)
(.fork 1 2
(.fork 0 2
(.fork 2 4
(G 5251 172783 (-50676) 830 86205 (-850) (-1000) 850 1000 (-1000) (-1000) 1000 1000 1000 1000 430 430)
(.fork 2 5
(G 5251 172783 (-50706) 830 86187 (-850) (-1000) 850 1000 (-1000) (-1000) 1000 1000 1000 1000 430 430)
(G 5251 172783 (-1020) 50741 86164 (-432) (-1000) 432 1000 (-1000) (-1000) (-1000) (-1000) 1000 1000 843 843)))
(G 5233 172814 (-50655) 908 86217 (-850) (-1000) 850 1000 (-1000) (-1000) 1000 1000 1000 1000 430 430))
(G 5233 172814 (-50623) 940 86235 (-850) (-1000) 850 1000 (-1000) (-1000) 1000 1000 1000 1000 430 430)))))
theorem k41098 : Valid (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (root ![1,2,3,4,0] 2) 0 5) 1 5) 5 2) 4 2) 2 3) 0 3) 1 3) 5 3) 4 3) 0 3) 1 3) 5 3) 3 2) 5 2) 1 2) 0 2) 2 3) 4 3) 4 2) 2 3) 0 3) 1 3) 5 3) 4 3) 3 2) 5 2) 1 2) 0 2) 4 2) 1 3) 2 3) 0 3) 5 3) 4 3) 2 3) 0 3) 1 3) 3 5) := sound (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (root ![1,2,3,4,0] 2) 0 5) 1 5) 5 2) 4 2) 2 3) 0 3) 1 3) 5 3) 4 3) 0 3) 1 3) 5 3) 3 2) 5 2) 1 2) 0 2) 2 3) 4 3) 4 2) 2 3) 0 3) 1 3) 5 3) 4 3) 3 2) 5 2) 1 2) 0 2) 4 2) 1 3) 2 3) 0 3) 5 3) 4 3) 2 3) 0 3) 1 3) 3 5) w41097 (by decide +kernel)
def w41099 : Proof := (.fork 3 4
(.fork 4 5
(.fork 2 5
(G 5233 172814 (-50292) 777 86430 (-850) (-1000) 850 1000 (-1000) (-1000) 1000 1000 1000 1000 440 440)
(.fork 1 2
(.fork 0 2
(G 5233 172814 (-50592) 1132 86251 (-845) (-1000) 845 1000 (-1000) (-1000) 1000 1000 1000 1000 430 430)
(G 5233 172814 (-50357) 712 86392 (-850) (-1000) 850 1000 (-1000) (-1000) 1000 1000 1000 1000 440 440))
(G 5233 172814 (-50325) 744 86411 (-850) (-1000) 850 1000 (-1000) (-1000) 1000 1000 1000 1000 440 440)))
(.fork 1 4
(.fork 2 4
(G 5233 172814 (-50246) 527 86458 (-850) (-1000) 850 1000 (-1000) (-1000) 1000 1000 1000 1000 440 440)
(.fork 0 2
(G 5233 172814 (-50537) 1040 86284 (-845) (-1000) 845 1000 (-1000) (-1000) 1000 1000 1000 1000 430 430)
(G 5233 172814 (-50302) 619 86426 (-850) (-1000) 850 1000 (-1000) (-1000) 1000 1000 1000 1000 440 440)))
(.fork 1 2
(.fork 0 2
(G 5233 172814 (-50549) 1102 86276 (-845) (-1000) 845 1000 (-1000) (-1000) 1000 1000 1000 1000 430 430)
(G 5233 172814 (-50314) 681 86418 (-850) (-1000) 850 1000 (-1000) (-1000) 1000 1000 1000 1000 440 440))
(G 5233 172814 (-50282) 714 86436 (-850) (-1000) 850 1000 (-1000) (-1000) 1000 1000 1000 1000 440 440))))
(.fork 2 3
(.fork 0 3
(.fork 1 3
(G 5197 172876 (-50759) 1313 86150 (-847) (-1000) 847 1000 (-1000) (-1000) 1000 1000 1000 1000 433 433)
(G 5215 172845 (-50633) 1246 86225 (-847) (-1000) 847 1000 (-1000) (-1000) 1000 1000 1000 1000 433 433))
(G 5215 172845 (-50571) 1220 86262 (-847) (-1000) 847 1000 (-1000) (-1000) 1000 1000 1000 1000 433 433))
(.fork 2 5
(G 5233 172814 (-50538) 1146 86282 (-847) (-1000) 847 1000 (-1000) (-1000) 1000 1000 1000 1000 433 433)
(.fork 1 2
(.fork 0 2
(G 5233 172814 (-50697) 1188 86188 (-845) (-1000) 845 1000 (-1000) (-1000) 1000 1000 1000 1000 430 430)
(G 5233 172814 (-50603) 1081 86245 (-847) (-1000) 847 1000 (-1000) (-1000) 1000 1000 1000 1000 433 433))
(G 5233 172814 (-50571) 1113 86263 (-847) (-1000) 847 1000 (-1000) (-1000) 1000 1000 1000 1000 433 433)))))
theorem k41100 : Valid (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (root ![1,2,3,4,0] 2) 0 5) 1 5) 5 2) 4 2) 2 3) 0 3) 1 3) 5 3) 4 3) 0 3) 1 3) 5 3) 3 2) 5 2) 1 2) 0 2) 2 3) 4 3) 4 2) 2 3) 0 3) 1 3) 5 3) 4 3) 3 2) 5 2) 1 2) 0 2) 4 2) 1 3) 2 3) 0 3) 5 3) 4 3) 2 3) 0 3) 1 3) 5 3) := sound (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (root ![1,2,3,4,0] 2) 0 5) 1 5) 5 2) 4 2) 2 3) 0 3) 1 3) 5 3) 4 3) 0 3) 1 3) 5 3) 3 2) 5 2) 1 2) 0 2) 2 3) 4 3) 4 2) 2 3) 0 3) 1 3) 5 3) 4 3) 3 2) 5 2) 1 2) 0 2) 4 2) 1 3) 2 3) 0 3) 5 3) 4 3) 2 3) 0 3) 1 3) 5 3) w41099 (by decide +kernel)
theorem k41101 : Valid (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (root ![1,2,3,4,0] 2) 0 5) 1 5) 5 2) 4 2) 2 3) 0 3) 1 3) 5 3) 4 3) 0 3) 1 3) 5 3) 3 2) 5 2) 1 2) 0 2) 2 3) 4 3) 4 2) 2 3) 0 3) 1 3) 5 3) 4 3) 3 2) 5 2) 1 2) 0 2) 4 2) 1 3) 2 3) 0 3) 5 3) 4 3) 2 3) 0 3) 1 3) := glue (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (root ![1,2,3,4,0] 2) 0 5) 1 5) 5 2) 4 2) 2 3) 0 3) 1 3) 5 3) 4 3) 0 3) 1 3) 5 3) 3 2) 5 2) 1 2) 0 2) 2 3) 4 3) 4 2) 2 3) 0 3) 1 3) 5 3) 4 3) 3 2) 5 2) 1 2) 0 2) 4 2) 1 3) 2 3) 0 3) 5 3) 4 3) 2 3) 0 3) 1 3) 3 5 k41098 k41100 (by decide +kernel)
def w41102 : Proof := (.fork 1 2
(.fork 2 5
(G 5233 172814 (-50805) 304 86132 (-860) (-1000) 860 1000 (-1000) (-1000) 1000 1000 1000 1000 430 430)
(.fork 3 4
(.fork 2 4
(G 5233 172814 (-50528) 728 86292 (-850) (-1000) 850 1000 (-1000) (-1000) 1000 1000 1000 1000 430 430)
(.fork 0 2
(.fork 2 3
(G 5251 172783 (-50605) 741 86247 (-850) (-1000) 850 1000 (-1000) (-1000) 1000 1000 1000 1000 430 430)
(.fork 1 2
(.fork 2 5
(G 5251 172783 (-50680) 739 86203 (-850) (-1000) 850 1000 (-1000) (-1000) 1000 1000 1000 1000 430 430)
(G 5251 172783 (-50569) 999 86266 (-845) (-1000) 845 1000 (-1000) (-1000) 1000 1000 1000 1000 430 430))
(G 5251 172783 (-50635) 742 86230 (-850) (-1000) 850 1000 (-1000) (-1000) 1000 1000 1000 1000 430 430)))
(G 5233 172814 (-50583) 819 86259 (-850) (-1000) 850 1000 (-1000) (-1000) 1000 1000 1000 1000 430 430)))
(.fork 2 3
(G 5233 172814 (-50564) 913 86270 (-850) (-1000) 850 1000 (-1000) (-1000) 1000 1000 1000 1000 430 430)
(.fork 0 2
(.fork 2 4
(G 5251 172783 (-50618) 803 86239 (-850) (-1000) 850 1000 (-1000) (-1000) 1000 1000 1000 1000 430 430)
(.fork 1 2
(.fork 2 5
(G 5251 172783 (-50693) 801 86195 (-850) (-1000) 850 1000 (-1000) (-1000) 1000 1000 1000 1000 430 430)
(G 5251 172783 (-991) 50728 86173 (-432) (-1000) 432 1000 (-1000) (-1000) (-1000) (-1000) 1000 1000 843 843))
(G 5251 172783 (-50647) 804 86222 (-850) (-1000) 850 1000 (-1000) (-1000) 1000 1000 1000 1000 430 430)))
(G 5233 172814 (-50595) 881 86251 (-850) (-1000) 850 1000 (-1000) (-1000) 1000 1000 1000 1000 430 430)))))
(G 5233 172814 (-50714) 308 86186 (-860) (-1000) 860 1000 (-1000) (-1000) 1000 1000 1000 1000 430 430))
theorem k41103 : Valid (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (root ![1,2,3,4,0] 2) 0 5) 1 5) 5 2) 4 2) 2 3) 0 3) 1 3) 5 3) 4 3) 0 3) 1 3) 5 3) 3 2) 5 2) 1 2) 0 2) 2 3) 4 3) 4 2) 2 3) 0 3) 1 3) 5 3) 4 3) 3 2) 5 2) 1 2) 0 2) 4 2) 1 3) 2 3) 0 3) 5 3) 4 3) 2 3) 0 3) 3 1) := sound (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (root ![1,2,3,4,0] 2) 0 5) 1 5) 5 2) 4 2) 2 3) 0 3) 1 3) 5 3) 4 3) 0 3) 1 3) 5 3) 3 2) 5 2) 1 2) 0 2) 2 3) 4 3) 4 2) 2 3) 0 3) 1 3) 5 3) 4 3) 3 2) 5 2) 1 2) 0 2) 4 2) 1 3) 2 3) 0 3) 5 3) 4 3) 2 3) 0 3) 3 1) w41102 (by decide +kernel)
theorem k41104 : Valid (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (root ![1,2,3,4,0] 2) 0 5) 1 5) 5 2) 4 2) 2 3) 0 3) 1 3) 5 3) 4 3) 0 3) 1 3) 5 3) 3 2) 5 2) 1 2) 0 2) 2 3) 4 3) 4 2) 2 3) 0 3) 1 3) 5 3) 4 3) 3 2) 5 2) 1 2) 0 2) 4 2) 1 3) 2 3) 0 3) 5 3) 4 3) 2 3) 0 3) := glue (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (root ![1,2,3,4,0] 2) 0 5) 1 5) 5 2) 4 2) 2 3) 0 3) 1 3) 5 3) 4 3) 0 3) 1 3) 5 3) 3 2) 5 2) 1 2) 0 2) 2 3) 4 3) 4 2) 2 3) 0 3) 1 3) 5 3) 4 3) 3 2) 5 2) 1 2) 0 2) 4 2) 1 3) 2 3) 0 3) 5 3) 4 3) 2 3) 0 3) 1 3 k41101 k41103 (by decide +kernel)
def w41105 : Proof := (.fork 0 2
(.fork 1 2
(.fork 2 5
(G 5233 172814 (-50775) 246 86150 (-860) (-1000) 860 1000 (-1000) (-1000) 1000 1000 1000 1000 430 430)
(.fork 2 4
(G 5233 172814 (-50511) 732 86303 (-850) (-1000) 850 1000 (-1000) (-1000) 1000 1000 1000 1000 430 430)
(.fork 2 3
(G 5233 172814 (-50566) 823 86269 (-850) (-1000) 850 1000 (-1000) (-1000) 1000 1000 1000 1000 430 430)
(.fork 0 2
(.fork 1 2
(.fork 2 5
(G 5251 172783 (-50672) 741 86208 (-850) (-1000) 850 1000 (-1000) (-1000) 1000 1000 1000 1000 430 430)
(G 5251 172783 (-50560) 1001 86271 (-845) (-1000) 845 1000 (-1000) (-1000) 1000 1000 1000 1000 430 430))
(G 5251 172783 (-50626) 744 86235 (-850) (-1000) 850 1000 (-1000) (-1000) 1000 1000 1000 1000 430 430))
(G 5251 172783 (-50579) 746 86262 (-850) (-1000) 850 1000 (-1000) (-1000) 1000 1000 1000 1000 430 430)))))
(G 5233 172814 (-50684) 250 86204 (-860) (-1000) 860 1000 (-1000) (-1000) 1000 1000 1000 1000 430 430))
(G 5233 172814 (-50590) 255 86259 (-860) (-1000) 860 1000 (-1000) (-1000) 1000 1000 1000 1000 430 430))
theorem k41106 : Valid (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (root ![1,2,3,4,0] 2) 0 5) 1 5) 5 2) 4 2) 2 3) 0 3) 1 3) 5 3) 4 3) 0 3) 1 3) 5 3) 3 2) 5 2) 1 2) 0 2) 2 3) 4 3) 4 2) 2 3) 0 3) 1 3) 5 3) 4 3) 3 2) 5 2) 1 2) 0 2) 4 2) 1 3) 2 3) 0 3) 5 3) 4 3) 2 3) 3 0) := sound (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (root ![1,2,3,4,0] 2) 0 5) 1 5) 5 2) 4 2) 2 3) 0 3) 1 3) 5 3) 4 3) 0 3) 1 3) 5 3) 3 2) 5 2) 1 2) 0 2) 2 3) 4 3) 4 2) 2 3) 0 3) 1 3) 5 3) 4 3) 3 2) 5 2) 1 2) 0 2) 4 2) 1 3) 2 3) 0 3) 5 3) 4 3) 2 3) 3 0) w41105 (by decide +kernel)
theorem k41107 : Valid (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (root ![1,2,3,4,0] 2) 0 5) 1 5) 5 2) 4 2) 2 3) 0 3) 1 3) 5 3) 4 3) 0 3) 1 3) 5 3) 3 2) 5 2) 1 2) 0 2) 2 3) 4 3) 4 2) 2 3) 0 3) 1 3) 5 3) 4 3) 3 2) 5 2) 1 2) 0 2) 4 2) 1 3) 2 3) 0 3) 5 3) 4 3) 2 3) := glue (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (root ![1,2,3,4,0] 2) 0 5) 1 5) 5 2) 4 2) 2 3) 0 3) 1 3) 5 3) 4 3) 0 3) 1 3) 5 3) 3 2) 5 2) 1 2) 0 2) 2 3) 4 3) 4 2) 2 3) 0 3) 1 3) 5 3) 4 3) 3 2) 5 2) 1 2) 0 2) 4 2) 1 3) 2 3) 0 3) 5 3) 4 3) 2 3) 0 3 k41104 k41106 (by decide +kernel)
def w41108 : Proof := (.fork 0 3
(.fork 1 3
(.fork 3 5
(G 5268 172754 (-50672) 848 86207 (-850) (-1000) 850 1000 (-1000) (-1000) 1000 1000 1000 1000 420 420)
(.fork 2 4
(.fork 3 4
(G 5268 172754 (-50461) 582 86333 (-850) (-1000) 850 1000 (-1000) (-1000) 1000 1000 1000 1000 430 430)
(.fork 2 3
(.fork 0 3
(.fork 1 3
(.fork 3 5
(G 5268 172754 (-50647) 667 86223 (-850) (-1000) 850 1000 (-1000) (-1000) 1000 1000 1000 1000 430 430)
(G 5268 172754 (-50505) 754 86306 (-847) (-1000) 847 1000 (-1000) (-1000) 1000 1000 1000 1000 433 433))
(G 5268 172754 (-50601) 669 86250 (-850) (-1000) 850 1000 (-1000) (-1000) 1000 1000 1000 1000 430 430))
(G 5268 172754 (-50554) 672 86278 (-850) (-1000) 850 1000 (-1000) (-1000) 1000 1000 1000 1000 430 430))
(G 5268 172754 (-50496) 613 86312 (-850) (-1000) 850 1000 (-1000) (-1000) 1000 1000 1000 1000 430 430)))
(.fork 2 3
(.fork 3 4
(G 5268 172754 (-50478) 617 86322 (-850) (-1000) 850 1000 (-1000) (-1000) 1000 1000 1000 1000 430 430)
(.fork 0 3
(.fork 1 3
(.fork 3 5
(G 5268 172754 (-50629) 670 86234 (-850) (-1000) 850 1000 (-1000) (-1000) 1000 1000 1000 1000 430 430)
(G 5268 172754 (-860) 50665 86211 (-432) (-1000) 432 1000 (-1000) (-1000) (-1000) (-1000) 1000 1000 843 843))
(G 5268 172754 (-50584) 673 86260 (-850) (-1000) 850 1000 (-1000) (-1000) 1000 1000 1000 1000 430 430))
(G 5268 172754 (-50537) 675 86288 (-850) (-1000) 850 1000 (-1000) (-1000) 1000 1000 1000 1000 430 430)))
(G 5268 172754 (-50408) 592 86363 (-850) (-1000) 850 1000 (-1000) (-1000) 1000 1000 1000 1000 430 430))))
(G 5268 172754 (-50582) 854 86259 (-850) (-1000) 850 1000 (-1000) (-1000) 1000 1000 1000 1000 420 420))
(G 5268 172754 (-50489) 859 86314 (-850) (-1000) 850 1000 (-1000) (-1000) 1000 1000 1000 1000 420 420))
theorem k41109 : Valid (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (root ![1,2,3,4,0] 2) 0 5) 1 5) 5 2) 4 2) 2 3) 0 3) 1 3) 5 3) 4 3) 0 3) 1 3) 5 3) 3 2) 5 2) 1 2) 0 2) 2 3) 4 3) 4 2) 2 3) 0 3) 1 3) 5 3) 4 3) 3 2) 5 2) 1 2) 0 2) 4 2) 1 3) 2 3) 0 3) 5 3) 4 3) 3 2) 2 5) := sound (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (root ![1,2,3,4,0] 2) 0 5) 1 5) 5 2) 4 2) 2 3) 0 3) 1 3) 5 3) 4 3) 0 3) 1 3) 5 3) 3 2) 5 2) 1 2) 0 2) 2 3) 4 3) 4 2) 2 3) 0 3) 1 3) 5 3) 4 3) 3 2) 5 2) 1 2) 0 2) 4 2) 1 3) 2 3) 0 3) 5 3) 4 3) 3 2) 2 5) w41108 (by decide +kernel)
def w41110 : Proof := (.fork 2 4
(.fork 0 4
(.fork 1 4
(.fork 4 5
(.fork 3 5
(G 5286 172723 (-50401) 360 86369 (-850) (-1000) 850 1000 (-1000) (-1000) 1000 1000 1000 1000 430 430)
(G 5268 172754 (-50331) 543 86409 (-847) (-1000) 847 1000 (-1000) (-1000) 1000 1000 1000 1000 432 432))
(G 5268 172754 (-50267) 488 86446 (-847) (-1000) 847 1000 (-1000) (-1000) 1000 1000 1000 1000 433 433))
(.fork 1 3
(.fork 3 5
(G 5286 172723 (-50446) 389 86343 (-850) (-1000) 850 1000 (-1000) (-1000) 1000 1000 1000 1000 430 430)
(G 5268 172754 (-50375) 572 86383 (-847) (-1000) 847 1000 (-1000) (-1000) 1000 1000 1000 1000 432 432))
(G 5286 172723 (-50386) 363 86378 (-850) (-1000) 850 1000 (-1000) (-1000) 1000 1000 1000 1000 430 430)))
(.fork 0 3
(.fork 1 3
(.fork 3 5
(G 5286 172723 (-50489) 419 86317 (-850) (-1000) 850 1000 (-1000) (-1000) 1000 1000 1000 1000 430 430)
(G 5268 172754 (-50418) 602 86358 (-847) (-1000) 847 1000 (-1000) (-1000) 1000 1000 1000 1000 432 432))
(G 5286 172723 (-50429) 392 86352 (-850) (-1000) 850 1000 (-1000) (-1000) 1000 1000 1000 1000 430 430))
(G 5286 172723 (-50368) 365 86388 (-850) (-1000) 850 1000 (-1000) (-1000) 1000 1000 1000 1000 430 430)))
(.fork 2 3
(.fork 0 3
(.fork 1 3
(.fork 3 5
(.fork 2 5
(G 5286 172723 (-50518) 419 86300 (-850) (-1000) 850 1000 (-1000) (-1000) 1000 1000 1000 1000 430 430)
(G 5286 172723 (-50558) 767 86275 (-845) (-1000) 845 1000 (-1000) (-1000) 1000 1000 1000 1000 426 426))
(G 5268 172754 (-50563) 794 86271 (-845) (-1000) 845 1000 (-1000) (-1000) 1000 1000 1000 1000 428 428))
(.fork 1 2
(.fork 2 5
(G 5286 172723 (-50504) 390 86309 (-850) (-1000) 850 1000 (-1000) (-1000) 1000 1000 1000 1000 430 430)
(G 5286 172723 (-50544) 738 86283 (-845) (-1000) 845 1000 (-1000) (-1000) 1000 1000 1000 1000 426 426))
(G 5286 172723 (-50459) 392 86335 (-850) (-1000) 850 1000 (-1000) (-1000) 1000 1000 1000 1000 430 430)))
(.fork 0 2
(.fork 1 2
(.fork 2 5
(G 5286 172723 (-50489) 360 86318 (-850) (-1000) 850 1000 (-1000) (-1000) 1000 1000 1000 1000 430 430)
(G 5286 172723 (-50530) 709 86292 (-845) (-1000) 845 1000 (-1000) (-1000) 1000 1000 1000 1000 426 426))
(G 5286 172723 (-50444) 363 86344 (-850) (-1000) 850 1000 (-1000) (-1000) 1000 1000 1000 1000 430 430))
(G 5286 172723 (-50397) 365 86371 (-850) (-1000) 850 1000 (-1000) (-1000) 1000 1000 1000 1000 430 430)))
(L 1)))
theorem k41111 : Valid (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (root ![1,2,3,4,0] 2) 0 5) 1 5) 5 2) 4 2) 2 3) 0 3) 1 3) 5 3) 4 3) 0 3) 1 3) 5 3) 3 2) 5 2) 1 2) 0 2) 2 3) 4 3) 4 2) 2 3) 0 3) 1 3) 5 3) 4 3) 3 2) 5 2) 1 2) 0 2) 4 2) 1 3) 2 3) 0 3) 5 3) 4 3) 3 2) 5 2) 1 2) 0 2) := sound (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (root ![1,2,3,4,0] 2) 0 5) 1 5) 5 2) 4 2) 2 3) 0 3) 1 3) 5 3) 4 3) 0 3) 1 3) 5 3) 3 2) 5 2) 1 2) 0 2) 2 3) 4 3) 4 2) 2 3) 0 3) 1 3) 5 3) 4 3) 3 2) 5 2) 1 2) 0 2) 4 2) 1 3) 2 3) 0 3) 5 3) 4 3) 3 2) 5 2) 1 2) 0 2) w41110 (by decide +kernel)
def w41112 : Proof := (.fork 0 3
(.fork 2 4
(.fork 1 4
(.fork 4 5
(.fork 3 5
(G 5268 172754 (-50385) 469 86378 (-850) (-1000) 850 1000 (-1000) (-1000) 1000 1000 1000 1000 430 430)
(.fork 2 3
(.fork 1 3
(.fork 3 4
(G 5268 172754 (-50560) 549 86275 (-850) (-1000) 850 1000 (-1000) (-1000) 1000 1000 1000 1000 430 430)
(.fork 0 3
(G 5268 172754 (-827) 50586 86258 (-432) (-1000) 432 1000 (-1000) (-1000) (-1000) (-1000) 1000 1000 843 843)
(G 5268 172754 (-50618) 608 86241 (-850) (-1000) 850 1000 (-1000) (-1000) 1000 1000 1000 1000 430 430)))
(G 5268 172754 (-50508) 521 86306 (-850) (-1000) 850 1000 (-1000) (-1000) 1000 1000 1000 1000 430 430))
(G 5268 172754 (-50455) 493 86337 (-850) (-1000) 850 1000 (-1000) (-1000) 1000 1000 1000 1000 430 430)))
(.fork 3 4
(G 5268 172754 (-50438) 459 86347 (-850) (-1000) 850 1000 (-1000) (-1000) 1000 1000 1000 1000 430 430)
(.fork 2 3
(.fork 1 3
(.fork 3 5
(G 5268 172754 (-50577) 546 86265 (-850) (-1000) 850 1000 (-1000) (-1000) 1000 1000 1000 1000 430 430)
(.fork 0 3
(G 5268 172754 (-50493) 692 86313 (-847) (-1000) 847 1000 (-1000) (-1000) 1000 1000 1000 1000 433 433)
(G 5268 172754 (-50636) 605 86230 (-850) (-1000) 850 1000 (-1000) (-1000) 1000 1000 1000 1000 430 430)))
(G 5268 172754 (-50525) 518 86295 (-850) (-1000) 850 1000 (-1000) (-1000) 1000 1000 1000 1000 430 430))
(G 5268 172754 (-50473) 490 86326 (-850) (-1000) 850 1000 (-1000) (-1000) 1000 1000 1000 1000 430 430))))
(.fork 1 3
(.fork 3 5
(G 5268 172754 (-50430) 498 86352 (-850) (-1000) 850 1000 (-1000) (-1000) 1000 1000 1000 1000 430 430)
(.fork 2 3
(.fork 3 4
(G 5268 172754 (-50553) 551 86279 (-850) (-1000) 850 1000 (-1000) (-1000) 1000 1000 1000 1000 430 430)
(.fork 0 3
(G 5268 172754 (-813) 50611 86243 (-432) (-1000) 432 1000 (-1000) (-1000) (-1000) (-1000) 1000 1000 843 843)
(G 5268 172754 (-50610) 610 86245 (-850) (-1000) 850 1000 (-1000) (-1000) 1000 1000 1000 1000 430 430)))
(G 5268 172754 (-50500) 523 86310 (-850) (-1000) 850 1000 (-1000) (-1000) 1000 1000 1000 1000 430 430)))
(G 5268 172754 (-50370) 471 86387 (-850) (-1000) 850 1000 (-1000) (-1000) 1000 1000 1000 1000 430 430)))
(.fork 2 3
(.fork 1 3
(.fork 3 5
(G 5268 172754 (-50473) 528 86326 (-850) (-1000) 850 1000 (-1000) (-1000) 1000 1000 1000 1000 430 430)
(.fork 3 4
(G 5268 172754 (-50543) 552 86285 (-850) (-1000) 850 1000 (-1000) (-1000) 1000 1000 1000 1000 430 430)
(.fork 0 3
(G 5268 172754 (-800) 50636 86228 (-432) (-1000) 432 1000 (-1000) (-1000) (-1000) (-1000) 1000 1000 843 843)
(G 5268 172754 (-50601) 611 86250 (-850) (-1000) 850 1000 (-1000) (-1000) 1000 1000 1000 1000 430 430))))
(G 5268 172754 (-50413) 501 86361 (-850) (-1000) 850 1000 (-1000) (-1000) 1000 1000 1000 1000 430 430))
(G 5268 172754 (-50352) 474 86397 (-850) (-1000) 850 1000 (-1000) (-1000) 1000 1000 1000 1000 430 430)))
(G 5268 172754 (-50618) 732 86240 (-850) (-1000) 850 1000 (-1000) (-1000) 1000 1000 1000 1000 420 420))
theorem k41113 : Valid (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (root ![1,2,3,4,0] 2) 0 5) 1 5) 5 2) 4 2) 2 3) 0 3) 1 3) 5 3) 4 3) 0 3) 1 3) 5 3) 3 2) 5 2) 1 2) 0 2) 2 3) 4 3) 4 2) 2 3) 0 3) 1 3) 5 3) 4 3) 3 2) 5 2) 1 2) 0 2) 4 2) 1 3) 2 3) 0 3) 5 3) 4 3) 3 2) 5 2) 1 2) 2 0) := sound (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (root ![1,2,3,4,0] 2) 0 5) 1 5) 5 2) 4 2) 2 3) 0 3) 1 3) 5 3) 4 3) 0 3) 1 3) 5 3) 3 2) 5 2) 1 2) 0 2) 2 3) 4 3) 4 2) 2 3) 0 3) 1 3) 5 3) 4 3) 3 2) 5 2) 1 2) 0 2) 4 2) 1 3) 2 3) 0 3) 5 3) 4 3) 3 2) 5 2) 1 2) 2 0) w41112 (by decide +kernel)
theorem k41114 : Valid (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (root ![1,2,3,4,0] 2) 0 5) 1 5) 5 2) 4 2) 2 3) 0 3) 1 3) 5 3) 4 3) 0 3) 1 3) 5 3) 3 2) 5 2) 1 2) 0 2) 2 3) 4 3) 4 2) 2 3) 0 3) 1 3) 5 3) 4 3) 3 2) 5 2) 1 2) 0 2) 4 2) 1 3) 2 3) 0 3) 5 3) 4 3) 3 2) 5 2) 1 2) := glue (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (root ![1,2,3,4,0] 2) 0 5) 1 5) 5 2) 4 2) 2 3) 0 3) 1 3) 5 3) 4 3) 0 3) 1 3) 5 3) 3 2) 5 2) 1 2) 0 2) 2 3) 4 3) 4 2) 2 3) 0 3) 1 3) 5 3) 4 3) 3 2) 5 2) 1 2) 0 2) 4 2) 1 3) 2 3) 0 3) 5 3) 4 3) 3 2) 5 2) 1 2) 0 2 k41111 k41113 (by decide +kernel)
def w41115 : Proof := (.fork 0 3
(.fork 1 3
(.fork 2 4
(.fork 4 5
(.fork 3 5
(G 5268 172754 (-50398) 530 86370 (-850) (-1000) 850 1000 (-1000) (-1000) 1000 1000 1000 1000 430 430)
(.fork 2 3
(.fork 3 4
(G 5268 172754 (-50520) 583 86298 (-850) (-1000) 850 1000 (-1000) (-1000) 1000 1000 1000 1000 430 430)
(.fork 0 3
(.fork 1 3
(G 5268 172754 (-843) 50626 86234 (-432) (-1000) 432 1000 (-1000) (-1000) (-1000) (-1000) 1000 1000 843 843)
(G 5268 172754 (-50626) 639 86236 (-850) (-1000) 850 1000 (-1000) (-1000) 1000 1000 1000 1000 430 430))
(G 5268 172754 (-50578) 641 86264 (-850) (-1000) 850 1000 (-1000) (-1000) 1000 1000 1000 1000 430 430)))
(G 5268 172754 (-50468) 555 86329 (-850) (-1000) 850 1000 (-1000) (-1000) 1000 1000 1000 1000 430 430)))
(.fork 3 4
(G 5268 172754 (-50450) 520 86339 (-850) (-1000) 850 1000 (-1000) (-1000) 1000 1000 1000 1000 430 430)
(.fork 2 3
(.fork 3 5
(G 5268 172754 (-50537) 580 86288 (-850) (-1000) 850 1000 (-1000) (-1000) 1000 1000 1000 1000 430 430)
(.fork 0 3
(.fork 1 3
(G 5268 172754 (-50500) 723 86309 (-847) (-1000) 847 1000 (-1000) (-1000) 1000 1000 1000 1000 433 433)
(G 5268 172754 (-50643) 635 86226 (-850) (-1000) 850 1000 (-1000) (-1000) 1000 1000 1000 1000 430 430))
(G 5268 172754 (-50596) 638 86253 (-850) (-1000) 850 1000 (-1000) (-1000) 1000 1000 1000 1000 430 430)))
(G 5268 172754 (-50486) 551 86319 (-850) (-1000) 850 1000 (-1000) (-1000) 1000 1000 1000 1000 430 430))))
(.fork 2 3
(.fork 3 5
(G 5268 172754 (-50442) 560 86344 (-850) (-1000) 850 1000 (-1000) (-1000) 1000 1000 1000 1000 430 430)
(.fork 3 4
(G 5268 172754 (-50513) 584 86303 (-850) (-1000) 850 1000 (-1000) (-1000) 1000 1000 1000 1000 430 430)
(.fork 0 3
(.fork 1 3
(G 5268 172754 (-830) 50652 86219 (-432) (-1000) 432 1000 (-1000) (-1000) (-1000) (-1000) 1000 1000 843 843)
(G 5268 172754 (-50618) 640 86241 (-850) (-1000) 850 1000 (-1000) (-1000) 1000 1000 1000 1000 430 430))
(G 5268 172754 (-50570) 643 86268 (-850) (-1000) 850 1000 (-1000) (-1000) 1000 1000 1000 1000 430 430))))
(G 5268 172754 (-50383) 533 86379 (-850) (-1000) 850 1000 (-1000) (-1000) 1000 1000 1000 1000 430 430)))
(G 5268 172754 (-50649) 790 86221 (-850) (-1000) 850 1000 (-1000) (-1000) 1000 1000 1000 1000 420 420))
(G 5268 172754 (-50555) 795 86276 (-850) (-1000) 850 1000 (-1000) (-1000) 1000 1000 1000 1000 420 420))
theorem k41116 : Valid (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (root ![1,2,3,4,0] 2) 0 5) 1 5) 5 2) 4 2) 2 3) 0 3) 1 3) 5 3) 4 3) 0 3) 1 3) 5 3) 3 2) 5 2) 1 2) 0 2) 2 3) 4 3) 4 2) 2 3) 0 3) 1 3) 5 3) 4 3) 3 2) 5 2) 1 2) 0 2) 4 2) 1 3) 2 3) 0 3) 5 3) 4 3) 3 2) 5 2) 2 1) := sound (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (root ![1,2,3,4,0] 2) 0 5) 1 5) 5 2) 4 2) 2 3) 0 3) 1 3) 5 3) 4 3) 0 3) 1 3) 5 3) 3 2) 5 2) 1 2) 0 2) 2 3) 4 3) 4 2) 2 3) 0 3) 1 3) 5 3) 4 3) 3 2) 5 2) 1 2) 0 2) 4 2) 1 3) 2 3) 0 3) 5 3) 4 3) 3 2) 5 2) 2 1) w41115 (by decide +kernel)
theorem k41117 : Valid (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (root ![1,2,3,4,0] 2) 0 5) 1 5) 5 2) 4 2) 2 3) 0 3) 1 3) 5 3) 4 3) 0 3) 1 3) 5 3) 3 2) 5 2) 1 2) 0 2) 2 3) 4 3) 4 2) 2 3) 0 3) 1 3) 5 3) 4 3) 3 2) 5 2) 1 2) 0 2) 4 2) 1 3) 2 3) 0 3) 5 3) 4 3) 3 2) 5 2) := glue (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (root ![1,2,3,4,0] 2) 0 5) 1 5) 5 2) 4 2) 2 3) 0 3) 1 3) 5 3) 4 3) 0 3) 1 3) 5 3) 3 2) 5 2) 1 2) 0 2) 2 3) 4 3) 4 2) 2 3) 0 3) 1 3) 5 3) 4 3) 3 2) 5 2) 1 2) 0 2) 4 2) 1 3) 2 3) 0 3) 5 3) 4 3) 3 2) 5 2) 1 2 k41114 k41116 (by decide +kernel)
theorem k41118 : Valid (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (root ![1,2,3,4,0] 2) 0 5) 1 5) 5 2) 4 2) 2 3) 0 3) 1 3) 5 3) 4 3) 0 3) 1 3) 5 3) 3 2) 5 2) 1 2) 0 2) 2 3) 4 3) 4 2) 2 3) 0 3) 1 3) 5 3) 4 3) 3 2) 5 2) 1 2) 0 2) 4 2) 1 3) 2 3) 0 3) 5 3) 4 3) 3 2) := glue (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (root ![1,2,3,4,0] 2) 0 5) 1 5) 5 2) 4 2) 2 3) 0 3) 1 3) 5 3) 4 3) 0 3) 1 3) 5 3) 3 2) 5 2) 1 2) 0 2) 2 3) 4 3) 4 2) 2 3) 0 3) 1 3) 5 3) 4 3) 3 2) 5 2) 1 2) 0 2) 4 2) 1 3) 2 3) 0 3) 5 3) 4 3) 3 2) 2 5 k41109 k41117 (by decide +kernel)
theorem k41119 : Valid (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (root ![1,2,3,4,0] 2) 0 5) 1 5) 5 2) 4 2) 2 3) 0 3) 1 3) 5 3) 4 3) 0 3) 1 3) 5 3) 3 2) 5 2) 1 2) 0 2) 2 3) 4 3) 4 2) 2 3) 0 3) 1 3) 5 3) 4 3) 3 2) 5 2) 1 2) 0 2) 4 2) 1 3) 2 3) 0 3) 5 3) 4 3) := glue (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (root ![1,2,3,4,0] 2) 0 5) 1 5) 5 2) 4 2) 2 3) 0 3) 1 3) 5 3) 4 3) 0 3) 1 3) 5 3) 3 2) 5 2) 1 2) 0 2) 2 3) 4 3) 4 2) 2 3) 0 3) 1 3) 5 3) 4 3) 3 2) 5 2) 1 2) 0 2) 4 2) 1 3) 2 3) 0 3) 5 3) 4 3) 2 3 k41107 k41118 (by decide +kernel)
theorem k41120 : Valid (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (root ![1,2,3,4,0] 2) 0 5) 1 5) 5 2) 4 2) 2 3) 0 3) 1 3) 5 3) 4 3) 0 3) 1 3) 5 3) 3 2) 5 2) 1 2) 0 2) 2 3) 4 3) 4 2) 2 3) 0 3) 1 3) 5 3) 4 3) 3 2) 5 2) 1 2) 0 2) 4 2) 1 3) 2 3) 0 3) 5 3) := glue (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (root ![1,2,3,4,0] 2) 0 5) 1 5) 5 2) 4 2) 2 3) 0 3) 1 3) 5 3) 4 3) 0 3) 1 3) 5 3) 3 2) 5 2) 1 2) 0 2) 2 3) 4 3) 4 2) 2 3) 0 3) 1 3) 5 3) 4 3) 3 2) 5 2) 1 2) 0 2) 4 2) 1 3) 2 3) 0 3) 5 3) 3 4 k41096 k41119 (by decide +kernel)
theorem k41121 : Valid (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (root ![1,2,3,4,0] 2) 0 5) 1 5) 5 2) 4 2) 2 3) 0 3) 1 3) 5 3) 4 3) 0 3) 1 3) 5 3) 3 2) 5 2) 1 2) 0 2) 2 3) 4 3) 4 2) 2 3) 0 3) 1 3) 5 3) 4 3) 3 2) 5 2) 1 2) 0 2) 4 2) 1 3) 2 3) 0 3) := glue (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (root ![1,2,3,4,0] 2) 0 5) 1 5) 5 2) 4 2) 2 3) 0 3) 1 3) 5 3) 4 3) 0 3) 1 3) 5 3) 3 2) 5 2) 1 2) 0 2) 2 3) 4 3) 4 2) 2 3) 0 3) 1 3) 5 3) 4 3) 3 2) 5 2) 1 2) 0 2) 4 2) 1 3) 2 3) 0 3) 3 5 k41094 k41120 (by decide +kernel)
def w41122 : Proof := (.fork 0 2
(.fork 2 5
(G 5268 172754 (-50605) 138 86250 (-860) (-1000) 860 1000 (-1000) (-1000) 1000 1000 1000 1000 410 410)
(.fork 1 4
(.fork 2 4
(G 5268 172754 (-50119) (-538) 86532 (-860) (-1000) 860 1000 (-1000) (-1000) 1000 1000 1000 1000 430 430)
(.fork 2 3
(.fork 3 4
(G 5304 172692 (-50239) (-484) 86463 (-860) (-1000) 860 1000 (-1000) (-1000) 1000 1000 1000 1000 430 430)
(.fork 0 3
(.fork 3 5
(G 5304 172692 (-50198) (-299) 86487 (-860) (-1000) 860 1000 (-1000) (-1000) 1000 1000 1000 1000 430 430)
(.fork 1 2
(.fork 2 3
(G 5268 172754 (-51019) 379 86005 (-860) (-1000) 860 1000 (-1000) (-1000) 1000 1000 1000 1000 410 410)
(G 5286 172723 (-50338) (-170) 86406 (-860) (-1000) 860 1000 (-1000) (-1000) 1000 1000 1000 1000 430 430))
(G 5268 172754 (-50965) 291 86038 (-860) (-1000) 860 1000 (-1000) (-1000) 1000 1000 1000 1000 410 410)))
(G 5304 172692 (-50170) (-358) 86504 (-860) (-1000) 860 1000 (-1000) (-1000) 1000 1000 1000 1000 430 430)))
(.fork 1 2
(L 1)
(G 5304 172692 (-50271) (-515) 86444 (-860) (-1000) 860 1000 (-1000) (-1000) 1000 1000 1000 1000 430 430))))
(.fork 1 2
(.fork 2 3
(.fork 0 3
(.fork 3 5
(G 5304 172692 (-50243) (-270) 86461 (-860) (-1000) 860 1000 (-1000) (-1000) 1000 1000 1000 1000 430 430)
(.fork 1 4
(.fork 2 4
(G 5268 172754 (-50966) 291 86037 (-860) (-1000) 860 1000 (-1000) (-1000) 1000 1000 1000 1000 410 410)
(.fork 2 3
(G 5268 172754 (-51020) 379 86005 (-860) (-1000) 860 1000 (-1000) (-1000) 1000 1000 1000 1000 410 410)
(G 5286 172723 (-50339) (-170) 86406 (-860) (-1000) 860 1000 (-1000) (-1000) 1000 1000 1000 1000 430 430)))
(.fork 2 3
(G 5268 172754 (-50324) (-61) 86415 (-860) (-1000) 860 1000 (-1000) (-1000) 1000 1000 1000 1000 430 430)
(G 5286 172723 (-50383) (-141) 86380 (-860) (-1000) 860 1000 (-1000) (-1000) 1000 1000 1000 1000 430 430))))
(G 5304 172692 (-50214) (-330) 86478 (-860) (-1000) 860 1000 (-1000) (-1000) 1000 1000 1000 1000 430 430))
(.fork 2 4
(G 5304 172692 (-50296) (-395) 86430 (-860) (-1000) 860 1000 (-1000) (-1000) 1000 1000 1000 1000 430 430)
(L 1)))
(G 5268 172754 (-50191) (-176) 86492 (-860) (-1000) 860 1000 (-1000) (-1000) 1000 1000 1000 1000 430 430))))
(G 5268 172754 (-50423) 147 86357 (-860) (-1000) 860 1000 (-1000) (-1000) 1000 1000 1000 1000 410 410))
theorem k41123 : Valid (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (root ![1,2,3,4,0] 2) 0 5) 1 5) 5 2) 4 2) 2 3) 0 3) 1 3) 5 3) 4 3) 0 3) 1 3) 5 3) 3 2) 5 2) 1 2) 0 2) 2 3) 4 3) 4 2) 2 3) 0 3) 1 3) 5 3) 4 3) 3 2) 5 2) 1 2) 0 2) 4 2) 1 3) 2 3) 3 0) := sound (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (root ![1,2,3,4,0] 2) 0 5) 1 5) 5 2) 4 2) 2 3) 0 3) 1 3) 5 3) 4 3) 0 3) 1 3) 5 3) 3 2) 5 2) 1 2) 0 2) 2 3) 4 3) 4 2) 2 3) 0 3) 1 3) 5 3) 4 3) 3 2) 5 2) 1 2) 0 2) 4 2) 1 3) 2 3) 3 0) w41122 (by decide +kernel)
theorem k41124 : Valid (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (root ![1,2,3,4,0] 2) 0 5) 1 5) 5 2) 4 2) 2 3) 0 3) 1 3) 5 3) 4 3) 0 3) 1 3) 5 3) 3 2) 5 2) 1 2) 0 2) 2 3) 4 3) 4 2) 2 3) 0 3) 1 3) 5 3) 4 3) 3 2) 5 2) 1 2) 0 2) 4 2) 1 3) 2 3) := glue (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (root ![1,2,3,4,0] 2) 0 5) 1 5) 5 2) 4 2) 2 3) 0 3) 1 3) 5 3) 4 3) 0 3) 1 3) 5 3) 3 2) 5 2) 1 2) 0 2) 2 3) 4 3) 4 2) 2 3) 0 3) 1 3) 5 3) 4 3) 3 2) 5 2) 1 2) 0 2) 4 2) 1 3) 2 3) 0 3 k41121 k41123 (by decide +kernel)
def w41125 : Proof := (.fork 1 2
(.fork 0 3
(.fork 3 5
(G 5339 172632 (-38663) 71618 58103 (-1000) 1000 (-1000) (-1000) 1000 (-1000) 1000 1000 1000 1000 (-1000) (-1000))
(.fork 2 4
(.fork 3 4
(G 5339 172632 (-38772) 71552 58112 (-1000) 1000 (-1000) (-1000) 1000 (-1000) 1000 1000 1000 1000 (-1000) (-1000))
(L 1))
(L 1)))
(G 5339 172632 (-38607) 71617 58143 (-1000) 1000 (-1000) (-1000) 1000 (-1000) 1000 1000 1000 1000 (-1000) (-1000)))
(.fork 0 3
(.fork 3 5
(G 5268 172754 (-38757) 71630 58026 (-1000) (-1000) 1000 (-1000) (-1000) 1000 1000 1000 1000 1000 (-1000) (-1000))
(.fork 3 4
(G 5268 172754 (-38815) 71615 58006 (-1000) (-1000) 1000 (-1000) (-1000) 1000 1000 1000 1000 1000 (-1000) (-1000))
(.fork 1 2
(L 1)
(.fork 1 3
(L 1)
(G 5268 172754 (-50258) (-330) 86452 (-860) (-1000) 860 1000 (-1000) (-1000) 1000 1000 1000 1000 430 430)))))
(G 5268 172754 (-38701) 71628 58066 (-1000) (-1000) 1000 (-1000) (-1000) 1000 1000 1000 1000 1000 (-1000) (-1000))))
theorem k41126 : Valid (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (root ![1,2,3,4,0] 2) 0 5) 1 5) 5 2) 4 2) 2 3) 0 3) 1 3) 5 3) 4 3) 0 3) 1 3) 5 3) 3 2) 5 2) 1 2) 0 2) 2 3) 4 3) 4 2) 2 3) 0 3) 1 3) 5 3) 4 3) 3 2) 5 2) 1 2) 0 2) 4 2) 1 3) 3 2) := sound (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (root ![1,2,3,4,0] 2) 0 5) 1 5) 5 2) 4 2) 2 3) 0 3) 1 3) 5 3) 4 3) 0 3) 1 3) 5 3) 3 2) 5 2) 1 2) 0 2) 2 3) 4 3) 4 2) 2 3) 0 3) 1 3) 5 3) 4 3) 3 2) 5 2) 1 2) 0 2) 4 2) 1 3) 3 2) w41125 (by decide +kernel)
theorem k41127 : Valid (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (root ![1,2,3,4,0] 2) 0 5) 1 5) 5 2) 4 2) 2 3) 0 3) 1 3) 5 3) 4 3) 0 3) 1 3) 5 3) 3 2) 5 2) 1 2) 0 2) 2 3) 4 3) 4 2) 2 3) 0 3) 1 3) 5 3) 4 3) 3 2) 5 2) 1 2) 0 2) 4 2) 1 3) := glue (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (root ![1,2,3,4,0] 2) 0 5) 1 5) 5 2) 4 2) 2 3) 0 3) 1 3) 5 3) 4 3) 0 3) 1 3) 5 3) 3 2) 5 2) 1 2) 0 2) 2 3) 4 3) 4 2) 2 3) 0 3) 1 3) 5 3) 4 3) 3 2) 5 2) 1 2) 0 2) 4 2) 1 3) 2 3 k41124 k41126 (by decide +kernel)
def w41128 : Proof := (G 5268 172754 (-38585) 71634 58135 (-1000) (-1000) 1000 (-1000) (-1000) 1000 1000 1000 1000 1000 (-1000) (-1000))
theorem k41129 : Valid (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (root ![1,2,3,4,0] 2) 0 5) 1 5) 5 2) 4 2) 2 3) 0 3) 1 3) 5 3) 4 3) 0 3) 1 3) 5 3) 3 2) 5 2) 1 2) 0 2) 2 3) 4 3) 4 2) 2 3) 0 3) 1 3) 5 3) 4 3) 3 2) 5 2) 1 2) 0 2) 4 2) 3 1) := sound (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (root ![1,2,3,4,0] 2) 0 5) 1 5) 5 2) 4 2) 2 3) 0 3) 1 3) 5 3) 4 3) 0 3) 1 3) 5 3) 3 2) 5 2) 1 2) 0 2) 2 3) 4 3) 4 2) 2 3) 0 3) 1 3) 5 3) 4 3) 3 2) 5 2) 1 2) 0 2) 4 2) 3 1) w41128 (by decide +kernel)
theorem k41130 : Valid (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (root ![1,2,3,4,0] 2) 0 5) 1 5) 5 2) 4 2) 2 3) 0 3) 1 3) 5 3) 4 3) 0 3) 1 3) 5 3) 3 2) 5 2) 1 2) 0 2) 2 3) 4 3) 4 2) 2 3) 0 3) 1 3) 5 3) 4 3) 3 2) 5 2) 1 2) 0 2) 4 2) := glue (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (root ![1,2,3,4,0] 2) 0 5) 1 5) 5 2) 4 2) 2 3) 0 3) 1 3) 5 3) 4 3) 0 3) 1 3) 5 3) 3 2) 5 2) 1 2) 0 2) 2 3) 4 3) 4 2) 2 3) 0 3) 1 3) 5 3) 4 3) 3 2) 5 2) 1 2) 0 2) 4 2) 1 3 k41127 k41129 (by decide +kernel)
theorem k41131 : Valid (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (root ![1,2,3,4,0] 2) 0 5) 1 5) 5 2) 4 2) 2 3) 0 3) 1 3) 5 3) 4 3) 0 3) 1 3) 5 3) 3 2) 5 2) 1 2) 0 2) 2 3) 4 3) 4 2) 2 3) 0 3) 1 3) 5 3) 4 3) 3 2) 5 2) 1 2) 0 2) := glue (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (root ![1,2,3,4,0] 2) 0 5) 1 5) 5 2) 4 2) 2 3) 0 3) 1 3) 5 3) 4 3) 0 3) 1 3) 5 3) 3 2) 5 2) 1 2) 0 2) 2 3) 4 3) 4 2) 2 3) 0 3) 1 3) 5 3) 4 3) 3 2) 5 2) 1 2) 0 2) 2 4 k41092 k41130 (by decide +kernel)
def w41132 : Proof := (.fork 0 3
(.fork 3 4
(G 5197 172876 (-38883) 71442 58173 (-1000) 1000 (-1000) (-1000) 1000 (-1000) 1000 1000 1000 1000 (-1000) (-1000))
(.fork 2 3
(.fork 1 3
(.fork 3 5
(G 5197 172876 (-50719) 772 86180 (-860) (-1000) 860 1000 (-1000) (-1000) 1000 1000 1000 1000 410 410)
(.fork 0 3
(.fork 2 4
(.fork 1 4
(.fork 4 5
(.fork 3 5
(G 5197 172876 (-50567) 460 86272 (-860) (-1000) 860 1000 (-1000) (-1000) 1000 1000 1000 1000 430 430)
(.fork 2 3
(.fork 1 3
(.fork 3 4
(G 5197 172876 (-50917) 620 86064 (-860) (-1000) 860 1000 (-1000) (-1000) 1000 1000 1000 1000 430 430)
(.fork 0 3
(G 5197 172876 (-50573) 1349 86259 (-847) (-1000) 847 1000 (-1000) (-1000) 1000 1000 1000 1000 433 433)
(G 5197 172876 (-51035) 736 85993 (-860) (-1000) 860 1000 (-1000) (-1000) 1000 1000 1000 1000 430 430)))
(G 5197 172876 (-50813) 564 86126 (-860) (-1000) 860 1000 (-1000) (-1000) 1000 1000 1000 1000 430 430))
(G 5197 172876 (-50708) 508 86189 (-860) (-1000) 860 1000 (-1000) (-1000) 1000 1000 1000 1000 430 430)))
(.fork 3 4
(G 5197 172876 (-49915) (-15) 86652 (-860) (-1000) 860 1000 (-1000) (-1000) 1000 1000 1000 1000 450 450)
(.fork 2 3
(.fork 1 3
(.fork 3 5
(G 5197 172876 (-50198) 160 86487 (-860) (-1000) 860 1000 (-1000) (-1000) 1000 1000 1000 1000 450 450)
(.fork 0 3
(G 5197 172876 (-50458) 1257 86327 (-847) (-1000) 847 1000 (-1000) (-1000) 1000 1000 1000 1000 437 437)
(G 5197 172876 (-50318) 279 86417 (-860) (-1000) 860 1000 (-1000) (-1000) 1000 1000 1000 1000 450 450)))
(G 5197 172876 (-50092) 103 86549 (-860) (-1000) 860 1000 (-1000) (-1000) 1000 1000 1000 1000 450 450))
(G 5197 172876 (-49985) 46 86611 (-860) (-1000) 860 1000 (-1000) (-1000) 1000 1000 1000 1000 450 450))))
(.fork 1 3
(.fork 3 5
(G 5197 172876 (-50656) 518 86219 (-860) (-1000) 860 1000 (-1000) (-1000) 1000 1000 1000 1000 430 430)
(.fork 2 3
(.fork 3 4
(G 5197 172876 (-50903) 623 86073 (-860) (-1000) 860 1000 (-1000) (-1000) 1000 1000 1000 1000 430 430)
(.fork 0 3
(G 5197 172876 (-51015) 1388 85997 (-847) (-1000) 847 1000 (-1000) (-1000) 1000 1000 1000 1000 432 432)
(G 5197 172876 (-51020) 740 86003 (-860) (-1000) 860 1000 (-1000) (-1000) 1000 1000 1000 1000 430 430)))
(G 5197 172876 (-50797) 567 86136 (-860) (-1000) 860 1000 (-1000) (-1000) 1000 1000 1000 1000 430 430)))
(G 5197 172876 (-50536) 465 86290 (-860) (-1000) 860 1000 (-1000) (-1000) 1000 1000 1000 1000 430 430)))
(.fork 2 3
(.fork 1 3
(.fork 3 5
(G 5197 172876 (-50743) 577 86167 (-860) (-1000) 860 1000 (-1000) (-1000) 1000 1000 1000 1000 430 430)
(.fork 3 4
(G 5197 172876 (-50884) 626 86084 (-860) (-1000) 860 1000 (-1000) (-1000) 1000 1000 1000 1000 430 430)
(.fork 0 3
(G 5197 172876 (-51014) 1394 85998 (-847) (-1000) 847 1000 (-1000) (-1000) 1000 1000 1000 1000 432 432)
(G 5197 172876 (-51002) 743 86013 (-860) (-1000) 860 1000 (-1000) (-1000) 1000 1000 1000 1000 430 430))))
(G 5197 172876 (-50623) 524 86238 (-860) (-1000) 860 1000 (-1000) (-1000) 1000 1000 1000 1000 430 430))
(G 5197 172876 (-50499) 471 86311 (-860) (-1000) 860 1000 (-1000) (-1000) 1000 1000 1000 1000 430 430)))
(G 5197 172876 (-51015) 983 86003 (-860) (-1000) 860 1000 (-1000) (-1000) 1000 1000 1000 1000 410 410)))
(G 5197 172876 (-50484) 670 86318 (-860) (-1000) 860 1000 (-1000) (-1000) 1000 1000 1000 1000 410 410))
(G 5197 172876 (-50243) 570 86460 (-860) (-1000) 860 1000 (-1000) (-1000) 1000 1000 1000 1000 410 410)))
(G 5197 172876 (-38721) 71501 58209 (-1000) 1000 (-1000) (-1000) 1000 (-1000) 1000 1000 1000 1000 (-1000) (-1000)))
theorem k41133 : Valid (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (root ![1,2,3,4,0] 2) 0 5) 1 5) 5 2) 4 2) 2 3) 0 3) 1 3) 5 3) 4 3) 0 3) 1 3) 5 3) 3 2) 5 2) 1 2) 0 2) 2 3) 4 3) 4 2) 2 3) 0 3) 1 3) 5 3) 4 3) 3 2) 5 2) 1 2) 2 0) := sound (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (root ![1,2,3,4,0] 2) 0 5) 1 5) 5 2) 4 2) 2 3) 0 3) 1 3) 5 3) 4 3) 0 3) 1 3) 5 3) 3 2) 5 2) 1 2) 0 2) 2 3) 4 3) 4 2) 2 3) 0 3) 1 3) 5 3) 4 3) 3 2) 5 2) 1 2) 2 0) w41132 (by decide +kernel)
theorem k41134 : Valid (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (root ![1,2,3,4,0] 2) 0 5) 1 5) 5 2) 4 2) 2 3) 0 3) 1 3) 5 3) 4 3) 0 3) 1 3) 5 3) 3 2) 5 2) 1 2) 0 2) 2 3) 4 3) 4 2) 2 3) 0 3) 1 3) 5 3) 4 3) 3 2) 5 2) 1 2) := glue (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (root ![1,2,3,4,0] 2) 0 5) 1 5) 5 2) 4 2) 2 3) 0 3) 1 3) 5 3) 4 3) 0 3) 1 3) 5 3) 3 2) 5 2) 1 2) 0 2) 2 3) 4 3) 4 2) 2 3) 0 3) 1 3) 5 3) 4 3) 3 2) 5 2) 1 2) 0 2 k41131 k41133 (by decide +kernel)
def w41135 : Proof := (.fork 0 3
(.fork 1 3
(.fork 3 4
(G 5197 172876 (-39004) 71436 58100 (-1000) 1000 (-1000) (-1000) 1000 (-1000) 1000 1000 1000 1000 (-1000) (-1000))
(.fork 2 3
(.fork 3 5
(G 5197 172876 (-50594) 896 86252 (-860) (-1000) 860 1000 (-1000) (-1000) 1000 1000 1000 1000 410 410)
(.fork 0 3
(.fork 1 3
(.fork 2 4
(.fork 4 5
(.fork 3 5
(G 5197 172876 (-50592) 582 86256 (-860) (-1000) 860 1000 (-1000) (-1000) 1000 1000 1000 1000 430 430)
(.fork 2 3
(.fork 3 4
(G 5197 172876 (-50838) 686 86111 (-860) (-1000) 860 1000 (-1000) (-1000) 1000 1000 1000 1000 430 430)
(.fork 0 3
(.fork 1 3
(G 5197 172876 (-50585) 1412 86251 (-847) (-1000) 847 1000 (-1000) (-1000) 1000 1000 1000 1000 433 433)
(G 5197 172876 (-51050) 798 85984 (-860) (-1000) 860 1000 (-1000) (-1000) 1000 1000 1000 1000 430 430))
(G 5197 172876 (-50956) 803 86040 (-860) (-1000) 860 1000 (-1000) (-1000) 1000 1000 1000 1000 430 430)))
(G 5197 172876 (-50733) 630 86173 (-860) (-1000) 860 1000 (-1000) (-1000) 1000 1000 1000 1000 430 430)))
(.fork 3 4
(G 5197 172876 (-49939) 109 86637 (-860) (-1000) 860 1000 (-1000) (-1000) 1000 1000 1000 1000 450 450)
(.fork 2 3
(.fork 3 5
(G 5197 172876 (-50117) 228 86535 (-860) (-1000) 860 1000 (-1000) (-1000) 1000 1000 1000 1000 450 450)
(.fork 0 3
(.fork 1 3
(G 5197 172876 (-50470) 1320 86319 (-847) (-1000) 847 1000 (-1000) (-1000) 1000 1000 1000 1000 437 437)
(G 5197 172876 (-50333) 342 86409 (-860) (-1000) 860 1000 (-1000) (-1000) 1000 1000 1000 1000 450 450))
(G 5197 172876 (-50236) 348 86465 (-860) (-1000) 860 1000 (-1000) (-1000) 1000 1000 1000 1000 450 450)))
(G 5197 172876 (-50010) 171 86596 (-860) (-1000) 860 1000 (-1000) (-1000) 1000 1000 1000 1000 450 450))))
(.fork 2 3
(.fork 3 5
(G 5197 172876 (-50682) 641 86203 (-860) (-1000) 860 1000 (-1000) (-1000) 1000 1000 1000 1000 430 430)
(.fork 3 4
(G 5197 172876 (-50823) 689 86119 (-860) (-1000) 860 1000 (-1000) (-1000) 1000 1000 1000 1000 430 430)
(.fork 0 3
(.fork 1 3
(G 5197 172876 (-51015) 1451 85996 (-847) (-1000) 847 1000 (-1000) (-1000) 1000 1000 1000 1000 432 432)
(G 5197 172876 (-51034) 801 85993 (-860) (-1000) 860 1000 (-1000) (-1000) 1000 1000 1000 1000 430 430))
(G 5197 172876 (-50940) 806 86049 (-860) (-1000) 860 1000 (-1000) (-1000) 1000 1000 1000 1000 430 430))))
(G 5197 172876 (-50561) 588 86274 (-860) (-1000) 860 1000 (-1000) (-1000) 1000 1000 1000 1000 430 430)))
(G 5197 172876 (-51077) 1095 85965 (-860) (-1000) 860 1000 (-1000) (-1000) 1000 1000 1000 1000 410 410))
(G 5197 172876 (-50891) 1106 86075 (-860) (-1000) 860 1000 (-1000) (-1000) 1000 1000 1000 1000 410 410)))
(G 5197 172876 (-50360) 796 86390 (-860) (-1000) 860 1000 (-1000) (-1000) 1000 1000 1000 1000 410 410)))
(G 5197 172876 (-38850) 71497 58128 (-1000) 1000 (-1000) (-1000) 1000 (-1000) 1000 1000 1000 1000 (-1000) (-1000)))
(G 5197 172876 (-38737) 71493 58208 (-1000) 1000 (-1000) (-1000) 1000 (-1000) 1000 1000 1000 1000 (-1000) (-1000)))
theorem k41136 : Valid (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (root ![1,2,3,4,0] 2) 0 5) 1 5) 5 2) 4 2) 2 3) 0 3) 1 3) 5 3) 4 3) 0 3) 1 3) 5 3) 3 2) 5 2) 1 2) 0 2) 2 3) 4 3) 4 2) 2 3) 0 3) 1 3) 5 3) 4 3) 3 2) 5 2) 2 1) := sound (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (root ![1,2,3,4,0] 2) 0 5) 1 5) 5 2) 4 2) 2 3) 0 3) 1 3) 5 3) 4 3) 0 3) 1 3) 5 3) 3 2) 5 2) 1 2) 0 2) 2 3) 4 3) 4 2) 2 3) 0 3) 1 3) 5 3) 4 3) 3 2) 5 2) 2 1) w41135 (by decide +kernel)
theorem k41137 : Valid (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (root ![1,2,3,4,0] 2) 0 5) 1 5) 5 2) 4 2) 2 3) 0 3) 1 3) 5 3) 4 3) 0 3) 1 3) 5 3) 3 2) 5 2) 1 2) 0 2) 2 3) 4 3) 4 2) 2 3) 0 3) 1 3) 5 3) 4 3) 3 2) 5 2) := glue (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (root ![1,2,3,4,0] 2) 0 5) 1 5) 5 2) 4 2) 2 3) 0 3) 1 3) 5 3) 4 3) 0 3) 1 3) 5 3) 3 2) 5 2) 1 2) 0 2) 2 3) 4 3) 4 2) 2 3) 0 3) 1 3) 5 3) 4 3) 3 2) 5 2) 1 2 k41134 k41136 (by decide +kernel)
theorem k41138 : Valid (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (root ![1,2,3,4,0] 2) 0 5) 1 5) 5 2) 4 2) 2 3) 0 3) 1 3) 5 3) 4 3) 0 3) 1 3) 5 3) 3 2) 5 2) 1 2) 0 2) 2 3) 4 3) 4 2) 2 3) 0 3) 1 3) 5 3) 4 3) 3 2) := glue (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (root ![1,2,3,4,0] 2) 0 5) 1 5) 5 2) 4 2) 2 3) 0 3) 1 3) 5 3) 4 3) 0 3) 1 3) 5 3) 3 2) 5 2) 1 2) 0 2) 2 3) 4 3) 4 2) 2 3) 0 3) 1 3) 5 3) 4 3) 3 2) 2 5 k41090 k41137 (by decide +kernel)
theorem k41139 : Valid (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (root ![1,2,3,4,0] 2) 0 5) 1 5) 5 2) 4 2) 2 3) 0 3) 1 3) 5 3) 4 3) 0 3) 1 3) 5 3) 3 2) 5 2) 1 2) 0 2) 2 3) 4 3) 4 2) 2 3) 0 3) 1 3) 5 3) 4 3) := glue (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (root ![1,2,3,4,0] 2) 0 5) 1 5) 5 2) 4 2) 2 3) 0 3) 1 3) 5 3) 4 3) 0 3) 1 3) 5 3) 3 2) 5 2) 1 2) 0 2) 2 3) 4 3) 4 2) 2 3) 0 3) 1 3) 5 3) 4 3) 2 3 k41088 k41138 (by decide +kernel)
theorem k41140 : Valid (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (root ![1,2,3,4,0] 2) 0 5) 1 5) 5 2) 4 2) 2 3) 0 3) 1 3) 5 3) 4 3) 0 3) 1 3) 5 3) 3 2) 5 2) 1 2) 0 2) 2 3) 4 3) 4 2) 2 3) 0 3) 1 3) 5 3) := glue (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (root ![1,2,3,4,0] 2) 0 5) 1 5) 5 2) 4 2) 2 3) 0 3) 1 3) 5 3) 4 3) 0 3) 1 3) 5 3) 3 2) 5 2) 1 2) 0 2) 2 3) 4 3) 4 2) 2 3) 0 3) 1 3) 5 3) 3 4 k41062 k41139 (by decide +kernel)
theorem k41141 : Valid (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (root ![1,2,3,4,0] 2) 0 5) 1 5) 5 2) 4 2) 2 3) 0 3) 1 3) 5 3) 4 3) 0 3) 1 3) 5 3) 3 2) 5 2) 1 2) 0 2) 2 3) 4 3) 4 2) 2 3) 0 3) 1 3) := glue (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (root ![1,2,3,4,0] 2) 0 5) 1 5) 5 2) 4 2) 2 3) 0 3) 1 3) 5 3) 4 3) 0 3) 1 3) 5 3) 3 2) 5 2) 1 2) 0 2) 2 3) 4 3) 4 2) 2 3) 0 3) 1 3) 3 5 k41060 k41140 (by decide +kernel)
def w41142 : Proof := (G 5197 172876 (-38288) 59113 70991 1000 1000 1000 1000 1000 1000 1000 (-800) (-800) (-1000) (-1000) 1000)
theorem k41143 : Valid (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (root ![1,2,3,4,0] 2) 0 5) 1 5) 5 2) 4 2) 2 3) 0 3) 1 3) 5 3) 4 3) 0 3) 1 3) 5 3) 3 2) 5 2) 1 2) 0 2) 2 3) 4 3) 4 2) 2 3) 0 3) 3 1) := sound (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (root ![1,2,3,4,0] 2) 0 5) 1 5) 5 2) 4 2) 2 3) 0 3) 1 3) 5 3) 4 3) 0 3) 1 3) 5 3) 3 2) 5 2) 1 2) 0 2) 2 3) 4 3) 4 2) 2 3) 0 3) 3 1) w41142 (by decide +kernel)
theorem k41144 : Valid (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (root ![1,2,3,4,0] 2) 0 5) 1 5) 5 2) 4 2) 2 3) 0 3) 1 3) 5 3) 4 3) 0 3) 1 3) 5 3) 3 2) 5 2) 1 2) 0 2) 2 3) 4 3) 4 2) 2 3) 0 3) := glue (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (root ![1,2,3,4,0] 2) 0 5) 1 5) 5 2) 4 2) 2 3) 0 3) 1 3) 5 3) 4 3) 0 3) 1 3) 5 3) 3 2) 5 2) 1 2) 0 2) 2 3) 4 3) 4 2) 2 3) 0 3) 1 3 k41141 k41143 (by decide +kernel)
def w41145 : Proof := (G 5197 172876 (-38251) 58918 71172 1000 1000 1000 1000 1000 1000 1000 (-800) (-800) (-1000) (-1000) 1000)
theorem k41146 : Valid (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (root ![1,2,3,4,0] 2) 0 5) 1 5) 5 2) 4 2) 2 3) 0 3) 1 3) 5 3) 4 3) 0 3) 1 3) 5 3) 3 2) 5 2) 1 2) 0 2) 2 3) 4 3) 4 2) 2 3) 3 0) := sound (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (root ![1,2,3,4,0] 2) 0 5) 1 5) 5 2) 4 2) 2 3) 0 3) 1 3) 5 3) 4 3) 0 3) 1 3) 5 3) 3 2) 5 2) 1 2) 0 2) 2 3) 4 3) 4 2) 2 3) 3 0) w41145 (by decide +kernel)
theorem k41147 : Valid (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (root ![1,2,3,4,0] 2) 0 5) 1 5) 5 2) 4 2) 2 3) 0 3) 1 3) 5 3) 4 3) 0 3) 1 3) 5 3) 3 2) 5 2) 1 2) 0 2) 2 3) 4 3) 4 2) 2 3) := glue (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (root ![1,2,3,4,0] 2) 0 5) 1 5) 5 2) 4 2) 2 3) 0 3) 1 3) 5 3) 4 3) 0 3) 1 3) 5 3) 3 2) 5 2) 1 2) 0 2) 2 3) 4 3) 4 2) 2 3) 0 3 k41144 k41146 (by decide +kernel)
def w41148 : Proof := (G 5478 172393 (-36334) 71456 59782 (-1000) 1000 (-1000) (-1000) 1000 (-1000) 1000 1000 1000 1000 (-1000) (-1000))
theorem k41149 : Valid (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (root ![1,2,3,4,0] 2) 0 5) 1 5) 5 2) 4 2) 2 3) 0 3) 1 3) 5 3) 4 3) 0 3) 1 3) 5 3) 3 2) 5 2) 1 2) 0 2) 2 3) 4 3) 4 2) 3 2) := sound (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (root ![1,2,3,4,0] 2) 0 5) 1 5) 5 2) 4 2) 2 3) 0 3) 1 3) 5 3) 4 3) 0 3) 1 3) 5 3) 3 2) 5 2) 1 2) 0 2) 2 3) 4 3) 4 2) 3 2) w41148 (by decide +kernel)
theorem k41150 : Valid (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (root ![1,2,3,4,0] 2) 0 5) 1 5) 5 2) 4 2) 2 3) 0 3) 1 3) 5 3) 4 3) 0 3) 1 3) 5 3) 3 2) 5 2) 1 2) 0 2) 2 3) 4 3) 4 2) := glue (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (root ![1,2,3,4,0] 2) 0 5) 1 5) 5 2) 4 2) 2 3) 0 3) 1 3) 5 3) 4 3) 0 3) 1 3) 5 3) 3 2) 5 2) 1 2) 0 2) 2 3) 4 3) 4 2) 2 3 k41147 k41149 (by decide +kernel)
theorem k41151 : Valid (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (root ![1,2,3,4,0] 2) 0 5) 1 5) 5 2) 4 2) 2 3) 0 3) 1 3) 5 3) 4 3) 0 3) 1 3) 5 3) 3 2) 5 2) 1 2) 0 2) 2 3) 4 3) := glue (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (root ![1,2,3,4,0] 2) 0 5) 1 5) 5 2) 4 2) 2 3) 0 3) 1 3) 5 3) 4 3) 0 3) 1 3) 5 3) 3 2) 5 2) 1 2) 0 2) 2 3) 4 3) 2 4 k41058 k41150 (by decide +kernel)
theorem k41152 : Valid (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (root ![1,2,3,4,0] 2) 0 5) 1 5) 5 2) 4 2) 2 3) 0 3) 1 3) 5 3) 4 3) 0 3) 1 3) 5 3) 3 2) 5 2) 1 2) 0 2) 2 3) := glue (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (root ![1,2,3,4,0] 2) 0 5) 1 5) 5 2) 4 2) 2 3) 0 3) 1 3) 5 3) 4 3) 0 3) 1 3) 5 3) 3 2) 5 2) 1 2) 0 2) 2 3) 3 4 k41038 k41151 (by decide +kernel)
def w41153 : Proof := (G 4900 173388 (-34675) 70631 61716 (-1000) 1000 (-1000) (-1000) 1000 (-1000) 1000 1000 1000 1000 (-1000) (-1000))
theorem k41154 : Valid (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (root ![1,2,3,4,0] 2) 0 5) 1 5) 5 2) 4 2) 2 3) 0 3) 1 3) 5 3) 4 3) 0 3) 1 3) 5 3) 3 2) 5 2) 1 2) 0 2) 3 2) := sound (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (root ![1,2,3,4,0] 2) 0 5) 1 5) 5 2) 4 2) 2 3) 0 3) 1 3) 5 3) 4 3) 0 3) 1 3) 5 3) 3 2) 5 2) 1 2) 0 2) 3 2) w41153 (by decide +kernel)
theorem k41155 : Valid (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (root ![1,2,3,4,0] 2) 0 5) 1 5) 5 2) 4 2) 2 3) 0 3) 1 3) 5 3) 4 3) 0 3) 1 3) 5 3) 3 2) 5 2) 1 2) 0 2) := glue (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (root ![1,2,3,4,0] 2) 0 5) 1 5) 5 2) 4 2) 2 3) 0 3) 1 3) 5 3) 4 3) 0 3) 1 3) 5 3) 3 2) 5 2) 1 2) 0 2) 2 3 k41152 k41154 (by decide +kernel)
def w41156 : Proof := (G 3464 175871 (-40687) 70129 58536 (-1000) 1000 (-1000) (-1000) 1000 (-1000) 1000 1000 1000 1000 (-1000) (-1000))
theorem k41157 : Valid (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (root ![1,2,3,4,0] 2) 0 5) 1 5) 5 2) 4 2) 2 3) 0 3) 1 3) 5 3) 4 3) 0 3) 1 3) 5 3) 3 2) 5 2) 1 2) 2 0) 3 4) := sound (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (root ![1,2,3,4,0] 2) 0 5) 1 5) 5 2) 4 2) 2 3) 0 3) 1 3) 5 3) 4 3) 0 3) 1 3) 5 3) 3 2) 5 2) 1 2) 2 0) 3 4) w41156 (by decide +kernel)
def w41158 : Proof := (G 4900 173388 (-38163) 71034 59142 (-1000) 1000 (-1000) (-1000) 1000 (-1000) 1000 1000 1000 1000 (-1000) (-1000))
theorem k41159 : Valid (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (root ![1,2,3,4,0] 2) 0 5) 1 5) 5 2) 4 2) 2 3) 0 3) 1 3) 5 3) 4 3) 0 3) 1 3) 5 3) 3 2) 5 2) 1 2) 2 0) 4 3) 0 3) 0 2) 2 3) 1 3) 3 5) := sound (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (root ![1,2,3,4,0] 2) 0 5) 1 5) 5 2) 4 2) 2 3) 0 3) 1 3) 5 3) 4 3) 0 3) 1 3) 5 3) 3 2) 5 2) 1 2) 2 0) 4 3) 0 3) 0 2) 2 3) 1 3) 3 5) w41158 (by decide +kernel)
def w41160 : Proof := (G 4900 173388 (-38848) 70755 59030 (-1000) 1000 (-1000) (-1000) 1000 (-1000) 1000 1000 1000 1000 (-1000) (-1000))
theorem k41161 : Valid (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (root ![1,2,3,4,0] 2) 0 5) 1 5) 5 2) 4 2) 2 3) 0 3) 1 3) 5 3) 4 3) 0 3) 1 3) 5 3) 3 2) 5 2) 1 2) 2 0) 4 3) 0 3) 0 2) 2 3) 1 3) 5 3) 3 4) := sound (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (root ![1,2,3,4,0] 2) 0 5) 1 5) 5 2) 4 2) 2 3) 0 3) 1 3) 5 3) 4 3) 0 3) 1 3) 5 3) 3 2) 5 2) 1 2) 2 0) 4 3) 0 3) 0 2) 2 3) 1 3) 5 3) 3 4) w41160 (by decide +kernel)
def w41162 : Proof := (.fork 1 4
(.fork 4 5
(.fork 3 5
(G 4900 173388 (-49999) 1447 86591 (-880) (-1000) 880 1000 (-1000) (-1000) 1000 1000 1000 1000 410 410)
(.fork 2 3
(.fork 1 3
(.fork 3 4
(G 4900 173388 (-50374) 666 86383 (-890) (-1000) 890 1000 (-1000) (-1000) 1000 1000 1000 1000 450 450)
(.fork 0 3
(.fork 3 5
(G 4900 173388 (-50510) 2062 86281 (-870) (-1000) 870 1000 (-1000) (-1000) 1000 1000 1000 1000 450 450)
(.fork 2 3
(.fork 1 3
(.fork 3 4
(G 4900 173388 (-51238) 2367 85843 (-870) (-1000) 870 1000 (-1000) (-1000) 1000 1000 1000 1000 450 450)
(.fork 0 3
(G 4900 173388 (-51122) 3670 85867 (-850) (-1000) 850 1000 (-1000) (-1000) 1000 1000 1000 1000 450 450)
(G 4900 173388 (-51481) 2606 85691 (-870) (-1000) 870 1000 (-1000) (-1000) 1000 1000 1000 1000 450 450)))
(G 4900 173388 (-51022) 2255 85975 (-870) (-1000) 870 1000 (-1000) (-1000) 1000 1000 1000 1000 450 450))
(G 4900 173388 (-50803) 2145 86107 (-870) (-1000) 870 1000 (-1000) (-1000) 1000 1000 1000 1000 450 450)))
(G 4900 173388 (-50861) 1133 86093 (-890) (-1000) 890 1000 (-1000) (-1000) 1000 1000 1000 1000 450 450)))
(G 4900 173388 (-49943) 450 86634 (-890) (-1000) 890 1000 (-1000) (-1000) 1000 1000 1000 1000 450 450))
(G 4900 173388 (-49508) 238 86885 (-890) (-1000) 890 1000 (-1000) (-1000) 1000 1000 1000 1000 450 450)))
(.fork 3 4
(G 4900 173388 (-49388) (-23) 86953 (-890) (-1000) 890 1000 (-1000) (-1000) 1000 1000 1000 1000 450 450)
(.fork 2 3
(.fork 1 3
(.fork 3 5
(G 4900 173388 (-50526) 631 86295 (-890) (-1000) 890 1000 (-1000) (-1000) 1000 1000 1000 1000 450 450)
(.fork 0 3
(.fork 3 4
(G 4900 173388 (-50731) 1984 86154 (-870) (-1000) 870 1000 (-1000) (-1000) 1000 1000 1000 1000 450 450)
(.fork 2 3
(.fork 1 3
(.fork 3 5
(G 4900 173388 (-51310) 2339 85801 (-870) (-1000) 870 1000 (-1000) (-1000) 1000 1000 1000 1000 450 450)
(.fork 0 3
(G 4900 173388 (-51081) 3640 85893 (-850) (-1000) 850 1000 (-1000) (-1000) 1000 1000 1000 1000 450 450)
(G 4900 173388 (-51553) 2576 85648 (-870) (-1000) 870 1000 (-1000) (-1000) 1000 1000 1000 1000 450 450)))
(G 4900 173388 (-51094) 2228 85933 (-870) (-1000) 870 1000 (-1000) (-1000) 1000 1000 1000 1000 450 450))
(G 4900 173388 (-50876) 2118 86065 (-870) (-1000) 870 1000 (-1000) (-1000) 1000 1000 1000 1000 450 450)))
(G 4900 173388 (-51010) 1091 86004 (-890) (-1000) 890 1000 (-1000) (-1000) 1000 1000 1000 1000 450 450)))
(G 4900 173388 (-50097) 418 86545 (-890) (-1000) 890 1000 (-1000) (-1000) 1000 1000 1000 1000 450 450))
(G 4900 173388 (-49663) 208 86796 (-890) (-1000) 890 1000 (-1000) (-1000) 1000 1000 1000 1000 450 450))))
(.fork 1 3
(.fork 3 5
(G 4900 173388 (-50350) 1667 86383 (-880) (-1000) 880 1000 (-1000) (-1000) 1000 1000 1000 1000 410 410)
(.fork 2 3
(.fork 3 4
(G 4900 173388 (-50310) 681 86420 (-890) (-1000) 890 1000 (-1000) (-1000) 1000 1000 1000 1000 450 450)
(.fork 0 3
(.fork 1 3
(.fork 3 5
(G 4900 173388 (-50695) 2185 86170 (-870) (-1000) 870 1000 (-1000) (-1000) 1000 1000 1000 1000 450 450)
(.fork 2 3
(.fork 3 4
(G 4900 173388 (-51208) 2380 85861 (-870) (-1000) 870 1000 (-1000) (-1000) 1000 1000 1000 1000 450 450)
(.fork 0 3
(G 4900 173388 (-51139) 3685 85856 (-850) (-1000) 850 1000 (-1000) (-1000) 1000 1000 1000 1000 450 450)
(G 4900 173388 (-51449) 2621 85710 (-870) (-1000) 870 1000 (-1000) (-1000) 1000 1000 1000 1000 450 450)))
(G 4900 173388 (-50988) 2268 85995 (-870) (-1000) 870 1000 (-1000) (-1000) 1000 1000 1000 1000 450 450)))
(G 4900 173388 (-50445) 2087 86319 (-870) (-1000) 870 1000 (-1000) (-1000) 1000 1000 1000 1000 450 450))
(G 4900 173388 (-50791) 1152 86133 (-890) (-1000) 890 1000 (-1000) (-1000) 1000 1000 1000 1000 450 450)))
(G 4900 173388 (-49871) 464 86676 (-890) (-1000) 890 1000 (-1000) (-1000) 1000 1000 1000 1000 450 450)))
(G 4900 173388 (-49876) 1483 86662 (-880) (-1000) 880 1000 (-1000) (-1000) 1000 1000 1000 1000 410 410)))
theorem k41163 : Valid (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (root ![1,2,3,4,0] 2) 0 5) 1 5) 5 2) 4 2) 2 3) 0 3) 1 3) 5 3) 4 3) 0 3) 1 3) 5 3) 3 2) 5 2) 1 2) 2 0) 4 3) 0 3) 0 2) 2 3) 1 3) 5 3) 4 3) 0 3) 2 4) := sound (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (root ![1,2,3,4,0] 2) 0 5) 1 5) 5 2) 4 2) 2 3) 0 3) 1 3) 5 3) 4 3) 0 3) 1 3) 5 3) 3 2) 5 2) 1 2) 2 0) 4 3) 0 3) 0 2) 2 3) 1 3) 5 3) 4 3) 0 3) 2 4) w41162 (by decide +kernel)
def w41164 : Proof := (.fork 2 3
(.fork 1 3
(.fork 3 5
(G 4900 173388 (-50696) 1894 86176 (-880) (-1000) 880 1000 (-1000) (-1000) 1000 1000 1000 1000 410 410)
(.fork 3 4
(G 4900 173388 (-50228) 698 86468 (-890) (-1000) 890 1000 (-1000) (-1000) 1000 1000 1000 1000 450 450)
(.fork 0 3
(.fork 2 3
(.fork 1 3
(.fork 3 5
(G 4900 173388 (-50876) 2311 86060 (-870) (-1000) 870 1000 (-1000) (-1000) 1000 1000 1000 1000 450 450)
(.fork 3 4
(G 4900 173388 (-51169) 2394 85884 (-870) (-1000) 870 1000 (-1000) (-1000) 1000 1000 1000 1000 450 450)
(.fork 0 3
(G 4900 173388 (-51156) 3701 85845 (-850) (-1000) 850 1000 (-1000) (-1000) 1000 1000 1000 1000 450 450)
(G 4900 173388 (-51412) 2635 85731 (-870) (-1000) 870 1000 (-1000) (-1000) 1000 1000 1000 1000 450 450))))
(G 4900 173388 (-50625) 2211 86210 (-870) (-1000) 870 1000 (-1000) (-1000) 1000 1000 1000 1000 450 450))
(G 4900 173388 (-50368) 2112 86363 (-870) (-1000) 870 1000 (-1000) (-1000) 1000 1000 1000 1000 450 450))
(G 4900 173388 (-50715) 1173 86178 (-890) (-1000) 890 1000 (-1000) (-1000) 1000 1000 1000 1000 450 450))))
(G 4900 173388 (-50218) 1708 86459 (-880) (-1000) 880 1000 (-1000) (-1000) 1000 1000 1000 1000 410 410))
(G 4900 173388 (-49727) 1523 86746 (-880) (-1000) 880 1000 (-1000) (-1000) 1000 1000 1000 1000 410 410))
theorem k41165 : Valid (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (root ![1,2,3,4,0] 2) 0 5) 1 5) 5 2) 4 2) 2 3) 0 3) 1 3) 5 3) 4 3) 0 3) 1 3) 5 3) 3 2) 5 2) 1 2) 2 0) 4 3) 0 3) 0 2) 2 3) 1 3) 5 3) 4 3) 0 3) 4 2) := sound (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (root ![1,2,3,4,0] 2) 0 5) 1 5) 5 2) 4 2) 2 3) 0 3) 1 3) 5 3) 4 3) 0 3) 1 3) 5 3) 3 2) 5 2) 1 2) 2 0) 4 3) 0 3) 0 2) 2 3) 1 3) 5 3) 4 3) 0 3) 4 2) w41164 (by decide +kernel)
theorem k41166 : Valid (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (root ![1,2,3,4,0] 2) 0 5) 1 5) 5 2) 4 2) 2 3) 0 3) 1 3) 5 3) 4 3) 0 3) 1 3) 5 3) 3 2) 5 2) 1 2) 2 0) 4 3) 0 3) 0 2) 2 3) 1 3) 5 3) 4 3) 0 3) := glue (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (root ![1,2,3,4,0] 2) 0 5) 1 5) 5 2) 4 2) 2 3) 0 3) 1 3) 5 3) 4 3) 0 3) 1 3) 5 3) 3 2) 5 2) 1 2) 2 0) 4 3) 0 3) 0 2) 2 3) 1 3) 5 3) 4 3) 0 3) 2 4 k41163 k41165 (by decide +kernel)
def w41167 : Proof := (G 4900 173388 3824 49520 86794 1000 500 500 1000 (-1000) (-1000) 1000 1000 1000 (-900) (-1000) 900)
theorem k41168 : Valid (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (root ![1,2,3,4,0] 2) 0 5) 1 5) 5 2) 4 2) 2 3) 0 3) 1 3) 5 3) 4 3) 0 3) 1 3) 5 3) 3 2) 5 2) 1 2) 2 0) 4 3) 0 3) 0 2) 2 3) 1 3) 5 3) 4 3) 3 0) := sound (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (root ![1,2,3,4,0] 2) 0 5) 1 5) 5 2) 4 2) 2 3) 0 3) 1 3) 5 3) 4 3) 0 3) 1 3) 5 3) 3 2) 5 2) 1 2) 2 0) 4 3) 0 3) 0 2) 2 3) 1 3) 5 3) 4 3) 3 0) w41167 (by decide +kernel)
theorem k41169 : Valid (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (root ![1,2,3,4,0] 2) 0 5) 1 5) 5 2) 4 2) 2 3) 0 3) 1 3) 5 3) 4 3) 0 3) 1 3) 5 3) 3 2) 5 2) 1 2) 2 0) 4 3) 0 3) 0 2) 2 3) 1 3) 5 3) 4 3) := glue (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (root ![1,2,3,4,0] 2) 0 5) 1 5) 5 2) 4 2) 2 3) 0 3) 1 3) 5 3) 4 3) 0 3) 1 3) 5 3) 3 2) 5 2) 1 2) 2 0) 4 3) 0 3) 0 2) 2 3) 1 3) 5 3) 4 3) 0 3 k41166 k41168 (by decide +kernel)
theorem k41170 : Valid (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (root ![1,2,3,4,0] 2) 0 5) 1 5) 5 2) 4 2) 2 3) 0 3) 1 3) 5 3) 4 3) 0 3) 1 3) 5 3) 3 2) 5 2) 1 2) 2 0) 4 3) 0 3) 0 2) 2 3) 1 3) 5 3) := glue (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (root ![1,2,3,4,0] 2) 0 5) 1 5) 5 2) 4 2) 2 3) 0 3) 1 3) 5 3) 4 3) 0 3) 1 3) 5 3) 3 2) 5 2) 1 2) 2 0) 4 3) 0 3) 0 2) 2 3) 1 3) 5 3) 3 4 k41161 k41169 (by decide +kernel)
theorem k41171 : Valid (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (root ![1,2,3,4,0] 2) 0 5) 1 5) 5 2) 4 2) 2 3) 0 3) 1 3) 5 3) 4 3) 0 3) 1 3) 5 3) 3 2) 5 2) 1 2) 2 0) 4 3) 0 3) 0 2) 2 3) 1 3) := glue (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (root ![1,2,3,4,0] 2) 0 5) 1 5) 5 2) 4 2) 2 3) 0 3) 1 3) 5 3) 4 3) 0 3) 1 3) 5 3) 3 2) 5 2) 1 2) 2 0) 4 3) 0 3) 0 2) 2 3) 1 3) 3 5 k41159 k41170 (by decide +kernel)
def w41172 : Proof := (G 4900 173388 (-37703) 71046 59422 (-1000) 1000 (-1000) (-1000) 1000 (-1000) 1000 1000 1000 1000 (-1000) (-1000))
theorem k41173 : Valid (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (root ![1,2,3,4,0] 2) 0 5) 1 5) 5 2) 4 2) 2 3) 0 3) 1 3) 5 3) 4 3) 0 3) 1 3) 5 3) 3 2) 5 2) 1 2) 2 0) 4 3) 0 3) 0 2) 2 3) 3 1) := sound (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (root ![1,2,3,4,0] 2) 0 5) 1 5) 5 2) 4 2) 2 3) 0 3) 1 3) 5 3) 4 3) 0 3) 1 3) 5 3) 3 2) 5 2) 1 2) 2 0) 4 3) 0 3) 0 2) 2 3) 3 1) w41172 (by decide +kernel)
theorem k41174 : Valid (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (root ![1,2,3,4,0] 2) 0 5) 1 5) 5 2) 4 2) 2 3) 0 3) 1 3) 5 3) 4 3) 0 3) 1 3) 5 3) 3 2) 5 2) 1 2) 2 0) 4 3) 0 3) 0 2) 2 3) := glue (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (root ![1,2,3,4,0] 2) 0 5) 1 5) 5 2) 4 2) 2 3) 0 3) 1 3) 5 3) 4 3) 0 3) 1 3) 5 3) 3 2) 5 2) 1 2) 2 0) 4 3) 0 3) 0 2) 2 3) 1 3 k41171 k41173 (by decide +kernel)
def w41175 : Proof := (G 4900 173388 (-37223) 71050 59719 (-1000) 1000 (-1000) (-1000) 1000 (-1000) 1000 1000 1000 1000 (-1000) (-1000))
theorem k41176 : Valid (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (root ![1,2,3,4,0] 2) 0 5) 1 5) 5 2) 4 2) 2 3) 0 3) 1 3) 5 3) 4 3) 0 3) 1 3) 5 3) 3 2) 5 2) 1 2) 2 0) 4 3) 0 3) 0 2) 3 2) := sound (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (root ![1,2,3,4,0] 2) 0 5) 1 5) 5 2) 4 2) 2 3) 0 3) 1 3) 5 3) 4 3) 0 3) 1 3) 5 3) 3 2) 5 2) 1 2) 2 0) 4 3) 0 3) 0 2) 3 2) w41175 (by decide +kernel)
theorem k41177 : Valid (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (root ![1,2,3,4,0] 2) 0 5) 1 5) 5 2) 4 2) 2 3) 0 3) 1 3) 5 3) 4 3) 0 3) 1 3) 5 3) 3 2) 5 2) 1 2) 2 0) 4 3) 0 3) 0 2) := glue (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (root ![1,2,3,4,0] 2) 0 5) 1 5) 5 2) 4 2) 2 3) 0 3) 1 3) 5 3) 4 3) 0 3) 1 3) 5 3) 3 2) 5 2) 1 2) 2 0) 4 3) 0 3) 0 2) 2 3 k41174 k41176 (by decide +kernel)
def w41178 : Proof := (G 4900 173388 (-38189) 71016 59147 (-1000) 1000 (-1000) (-1000) 1000 (-1000) 1000 1000 1000 1000 (-1000) (-1000))
theorem k41179 : Valid (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (root ![1,2,3,4,0] 2) 0 5) 1 5) 5 2) 4 2) 2 3) 0 3) 1 3) 5 3) 4 3) 0 3) 1 3) 5 3) 3 2) 5 2) 1 2) 2 0) 4 3) 0 3) 2 0) 0 1) 1 3) 3 5) := sound (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (root ![1,2,3,4,0] 2) 0 5) 1 5) 5 2) 4 2) 2 3) 0 3) 1 3) 5 3) 4 3) 0 3) 1 3) 5 3) 3 2) 5 2) 1 2) 2 0) 4 3) 0 3) 2 0) 0 1) 1 3) 3 5) w41178 (by decide +kernel)
def w41180 : Proof := (G 4900 173388 (-38875) 70737 59034 (-1000) 1000 (-1000) (-1000) 1000 (-1000) 1000 1000 1000 1000 (-1000) (-1000))
theorem k41181 : Valid (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (root ![1,2,3,4,0] 2) 0 5) 1 5) 5 2) 4 2) 2 3) 0 3) 1 3) 5 3) 4 3) 0 3) 1 3) 5 3) 3 2) 5 2) 1 2) 2 0) 4 3) 0 3) 2 0) 0 1) 1 3) 5 3) 3 4) := sound (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (root ![1,2,3,4,0] 2) 0 5) 1 5) 5 2) 4 2) 2 3) 0 3) 1 3) 5 3) 4 3) 0 3) 1 3) 5 3) 3 2) 5 2) 1 2) 2 0) 4 3) 0 3) 2 0) 0 1) 1 3) 5 3) 3 4) w41180 (by decide +kernel)
def w41182 : Proof := (.fork 0 3
(.fork 2 3
(.fork 1 4
(.fork 4 5
(.fork 3 5
(G 4900 173388 (-50080) 1922 86535 (-880) (-1000) 880 1000 (-1000) (-1000) 1000 1000 1000 1000 410 410)
(.fork 1 3
(.fork 3 4
(G 4900 173388 (-50029) 946 86581 (-890) (-1000) 890 1000 (-1000) (-1000) 1000 1000 1000 1000 450 450)
(.fork 2 3
(.fork 0 3
(.fork 3 5
(G 4900 173388 (-50556) 2318 86248 (-870) (-1000) 870 1000 (-1000) (-1000) 1000 1000 1000 1000 450 450)
(.fork 1 3
(.fork 3 4
(G 4900 173388 (-51067) 2511 85941 (-870) (-1000) 870 1000 (-1000) (-1000) 1000 1000 1000 1000 450 450)
(.fork 2 3
(.fork 0 3
(G 4900 173388 (-51114) 3804 85866 (-850) (-1000) 850 1000 (-1000) (-1000) 1000 1000 1000 1000 450 450)
(G 4900 173388 (-51508) 2735 85671 (-870) (-1000) 870 1000 (-1000) (-1000) 1000 1000 1000 1000 450 450))
(G 4900 173388 (-51310) 2751 85789 (-870) (-1000) 870 1000 (-1000) (-1000) 1000 1000 1000 1000 450 450)))
(G 4900 173388 (-50850) 2400 86073 (-870) (-1000) 870 1000 (-1000) (-1000) 1000 1000 1000 1000 450 450)))
(G 4900 173388 (-50913) 1384 86058 (-890) (-1000) 890 1000 (-1000) (-1000) 1000 1000 1000 1000 450 450))
(G 4900 173388 (-50515) 1415 86292 (-890) (-1000) 890 1000 (-1000) (-1000) 1000 1000 1000 1000 450 450)))
(G 4900 173388 (-49597) 730 86831 (-890) (-1000) 890 1000 (-1000) (-1000) 1000 1000 1000 1000 450 450)))
(.fork 3 4
(G 4900 173388 (-49473) 453 86904 (-890) (-1000) 890 1000 (-1000) (-1000) 1000 1000 1000 1000 450 450)
(.fork 1 3
(.fork 3 5
(G 4900 173388 (-50183) 906 86492 (-890) (-1000) 890 1000 (-1000) (-1000) 1000 1000 1000 1000 450 450)
(.fork 2 3
(.fork 0 3
(.fork 3 4
(G 4900 173388 (-50777) 2235 86121 (-870) (-1000) 870 1000 (-1000) (-1000) 1000 1000 1000 1000 450 450)
(.fork 1 3
(.fork 3 5
(G 4900 173388 (-51139) 2482 85899 (-870) (-1000) 870 1000 (-1000) (-1000) 1000 1000 1000 1000 450 450)
(.fork 2 3
(.fork 0 3
(G 4900 173388 (-51070) 3772 85893 (-850) (-1000) 850 1000 (-1000) (-1000) 1000 1000 1000 1000 450 450)
(G 4900 173388 (-51579) 2704 85629 (-870) (-1000) 870 1000 (-1000) (-1000) 1000 1000 1000 1000 450 450))
(G 4900 173388 (-51382) 2720 85747 (-870) (-1000) 870 1000 (-1000) (-1000) 1000 1000 1000 1000 450 450)))
(G 4900 173388 (-50923) 2371 86030 (-870) (-1000) 870 1000 (-1000) (-1000) 1000 1000 1000 1000 450 450)))
(G 4900 173388 (-51063) 1339 85970 (-890) (-1000) 890 1000 (-1000) (-1000) 1000 1000 1000 1000 450 450))
(G 4900 173388 (-50667) 1369 86203 (-890) (-1000) 890 1000 (-1000) (-1000) 1000 1000 1000 1000 450 450)))
(G 4900 173388 (-49753) 694 86742 (-890) (-1000) 890 1000 (-1000) (-1000) 1000 1000 1000 1000 450 450))))
(.fork 1 3
(.fork 3 5
(G 4900 173388 (-50434) 2148 86324 (-880) (-1000) 880 1000 (-1000) (-1000) 1000 1000 1000 1000 410 410)
(.fork 3 4
(G 4900 173388 (-49964) 962 86618 (-890) (-1000) 890 1000 (-1000) (-1000) 1000 1000 1000 1000 450 450)
(.fork 2 3
(.fork 0 3
(.fork 1 3
(.fork 3 5
(G 4900 173388 (-50741) 2443 86136 (-870) (-1000) 870 1000 (-1000) (-1000) 1000 1000 1000 1000 450 450)
(.fork 3 4
(G 4900 173388 (-51036) 2525 85959 (-870) (-1000) 870 1000 (-1000) (-1000) 1000 1000 1000 1000 450 450)
(.fork 2 3
(.fork 0 3
(G 4900 173388 (-51132) 3819 85854 (-850) (-1000) 850 1000 (-1000) (-1000) 1000 1000 1000 1000 450 450)
(G 4900 173388 (-51475) 2750 85690 (-870) (-1000) 870 1000 (-1000) (-1000) 1000 1000 1000 1000 450 450))
(G 4900 173388 (-51277) 2766 85808 (-870) (-1000) 870 1000 (-1000) (-1000) 1000 1000 1000 1000 450 450))))
(G 4900 173388 (-50491) 2345 86285 (-870) (-1000) 870 1000 (-1000) (-1000) 1000 1000 1000 1000 450 450))
(G 4900 173388 (-50844) 1405 86098 (-890) (-1000) 890 1000 (-1000) (-1000) 1000 1000 1000 1000 450 450))
(G 4900 173388 (-50445) 1436 86332 (-890) (-1000) 890 1000 (-1000) (-1000) 1000 1000 1000 1000 450 450))))
(G 4900 173388 (-49956) 1966 86605 (-880) (-1000) 880 1000 (-1000) (-1000) 1000 1000 1000 1000 410 410)))
(G 4900 173388 3329 49798 86655 1000 500 500 1000 (-1000) (-1000) 1000 1000 1000 (-900) (-1000) 900))
(G 4900 173388 (-38926) 71363 58242 (-1000) (-1000) 1000 (-1000) (-1000) 1000 1000 1000 1000 1000 (-1000) (-1000)))
theorem k41183 : Valid (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (root ![1,2,3,4,0] 2) 0 5) 1 5) 5 2) 4 2) 2 3) 0 3) 1 3) 5 3) 4 3) 0 3) 1 3) 5 3) 3 2) 5 2) 1 2) 2 0) 4 3) 0 3) 2 0) 0 1) 1 3) 5 3) 4 3) := sound (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (root ![1,2,3,4,0] 2) 0 5) 1 5) 5 2) 4 2) 2 3) 0 3) 1 3) 5 3) 4 3) 0 3) 1 3) 5 3) 3 2) 5 2) 1 2) 2 0) 4 3) 0 3) 2 0) 0 1) 1 3) 5 3) 4 3) w41182 (by decide +kernel)
theorem k41184 : Valid (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (root ![1,2,3,4,0] 2) 0 5) 1 5) 5 2) 4 2) 2 3) 0 3) 1 3) 5 3) 4 3) 0 3) 1 3) 5 3) 3 2) 5 2) 1 2) 2 0) 4 3) 0 3) 2 0) 0 1) 1 3) 5 3) := glue (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (root ![1,2,3,4,0] 2) 0 5) 1 5) 5 2) 4 2) 2 3) 0 3) 1 3) 5 3) 4 3) 0 3) 1 3) 5 3) 3 2) 5 2) 1 2) 2 0) 4 3) 0 3) 2 0) 0 1) 1 3) 5 3) 3 4 k41181 k41183 (by decide +kernel)
theorem k41185 : Valid (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (root ![1,2,3,4,0] 2) 0 5) 1 5) 5 2) 4 2) 2 3) 0 3) 1 3) 5 3) 4 3) 0 3) 1 3) 5 3) 3 2) 5 2) 1 2) 2 0) 4 3) 0 3) 2 0) 0 1) 1 3) := glue (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (root ![1,2,3,4,0] 2) 0 5) 1 5) 5 2) 4 2) 2 3) 0 3) 1 3) 5 3) 4 3) 0 3) 1 3) 5 3) 3 2) 5 2) 1 2) 2 0) 4 3) 0 3) 2 0) 0 1) 1 3) 3 5 k41179 k41184 (by decide +kernel)
def w41186 : Proof := (G 4900 173388 (-37728) 71029 59426 (-1000) 1000 (-1000) (-1000) 1000 (-1000) 1000 1000 1000 1000 (-1000) (-1000))
theorem k41187 : Valid (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (root ![1,2,3,4,0] 2) 0 5) 1 5) 5 2) 4 2) 2 3) 0 3) 1 3) 5 3) 4 3) 0 3) 1 3) 5 3) 3 2) 5 2) 1 2) 2 0) 4 3) 0 3) 2 0) 0 1) 3 1) := sound (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (root ![1,2,3,4,0] 2) 0 5) 1 5) 5 2) 4 2) 2 3) 0 3) 1 3) 5 3) 4 3) 0 3) 1 3) 5 3) 3 2) 5 2) 1 2) 2 0) 4 3) 0 3) 2 0) 0 1) 3 1) w41186 (by decide +kernel)
theorem k41188 : Valid (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (root ![1,2,3,4,0] 2) 0 5) 1 5) 5 2) 4 2) 2 3) 0 3) 1 3) 5 3) 4 3) 0 3) 1 3) 5 3) 3 2) 5 2) 1 2) 2 0) 4 3) 0 3) 2 0) 0 1) := glue (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (root ![1,2,3,4,0] 2) 0 5) 1 5) 5 2) 4 2) 2 3) 0 3) 1 3) 5 3) 4 3) 0 3) 1 3) 5 3) 3 2) 5 2) 1 2) 2 0) 4 3) 0 3) 2 0) 0 1) 1 3 k41185 k41187 (by decide +kernel)
def w41189 : Proof := (.fork 3 5
(G 4900 173388 (-38209) 70993 59162 (-1000) 1000 (-1000) (-1000) 1000 (-1000) 1000 1000 1000 1000 (-1000) (-1000))
(.fork 3 4
(G 4900 173388 (-38895) 70714 59048 (-1000) 1000 (-1000) (-1000) 1000 (-1000) 1000 1000 1000 1000 (-1000) (-1000))
(.fork 1 3
(.fork 2 3
(.fork 0 3
(.fork 4 5
(.fork 3 5
(G 4900 173388 (-50150) 2408 86482 (-880) (-1000) 880 1000 (-1000) (-1000) 1000 1000 1000 1000 410 410)
(.fork 3 4
(G 4900 173388 (-49670) 1235 86783 (-890) (-1000) 890 1000 (-1000) (-1000) 1000 1000 1000 1000 450 450)
(.fork 2 3
(.fork 1 3
(.fork 0 3
(.fork 3 5
(G 4900 173388 (-50596) 2578 86217 (-870) (-1000) 870 1000 (-1000) (-1000) 1000 1000 1000 1000 450 450)
(.fork 3 4
(G 4900 173388 (-50890) 2658 86041 (-870) (-1000) 870 1000 (-1000) (-1000) 1000 1000 1000 1000 450 450)
(.fork 2 3
(.fork 1 3
(.fork 0 3
(G 4900 173388 (-51107) 3937 85864 (-850) (-1000) 850 1000 (-1000) (-1000) 1000 1000 1000 1000 450 450)
(G 4900 173388 (-51527) 2865 85655 (-870) (-1000) 870 1000 (-1000) (-1000) 1000 1000 1000 1000 450 450))
(G 4900 173388 (-51332) 2881 85771 (-870) (-1000) 870 1000 (-1000) (-1000) 1000 1000 1000 1000 450 450))
(G 4900 173388 (-51134) 2899 85889 (-870) (-1000) 870 1000 (-1000) (-1000) 1000 1000 1000 1000 450 450))))
(G 4900 173388 (-50951) 1640 86031 (-890) (-1000) 890 1000 (-1000) (-1000) 1000 1000 1000 1000 450 450))
(G 4900 173388 (-50558) 1671 86262 (-890) (-1000) 890 1000 (-1000) (-1000) 1000 1000 1000 1000 450 450))
(G 4900 173388 (-50156) 1706 86495 (-890) (-1000) 890 1000 (-1000) (-1000) 1000 1000 1000 1000 450 450))))
(.fork 3 4
(G 4900 173388 (-49546) 940 86858 (-890) (-1000) 890 1000 (-1000) (-1000) 1000 1000 1000 1000 450 450)
(.fork 3 5
(G 4900 173388 (-49827) 1191 86694 (-890) (-1000) 890 1000 (-1000) (-1000) 1000 1000 1000 1000 450 450)
(.fork 2 3
(.fork 1 3
(.fork 0 3
(.fork 3 4
(G 4900 173388 (-50817) 2488 86090 (-870) (-1000) 870 1000 (-1000) (-1000) 1000 1000 1000 1000 450 450)
(.fork 3 5
(G 4900 173388 (-50963) 2627 85999 (-870) (-1000) 870 1000 (-1000) (-1000) 1000 1000 1000 1000 450 450)
(.fork 2 3
(.fork 1 3
(.fork 0 3
(G 4900 173388 (-51086) 3904 85878 (-850) (-1000) 850 1000 (-1000) (-1000) 1000 1000 1000 1000 450 450)
(G 4900 173388 (-51598) 2833 85613 (-870) (-1000) 870 1000 (-1000) (-1000) 1000 1000 1000 1000 450 450))
(G 4900 173388 (-51404) 2849 85729 (-870) (-1000) 870 1000 (-1000) (-1000) 1000 1000 1000 1000 450 450))
(G 4900 173388 (-51206) 2866 85847 (-870) (-1000) 870 1000 (-1000) (-1000) 1000 1000 1000 1000 450 450))))
(G 4900 173388 (-49577) 25 86845 (-900) (-1000) 900 1000 (-1000) (-1000) 1000 1000 1000 1000 500 500))
(G 4900 173388 (-50710) 1621 86174 (-890) (-1000) 890 1000 (-1000) (-1000) 1000 1000 1000 1000 450 450))
(G 4900 173388 (-50310) 1656 86407 (-890) (-1000) 890 1000 (-1000) (-1000) 1000 1000 1000 1000 450 450)))))
(G 4900 173388 2832 50056 86524 1000 500 500 1000 (-1000) (-1000) 1000 1000 1000 (-900) (-1000) 900))
(G 4900 173388 3188 49826 86644 1000 500 500 1000 (-1000) (-1000) 1000 1000 1000 (-900) (-1000) 900))
(G 4900 173388 (-38951) 71339 58254 (-1000) (-1000) 1000 (-1000) (-1000) 1000 1000 1000 1000 1000 (-1000) (-1000)))))
theorem k41190 : Valid (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (root ![1,2,3,4,0] 2) 0 5) 1 5) 5 2) 4 2) 2 3) 0 3) 1 3) 5 3) 4 3) 0 3) 1 3) 5 3) 3 2) 5 2) 1 2) 2 0) 4 3) 0 3) 2 0) 1 0) 0 5) := sound (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (root ![1,2,3,4,0] 2) 0 5) 1 5) 5 2) 4 2) 2 3) 0 3) 1 3) 5 3) 4 3) 0 3) 1 3) 5 3) 3 2) 5 2) 1 2) 2 0) 4 3) 0 3) 2 0) 1 0) 0 5) w41189 (by decide +kernel)
def w41191 : Proof := (.fork 3 4
(G 4243 174522 2378 49158 87051 1000 500 500 1000 (-1000) (-1000) 1000 1000 1000 (-900) (-1000) 900)
(.fork 0 3
(.fork 2 3
(.fork 1 3
(.fork 3 5
(G 4583 173934 1613 50683 86190 1000 500 500 1000 (-1000) (-1000) 1000 1000 1000 (-900) (-1000) 900)
(.fork 3 4
(G 4583 173934 (-49941) 2163 86610 (-890) (-1000) 890 1000 (-1000) (-1000) 1000 1000 1000 1000 450 450)
(.fork 0 3
(.fork 2 3
(.fork 1 3
(.fork 3 5
(G 4744 173657 (-51309) 2209 85805 (-890) (-1000) 890 1000 (-1000) (-1000) 1000 1000 1000 1000 450 450)
(.fork 3 4
(G 4744 173657 (-51017) 3106 85951 (-870) (-1000) 870 1000 (-1000) (-1000) 1000 1000 1000 1000 450 450)
(.fork 0 3
(.fork 2 3
(.fork 1 3
(.fork 3 5
(G 4822 173522 (-51701) 3144 85540 (-870) (-1000) 870 1000 (-1000) (-1000) 1000 1000 1000 1000 450 450)
(G 4822 173522 (-50816) 4072 86030 (-850) (-1000) 850 1000 (-1000) (-1000) 1000 1000 1000 1000 460 460))
(G 4822 173522 (-51506) 3161 85657 (-870) (-1000) 870 1000 (-1000) (-1000) 1000 1000 1000 1000 450 450))
(G 4822 173522 (-51308) 3178 85775 (-870) (-1000) 870 1000 (-1000) (-1000) 1000 1000 1000 1000 450 450))
(G 4744 173657 (-51246) 3493 85800 (-870) (-1000) 870 1000 (-1000) (-1000) 1000 1000 1000 1000 450 450))))
(G 4744 173657 (-50916) 2242 86038 (-890) (-1000) 890 1000 (-1000) (-1000) 1000 1000 1000 1000 450 450))
(G 4744 173657 (-50514) 2279 86274 (-890) (-1000) 890 1000 (-1000) (-1000) 1000 1000 1000 1000 450 450))
(G 4583 173934 (-50388) 2919 86328 (-890) (-1000) 890 1000 (-1000) (-1000) 1000 1000 1000 1000 450 450))))
(G 4583 173934 1961 50464 86311 1000 500 500 1000 (-1000) (-1000) 1000 1000 1000 (-900) (-1000) 900))
(G 4583 173934 2318 50227 86440 1000 500 500 1000 (-1000) (-1000) 1000 1000 1000 (-900) (-1000) 900))
(G 4243 174522 1441 50617 86231 1000 500 500 1000 (-1000) (-1000) 1000 1000 1000 (-900) (-1000) 900)))
theorem k41192 : Valid (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (root ![1,2,3,4,0] 2) 0 5) 1 5) 5 2) 4 2) 2 3) 0 3) 1 3) 5 3) 4 3) 0 3) 1 3) 5 3) 3 2) 5 2) 1 2) 2 0) 4 3) 0 3) 2 0) 1 0) 5 0) := sound (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (root ![1,2,3,4,0] 2) 0 5) 1 5) 5 2) 4 2) 2 3) 0 3) 1 3) 5 3) 4 3) 0 3) 1 3) 5 3) 3 2) 5 2) 1 2) 2 0) 4 3) 0 3) 2 0) 1 0) 5 0) w41191 (by decide +kernel)
theorem k41193 : Valid (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (root ![1,2,3,4,0] 2) 0 5) 1 5) 5 2) 4 2) 2 3) 0 3) 1 3) 5 3) 4 3) 0 3) 1 3) 5 3) 3 2) 5 2) 1 2) 2 0) 4 3) 0 3) 2 0) 1 0) := glue (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (root ![1,2,3,4,0] 2) 0 5) 1 5) 5 2) 4 2) 2 3) 0 3) 1 3) 5 3) 4 3) 0 3) 1 3) 5 3) 3 2) 5 2) 1 2) 2 0) 4 3) 0 3) 2 0) 1 0) 0 5 k41190 k41192 (by decide +kernel)
theorem k41194 : Valid (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (root ![1,2,3,4,0] 2) 0 5) 1 5) 5 2) 4 2) 2 3) 0 3) 1 3) 5 3) 4 3) 0 3) 1 3) 5 3) 3 2) 5 2) 1 2) 2 0) 4 3) 0 3) 2 0) := glue (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (root ![1,2,3,4,0] 2) 0 5) 1 5) 5 2) 4 2) 2 3) 0 3) 1 3) 5 3) 4 3) 0 3) 1 3) 5 3) 3 2) 5 2) 1 2) 2 0) 4 3) 0 3) 2 0) 0 1 k41188 k41193 (by decide +kernel)
theorem k41195 : Valid (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (root ![1,2,3,4,0] 2) 0 5) 1 5) 5 2) 4 2) 2 3) 0 3) 1 3) 5 3) 4 3) 0 3) 1 3) 5 3) 3 2) 5 2) 1 2) 2 0) 4 3) 0 3) := glue (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (root ![1,2,3,4,0] 2) 0 5) 1 5) 5 2) 4 2) 2 3) 0 3) 1 3) 5 3) 4 3) 0 3) 1 3) 5 3) 3 2) 5 2) 1 2) 2 0) 4 3) 0 3) 0 2 k41177 k41194 (by decide +kernel)
def w41196 : Proof := (G 3464 175871 (-49745) (-1433) 86738 (-1000) (-1000) 1000 1000 (-1000) (-1000) 1000 1000 1000 1000 400 400)
theorem k41197 : Valid (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (root ![1,2,3,4,0] 2) 0 5) 1 5) 5 2) 4 2) 2 3) 0 3) 1 3) 5 3) 4 3) 0 3) 1 3) 5 3) 3 2) 5 2) 1 2) 2 0) 4 3) 3 0) := sound (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (root ![1,2,3,4,0] 2) 0 5) 1 5) 5 2) 4 2) 2 3) 0 3) 1 3) 5 3) 4 3) 0 3) 1 3) 5 3) 3 2) 5 2) 1 2) 2 0) 4 3) 3 0) w41196 (by decide +kernel)
theorem k41198 : Valid (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (root ![1,2,3,4,0] 2) 0 5) 1 5) 5 2) 4 2) 2 3) 0 3) 1 3) 5 3) 4 3) 0 3) 1 3) 5 3) 3 2) 5 2) 1 2) 2 0) 4 3) := glue (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (root ![1,2,3,4,0] 2) 0 5) 1 5) 5 2) 4 2) 2 3) 0 3) 1 3) 5 3) 4 3) 0 3) 1 3) 5 3) 3 2) 5 2) 1 2) 2 0) 4 3) 0 3 k41195 k41197 (by decide +kernel)
theorem k41199 : Valid (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (root ![1,2,3,4,0] 2) 0 5) 1 5) 5 2) 4 2) 2 3) 0 3) 1 3) 5 3) 4 3) 0 3) 1 3) 5 3) 3 2) 5 2) 1 2) 2 0) := glue (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (root ![1,2,3,4,0] 2) 0 5) 1 5) 5 2) 4 2) 2 3) 0 3) 1 3) 5 3) 4 3) 0 3) 1 3) 5 3) 3 2) 5 2) 1 2) 2 0) 3 4 k41157 k41198 (by decide +kernel)
theorem k41200 : Valid (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (root ![1,2,3,4,0] 2) 0 5) 1 5) 5 2) 4 2) 2 3) 0 3) 1 3) 5 3) 4 3) 0 3) 1 3) 5 3) 3 2) 5 2) 1 2) := glue (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (root ![1,2,3,4,0] 2) 0 5) 1 5) 5 2) 4 2) 2 3) 0 3) 1 3) 5 3) 4 3) 0 3) 1 3) 5 3) 3 2) 5 2) 1 2) 0 2 k41155 k41199 (by decide +kernel)
def w41201 : Proof := (G 3464 175871 (-41166) 69990 58368 (-1000) 1000 (-1000) (-1000) 1000 (-1000) 1000 1000 1000 1000 (-1000) (-1000))
theorem k41202 : Valid (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (root ![1,2,3,4,0] 2) 0 5) 1 5) 5 2) 4 2) 2 3) 0 3) 1 3) 5 3) 4 3) 0 3) 1 3) 5 3) 3 2) 5 2) 2 1) 3 4) := sound (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (root ![1,2,3,4,0] 2) 0 5) 1 5) 5 2) 4 2) 2 3) 0 3) 1 3) 5 3) 4 3) 0 3) 1 3) 5 3) 3 2) 5 2) 2 1) 3 4) w41201 (by decide +kernel)
def w41203 : Proof := (G 4900 173388 (-38203) 71021 59131 (-1000) 1000 (-1000) (-1000) 1000 (-1000) 1000 1000 1000 1000 (-1000) (-1000))
theorem k41204 : Valid (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (root ![1,2,3,4,0] 2) 0 5) 1 5) 5 2) 4 2) 2 3) 0 3) 1 3) 5 3) 4 3) 0 3) 1 3) 5 3) 3 2) 5 2) 2 1) 4 3) 1 3) 0 3) 1 2) 0 2) 2 3) 3 5) := sound (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (root ![1,2,3,4,0] 2) 0 5) 1 5) 5 2) 4 2) 2 3) 0 3) 1 3) 5 3) 4 3) 0 3) 1 3) 5 3) 3 2) 5 2) 2 1) 4 3) 1 3) 0 3) 1 2) 0 2) 2 3) 3 5) w41203 (by decide +kernel)
def w41205 : Proof := (G 4900 173388 (-38889) 70743 59018 (-1000) 1000 (-1000) (-1000) 1000 (-1000) 1000 1000 1000 1000 (-1000) (-1000))
theorem k41206 : Valid (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (root ![1,2,3,4,0] 2) 0 5) 1 5) 5 2) 4 2) 2 3) 0 3) 1 3) 5 3) 4 3) 0 3) 1 3) 5 3) 3 2) 5 2) 2 1) 4 3) 1 3) 0 3) 1 2) 0 2) 2 3) 5 3) 3 4) := sound (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (root ![1,2,3,4,0] 2) 0 5) 1 5) 5 2) 4 2) 2 3) 0 3) 1 3) 5 3) 4 3) 0 3) 1 3) 5 3) 3 2) 5 2) 2 1) 4 3) 1 3) 0 3) 1 2) 0 2) 2 3) 5 3) 3 4) w41205 (by decide +kernel)
def w41207 : Proof := (.fork 0 3
(.fork 1 3
(.fork 2 4
(.fork 4 5
(.fork 3 5
(G 4900 173388 (-50087) 1923 86531 (-880) (-1000) 880 1000 (-1000) (-1000) 1000 1000 1000 1000 410 410)
(.fork 2 3
(.fork 3 4
(G 4900 173388 (-50037) 946 86576 (-890) (-1000) 890 1000 (-1000) (-1000) 1000 1000 1000 1000 450 450)
(.fork 0 3
(.fork 1 3
(.fork 3 5
(G 4900 173388 (-50560) 2319 86246 (-870) (-1000) 870 1000 (-1000) (-1000) 1000 1000 1000 1000 450 450)
(.fork 2 3
(.fork 3 4
(G 4900 173388 (-51070) 2511 85939 (-870) (-1000) 870 1000 (-1000) (-1000) 1000 1000 1000 1000 450 450)
(.fork 0 3
(.fork 1 3
(G 4900 173388 (-51113) 3804 85866 (-850) (-1000) 850 1000 (-1000) (-1000) 1000 1000 1000 1000 450 450)
(G 4900 173388 (-51512) 2735 85668 (-870) (-1000) 870 1000 (-1000) (-1000) 1000 1000 1000 1000 450 450))
(G 4900 173388 (-51315) 2751 85786 (-870) (-1000) 870 1000 (-1000) (-1000) 1000 1000 1000 1000 450 450)))
(G 4900 173388 (-50854) 2400 86070 (-870) (-1000) 870 1000 (-1000) (-1000) 1000 1000 1000 1000 450 450)))
(G 4900 173388 (-50921) 1384 86053 (-890) (-1000) 890 1000 (-1000) (-1000) 1000 1000 1000 1000 450 450))
(G 4900 173388 (-50525) 1415 86286 (-890) (-1000) 890 1000 (-1000) (-1000) 1000 1000 1000 1000 450 450)))
(G 4900 173388 (-49605) 730 86826 (-890) (-1000) 890 1000 (-1000) (-1000) 1000 1000 1000 1000 450 450)))
(.fork 3 4
(G 4900 173388 (-49481) 453 86899 (-890) (-1000) 890 1000 (-1000) (-1000) 1000 1000 1000 1000 450 450)
(.fork 2 3
(.fork 3 5
(G 4900 173388 (-50191) 906 86487 (-890) (-1000) 890 1000 (-1000) (-1000) 1000 1000 1000 1000 450 450)
(.fork 0 3
(.fork 1 3
(.fork 3 4
(G 4900 173388 (-50781) 2235 86118 (-870) (-1000) 870 1000 (-1000) (-1000) 1000 1000 1000 1000 450 450)
(.fork 2 3
(.fork 3 5
(G 4900 173388 (-51143) 2482 85897 (-870) (-1000) 870 1000 (-1000) (-1000) 1000 1000 1000 1000 450 450)
(.fork 0 3
(.fork 1 3
(G 4900 173388 (-51069) 3773 85893 (-850) (-1000) 850 1000 (-1000) (-1000) 1000 1000 1000 1000 450 450)
(G 4900 173388 (-51583) 2704 85626 (-870) (-1000) 870 1000 (-1000) (-1000) 1000 1000 1000 1000 450 450))
(G 4900 173388 (-51387) 2720 85744 (-870) (-1000) 870 1000 (-1000) (-1000) 1000 1000 1000 1000 450 450)))
(G 4900 173388 (-50927) 2371 86028 (-870) (-1000) 870 1000 (-1000) (-1000) 1000 1000 1000 1000 450 450)))
(G 4900 173388 (-51071) 1339 85965 (-890) (-1000) 890 1000 (-1000) (-1000) 1000 1000 1000 1000 450 450))
(G 4900 173388 (-50677) 1369 86197 (-890) (-1000) 890 1000 (-1000) (-1000) 1000 1000 1000 1000 450 450)))
(G 4900 173388 (-49761) 694 86737 (-890) (-1000) 890 1000 (-1000) (-1000) 1000 1000 1000 1000 450 450))))
(.fork 2 3
(.fork 3 5
(G 4900 173388 (-50442) 2148 86319 (-880) (-1000) 880 1000 (-1000) (-1000) 1000 1000 1000 1000 410 410)
(.fork 3 4
(G 4900 173388 (-49972) 963 86613 (-890) (-1000) 890 1000 (-1000) (-1000) 1000 1000 1000 1000 450 450)
(.fork 0 3
(.fork 1 3
(.fork 2 3
(.fork 3 5
(G 4900 173388 (-50745) 2443 86133 (-870) (-1000) 870 1000 (-1000) (-1000) 1000 1000 1000 1000 450 450)
(.fork 3 4
(G 4900 173388 (-51040) 2525 85957 (-870) (-1000) 870 1000 (-1000) (-1000) 1000 1000 1000 1000 450 450)
(.fork 0 3
(.fork 1 3
(G 4900 173388 (-51131) 3819 85855 (-850) (-1000) 850 1000 (-1000) (-1000) 1000 1000 1000 1000 450 450)
(G 4900 173388 (-51479) 2750 85688 (-870) (-1000) 870 1000 (-1000) (-1000) 1000 1000 1000 1000 450 450))
(G 4900 173388 (-51282) 2767 85805 (-870) (-1000) 870 1000 (-1000) (-1000) 1000 1000 1000 1000 450 450))))
(G 4900 173388 (-50495) 2345 86283 (-870) (-1000) 870 1000 (-1000) (-1000) 1000 1000 1000 1000 450 450))
(G 4900 173388 (-50852) 1406 86094 (-890) (-1000) 890 1000 (-1000) (-1000) 1000 1000 1000 1000 450 450))
(G 4900 173388 (-50455) 1437 86326 (-890) (-1000) 890 1000 (-1000) (-1000) 1000 1000 1000 1000 450 450))))
(G 4900 173388 (-49964) 1966 86601 (-880) (-1000) 880 1000 (-1000) (-1000) 1000 1000 1000 1000 410 410)))
(G 4900 173388 (-39145) 71372 58084 (-1000) (-1000) 1000 (-1000) (-1000) 1000 1000 1000 1000 1000 (-1000) (-1000)))
(G 4900 173388 (-38928) 71367 58236 (-1000) (-1000) 1000 (-1000) (-1000) 1000 1000 1000 1000 1000 (-1000) (-1000)))
theorem k41208 : Valid (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (root ![1,2,3,4,0] 2) 0 5) 1 5) 5 2) 4 2) 2 3) 0 3) 1 3) 5 3) 4 3) 0 3) 1 3) 5 3) 3 2) 5 2) 2 1) 4 3) 1 3) 0 3) 1 2) 0 2) 2 3) 5 3) 4 3) := sound (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (root ![1,2,3,4,0] 2) 0 5) 1 5) 5 2) 4 2) 2 3) 0 3) 1 3) 5 3) 4 3) 0 3) 1 3) 5 3) 3 2) 5 2) 2 1) 4 3) 1 3) 0 3) 1 2) 0 2) 2 3) 5 3) 4 3) w41207 (by decide +kernel)
theorem k41209 : Valid (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (root ![1,2,3,4,0] 2) 0 5) 1 5) 5 2) 4 2) 2 3) 0 3) 1 3) 5 3) 4 3) 0 3) 1 3) 5 3) 3 2) 5 2) 2 1) 4 3) 1 3) 0 3) 1 2) 0 2) 2 3) 5 3) := glue (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (root ![1,2,3,4,0] 2) 0 5) 1 5) 5 2) 4 2) 2 3) 0 3) 1 3) 5 3) 4 3) 0 3) 1 3) 5 3) 3 2) 5 2) 2 1) 4 3) 1 3) 0 3) 1 2) 0 2) 2 3) 5 3) 3 4 k41206 k41208 (by decide +kernel)
theorem k41210 : Valid (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (root ![1,2,3,4,0] 2) 0 5) 1 5) 5 2) 4 2) 2 3) 0 3) 1 3) 5 3) 4 3) 0 3) 1 3) 5 3) 3 2) 5 2) 2 1) 4 3) 1 3) 0 3) 1 2) 0 2) 2 3) := glue (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (root ![1,2,3,4,0] 2) 0 5) 1 5) 5 2) 4 2) 2 3) 0 3) 1 3) 5 3) 4 3) 0 3) 1 3) 5 3) 3 2) 5 2) 2 1) 4 3) 1 3) 0 3) 1 2) 0 2) 2 3) 3 5 k41204 k41209 (by decide +kernel)
def w41211 : Proof := (G 4900 173388 (-37743) 71034 59410 (-1000) 1000 (-1000) (-1000) 1000 (-1000) 1000 1000 1000 1000 (-1000) (-1000))
theorem k41212 : Valid (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (root ![1,2,3,4,0] 2) 0 5) 1 5) 5 2) 4 2) 2 3) 0 3) 1 3) 5 3) 4 3) 0 3) 1 3) 5 3) 3 2) 5 2) 2 1) 4 3) 1 3) 0 3) 1 2) 0 2) 3 2) := sound (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (root ![1,2,3,4,0] 2) 0 5) 1 5) 5 2) 4 2) 2 3) 0 3) 1 3) 5 3) 4 3) 0 3) 1 3) 5 3) 3 2) 5 2) 2 1) 4 3) 1 3) 0 3) 1 2) 0 2) 3 2) w41211 (by decide +kernel)
theorem k41213 : Valid (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (root ![1,2,3,4,0] 2) 0 5) 1 5) 5 2) 4 2) 2 3) 0 3) 1 3) 5 3) 4 3) 0 3) 1 3) 5 3) 3 2) 5 2) 2 1) 4 3) 1 3) 0 3) 1 2) 0 2) := glue (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (root ![1,2,3,4,0] 2) 0 5) 1 5) 5 2) 4 2) 2 3) 0 3) 1 3) 5 3) 4 3) 0 3) 1 3) 5 3) 3 2) 5 2) 2 1) 4 3) 1 3) 0 3) 1 2) 0 2) 2 3 k41210 k41212 (by decide +kernel)
def w41214 : Proof := (.fork 3 5
(G 4900 173388 (-38223) 70998 59146 (-1000) 1000 (-1000) (-1000) 1000 (-1000) 1000 1000 1000 1000 (-1000) (-1000))
(.fork 3 4
(G 4900 173388 (-38909) 70719 59033 (-1000) 1000 (-1000) (-1000) 1000 (-1000) 1000 1000 1000 1000 (-1000) (-1000))
(.fork 2 3
(.fork 1 3
(.fork 0 3
(.fork 4 5
(.fork 3 5
(G 4900 173388 (-50158) 2408 86478 (-880) (-1000) 880 1000 (-1000) (-1000) 1000 1000 1000 1000 410 410)
(.fork 3 4
(G 4900 173388 (-49679) 1235 86778 (-890) (-1000) 890 1000 (-1000) (-1000) 1000 1000 1000 1000 450 450)
(.fork 2 3
(.fork 1 3
(.fork 0 3
(.fork 3 5
(G 4900 173388 (-50600) 2578 86215 (-870) (-1000) 870 1000 (-1000) (-1000) 1000 1000 1000 1000 450 450)
(.fork 3 4
(G 4900 173388 (-50894) 2658 86039 (-870) (-1000) 870 1000 (-1000) (-1000) 1000 1000 1000 1000 450 450)
(.fork 2 3
(.fork 1 3
(.fork 0 3
(G 4900 173388 (-51106) 3937 85865 (-850) (-1000) 850 1000 (-1000) (-1000) 1000 1000 1000 1000 450 450)
(G 4900 173388 (-51529) 2865 85654 (-870) (-1000) 870 1000 (-1000) (-1000) 1000 1000 1000 1000 450 450))
(G 4900 173388 (-51336) 2882 85769 (-870) (-1000) 870 1000 (-1000) (-1000) 1000 1000 1000 1000 450 450))
(G 4900 173388 (-51138) 2899 85886 (-870) (-1000) 870 1000 (-1000) (-1000) 1000 1000 1000 1000 450 450))))
(G 4900 173388 (-50955) 1640 86029 (-890) (-1000) 890 1000 (-1000) (-1000) 1000 1000 1000 1000 450 450))
(G 4900 173388 (-50566) 1671 86257 (-890) (-1000) 890 1000 (-1000) (-1000) 1000 1000 1000 1000 450 450))
(G 4900 173388 (-50167) 1707 86489 (-890) (-1000) 890 1000 (-1000) (-1000) 1000 1000 1000 1000 450 450))))
(.fork 3 4
(G 4900 173388 (-49554) 940 86853 (-890) (-1000) 890 1000 (-1000) (-1000) 1000 1000 1000 1000 450 450)
(.fork 3 5
(G 4900 173388 (-49835) 1191 86689 (-890) (-1000) 890 1000 (-1000) (-1000) 1000 1000 1000 1000 450 450)
(.fork 2 3
(.fork 1 3
(.fork 0 3
(.fork 3 4
(G 4900 173388 (-50821) 2488 86087 (-870) (-1000) 870 1000 (-1000) (-1000) 1000 1000 1000 1000 450 450)
(.fork 3 5
(G 4900 173388 (-50967) 2628 85997 (-870) (-1000) 870 1000 (-1000) (-1000) 1000 1000 1000 1000 450 450)
(.fork 2 3
(.fork 1 3
(.fork 0 3
(G 4900 173388 (-51087) 3904 85877 (-850) (-1000) 850 1000 (-1000) (-1000) 1000 1000 1000 1000 450 450)
(G 4900 173388 (-51600) 2833 85612 (-870) (-1000) 870 1000 (-1000) (-1000) 1000 1000 1000 1000 450 450))
(G 4900 173388 (-51408) 2850 85727 (-870) (-1000) 870 1000 (-1000) (-1000) 1000 1000 1000 1000 450 450))
(G 4900 173388 (-51211) 2867 85844 (-870) (-1000) 870 1000 (-1000) (-1000) 1000 1000 1000 1000 450 450))))
(G 4900 173388 (-49581) 28 86843 (-900) (-1000) 900 1000 (-1000) (-1000) 1000 1000 1000 1000 500 500))
(G 4900 173388 (-50718) 1622 86169 (-890) (-1000) 890 1000 (-1000) (-1000) 1000 1000 1000 1000 450 450))
(G 4900 173388 (-50321) 1656 86401 (-890) (-1000) 890 1000 (-1000) (-1000) 1000 1000 1000 1000 450 450)))))
(G 4900 173388 2816 50071 86516 1000 500 500 1000 (-1000) (-1000) 1000 1000 1000 (-900) (-1000) 900))
(G 4900 173388 (-39170) 71349 58096 (-1000) (-1000) 1000 (-1000) (-1000) 1000 1000 1000 1000 1000 (-1000) (-1000)))
(G 4900 173388 (-38953) 71343 58247 (-1000) (-1000) 1000 (-1000) (-1000) 1000 1000 1000 1000 1000 (-1000) (-1000)))))
theorem k41215 : Valid (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (root ![1,2,3,4,0] 2) 0 5) 1 5) 5 2) 4 2) 2 3) 0 3) 1 3) 5 3) 4 3) 0 3) 1 3) 5 3) 3 2) 5 2) 2 1) 4 3) 1 3) 0 3) 1 2) 2 0) 0 5) := sound (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (root ![1,2,3,4,0] 2) 0 5) 1 5) 5 2) 4 2) 2 3) 0 3) 1 3) 5 3) 4 3) 0 3) 1 3) 5 3) 3 2) 5 2) 2 1) 4 3) 1 3) 0 3) 1 2) 2 0) 0 5) w41214 (by decide +kernel)
def w41216 : Proof := (.fork 3 4
(G 4243 174522 2347 49186 87036 1000 500 500 1000 (-1000) (-1000) 1000 1000 1000 (-900) (-1000) 900)
(.fork 0 3
(.fork 2 3
(.fork 1 3
(.fork 3 5
(G 4583 173934 1597 50698 86181 1000 500 500 1000 (-1000) (-1000) 1000 1000 1000 (-900) (-1000) 900)
(.fork 3 4
(G 4583 173934 (-49949) 2164 86605 (-890) (-1000) 890 1000 (-1000) (-1000) 1000 1000 1000 1000 450 450)
(.fork 0 3
(.fork 2 3
(.fork 1 3
(.fork 3 5
(G 4744 173657 (-51313) 2209 85803 (-890) (-1000) 890 1000 (-1000) (-1000) 1000 1000 1000 1000 450 450)
(.fork 3 4
(G 4744 173657 (-51021) 3106 85949 (-870) (-1000) 870 1000 (-1000) (-1000) 1000 1000 1000 1000 450 450)
(.fork 0 3
(.fork 2 3
(.fork 1 3
(.fork 3 5
(G 4822 173522 (-51703) 3144 85539 (-870) (-1000) 870 1000 (-1000) (-1000) 1000 1000 1000 1000 450 450)
(G 4822 173522 (-50818) 4072 86029 (-850) (-1000) 850 1000 (-1000) (-1000) 1000 1000 1000 1000 460 460))
(G 4822 173522 (-51510) 3161 85655 (-870) (-1000) 870 1000 (-1000) (-1000) 1000 1000 1000 1000 450 450))
(G 4822 173522 (-51312) 3179 85773 (-870) (-1000) 870 1000 (-1000) (-1000) 1000 1000 1000 1000 450 450))
(G 4744 173657 (-51249) 3493 85798 (-870) (-1000) 870 1000 (-1000) (-1000) 1000 1000 1000 1000 450 450))))
(G 4744 173657 (-50924) 2242 86033 (-890) (-1000) 890 1000 (-1000) (-1000) 1000 1000 1000 1000 450 450))
(G 4744 173657 (-50524) 2279 86268 (-890) (-1000) 890 1000 (-1000) (-1000) 1000 1000 1000 1000 450 450))
(G 4583 173934 (-50396) 2919 86323 (-890) (-1000) 890 1000 (-1000) (-1000) 1000 1000 1000 1000 450 450))))
(G 4583 173934 1929 50494 86294 1000 500 500 1000 (-1000) (-1000) 1000 1000 1000 (-900) (-1000) 900))
(G 4583 173934 2278 50264 86419 1000 500 500 1000 (-1000) (-1000) 1000 1000 1000 (-900) (-1000) 900))
(G 4243 174522 1410 50646 86215 1000 500 500 1000 (-1000) (-1000) 1000 1000 1000 (-900) (-1000) 900)))
theorem k41217 : Valid (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (root ![1,2,3,4,0] 2) 0 5) 1 5) 5 2) 4 2) 2 3) 0 3) 1 3) 5 3) 4 3) 0 3) 1 3) 5 3) 3 2) 5 2) 2 1) 4 3) 1 3) 0 3) 1 2) 2 0) 5 0) := sound (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (root ![1,2,3,4,0] 2) 0 5) 1 5) 5 2) 4 2) 2 3) 0 3) 1 3) 5 3) 4 3) 0 3) 1 3) 5 3) 3 2) 5 2) 2 1) 4 3) 1 3) 0 3) 1 2) 2 0) 5 0) w41216 (by decide +kernel)
theorem k41218 : Valid (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (root ![1,2,3,4,0] 2) 0 5) 1 5) 5 2) 4 2) 2 3) 0 3) 1 3) 5 3) 4 3) 0 3) 1 3) 5 3) 3 2) 5 2) 2 1) 4 3) 1 3) 0 3) 1 2) 2 0) := glue (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (root ![1,2,3,4,0] 2) 0 5) 1 5) 5 2) 4 2) 2 3) 0 3) 1 3) 5 3) 4 3) 0 3) 1 3) 5 3) 3 2) 5 2) 2 1) 4 3) 1 3) 0 3) 1 2) 2 0) 0 5 k41215 k41217 (by decide +kernel)
theorem k41219 : Valid (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (root ![1,2,3,4,0] 2) 0 5) 1 5) 5 2) 4 2) 2 3) 0 3) 1 3) 5 3) 4 3) 0 3) 1 3) 5 3) 3 2) 5 2) 2 1) 4 3) 1 3) 0 3) 1 2) := glue (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (root ![1,2,3,4,0] 2) 0 5) 1 5) 5 2) 4 2) 2 3) 0 3) 1 3) 5 3) 4 3) 0 3) 1 3) 5 3) 3 2) 5 2) 2 1) 4 3) 1 3) 0 3) 1 2) 0 2 k41213 k41218 (by decide +kernel)
def w41220 : Proof := (.fork 3 5
(G 4900 173388 (-38231) 70999 59141 (-1000) 1000 (-1000) (-1000) 1000 (-1000) 1000 1000 1000 1000 (-1000) (-1000))
(.fork 3 4
(G 4900 173388 (-38917) 70720 59027 (-1000) 1000 (-1000) (-1000) 1000 (-1000) 1000 1000 1000 1000 (-1000) (-1000))
(.fork 2 3
(.fork 1 3
(.fork 0 3
(.fork 4 5
(.fork 3 5
(G 4900 173388 (-50156) 2410 86479 (-880) (-1000) 880 1000 (-1000) (-1000) 1000 1000 1000 1000 410 410)
(.fork 3 4
(G 4900 173388 (-49677) 1237 86780 (-890) (-1000) 890 1000 (-1000) (-1000) 1000 1000 1000 1000 450 450)
(.fork 2 3
(.fork 0 3
(.fork 1 3
(.fork 3 5
(G 4900 173388 (-50599) 2579 86215 (-870) (-1000) 870 1000 (-1000) (-1000) 1000 1000 1000 1000 450 450)
(.fork 3 4
(G 4900 173388 (-50893) 2659 86040 (-870) (-1000) 870 1000 (-1000) (-1000) 1000 1000 1000 1000 450 450)
(.fork 2 3
(.fork 0 3
(.fork 1 3
(G 4900 173388 (-51106) 3938 85864 (-850) (-1000) 850 1000 (-1000) (-1000) 1000 1000 1000 1000 450 450)
(G 4900 173388 (-51530) 2866 85653 (-870) (-1000) 870 1000 (-1000) (-1000) 1000 1000 1000 1000 450 450))
(G 4900 173388 (-51331) 2883 85772 (-870) (-1000) 870 1000 (-1000) (-1000) 1000 1000 1000 1000 450 450))
(G 4900 173388 (-51138) 2900 85886 (-870) (-1000) 870 1000 (-1000) (-1000) 1000 1000 1000 1000 450 450))))
(G 4900 173388 (-50958) 1641 86027 (-890) (-1000) 890 1000 (-1000) (-1000) 1000 1000 1000 1000 450 450))
(G 4900 173388 (-50557) 1674 86263 (-890) (-1000) 890 1000 (-1000) (-1000) 1000 1000 1000 1000 450 450))
(G 4900 173388 (-50166) 1708 86489 (-890) (-1000) 890 1000 (-1000) (-1000) 1000 1000 1000 1000 450 450))))
(.fork 3 4
(G 4900 173388 (-49552) 942 86854 (-890) (-1000) 890 1000 (-1000) (-1000) 1000 1000 1000 1000 450 450)
(.fork 3 5
(G 4900 173388 (-49833) 1193 86691 (-890) (-1000) 890 1000 (-1000) (-1000) 1000 1000 1000 1000 450 450)
(.fork 2 3
(.fork 0 3
(.fork 1 3
(.fork 3 4
(G 4900 173388 (-50820) 2489 86088 (-870) (-1000) 870 1000 (-1000) (-1000) 1000 1000 1000 1000 450 450)
(.fork 3 5
(G 4900 173388 (-50966) 2629 85997 (-870) (-1000) 870 1000 (-1000) (-1000) 1000 1000 1000 1000 450 450)
(.fork 2 3
(.fork 0 3
(.fork 1 3
(G 4900 173388 (-51087) 3904 85877 (-850) (-1000) 850 1000 (-1000) (-1000) 1000 1000 1000 1000 450 450)
(G 4900 173388 (-51602) 2834 85611 (-870) (-1000) 870 1000 (-1000) (-1000) 1000 1000 1000 1000 450 450))
(G 4900 173388 (-51403) 2851 85730 (-870) (-1000) 870 1000 (-1000) (-1000) 1000 1000 1000 1000 450 450))
(G 4900 173388 (-51211) 2868 85844 (-870) (-1000) 870 1000 (-1000) (-1000) 1000 1000 1000 1000 450 450))))
(G 4900 173388 (-51108) 1592 85939 (-890) (-1000) 890 1000 (-1000) (-1000) 1000 1000 1000 1000 450 450))
(G 4900 173388 (-50709) 1624 86174 (-890) (-1000) 890 1000 (-1000) (-1000) 1000 1000 1000 1000 450 450))
(G 4900 173388 (-50321) 1658 86401 (-890) (-1000) 890 1000 (-1000) (-1000) 1000 1000 1000 1000 450 450)))))
(G 4900 173388 2806 50072 86515 1000 500 500 1000 (-1000) (-1000) 1000 1000 1000 (-900) (-1000) 900))
(G 4900 173388 (-39180) 71347 58090 (-1000) (-1000) 1000 (-1000) (-1000) 1000 1000 1000 1000 1000 (-1000) (-1000)))
(G 4900 173388 (-38023) 71984 58073 1000 1000 1000 1000 1000 1000 (-1000) (-1000) 1000 1000 (-1000) (-1000)))))
theorem k41221 : Valid (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (root ![1,2,3,4,0] 2) 0 5) 1 5) 5 2) 4 2) 2 3) 0 3) 1 3) 5 3) 4 3) 0 3) 1 3) 5 3) 3 2) 5 2) 2 1) 4 3) 1 3) 0 3) 2 1) 1 5) 0 5) := sound (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (root ![1,2,3,4,0] 2) 0 5) 1 5) 5 2) 4 2) 2 3) 0 3) 1 3) 5 3) 4 3) 0 3) 1 3) 5 3) 3 2) 5 2) 2 1) 4 3) 1 3) 0 3) 2 1) 1 5) 0 5) w41220 (by decide +kernel)
def w41222 : Proof := (.fork 3 4
(G 4243 174522 2328 49188 87035 1000 500 500 1000 (-1000) (-1000) 1000 1000 1000 (-900) (-1000) 900)
(.fork 0 3
(.fork 2 3
(.fork 3 5
(G 4583 173934 1924 50475 86305 1000 500 500 1000 (-1000) (-1000) 1000 1000 1000 (-900) (-1000) 900)
(.fork 1 3
(.fork 3 4
(G 4583 173934 (-49947) 2165 86606 (-890) (-1000) 890 1000 (-1000) (-1000) 1000 1000 1000 1000 450 450)
(.fork 0 3
(.fork 2 3
(.fork 3 5
(G 4744 173657 (-50915) 2245 86039 (-890) (-1000) 890 1000 (-1000) (-1000) 1000 1000 1000 1000 450 450)
(.fork 1 3
(.fork 3 4
(G 4744 173657 (-51020) 3107 85949 (-870) (-1000) 870 1000 (-1000) (-1000) 1000 1000 1000 1000 450 450)
(.fork 0 3
(.fork 2 3
(.fork 3 5
(G 4822 173522 (-51506) 3162 85657 (-870) (-1000) 870 1000 (-1000) (-1000) 1000 1000 1000 1000 450 450)
(.fork 1 3
(G 4822 173522 (-50818) 4072 86029 (-850) (-1000) 850 1000 (-1000) (-1000) 1000 1000 1000 1000 460 460)
(G 4822 173522 (-51704) 3145 85538 (-870) (-1000) 870 1000 (-1000) (-1000) 1000 1000 1000 1000 450 450)))
(G 4822 173522 (-51312) 3180 85773 (-870) (-1000) 870 1000 (-1000) (-1000) 1000 1000 1000 1000 450 450))
(G 4744 173657 (-51248) 3494 85799 (-870) (-1000) 870 1000 (-1000) (-1000) 1000 1000 1000 1000 450 450)))
(G 4744 173657 (-51316) 2210 85801 (-890) (-1000) 890 1000 (-1000) (-1000) 1000 1000 1000 1000 450 450)))
(G 4744 173657 (-50524) 2281 86268 (-890) (-1000) 890 1000 (-1000) (-1000) 1000 1000 1000 1000 450 450))
(G 4583 173934 (-50394) 2921 86325 (-890) (-1000) 890 1000 (-1000) (-1000) 1000 1000 1000 1000 450 450)))
(G 4583 173934 1571 50714 86172 1000 500 500 1000 (-1000) (-1000) 1000 1000 1000 (-900) (-1000) 900)))
(G 4583 173934 2250 50274 86414 1000 500 500 1000 (-1000) (-1000) 1000 1000 1000 (-900) (-1000) 900))
(G 4243 174522 1390 50649 86214 1000 500 500 1000 (-1000) (-1000) 1000 1000 1000 (-900) (-1000) 900)))
theorem k41223 : Valid (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (root ![1,2,3,4,0] 2) 0 5) 1 5) 5 2) 4 2) 2 3) 0 3) 1 3) 5 3) 4 3) 0 3) 1 3) 5 3) 3 2) 5 2) 2 1) 4 3) 1 3) 0 3) 2 1) 1 5) 5 0) := sound (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (root ![1,2,3,4,0] 2) 0 5) 1 5) 5 2) 4 2) 2 3) 0 3) 1 3) 5 3) 4 3) 0 3) 1 3) 5 3) 3 2) 5 2) 2 1) 4 3) 1 3) 0 3) 2 1) 1 5) 5 0) w41222 (by decide +kernel)
theorem k41224 : Valid (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (root ![1,2,3,4,0] 2) 0 5) 1 5) 5 2) 4 2) 2 3) 0 3) 1 3) 5 3) 4 3) 0 3) 1 3) 5 3) 3 2) 5 2) 2 1) 4 3) 1 3) 0 3) 2 1) 1 5) := glue (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (root ![1,2,3,4,0] 2) 0 5) 1 5) 5 2) 4 2) 2 3) 0 3) 1 3) 5 3) 4 3) 0 3) 1 3) 5 3) 3 2) 5 2) 2 1) 4 3) 1 3) 0 3) 2 1) 1 5) 0 5 k41221 k41223 (by decide +kernel)
def w41225 : Proof := (.fork 1 4
(.fork 3 4
(G 4243 174522 1947 48963 87171 1000 500 500 1000 (-1000) (-1000) 1000 1000 1000 (-900) (-1000) 900)
(.fork 0 3
(.fork 1 3
(.fork 2 3
(.fork 3 5
(G 4583 173934 1384 50600 86242 1000 500 500 1000 (-1000) (-1000) 1000 1000 1000 (-900) (-1000) 900)
(.fork 3 4
(G 4583 173934 (-50105) 2109 86516 (-890) (-1000) 890 1000 (-1000) (-1000) 1000 1000 1000 1000 450 450)
(.fork 0 3
(.fork 1 3
(.fork 2 3
(.fork 3 5
(G 4744 173657 (-51392) 2182 85756 (-890) (-1000) 890 1000 (-1000) (-1000) 1000 1000 1000 1000 450 450)
(.fork 3 4
(G 4744 173657 (-51095) 3074 85906 (-870) (-1000) 870 1000 (-1000) (-1000) 1000 1000 1000 1000 450 450)
(.fork 0 3
(.fork 1 3
(.fork 2 3
(.fork 3 5
(G 4822 173522 (-51741) 3128 85517 (-870) (-1000) 870 1000 (-1000) (-1000) 1000 1000 1000 1000 450 450)
(G 4822 173522 (-50855) 4052 86008 (-850) (-1000) 850 1000 (-1000) (-1000) 1000 1000 1000 1000 460 460))
(G 4822 173522 (-51547) 3145 85633 (-870) (-1000) 870 1000 (-1000) (-1000) 1000 1000 1000 1000 450 450))
(G 4822 173522 (-51421) 3129 85710 (-870) (-1000) 870 1000 (-1000) (-1000) 1000 1000 1000 1000 450 450))
(G 4744 173657 (-51322) 3458 85756 (-870) (-1000) 870 1000 (-1000) (-1000) 1000 1000 1000 1000 450 450))))
(G 4744 173657 (-51001) 2215 85988 (-890) (-1000) 890 1000 (-1000) (-1000) 1000 1000 1000 1000 450 450))
(G 4744 173657 (-50752) 2195 86136 (-890) (-1000) 890 1000 (-1000) (-1000) 1000 1000 1000 1000 450 450))
(G 4583 173934 (-50550) 2854 86235 (-890) (-1000) 890 1000 (-1000) (-1000) 1000 1000 1000 1000 450 450))))
(G 4583 173934 1722 50389 86360 1000 500 500 1000 (-1000) (-1000) 1000 1000 1000 (-900) (-1000) 900))
(G 4583 173934 1688 49921 86631 1000 500 500 1000 (-1000) (-1000) 1000 1000 1000 (-900) (-1000) 900))
(G 4243 174522 1023 50415 86356 1000 500 500 1000 (-1000) (-1000) 1000 1000 1000 (-900) (-1000) 900)))
(.fork 1 3
(.fork 0 3
(.fork 2 3
(.fork 3 5
(G 4583 173934 785 85448 51942 1000 500 500 1000 (-1000) (-1000) (-900) 900 (-1000) 1000 1000 1000)
(.fork 3 4
(G 4583 173934 (-49332) 3429 86917 (-890) (-1000) 890 1000 (-1000) (-1000) 1000 1000 1000 1000 450 450)
(.fork 1 3
(.fork 0 3
(.fork 3 4
(G 4744 173657 (-50842) 2702 86068 (-890) (-1000) 890 1000 (-1000) (-1000) 1000 1000 1000 1000 450 450)
(.fork 2 3
(.fork 3 5
(G 4744 173657 (-51489) 2692 85684 (-890) (-1000) 890 1000 (-1000) (-1000) 1000 1000 1000 1000 450 450)
(.fork 1 3
(.fork 0 3
(.fork 3 4
(G 4822 173522 (-51468) 3387 85672 (-870) (-1000) 870 1000 (-1000) (-1000) 1000 1000 1000 1000 450 450)
(.fork 2 3
(.fork 3 5
(G 4822 173522 (-51789) 3387 85477 (-870) (-1000) 870 1000 (-1000) (-1000) 1000 1000 1000 1000 450 450)
(G 4822 173522 (-50899) 4322 85968 (-850) (-1000) 850 1000 (-1000) (-1000) 1000 1000 1000 1000 460 460))
(G 4822 173522 (-51595) 3404 85594 (-870) (-1000) 870 1000 (-1000) (-1000) 1000 1000 1000 1000 450 450)))
(G 4744 173657 (-51368) 3719 85717 (-870) (-1000) 870 1000 (-1000) (-1000) 1000 1000 1000 1000 450 450))
(G 4744 173657 (-51231) 3851 85794 (-870) (-1000) 870 1000 (-1000) (-1000) 1000 1000 1000 1000 450 450)))
(G 4744 173657 (-51095) 2728 85918 (-890) (-1000) 890 1000 (-1000) (-1000) 1000 1000 1000 1000 450 450)))
(G 4583 173934 (-50637) 3371 86166 (-890) (-1000) 890 1000 (-1000) (-1000) 1000 1000 1000 1000 450 450))
(G 4583 173934 (-50354) 3644 86320 (-890) (-1000) 890 1000 (-1000) (-1000) 1000 1000 1000 1000 450 450))))
(G 4583 173934 1156 85602 51681 1000 500 500 1000 (-1000) (-1000) (-900) 900 (-1000) 1000 1000 1000))
(G 4243 174522 297 85368 52080 1000 500 500 1000 (-1000) (-1000) (-900) 900 (-1000) 1000 1000 1000))
(G 4243 174522 199 85370 52076 1000 500 500 1000 (-1000) (-1000) (-900) 900 (-1000) 1000 1000 1000)))
theorem k41226 : Valid (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (root ![1,2,3,4,0] 2) 0 5) 1 5) 5 2) 4 2) 2 3) 0 3) 1 3) 5 3) 4 3) 0 3) 1 3) 5 3) 3 2) 5 2) 2 1) 4 3) 1 3) 0 3) 2 1) 5 1) := sound (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (root ![1,2,3,4,0] 2) 0 5) 1 5) 5 2) 4 2) 2 3) 0 3) 1 3) 5 3) 4 3) 0 3) 1 3) 5 3) 3 2) 5 2) 2 1) 4 3) 1 3) 0 3) 2 1) 5 1) w41225 (by decide +kernel)
theorem k41227 : Valid (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (root ![1,2,3,4,0] 2) 0 5) 1 5) 5 2) 4 2) 2 3) 0 3) 1 3) 5 3) 4 3) 0 3) 1 3) 5 3) 3 2) 5 2) 2 1) 4 3) 1 3) 0 3) 2 1) := glue (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (root ![1,2,3,4,0] 2) 0 5) 1 5) 5 2) 4 2) 2 3) 0 3) 1 3) 5 3) 4 3) 0 3) 1 3) 5 3) 3 2) 5 2) 2 1) 4 3) 1 3) 0 3) 2 1) 1 5 k41224 k41226 (by decide +kernel)
theorem k41228 : Valid (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (root ![1,2,3,4,0] 2) 0 5) 1 5) 5 2) 4 2) 2 3) 0 3) 1 3) 5 3) 4 3) 0 3) 1 3) 5 3) 3 2) 5 2) 2 1) 4 3) 1 3) 0 3) := glue (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (root ![1,2,3,4,0] 2) 0 5) 1 5) 5 2) 4 2) 2 3) 0 3) 1 3) 5 3) 4 3) 0 3) 1 3) 5 3) 3 2) 5 2) 2 1) 4 3) 1 3) 0 3) 1 2 k41219 k41227 (by decide +kernel)
def w41229 : Proof := (G 3464 175871 (-50707) 249 86190 (-1000) (-1000) 1000 1000 (-1000) (-1000) 1000 1000 1000 1000 400 400)
theorem k41230 : Valid (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (root ![1,2,3,4,0] 2) 0 5) 1 5) 5 2) 4 2) 2 3) 0 3) 1 3) 5 3) 4 3) 0 3) 1 3) 5 3) 3 2) 5 2) 2 1) 4 3) 1 3) 3 0) := sound (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (root ![1,2,3,4,0] 2) 0 5) 1 5) 5 2) 4 2) 2 3) 0 3) 1 3) 5 3) 4 3) 0 3) 1 3) 5 3) 3 2) 5 2) 2 1) 4 3) 1 3) 3 0) w41229 (by decide +kernel)
theorem k41231 : Valid (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (root ![1,2,3,4,0] 2) 0 5) 1 5) 5 2) 4 2) 2 3) 0 3) 1 3) 5 3) 4 3) 0 3) 1 3) 5 3) 3 2) 5 2) 2 1) 4 3) 1 3) := glue (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (root ![1,2,3,4,0] 2) 0 5) 1 5) 5 2) 4 2) 2 3) 0 3) 1 3) 5 3) 4 3) 0 3) 1 3) 5 3) 3 2) 5 2) 2 1) 4 3) 1 3) 0 3 k41228 k41230 (by decide +kernel)
def w41232 : Proof := (G 3464 175871 (-41265) 71228 56778 (-1000) (-1000) 1000 (-1000) (-1000) 1000 1000 1000 1000 1000 (-1000) (-1000))
theorem k41233 : Valid (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (root ![1,2,3,4,0] 2) 0 5) 1 5) 5 2) 4 2) 2 3) 0 3) 1 3) 5 3) 4 3) 0 3) 1 3) 5 3) 3 2) 5 2) 2 1) 4 3) 3 1) := sound (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (root ![1,2,3,4,0] 2) 0 5) 1 5) 5 2) 4 2) 2 3) 0 3) 1 3) 5 3) 4 3) 0 3) 1 3) 5 3) 3 2) 5 2) 2 1) 4 3) 3 1) w41232 (by decide +kernel)
theorem k41234 : Valid (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (root ![1,2,3,4,0] 2) 0 5) 1 5) 5 2) 4 2) 2 3) 0 3) 1 3) 5 3) 4 3) 0 3) 1 3) 5 3) 3 2) 5 2) 2 1) 4 3) := glue (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (root ![1,2,3,4,0] 2) 0 5) 1 5) 5 2) 4 2) 2 3) 0 3) 1 3) 5 3) 4 3) 0 3) 1 3) 5 3) 3 2) 5 2) 2 1) 4 3) 1 3 k41231 k41233 (by decide +kernel)
theorem k41235 : Valid (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (root ![1,2,3,4,0] 2) 0 5) 1 5) 5 2) 4 2) 2 3) 0 3) 1 3) 5 3) 4 3) 0 3) 1 3) 5 3) 3 2) 5 2) 2 1) := glue (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (root ![1,2,3,4,0] 2) 0 5) 1 5) 5 2) 4 2) 2 3) 0 3) 1 3) 5 3) 4 3) 0 3) 1 3) 5 3) 3 2) 5 2) 2 1) 3 4 k41202 k41234 (by decide +kernel)
theorem k41236 : Valid (split (split (split (split (split (split (split (split (split (split (split (split (split (split (root ![1,2,3,4,0] 2) 0 5) 1 5) 5 2) 4 2) 2 3) 0 3) 1 3) 5 3) 4 3) 0 3) 1 3) 5 3) 3 2) 5 2) := glue (split (split (split (split (split (split (split (split (split (split (split (split (split (split (root ![1,2,3,4,0] 2) 0 5) 1 5) 5 2) 4 2) 2 3) 0 3) 1 3) 5 3) 4 3) 0 3) 1 3) 5 3) 3 2) 5 2) 1 2 k41200 k41235 (by decide +kernel)
theorem k41237 : Valid (split (split (split (split (split (split (split (split (split (split (split (split (split (root ![1,2,3,4,0] 2) 0 5) 1 5) 5 2) 4 2) 2 3) 0 3) 1 3) 5 3) 4 3) 0 3) 1 3) 5 3) 3 2) := glue (split (split (split (split (split (split (split (split (split (split (split (split (split (root ![1,2,3,4,0] 2) 0 5) 1 5) 5 2) 4 2) 2 3) 0 3) 1 3) 5 3) 4 3) 0 3) 1 3) 5 3) 3 2) 2 5 k41036 k41236 (by decide +kernel)
theorem k41238 : Valid (split (split (split (split (split (split (split (split (split (split (split (split (root ![1,2,3,4,0] 2) 0 5) 1 5) 5 2) 4 2) 2 3) 0 3) 1 3) 5 3) 4 3) 0 3) 1 3) 5 3) := glue (split (split (split (split (split (split (split (split (split (split (split (split (root ![1,2,3,4,0] 2) 0 5) 1 5) 5 2) 4 2) 2 3) 0 3) 1 3) 5 3) 4 3) 0 3) 1 3) 5 3) 2 3 k41010 k41237 (by decide +kernel)
theorem k41239 : Valid (split (split (split (split (split (split (split (split (split (split (split (root ![1,2,3,4,0] 2) 0 5) 1 5) 5 2) 4 2) 2 3) 0 3) 1 3) 5 3) 4 3) 0 3) 1 3) := glue (split (split (split (split (split (split (split (split (split (split (split (root ![1,2,3,4,0] 2) 0 5) 1 5) 5 2) 4 2) 2 3) 0 3) 1 3) 5 3) 4 3) 0 3) 1 3) 3 5 k40954 k41238 (by decide +kernel)
def w41240 : Proof := (G 3464 175871 (-40430) 70814 57886 (-1000) 1000 (-1000) (-1000) 1000 (-1000) 1000 1000 1000 1000 (-1000) (-1000))
theorem k41241 : Valid (split (split (split (split (split (split (split (split (split (split (split (root ![1,2,3,4,0] 2) 0 5) 1 5) 5 2) 4 2) 2 3) 0 3) 1 3) 5 3) 4 3) 0 3) 3 1) := sound (split (split (split (split (split (split (split (split (split (split (split (root ![1,2,3,4,0] 2) 0 5) 1 5) 5 2) 4 2) 2 3) 0 3) 1 3) 5 3) 4 3) 0 3) 3 1) w41240 (by decide +kernel)
theorem k41242 : Valid (split (split (split (split (split (split (split (split (split (split (root ![1,2,3,4,0] 2) 0 5) 1 5) 5 2) 4 2) 2 3) 0 3) 1 3) 5 3) 4 3) 0 3) := glue (split (split (split (split (split (split (split (split (split (split (root ![1,2,3,4,0] 2) 0 5) 1 5) 5 2) 4 2) 2 3) 0 3) 1 3) 5 3) 4 3) 0 3) 1 3 k41239 k41241 (by decide +kernel)
def w41243 : Proof := (G 3464 175871 (-39772) 71038 58067 (-1000) 1000 (-1000) (-1000) 1000 (-1000) 1000 1000 1000 1000 (-1000) (-1000))
theorem k41244 : Valid (split (split (split (split (split (split (split (split (split (split (root ![1,2,3,4,0] 2) 0 5) 1 5) 5 2) 4 2) 2 3) 0 3) 1 3) 5 3) 4 3) 3 0) := sound (split (split (split (split (split (split (split (split (split (split (root ![1,2,3,4,0] 2) 0 5) 1 5) 5 2) 4 2) 2 3) 0 3) 1 3) 5 3) 4 3) 3 0) w41243 (by decide +kernel)
theorem k41245 : Valid (split (split (split (split (split (split (split (split (split (root ![1,2,3,4,0] 2) 0 5) 1 5) 5 2) 4 2) 2 3) 0 3) 1 3) 5 3) 4 3) := glue (split (split (split (split (split (split (split (split (split (root ![1,2,3,4,0] 2) 0 5) 1 5) 5 2) 4 2) 2 3) 0 3) 1 3) 5 3) 4 3) 0 3 k41242 k41244 (by decide +kernel)
theorem k41246 : Valid (split (split (split (split (split (split (split (split (root ![1,2,3,4,0] 2) 0 5) 1 5) 5 2) 4 2) 2 3) 0 3) 1 3) 5 3) := glue (split (split (split (split (split (split (split (split (root ![1,2,3,4,0] 2) 0 5) 1 5) 5 2) 4 2) 2 3) 0 3) 1 3) 5 3) 3 4 k40952 k41245 (by decide +kernel)
theorem k41247 : Valid (split (split (split (split (split (split (split (root ![1,2,3,4,0] 2) 0 5) 1 5) 5 2) 4 2) 2 3) 0 3) 1 3) := glue (split (split (split (split (split (split (split (root ![1,2,3,4,0] 2) 0 5) 1 5) 5 2) 4 2) 2 3) 0 3) 1 3) 3 5 k40950 k41246 (by decide +kernel)
def w41248 : Proof := (G 4900 173388 (-17149) 69411 69915 (-1000) (-1000) 1000 (-1000) (-1000) 1000 1000 1000 1000 1000 (-1000) (-1000))
theorem k41249 : Valid (split (split (split (split (split (split (split (root ![1,2,3,4,0] 2) 0 5) 1 5) 5 2) 4 2) 2 3) 0 3) 3 1) := sound (split (split (split (split (split (split (split (root ![1,2,3,4,0] 2) 0 5) 1 5) 5 2) 4 2) 2 3) 0 3) 3 1) w41248 (by decide +kernel)
theorem k41250 : Valid (split (split (split (split (split (split (root ![1,2,3,4,0] 2) 0 5) 1 5) 5 2) 4 2) 2 3) 0 3) := glue (split (split (split (split (split (split (root ![1,2,3,4,0] 2) 0 5) 1 5) 5 2) 4 2) 2 3) 0 3) 1 3 k41247 k41249 (by decide +kernel)
def w41251 : Proof := (G 4900 173388 (-17386) 71280 67948 (-1000) (-1000) 1000 (-1000) (-1000) 1000 1000 1000 1000 1000 (-1000) (-1000))
theorem k41252 : Valid (split (split (split (split (split (split (root ![1,2,3,4,0] 2) 0 5) 1 5) 5 2) 4 2) 2 3) 3 0) := sound (split (split (split (split (split (split (root ![1,2,3,4,0] 2) 0 5) 1 5) 5 2) 4 2) 2 3) 3 0) w41251 (by decide +kernel)
theorem k41253 : Valid (split (split (split (split (split (root ![1,2,3,4,0] 2) 0 5) 1 5) 5 2) 4 2) 2 3) := glue (split (split (split (split (split (root ![1,2,3,4,0] 2) 0 5) 1 5) 5 2) 4 2) 2 3) 0 3 k41250 k41252 (by decide +kernel)
def w41254 : Proof := (.fork 2 5
(G 6929 169909 (-13822) 71651 68375 (-1000) (-1000) 1000 (-1000) (-1000) 1000 1000 1000 1000 1000 (-1000) (-1000))
(.fork 1 2
(.fork 0 2
(.fork 2 4
(G 6929 169909 (-14982) 70529 69291 (-1000) (-1000) 1000 (-1000) (-1000) 1000 1000 1000 1000 1000 (-1000) (-1000))
(.fork 2 3
(G 6929 169909 (-13134) 71394 68778 (-1000) 1000 (-1000) (-1000) 1000 (-1000) 1000 1000 1000 1000 (-1000) (-1000))
(G 8487 167262 (-5570) 75007 65901 (-800) 800 (-1000) (-800) 1000 (-800) 1000 1000 1000 1000 (-1000) (-1000))))
(G 6929 169909 (-13927) 71600 68407 (-1000) (-1000) 1000 (-1000) (-1000) 1000 1000 1000 1000 1000 (-1000) (-1000)))
(G 6929 169909 (-13822) 71668 68357 (-1000) (-1000) 1000 (-1000) (-1000) 1000 1000 1000 1000 1000 (-1000) (-1000))))
theorem k41255 : Valid (split (split (split (split (split (root ![1,2,3,4,0] 2) 0 5) 1 5) 5 2) 4 2) 3 2) := sound (split (split (split (split (split (root ![1,2,3,4,0] 2) 0 5) 1 5) 5 2) 4 2) 3 2) w41254 (by decide +kernel)
theorem k41256 : Valid (split (split (split (split (root ![1,2,3,4,0] 2) 0 5) 1 5) 5 2) 4 2) := glue (split (split (split (split (root ![1,2,3,4,0] 2) 0 5) 1 5) 5 2) 4 2) 2 3 k41253 k41255 (by decide +kernel)
theorem k41257 : Valid (split (split (split (root ![1,2,3,4,0] 2) 0 5) 1 5) 5 2) := glue (split (split (split (root ![1,2,3,4,0] 2) 0 5) 1 5) 5 2) 2 4 k40948 k41256 (by decide +kernel)
theorem k41258 : Valid (split (split (root ![1,2,3,4,0] 2) 0 5) 1 5) := glue (split (split (root ![1,2,3,4,0] 2) 0 5) 1 5) 2 5 k40916 k41257 (by decide +kernel)
end Tetra.Far.Fast
