import KernelTree
namespace Tetra.Far.Fast
set_option maxHeartbeats 5000000
set_option maxRecDepth 8192
-- 903 terminal cells.
def w8292 : Proof := (G 3464 175871 (-38895) 58671 71028 (-1000) 1000 (-1000) (-1000) 1000 (-1000) 1000 (-1000) (-1000) (-1000) (-1000) 1000)
theorem k8293 : Valid (split (split (split (split (split (split (split (split (split (split (split (split (split (split (root ![0,1,4,3,2] 2) 5 0) 0 4) 4 1) 1 3) 2 3) 5 3) 0 3) 4 3) 1 3) 5 3) 3 2) 2 5) 0 3) 3 4) := sound (split (split (split (split (split (split (split (split (split (split (split (split (split (split (root ![0,1,4,3,2] 2) 5 0) 0 4) 4 1) 1 3) 2 3) 5 3) 0 3) 4 3) 1 3) 5 3) 3 2) 2 5) 0 3) 3 4) w8292 (by decide +kernel)
def w8294 : Proof := (G 3464 175871 (-53429) 7149 84228 (-1000) (-1000) 1000 1000 (-1000) (-1000) 1000 1000 1000 1000 300 300)
theorem k8295 : Valid (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (root ![0,1,4,3,2] 2) 5 0) 0 4) 4 1) 1 3) 2 3) 5 3) 0 3) 4 3) 1 3) 5 3) 3 2) 2 5) 0 3) 4 3) 2 5) 1 5) 3 5) := sound (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (root ![0,1,4,3,2] 2) 5 0) 0 4) 4 1) 1 3) 2 3) 5 3) 0 3) 4 3) 1 3) 5 3) 3 2) 2 5) 0 3) 4 3) 2 5) 1 5) 3 5) w8294 (by decide +kernel)
def w8296 : Proof := (.fork 3 4
(.fork 4 5
(G 4243 174522 (-49656) 86412 8197 (-900) (-1000) 900 1000 (-1000) (-1000) (-400) 400 (-1000) (-1000) 1000 (-1000))
(G 4243 174522 (-38170) 59180 70998 (-1000) 1000 (-1000) (-1000) 1000 (-1000) 1000 (-1000) (-1000) (-1000) (-1000) 1000))
(.fork 2 3
(.fork 3 5
(G 4243 174522 (-51756) 6683 85303 (-920) (-1000) 920 1000 (-1000) (-1000) 1000 1000 1000 1000 370 370)
(.fork 1 3
(.fork 0 3
(.fork 3 4
(G 4583 173934 452 86146 50780 1000 500 500 1000 (-1000) (-1000) (-900) 900 (-1000) 1000 1000 1000)
(.fork 2 3
(.fork 3 5
(G 4583 173934 (-49941) 86525 4400 (-870) 870 (-1000) 1000 (-1000) (-1000) 1000 450 450 1000 1000 1000)
(.fork 1 3
(.fork 0 3
(.fork 3 4
(G 4744 173657 (-50967) 85972 3355 (-870) 870 (-1000) 1000 (-1000) (-1000) 1000 450 450 1000 1000 1000)
(.fork 2 3
(.fork 3 5
(G 4744 173657 (-51469) 4277 85631 (-870) (-1000) 870 1000 (-1000) (-1000) 1000 1000 1000 1000 450 450)
(.fork 1 3
(.fork 0 3
(.fork 3 4
(G 4822 173522 (-50877) 86050 2656 (-870) 870 (-1000) 1000 (-1000) (-1000) 1000 480 480 1000 1000 1000)
(.fork 2 3
(G 4822 173522 (-50655) 86124 4087 (-850) 850 (-1000) 1000 (-1000) (-1000) 1000 470 470 1000 1000 1000)
(G 4822 173522 (-50931) 86012 2838 (-870) 870 (-1000) 1000 (-1000) (-1000) 1000 480 480 1000 1000 1000)))
(G 4822 173522 (-51707) 3972 85502 (-870) (-1000) 870 1000 (-1000) (-1000) 1000 1000 1000 1000 450 450))
(G 4744 173657 (-51606) 4139 85555 (-870) (-1000) 870 1000 (-1000) (-1000) 1000 1000 1000 1000 450 450)))
(G 4744 173657 (-51064) 4313 85871 (-870) (-1000) 870 1000 (-1000) (-1000) 1000 1000 1000 1000 450 450)))
(G 4744 173657 (-50474) 86257 3481 (-870) 870 (-1000) 1000 (-1000) (-1000) 1000 450 450 1000 1000 1000))
(G 4583 173934 (-50232) 86370 4118 (-870) 870 (-1000) 1000 (-1000) (-1000) 1000 450 450 1000 1000 1000)))
(G 4583 173934 136 85765 51422 1000 500 500 1000 (-1000) (-1000) (-900) 900 (-1000) 1000 1000 1000)))
(G 4583 173934 602 86384 50373 1000 500 500 1000 (-1000) (-1000) (-900) 900 (-1000) 1000 1000 1000))
(G 4243 174522 (-52273) 6208 85023 (-920) (-1000) 920 1000 (-1000) (-1000) 1000 1000 1000 1000 370 370)))
(G 4243 174522 (-50510) 85925 8104 (-900) (-1000) 900 1000 (-1000) (-1000) (-400) 400 (-1000) (-1000) 1000 (-1000))))
theorem k8297 : Valid (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (root ![0,1,4,3,2] 2) 5 0) 0 4) 4 1) 1 3) 2 3) 5 3) 0 3) 4 3) 1 3) 5 3) 3 2) 2 5) 0 3) 4 3) 2 5) 1 5) 5 3) 0 5) := sound (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (root ![0,1,4,3,2] 2) 5 0) 0 4) 4 1) 1 3) 2 3) 5 3) 0 3) 4 3) 1 3) 5 3) 3 2) 2 5) 0 3) 4 3) 2 5) 1 5) 5 3) 0 5) w8296 (by decide +kernel)
def w8298 : Proof := (.fork 0 3
(.fork 3 4
(G 4243 174522 (-38201) 59164 70995 (-1000) 1000 (-1000) (-1000) 1000 (-1000) 1000 (-1000) (-1000) (-1000) (-1000) 1000)
(.fork 2 3
(.fork 1 3
(.fork 3 5
(G 4583 173934 1164 86463 50228 1000 500 500 1000 (-1000) (-1000) (-900) 900 (-1000) 1000 1000 1000)
(.fork 0 3
(.fork 3 4
(G 4583 173934 806 86379 50378 1000 500 500 1000 (-1000) (-1000) (-900) 900 (-1000) 1000 1000 1000)
(.fork 2 3
(.fork 1 3
(.fork 3 5
(G 4744 173657 (-50385) 86328 2963 (-870) 870 (-1000) 1000 (-1000) (-1000) 1000 450 450 1000 1000 1000)
(.fork 0 3
(.fork 3 4
(G 4744 173657 (-51065) 85927 2969 (-870) 870 (-1000) 1000 (-1000) (-1000) 1000 450 450 1000 1000 1000)
(.fork 2 3
(.fork 1 3
(.fork 3 5
(G 4822 173522 (-51635) 4008 85544 (-870) (-1000) 870 1000 (-1000) (-1000) 1000 1000 1000 1000 450 450)
(.fork 0 3
(.fork 3 4
(G 4822 173522 (-50925) 86027 2453 (-870) 870 (-1000) 1000 (-1000) (-1000) 1000 480 480 1000 1000 1000)
(.fork 2 3
(G 4822 173522 (-50706) 86104 3881 (-850) 850 (-1000) 1000 (-1000) (-1000) 1000 470 470 1000 1000 1000)
(G 4822 173522 (-50979) 85989 2634 (-870) 870 (-1000) 1000 (-1000) (-1000) 1000 480 480 1000 1000 1000)))
(G 4822 173522 (-50823) 86089 2382 (-870) 870 (-1000) 1000 (-1000) (-1000) 1000 480 480 1000 1000 1000)))
(G 4744 173657 (-51534) 4176 85597 (-870) (-1000) 870 1000 (-1000) (-1000) 1000 1000 1000 1000 450 450))
(G 4744 173657 (-51136) 4218 85833 (-870) (-1000) 870 1000 (-1000) (-1000) 1000 1000 1000 1000 450 450)))
(G 4744 173657 (-50869) 86048 2838 (-870) 870 (-1000) 1000 (-1000) (-1000) 1000 450 450 1000 1000 1000)))
(G 4583 173934 (-50146) 86443 3591 (-870) 870 (-1000) 1000 (-1000) (-1000) 1000 450 450 1000 1000 1000))
(G 4583 173934 493 86006 51017 1000 500 500 1000 (-1000) (-1000) (-900) 900 (-1000) 1000 1000 1000)))
(G 4583 173934 1061 86583 50022 1000 500 500 1000 (-1000) (-1000) (-900) 900 (-1000) 1000 1000 1000)))
(G 4243 174522 (-51785) 85316 6292 (-900) (-1000) 900 1000 (-1000) (-1000) (-400) 400 (-1000) (-1000) 1000 (-1000)))
(G 4243 174522 (-49875) 86409 6774 (-900) (-1000) 900 1000 (-1000) (-1000) (-400) 400 (-1000) (-1000) 1000 (-1000))))
(G 4243 174522 (-37709) 59633 70866 (-1000) 1000 (-1000) (-1000) 1000 (-1000) 1000 (-1000) (-1000) (-1000) (-1000) 1000))
theorem k8299 : Valid (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (root ![0,1,4,3,2] 2) 5 0) 0 4) 4 1) 1 3) 2 3) 5 3) 0 3) 4 3) 1 3) 5 3) 3 2) 2 5) 0 3) 4 3) 2 5) 1 5) 5 3) 5 0) := sound (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (root ![0,1,4,3,2] 2) 5 0) 0 4) 4 1) 1 3) 2 3) 5 3) 0 3) 4 3) 1 3) 5 3) 3 2) 2 5) 0 3) 4 3) 2 5) 1 5) 5 3) 5 0) w8298 (by decide +kernel)
theorem k8300 : Valid (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (root ![0,1,4,3,2] 2) 5 0) 0 4) 4 1) 1 3) 2 3) 5 3) 0 3) 4 3) 1 3) 5 3) 3 2) 2 5) 0 3) 4 3) 2 5) 1 5) 5 3) := glue (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (root ![0,1,4,3,2] 2) 5 0) 0 4) 4 1) 1 3) 2 3) 5 3) 0 3) 4 3) 1 3) 5 3) 3 2) 2 5) 0 3) 4 3) 2 5) 1 5) 5 3) 0 5 k8297 k8299 (by decide +kernel)
theorem k8301 : Valid (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (root ![0,1,4,3,2] 2) 5 0) 0 4) 4 1) 1 3) 2 3) 5 3) 0 3) 4 3) 1 3) 5 3) 3 2) 2 5) 0 3) 4 3) 2 5) 1 5) := glue (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (root ![0,1,4,3,2] 2) 5 0) 0 4) 4 1) 1 3) 2 3) 5 3) 0 3) 4 3) 1 3) 5 3) 3 2) 2 5) 0 3) 4 3) 2 5) 1 5) 3 5 k8295 k8300 (by decide +kernel)
def w8302 : Proof := (G 4243 174522 (-38660) 58723 71112 (-1000) 1000 (-1000) (-1000) 1000 (-1000) 1000 (-1000) (-1000) (-1000) (-1000) 1000)
theorem k8303 : Valid (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (root ![0,1,4,3,2] 2) 5 0) 0 4) 4 1) 1 3) 2 3) 5 3) 0 3) 4 3) 1 3) 5 3) 3 2) 2 5) 0 3) 4 3) 2 5) 5 1) 0 3) 3 4) := sound (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (root ![0,1,4,3,2] 2) 5 0) 0 4) 4 1) 1 3) 2 3) 5 3) 0 3) 4 3) 1 3) 5 3) 3 2) 2 5) 0 3) 4 3) 2 5) 5 1) 0 3) 3 4) w8302 (by decide +kernel)
def w8304 : Proof := (.fork 3 5
(G 4243 174522 (-52509) 5450 84930 (-920) (-1000) 920 1000 (-1000) (-1000) 1000 1000 1000 1000 380 380)
(.fork 0 3
(.fork 3 4
(G 4583 173934 (-52387) 85060 4522 (-900) (-1000) 900 1000 (-1000) (-1000) (-400) 400 (-1000) (-1000) 1000 (-1000))
(.fork 2 3
(.fork 1 3
(.fork 3 5
(G 4583 173934 (-50491) 86233 3809 (-870) 870 (-1000) 1000 (-1000) (-1000) 1000 450 450 1000 1000 1000)
(.fork 0 3
(.fork 3 4
(G 4744 173657 (-51072) 85916 3183 (-870) 870 (-1000) 1000 (-1000) (-1000) 1000 450 450 1000 1000 1000)
(.fork 2 3
(.fork 1 3
(.fork 3 5
(G 4744 173657 (-51729) 3987 85488 (-870) (-1000) 870 1000 (-1000) (-1000) 1000 1000 1000 1000 450 450)
(.fork 0 3
(.fork 3 4
(G 4822 173522 (-50929) 86021 2565 (-870) 870 (-1000) 1000 (-1000) (-1000) 1000 480 480 1000 1000 1000)
(.fork 2 3
(G 4822 173522 (-51071) 4451 85860 (-850) (-1000) 850 1000 (-1000) (-1000) 1000 1000 1000 1000 460 460)
(G 4822 173522 (-50984) 85983 2747 (-870) 870 (-1000) 1000 (-1000) (-1000) 1000 480 480 1000 1000 1000)))
(G 4822 173522 (-50827) 86084 2494 (-870) 870 (-1000) 1000 (-1000) (-1000) 1000 480 480 1000 1000 1000)))
(G 4744 173657 (-51551) 4077 85591 (-870) (-1000) 870 1000 (-1000) (-1000) 1000 1000 1000 1000 450 450))
(G 4744 173657 (-51168) 4134 85818 (-870) (-1000) 870 1000 (-1000) (-1000) 1000 1000 1000 1000 450 450)))
(G 4744 173657 (-50875) 86037 3050 (-870) 870 (-1000) 1000 (-1000) (-1000) 1000 450 450 1000 1000 1000)))
(G 4583 173934 (-50125) 86438 3997 (-870) 870 (-1000) 1000 (-1000) (-1000) 1000 450 450 1000 1000 1000))
(G 4583 173934 (-51534) 5495 85522 (-880) (-1000) 880 1000 (-1000) (-1000) 1000 1000 1000 1000 400 400)))
(G 4583 173934 (-51791) 85423 4537 (-900) (-1000) 900 1000 (-1000) (-1000) (-400) 400 (-1000) (-1000) 1000 (-1000))))
theorem k8305 : Valid (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (root ![0,1,4,3,2] 2) 5 0) 0 4) 4 1) 1 3) 2 3) 5 3) 0 3) 4 3) 1 3) 5 3) 3 2) 2 5) 0 3) 4 3) 2 5) 5 1) 0 3) 4 3) 2 3) 1 5) := sound (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (root ![0,1,4,3,2] 2) 5 0) 0 4) 4 1) 1 3) 2 3) 5 3) 0 3) 4 3) 1 3) 5 3) 3 2) 2 5) 0 3) 4 3) 2 5) 5 1) 0 3) 4 3) 2 3) 1 5) w8304 (by decide +kernel)
def w8306 : Proof := (G 4583 173934 (-40267) 57939 70864 (-1000) (-1000) 1000 (-1000) (-1000) 1000 1000 (-1000) (-1000) (-1000) 1000 (-1000))
theorem k8307 : Valid (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (root ![0,1,4,3,2] 2) 5 0) 0 4) 4 1) 1 3) 2 3) 5 3) 0 3) 4 3) 1 3) 5 3) 3 2) 2 5) 0 3) 4 3) 2 5) 5 1) 0 3) 4 3) 2 3) 5 1) 3 4) := sound (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (root ![0,1,4,3,2] 2) 5 0) 0 4) 4 1) 1 3) 2 3) 5 3) 0 3) 4 3) 1 3) 5 3) 3 2) 2 5) 0 3) 4 3) 2 5) 5 1) 0 3) 4 3) 2 3) 5 1) 3 4) w8306 (by decide +kernel)
def w8308 : Proof := (.fork 1 5
(.fork 3 5
(G 4583 173934 (-50357) 86318 3659 (-870) 870 (-1000) 1000 (-1000) (-1000) 1000 450 450 1000 1000 1000)
(.fork 0 3
(.fork 3 4
(G 4744 173657 (-50990) 85968 3092 (-870) 870 (-1000) 1000 (-1000) (-1000) 1000 450 450 1000 1000 1000)
(.fork 2 3
(.fork 1 3
(.fork 3 5
(G 4744 173657 (-51660) 3910 85534 (-870) (-1000) 870 1000 (-1000) (-1000) 1000 1000 1000 1000 450 450)
(.fork 0 3
(.fork 3 4
(G 4822 173522 (-50886) 86048 2516 (-870) 870 (-1000) 1000 (-1000) (-1000) 1000 480 480 1000 1000 1000)
(.fork 2 3
(G 4822 173522 (-51031) 4404 85886 (-850) (-1000) 850 1000 (-1000) (-1000) 1000 1000 1000 1000 460 460)
(G 4822 173522 (-50941) 86010 2698 (-870) 870 (-1000) 1000 (-1000) (-1000) 1000 480 480 1000 1000 1000)))
(G 4822 173522 (-50784) 86110 2445 (-870) 870 (-1000) 1000 (-1000) (-1000) 1000 480 480 1000 1000 1000)))
(G 4744 173657 (-51441) 3954 85663 (-870) (-1000) 870 1000 (-1000) (-1000) 1000 1000 1000 1000 450 450))
(G 4744 173657 (-51086) 4041 85872 (-870) (-1000) 870 1000 (-1000) (-1000) 1000 1000 1000 1000 450 450)))
(G 4744 173657 (-50793) 86089 2960 (-870) 870 (-1000) 1000 (-1000) (-1000) 1000 450 450 1000 1000 1000)))
(.fork 0 3
(.fork 3 4
(.fork 1 4
(G 4744 173657 (-51077) 85930 2693 (-870) 870 (-1000) 1000 (-1000) (-1000) 1000 450 450 1000 1000 1000)
(.fork 1 2
(G 4744 173657 (-51082) 3869 85882 (-870) (-1000) 870 1000 (-1000) (-1000) 1000 1000 1000 1000 450 450)
(G 4744 173657 (-50667) 86130 3801 (-850) 850 (-1000) 1000 (-1000) (-1000) 1000 450 450 1000 1000 1000)))
(.fork 2 3
(.fork 3 5
(.fork 1 5
(G 4744 173657 (-51521) 3755 85624 (-870) (-1000) 870 1000 (-1000) (-1000) 1000 1000 1000 1000 450 450)
(G 4822 173522 (-50767) 86045 4355 (-850) 850 (-1000) 1000 (-1000) (-1000) 1000 440 440 1000 1000 1000))
(.fork 0 1
(.fork 1 4
(.fork 3 4
(G 4822 173522 (-50842) 86082 2207 (-870) 870 (-1000) 1000 (-1000) (-1000) 1000 480 480 1000 1000 1000)
(.fork 2 3
(G 4822 173522 (-50974) 4255 85927 (-850) (-1000) 850 1000 (-1000) (-1000) 1000 1000 1000 1000 460 460)
(G 4822 173522 (-50897) 86045 2387 (-870) 870 (-1000) 1000 (-1000) (-1000) 1000 480 480 1000 1000 1000)))
(.fork 1 2
(.fork 2 3
(G 4822 173522 (-50895) 4148 85980 (-850) (-1000) 850 1000 (-1000) (-1000) 1000 1000 1000 1000 460 460)
(G 4822 173522 (-50796) 86104 2432 (-870) 870 (-1000) 1000 (-1000) (-1000) 1000 480 480 1000 1000 1000))
(G 4822 173522 (-50921) 3980 85972 (-850) (-1000) 850 1000 (-1000) (-1000) 1000 1000 1000 1000 460 460)))
(.fork 0 3
(.fork 3 4
(G 4822 173522 (-50898) 86048 2273 (-870) 870 (-1000) 1000 (-1000) (-1000) 1000 480 480 1000 1000 1000)
(.fork 2 3
(G 4822 173522 (-51032) 4318 85890 (-850) (-1000) 850 1000 (-1000) (-1000) 1000 1000 1000 1000 460 460)
(G 4822 173522 (-50953) 86011 2453 (-870) 870 (-1000) 1000 (-1000) (-1000) 1000 480 480 1000 1000 1000)))
(G 4822 173522 (-50796) 86110 2202 (-870) 870 (-1000) 1000 (-1000) (-1000) 1000 480 480 1000 1000 1000))))
(.fork 1 2
(G 4744 173657 (-51086) 3846 85880 (-870) (-1000) 870 1000 (-1000) (-1000) 1000 1000 1000 1000 450 450)
(.fork 1 5
(G 4744 173657 (-51385) 3697 85708 (-870) (-1000) 870 1000 (-1000) (-1000) 1000 1000 1000 1000 450 450)
(G 4822 173522 (-50715) 86081 4253 (-850) 850 (-1000) 1000 (-1000) (-1000) 1000 440 440 1000 1000 1000)))))
(.fork 0 1
(.fork 1 4
(G 4744 173657 (-51018) 85966 2632 (-870) 870 (-1000) 1000 (-1000) (-1000) 1000 450 450 1000 1000 1000)
(.fork 1 2
(G 4744 173657 (-51032) 3804 85914 (-870) (-1000) 870 1000 (-1000) (-1000) 1000 1000 1000 1000 450 450)
(G 4744 173657 (-50610) 86166 3740 (-850) 850 (-1000) 1000 (-1000) (-1000) 1000 450 450 1000 1000 1000)))
(G 4744 173657 (-50877) 86052 2562 (-870) 870 (-1000) 1000 (-1000) (-1000) 1000 450 450 1000 1000 1000))))
theorem k8309 : Valid (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (root ![0,1,4,3,2] 2) 5 0) 0 4) 4 1) 1 3) 2 3) 5 3) 0 3) 4 3) 1 3) 5 3) 3 2) 2 5) 0 3) 4 3) 2 5) 5 1) 0 3) 4 3) 2 3) 5 1) 4 3) 0 3) 2 3) := sound (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (root ![0,1,4,3,2] 2) 5 0) 0 4) 4 1) 1 3) 2 3) 5 3) 0 3) 4 3) 1 3) 5 3) 3 2) 2 5) 0 3) 4 3) 2 5) 5 1) 0 3) 4 3) 2 3) 5 1) 4 3) 0 3) 2 3) w8308 (by decide +kernel)
def w8310 : Proof := (.fork 1 2
(G 4583 173934 (-51548) 5132 85536 (-880) (-1000) 880 1000 (-1000) (-1000) 1000 1000 1000 1000 400 400)
(.fork 1 5
(G 4583 173934 (-50082) 86482 3552 (-870) 870 (-1000) 1000 (-1000) (-1000) 1000 450 450 1000 1000 1000)
(.fork 0 1
(.fork 1 3
(G 4744 173657 (-50519) 86246 3073 (-870) 870 (-1000) 1000 (-1000) (-1000) 1000 450 450 1000 1000 1000)
(G 4744 173657 (-40621) 57129 71317 (-1000) (-1000) 1000 (-1000) (-1000) 1000 1000 (-1000) (-1000) (-1000) 1000 (-1000)))
(G 4744 173657 (-50465) 86287 2789 (-870) 870 (-1000) 1000 (-1000) (-1000) 1000 450 450 1000 1000 1000))))
theorem k8311 : Valid (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (root ![0,1,4,3,2] 2) 5 0) 0 4) 4 1) 1 3) 2 3) 5 3) 0 3) 4 3) 1 3) 5 3) 3 2) 2 5) 0 3) 4 3) 2 5) 5 1) 0 3) 4 3) 2 3) 5 1) 4 3) 0 3) 3 2) := sound (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (root ![0,1,4,3,2] 2) 5 0) 0 4) 4 1) 1 3) 2 3) 5 3) 0 3) 4 3) 1 3) 5 3) 3 2) 2 5) 0 3) 4 3) 2 5) 5 1) 0 3) 4 3) 2 3) 5 1) 4 3) 0 3) 3 2) w8310 (by decide +kernel)
theorem k8312 : Valid (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (root ![0,1,4,3,2] 2) 5 0) 0 4) 4 1) 1 3) 2 3) 5 3) 0 3) 4 3) 1 3) 5 3) 3 2) 2 5) 0 3) 4 3) 2 5) 5 1) 0 3) 4 3) 2 3) 5 1) 4 3) 0 3) := glue (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (root ![0,1,4,3,2] 2) 5 0) 0 4) 4 1) 1 3) 2 3) 5 3) 0 3) 4 3) 1 3) 5 3) 3 2) 2 5) 0 3) 4 3) 2 5) 5 1) 0 3) 4 3) 2 3) 5 1) 4 3) 0 3) 2 3 k8309 k8311 (by decide +kernel)
def w8313 : Proof := (.fork 0 5
(.fork 3 5
(G 4583 173934 (-40465) 57405 71184 (-1000) (-1000) 1000 (-1000) (-1000) 1000 1000 (-1000) (-1000) (-1000) 1000 (-1000))
(.fork 2 3
(.fork 0 1
(.fork 1 3
(G 4744 173657 (-49351) 86962 1425 (-900) (-1000) 900 1000 (-1000) (-1000) (-500) 500 (-1000) (-1000) 1000 (-1000))
(G 4744 173657 (-40566) 57415 71119 (-1000) (-1000) 1000 (-1000) (-1000) 1000 1000 (-1000) (-1000) (-1000) 1000 (-1000)))
(G 4744 173657 (-48938) 87187 1858 (-900) (-1000) 900 1000 (-1000) (-1000) (-500) 500 (-1000) (-1000) 1000 (-1000)))
(G 4744 173657 (-40335) 57557 71136 (-1000) (-1000) 1000 (-1000) (-1000) 1000 1000 (-1000) (-1000) (-1000) 1000 (-1000))))
(.fork 0 1
(.fork 2 3
(.fork 1 5
(G 4744 173657 (-48722) 87315 1480 (-900) (-1000) 900 1000 (-1000) (-1000) (-500) 500 (-1000) (-1000) 1000 (-1000))
(.fork 1 3
(G 4822 173522 (-49107) 87106 972 (-900) (-1000) 900 1000 (-1000) (-1000) (-500) 500 (-1000) (-1000) 1000 (-1000))
(G 4822 173522 (-40070) 57477 71350 (-1000) 1000 (-1000) (-1000) 1000 (-1000) 1000 (-1000) (-1000) (-1000) (-1000) 1000)))
(G 4744 173657 (-40287) 57670 71072 (-1000) (-1000) 1000 (-1000) (-1000) 1000 1000 (-1000) (-1000) (-1000) 1000 (-1000)))
(G 4744 173657 1340 86675 49857 1000 500 500 1000 (-1000) (-1000) (-900) 900 (-1000) 1000 1000 1000)))
theorem k8314 : Valid (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (root ![0,1,4,3,2] 2) 5 0) 0 4) 4 1) 1 3) 2 3) 5 3) 0 3) 4 3) 1 3) 5 3) 3 2) 2 5) 0 3) 4 3) 2 5) 5 1) 0 3) 4 3) 2 3) 5 1) 4 3) 3 0) := sound (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (root ![0,1,4,3,2] 2) 5 0) 0 4) 4 1) 1 3) 2 3) 5 3) 0 3) 4 3) 1 3) 5 3) 3 2) 2 5) 0 3) 4 3) 2 5) 5 1) 0 3) 4 3) 2 3) 5 1) 4 3) 3 0) w8313 (by decide +kernel)
theorem k8315 : Valid (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (root ![0,1,4,3,2] 2) 5 0) 0 4) 4 1) 1 3) 2 3) 5 3) 0 3) 4 3) 1 3) 5 3) 3 2) 2 5) 0 3) 4 3) 2 5) 5 1) 0 3) 4 3) 2 3) 5 1) 4 3) := glue (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (root ![0,1,4,3,2] 2) 5 0) 0 4) 4 1) 1 3) 2 3) 5 3) 0 3) 4 3) 1 3) 5 3) 3 2) 2 5) 0 3) 4 3) 2 5) 5 1) 0 3) 4 3) 2 3) 5 1) 4 3) 0 3 k8312 k8314 (by decide +kernel)
theorem k8316 : Valid (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (root ![0,1,4,3,2] 2) 5 0) 0 4) 4 1) 1 3) 2 3) 5 3) 0 3) 4 3) 1 3) 5 3) 3 2) 2 5) 0 3) 4 3) 2 5) 5 1) 0 3) 4 3) 2 3) 5 1) := glue (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (root ![0,1,4,3,2] 2) 5 0) 0 4) 4 1) 1 3) 2 3) 5 3) 0 3) 4 3) 1 3) 5 3) 3 2) 2 5) 0 3) 4 3) 2 5) 5 1) 0 3) 4 3) 2 3) 5 1) 3 4 k8307 k8315 (by decide +kernel)
theorem k8317 : Valid (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (root ![0,1,4,3,2] 2) 5 0) 0 4) 4 1) 1 3) 2 3) 5 3) 0 3) 4 3) 1 3) 5 3) 3 2) 2 5) 0 3) 4 3) 2 5) 5 1) 0 3) 4 3) 2 3) := glue (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (root ![0,1,4,3,2] 2) 5 0) 0 4) 4 1) 1 3) 2 3) 5 3) 0 3) 4 3) 1 3) 5 3) 3 2) 2 5) 0 3) 4 3) 2 5) 5 1) 0 3) 4 3) 2 3) 1 5 k8305 k8316 (by decide +kernel)
def w8318 : Proof := (.fork 1 5
(G 4243 174522 (-50982) 85769 6674 (-900) (-1000) 900 1000 (-1000) (-1000) (-400) 400 (-1000) (-1000) 1000 (-1000))
(G 4583 173934 (-39322) 57989 71352 (-1000) 1000 (-1000) (-1000) 1000 (-1000) 1000 (-1000) (-1000) (-1000) (-1000) 1000))
theorem k8319 : Valid (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (root ![0,1,4,3,2] 2) 5 0) 0 4) 4 1) 1 3) 2 3) 5 3) 0 3) 4 3) 1 3) 5 3) 3 2) 2 5) 0 3) 4 3) 2 5) 5 1) 0 3) 4 3) 3 2) := sound (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (root ![0,1,4,3,2] 2) 5 0) 0 4) 4 1) 1 3) 2 3) 5 3) 0 3) 4 3) 1 3) 5 3) 3 2) 2 5) 0 3) 4 3) 2 5) 5 1) 0 3) 4 3) 3 2) w8318 (by decide +kernel)
theorem k8320 : Valid (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (root ![0,1,4,3,2] 2) 5 0) 0 4) 4 1) 1 3) 2 3) 5 3) 0 3) 4 3) 1 3) 5 3) 3 2) 2 5) 0 3) 4 3) 2 5) 5 1) 0 3) 4 3) := glue (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (root ![0,1,4,3,2] 2) 5 0) 0 4) 4 1) 1 3) 2 3) 5 3) 0 3) 4 3) 1 3) 5 3) 3 2) 2 5) 0 3) 4 3) 2 5) 5 1) 0 3) 4 3) 2 3 k8317 k8319 (by decide +kernel)
theorem k8321 : Valid (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (root ![0,1,4,3,2] 2) 5 0) 0 4) 4 1) 1 3) 2 3) 5 3) 0 3) 4 3) 1 3) 5 3) 3 2) 2 5) 0 3) 4 3) 2 5) 5 1) 0 3) := glue (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (root ![0,1,4,3,2] 2) 5 0) 0 4) 4 1) 1 3) 2 3) 5 3) 0 3) 4 3) 1 3) 5 3) 3 2) 2 5) 0 3) 4 3) 2 5) 5 1) 0 3) 3 4 k8303 k8320 (by decide +kernel)
def w8322 : Proof := (G 4243 174522 (-38171) 59189 70991 (-1000) 1000 (-1000) (-1000) 1000 (-1000) 1000 (-1000) (-1000) (-1000) (-1000) 1000)
theorem k8323 : Valid (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (root ![0,1,4,3,2] 2) 5 0) 0 4) 4 1) 1 3) 2 3) 5 3) 0 3) 4 3) 1 3) 5 3) 3 2) 2 5) 0 3) 4 3) 2 5) 5 1) 3 0) := sound (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (root ![0,1,4,3,2] 2) 5 0) 0 4) 4 1) 1 3) 2 3) 5 3) 0 3) 4 3) 1 3) 5 3) 3 2) 2 5) 0 3) 4 3) 2 5) 5 1) 3 0) w8322 (by decide +kernel)
theorem k8324 : Valid (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (root ![0,1,4,3,2] 2) 5 0) 0 4) 4 1) 1 3) 2 3) 5 3) 0 3) 4 3) 1 3) 5 3) 3 2) 2 5) 0 3) 4 3) 2 5) 5 1) := glue (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (root ![0,1,4,3,2] 2) 5 0) 0 4) 4 1) 1 3) 2 3) 5 3) 0 3) 4 3) 1 3) 5 3) 3 2) 2 5) 0 3) 4 3) 2 5) 5 1) 0 3 k8321 k8323 (by decide +kernel)
theorem k8325 : Valid (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (root ![0,1,4,3,2] 2) 5 0) 0 4) 4 1) 1 3) 2 3) 5 3) 0 3) 4 3) 1 3) 5 3) 3 2) 2 5) 0 3) 4 3) 2 5) := glue (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (root ![0,1,4,3,2] 2) 5 0) 0 4) 4 1) 1 3) 2 3) 5 3) 0 3) 4 3) 1 3) 5 3) 3 2) 2 5) 0 3) 4 3) 2 5) 1 5 k8301 k8324 (by decide +kernel)
def w8326 : Proof := (G 4583 173934 (-38222) 58960 71153 (-1000) 1000 (-1000) (-1000) 1000 (-1000) 1000 (-1000) (-1000) (-1000) (-1000) 1000)
theorem k8327 : Valid (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (root ![0,1,4,3,2] 2) 5 0) 0 4) 4 1) 1 3) 2 3) 5 3) 0 3) 4 3) 1 3) 5 3) 3 2) 2 5) 0 3) 4 3) 5 2) 2 3) 0 3) 3 4) := sound (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (root ![0,1,4,3,2] 2) 5 0) 0 4) 4 1) 1 3) 2 3) 5 3) 0 3) 4 3) 1 3) 5 3) 3 2) 2 5) 0 3) 4 3) 5 2) 2 3) 0 3) 3 4) w8326 (by decide +kernel)
def w8328 : Proof := (G 4583 173934 (-38910) 58232 71379 (-1000) 1000 (-1000) (-1000) 1000 (-1000) 1000 (-1000) (-1000) (-1000) (-1000) 1000)
theorem k8329 : Valid (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (root ![0,1,4,3,2] 2) 5 0) 0 4) 4 1) 1 3) 2 3) 5 3) 0 3) 4 3) 1 3) 5 3) 3 2) 2 5) 0 3) 4 3) 5 2) 2 3) 0 3) 4 3) 3 5) := sound (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (root ![0,1,4,3,2] 2) 5 0) 0 4) 4 1) 1 3) 2 3) 5 3) 0 3) 4 3) 1 3) 5 3) 3 2) 2 5) 0 3) 4 3) 5 2) 2 3) 0 3) 4 3) 3 5) w8328 (by decide +kernel)
def w8330 : Proof := (G 4744 173657 (-39840) 58185 70903 (-1000) (-1000) 1000 (-1000) (-1000) 1000 1000 (-1000) (-1000) (-1000) 1000 (-1000))
theorem k8331 : Valid (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (root ![0,1,4,3,2] 2) 5 0) 0 4) 4 1) 1 3) 2 3) 5 3) 0 3) 4 3) 1 3) 5 3) 3 2) 2 5) 0 3) 4 3) 5 2) 2 3) 0 3) 4 3) 5 3) 3 4) := sound (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (root ![0,1,4,3,2] 2) 5 0) 0 4) 4 1) 1 3) 2 3) 5 3) 0 3) 4 3) 1 3) 5 3) 3 2) 2 5) 0 3) 4 3) 5 2) 2 3) 0 3) 4 3) 5 3) 3 4) w8330 (by decide +kernel)
def w8332 : Proof := (.fork 3 5
(.fork 1 5
(G 4744 173657 (-50676) 4777 86076 (-880) (-1000) 880 1000 (-1000) (-1000) 1000 1000 1000 1000 410 410)
(.fork 0 1
(.fork 1 4
(G 4822 173522 (-50451) 86306 2447 (-870) 870 (-1000) 1000 (-1000) (-1000) 1000 450 450 1000 1000 1000)
(.fork 1 3
(G 4822 173522 (-50492) 3317 86253 (-870) (-1000) 870 1000 (-1000) (-1000) 1000 1000 1000 1000 450 450)
(.fork 1 2
(G 4822 173522 (-50721) 2989 86130 (-870) (-1000) 870 1000 (-1000) (-1000) 1000 1000 1000 1000 450 450)
(G 4822 173522 (-40432) 57064 71477 (-1000) 1000 (-1000) (-1000) 1000 (-1000) 1000 (-1000) (-1000) (-1000) (-1000) 1000))))
(G 4822 173522 (-50310) 86390 2378 (-870) 870 (-1000) 1000 (-1000) (-1000) 1000 450 450 1000 1000 1000)))
(.fork 2 3
(.fork 0 3
(.fork 3 4
(.fork 1 4
(G 4822 173522 (-51181) 85877 2382 (-870) 870 (-1000) 1000 (-1000) (-1000) 1000 450 450 1000 1000 1000)
(.fork 1 5
(G 4822 173522 (-51184) 3544 85835 (-870) (-1000) 870 1000 (-1000) (-1000) 1000 1000 1000 1000 450 450)
(G 4861 173455 (-51421) 4653 85640 (-850) (-1000) 850 1000 (-1000) (-1000) 1000 1000 1000 1000 430 430)))
(.fork 3 5
(.fork 1 5
(G 4822 173522 (-51189) 3523 85833 (-870) (-1000) 870 1000 (-1000) (-1000) 1000 1000 1000 1000 450 450)
(G 4861 173455 (-51423) 4627 85640 (-850) (-1000) 850 1000 (-1000) (-1000) 1000 1000 1000 1000 430 430))
(.fork 0 1
(.fork 1 4
(.fork 3 4
(G 4861 173455 (-50757) 86138 1989 (-870) 870 (-1000) 1000 (-1000) (-1000) 1000 480 480 1000 1000 1000)
(.fork 3 5
(G 4861 173455 (-50811) 86102 2168 (-870) 870 (-1000) 1000 (-1000) (-1000) 1000 480 480 1000 1000 1000)
(G 4880 173422 (-51656) 4152 85524 (-850) (-1000) 850 1000 (-1000) (-1000) 1000 1000 1000 1000 450 450)))
(.fork 2 3
(.fork 1 5
(.fork 3 5
(G 4861 173455 (-51500) 3653 85641 (-860) (-1000) 860 1000 (-1000) (-1000) 1000 1000 1000 1000 450 450)
(G 4880 173422 (-51646) 4100 85533 (-850) (-1000) 850 1000 (-1000) (-1000) 1000 1000 1000 1000 450 450))
(G 4880 173422 (-51636) 3938 85547 (-850) (-1000) 850 1000 (-1000) (-1000) 1000 1000 1000 1000 450 450))
(G 4861 173455 (-51005) 3975 85923 (-850) (-1000) 850 1000 (-1000) (-1000) 1000 1000 1000 1000 450 450)))
(.fork 0 3
(.fork 3 4
(G 4861 173455 (-50812) 86104 2054 (-870) 870 (-1000) 1000 (-1000) (-1000) 1000 480 480 1000 1000 1000)
(.fork 3 5
(G 4861 173455 (-50867) 86067 2234 (-870) 870 (-1000) 1000 (-1000) (-1000) 1000 480 480 1000 1000 1000)
(G 4880 173422 (-51646) 4217 85527 (-850) (-1000) 850 1000 (-1000) (-1000) 1000 1000 1000 1000 450 450)))
(G 4861 173455 (-50711) 86166 1984 (-870) 870 (-1000) 1000 (-1000) (-1000) 1000 480 480 1000 1000 1000)))))
(.fork 0 1
(.fork 1 4
(G 4822 173522 (-51122) 85914 2321 (-870) 870 (-1000) 1000 (-1000) (-1000) 1000 450 450 1000 1000 1000)
(.fork 1 5
(G 4822 173522 (-51135) 3480 85867 (-870) (-1000) 870 1000 (-1000) (-1000) 1000 1000 1000 1000 450 450)
(G 4861 173455 (-51374) 4592 85672 (-850) (-1000) 850 1000 (-1000) (-1000) 1000 1000 1000 1000 430 430)))
(G 4822 173522 (-50981) 85999 2251 (-870) 870 (-1000) 1000 (-1000) (-1000) 1000 450 450 1000 1000 1000)))
(.fork 0 1
(.fork 1 4
(G 4822 173522 (-50795) 86109 2253 (-870) 870 (-1000) 1000 (-1000) (-1000) 1000 450 450 1000 1000 1000)
(.fork 1 5
(G 4822 173522 (-50832) 3116 86060 (-870) (-1000) 870 1000 (-1000) (-1000) 1000 1000 1000 1000 450 450)
(.fork 1 2
(G 4861 173455 (-51048) 2756 85945 (-870) (-1000) 870 1000 (-1000) (-1000) 1000 1000 1000 1000 450 450)
(G 4861 173455 (-50921) 4121 85966 (-850) (-1000) 850 1000 (-1000) (-1000) 1000 1000 1000 1000 440 440))))
(G 4822 173522 (-50654) 86194 2184 (-870) 870 (-1000) 1000 (-1000) (-1000) 1000 450 450 1000 1000 1000))))
theorem k8333 : Valid (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (root ![0,1,4,3,2] 2) 5 0) 0 4) 4 1) 1 3) 2 3) 5 3) 0 3) 4 3) 1 3) 5 3) 3 2) 2 5) 0 3) 4 3) 5 2) 2 3) 0 3) 4 3) 5 3) 4 3) 2 3) 0 3) := sound (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (root ![0,1,4,3,2] 2) 5 0) 0 4) 4 1) 1 3) 2 3) 5 3) 0 3) 4 3) 1 3) 5 3) 3 2) 2 5) 0 3) 4 3) 5 2) 2 3) 0 3) 4 3) 5 3) 4 3) 2 3) 0 3) w8332 (by decide +kernel)
def w8334 : Proof := (.fork 0 1
(.fork 1 5
(G 4744 173657 (-50738) 4880 86034 (-880) (-1000) 880 1000 (-1000) (-1000) 1000 1000 1000 1000 410 410)
(.fork 1 3
(G 4822 173522 (-50421) 86337 1904 (-870) 870 (-1000) 1000 (-1000) (-1000) 1000 450 450 1000 1000 1000)
(.fork 1 2
(G 4822 173522 (-50489) 86295 2000 (-870) 870 (-1000) 1000 (-1000) (-1000) 1000 450 450 1000 1000 1000)
(G 4822 173522 (-40176) 57334 71405 (-1000) 1000 (-1000) (-1000) 1000 (-1000) 1000 (-1000) (-1000) (-1000) (-1000) 1000))))
(.fork 0 5
(.fork 2 5
(G 4744 173657 1416 86427 50283 1000 500 500 1000 (-1000) (-1000) (-900) 900 (-1000) 1000 1000 1000)
(G 4822 173522 (-49257) 87027 238 (-890) 890 (-1000) 1000 (-1000) (-1000) 1000 480 480 1000 1000 1000))
(G 4822 173522 (-49590) 86827 1412 (-870) 870 (-1000) 1000 (-1000) (-1000) 1000 450 450 1000 1000 1000)))
theorem k8335 : Valid (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (root ![0,1,4,3,2] 2) 5 0) 0 4) 4 1) 1 3) 2 3) 5 3) 0 3) 4 3) 1 3) 5 3) 3 2) 2 5) 0 3) 4 3) 5 2) 2 3) 0 3) 4 3) 5 3) 4 3) 2 3) 3 0) := sound (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (root ![0,1,4,3,2] 2) 5 0) 0 4) 4 1) 1 3) 2 3) 5 3) 0 3) 4 3) 1 3) 5 3) 3 2) 2 5) 0 3) 4 3) 5 2) 2 3) 0 3) 4 3) 5 3) 4 3) 2 3) 3 0) w8334 (by decide +kernel)
theorem k8336 : Valid (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (root ![0,1,4,3,2] 2) 5 0) 0 4) 4 1) 1 3) 2 3) 5 3) 0 3) 4 3) 1 3) 5 3) 3 2) 2 5) 0 3) 4 3) 5 2) 2 3) 0 3) 4 3) 5 3) 4 3) 2 3) := glue (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (root ![0,1,4,3,2] 2) 5 0) 0 4) 4 1) 1 3) 2 3) 5 3) 0 3) 4 3) 1 3) 5 3) 3 2) 2 5) 0 3) 4 3) 5 2) 2 3) 0 3) 4 3) 5 3) 4 3) 2 3) 0 3 k8333 k8335 (by decide +kernel)
def w8337 : Proof := (.fork 0 3
(.fork 1 2
(G 4744 173657 (-50088) 3731 86471 (-880) (-1000) 880 1000 (-1000) (-1000) 1000 1000 1000 1000 410 410)
(.fork 1 5
(G 4744 173657 (-50383) 4303 86273 (-880) (-1000) 880 1000 (-1000) (-1000) 1000 1000 1000 1000 410 410)
(.fork 0 1
(.fork 1 3
(G 4822 173522 (-50222) 86451 2009 (-870) 870 (-1000) 1000 (-1000) (-1000) 1000 450 450 1000 1000 1000)
(G 4822 173522 (-40112) 57295 71473 (-1000) 1000 (-1000) (-1000) 1000 (-1000) 1000 (-1000) (-1000) (-1000) (-1000) 1000))
(G 4822 173522 (-49895) 86644 1814 (-870) 870 (-1000) 1000 (-1000) (-1000) 1000 450 450 1000 1000 1000))))
(G 4744 173657 (-39830) 58027 71038 (-1000) (-1000) 1000 (-1000) (-1000) 1000 1000 (-1000) (-1000) (-1000) 1000 (-1000)))
theorem k8338 : Valid (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (root ![0,1,4,3,2] 2) 5 0) 0 4) 4 1) 1 3) 2 3) 5 3) 0 3) 4 3) 1 3) 5 3) 3 2) 2 5) 0 3) 4 3) 5 2) 2 3) 0 3) 4 3) 5 3) 4 3) 3 2) := sound (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (root ![0,1,4,3,2] 2) 5 0) 0 4) 4 1) 1 3) 2 3) 5 3) 0 3) 4 3) 1 3) 5 3) 3 2) 2 5) 0 3) 4 3) 5 2) 2 3) 0 3) 4 3) 5 3) 4 3) 3 2) w8337 (by decide +kernel)
theorem k8339 : Valid (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (root ![0,1,4,3,2] 2) 5 0) 0 4) 4 1) 1 3) 2 3) 5 3) 0 3) 4 3) 1 3) 5 3) 3 2) 2 5) 0 3) 4 3) 5 2) 2 3) 0 3) 4 3) 5 3) 4 3) := glue (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (root ![0,1,4,3,2] 2) 5 0) 0 4) 4 1) 1 3) 2 3) 5 3) 0 3) 4 3) 1 3) 5 3) 3 2) 2 5) 0 3) 4 3) 5 2) 2 3) 0 3) 4 3) 5 3) 4 3) 2 3 k8336 k8338 (by decide +kernel)
theorem k8340 : Valid (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (root ![0,1,4,3,2] 2) 5 0) 0 4) 4 1) 1 3) 2 3) 5 3) 0 3) 4 3) 1 3) 5 3) 3 2) 2 5) 0 3) 4 3) 5 2) 2 3) 0 3) 4 3) 5 3) := glue (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (root ![0,1,4,3,2] 2) 5 0) 0 4) 4 1) 1 3) 2 3) 5 3) 0 3) 4 3) 1 3) 5 3) 3 2) 2 5) 0 3) 4 3) 5 2) 2 3) 0 3) 4 3) 5 3) 3 4 k8331 k8339 (by decide +kernel)
theorem k8341 : Valid (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (root ![0,1,4,3,2] 2) 5 0) 0 4) 4 1) 1 3) 2 3) 5 3) 0 3) 4 3) 1 3) 5 3) 3 2) 2 5) 0 3) 4 3) 5 2) 2 3) 0 3) 4 3) := glue (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (root ![0,1,4,3,2] 2) 5 0) 0 4) 4 1) 1 3) 2 3) 5 3) 0 3) 4 3) 1 3) 5 3) 3 2) 2 5) 0 3) 4 3) 5 2) 2 3) 0 3) 4 3) 3 5 k8329 k8340 (by decide +kernel)
theorem k8342 : Valid (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (root ![0,1,4,3,2] 2) 5 0) 0 4) 4 1) 1 3) 2 3) 5 3) 0 3) 4 3) 1 3) 5 3) 3 2) 2 5) 0 3) 4 3) 5 2) 2 3) 0 3) := glue (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (root ![0,1,4,3,2] 2) 5 0) 0 4) 4 1) 1 3) 2 3) 5 3) 0 3) 4 3) 1 3) 5 3) 3 2) 2 5) 0 3) 4 3) 5 2) 2 3) 0 3) 3 4 k8327 k8341 (by decide +kernel)
def w8343 : Proof := (G 4583 173934 (-37730) 59427 71028 (-1000) 1000 (-1000) (-1000) 1000 (-1000) 1000 (-1000) (-1000) (-1000) (-1000) 1000)
theorem k8344 : Valid (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (root ![0,1,4,3,2] 2) 5 0) 0 4) 4 1) 1 3) 2 3) 5 3) 0 3) 4 3) 1 3) 5 3) 3 2) 2 5) 0 3) 4 3) 5 2) 2 3) 3 0) := sound (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (root ![0,1,4,3,2] 2) 5 0) 0 4) 4 1) 1 3) 2 3) 5 3) 0 3) 4 3) 1 3) 5 3) 3 2) 2 5) 0 3) 4 3) 5 2) 2 3) 3 0) w8343 (by decide +kernel)
theorem k8345 : Valid (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (root ![0,1,4,3,2] 2) 5 0) 0 4) 4 1) 1 3) 2 3) 5 3) 0 3) 4 3) 1 3) 5 3) 3 2) 2 5) 0 3) 4 3) 5 2) 2 3) := glue (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (root ![0,1,4,3,2] 2) 5 0) 0 4) 4 1) 1 3) 2 3) 5 3) 0 3) 4 3) 1 3) 5 3) 3 2) 2 5) 0 3) 4 3) 5 2) 2 3) 0 3 k8342 k8344 (by decide +kernel)
def w8346 : Proof := (G 4583 173934 (-37211) 59566 71184 (-1000) 1000 (-1000) (-1000) 1000 (-1000) 1000 (-1000) (-1000) (-1000) (-1000) 1000)
theorem k8347 : Valid (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (root ![0,1,4,3,2] 2) 5 0) 0 4) 4 1) 1 3) 2 3) 5 3) 0 3) 4 3) 1 3) 5 3) 3 2) 2 5) 0 3) 4 3) 5 2) 3 2) := sound (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (root ![0,1,4,3,2] 2) 5 0) 0 4) 4 1) 1 3) 2 3) 5 3) 0 3) 4 3) 1 3) 5 3) 3 2) 2 5) 0 3) 4 3) 5 2) 3 2) w8346 (by decide +kernel)
theorem k8348 : Valid (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (root ![0,1,4,3,2] 2) 5 0) 0 4) 4 1) 1 3) 2 3) 5 3) 0 3) 4 3) 1 3) 5 3) 3 2) 2 5) 0 3) 4 3) 5 2) := glue (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (root ![0,1,4,3,2] 2) 5 0) 0 4) 4 1) 1 3) 2 3) 5 3) 0 3) 4 3) 1 3) 5 3) 3 2) 2 5) 0 3) 4 3) 5 2) 2 3 k8345 k8347 (by decide +kernel)
theorem k8349 : Valid (split (split (split (split (split (split (split (split (split (split (split (split (split (split (root ![0,1,4,3,2] 2) 5 0) 0 4) 4 1) 1 3) 2 3) 5 3) 0 3) 4 3) 1 3) 5 3) 3 2) 2 5) 0 3) 4 3) := glue (split (split (split (split (split (split (split (split (split (split (split (split (split (split (root ![0,1,4,3,2] 2) 5 0) 0 4) 4 1) 1 3) 2 3) 5 3) 0 3) 4 3) 1 3) 5 3) 3 2) 2 5) 0 3) 4 3) 2 5 k8325 k8348 (by decide +kernel)
theorem k8350 : Valid (split (split (split (split (split (split (split (split (split (split (split (split (split (root ![0,1,4,3,2] 2) 5 0) 0 4) 4 1) 1 3) 2 3) 5 3) 0 3) 4 3) 1 3) 5 3) 3 2) 2 5) 0 3) := glue (split (split (split (split (split (split (split (split (split (split (split (split (split (root ![0,1,4,3,2] 2) 5 0) 0 4) 4 1) 1 3) 2 3) 5 3) 0 3) 4 3) 1 3) 5 3) 3 2) 2 5) 0 3) 3 4 k8293 k8349 (by decide +kernel)
def w8351 : Proof := (G 3464 175871 (-40235) 59935 69202 (-1000) (-1000) 1000 (-1000) (-1000) 1000 1000 (-1000) (-1000) (-1000) 1000 (-1000))
theorem k8352 : Valid (split (split (split (split (split (split (split (split (split (split (split (split (split (root ![0,1,4,3,2] 2) 5 0) 0 4) 4 1) 1 3) 2 3) 5 3) 0 3) 4 3) 1 3) 5 3) 3 2) 2 5) 3 0) := sound (split (split (split (split (split (split (split (split (split (split (split (split (split (root ![0,1,4,3,2] 2) 5 0) 0 4) 4 1) 1 3) 2 3) 5 3) 0 3) 4 3) 1 3) 5 3) 3 2) 2 5) 3 0) w8351 (by decide +kernel)
theorem k8353 : Valid (split (split (split (split (split (split (split (split (split (split (split (split (root ![0,1,4,3,2] 2) 5 0) 0 4) 4 1) 1 3) 2 3) 5 3) 0 3) 4 3) 1 3) 5 3) 3 2) 2 5) := glue (split (split (split (split (split (split (split (split (split (split (split (split (root ![0,1,4,3,2] 2) 5 0) 0 4) 4 1) 1 3) 2 3) 5 3) 0 3) 4 3) 1 3) 5 3) 3 2) 2 5) 0 3 k8350 k8352 (by decide +kernel)
def w8354 : Proof := (G 4900 173388 (-36104) 60681 70812 (-1000) 1000 (-1000) (-1000) 1000 (-1000) 1000 (-1000) (-1000) (-1000) (-1000) 1000)
theorem k8355 : Valid (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (root ![0,1,4,3,2] 2) 5 0) 0 4) 4 1) 1 3) 2 3) 5 3) 0 3) 4 3) 1 3) 5 3) 3 2) 5 2) 2 3) 0 3) 3 4) := sound (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (root ![0,1,4,3,2] 2) 5 0) 0 4) 4 1) 1 3) 2 3) 5 3) 0 3) 4 3) 1 3) 5 3) 3 2) 5 2) 2 3) 0 3) 3 4) w8354 (by decide +kernel)
def w8356 : Proof := (.fork 3 5
(G 4900 173388 (-36780) 59959 71079 (-1000) 1000 (-1000) (-1000) 1000 (-1000) 1000 (-1000) (-1000) (-1000) (-1000) 1000)
(.fork 0 3
(.fork 3 4
(G 4900 173388 (-37796) 59349 71057 (-1000) 1000 (-1000) (-1000) 1000 (-1000) 1000 (-1000) (-1000) (-1000) (-1000) 1000)
(.fork 2 3
(.fork 3 4
(G 4900 173388 (-39000) 58307 71269 (-1000) 1000 (-1000) (-1000) 1000 (-1000) 1000 (-1000) (-1000) (-1000) (-1000) 1000)
(.fork 3 5
(.fork 0 3
(.fork 1 5
(G 4900 173388 (-52041) 3266 85329 (-880) (-1000) 880 1000 (-1000) (-1000) 1000 1000 1000 1000 380 380)
(.fork 1 2
(G 4900 173388 (-49887) 86664 766 (-870) 870 (-1000) 1000 (-1000) (-1000) 1000 450 450 1000 1000 1000)
(.fork 0 1
(.fork 1 3
(G 4900 173388 (-50442) 86334 1427 (-870) 870 (-1000) 1000 (-1000) (-1000) 1000 450 450 1000 1000 1000)
(G 4900 173388 (-40008) 57389 71455 (-1000) 1000 (-1000) (-1000) 1000 (-1000) 1000 (-1000) (-1000) (-1000) (-1000) 1000))
(G 4900 173388 (-50117) 86526 1235 (-870) 870 (-1000) 1000 (-1000) (-1000) 1000 450 450 1000 1000 1000))))
(G 4900 173388 (-39117) 58161 71324 (-1000) 1000 (-1000) (-1000) 1000 (-1000) 1000 (-1000) (-1000) (-1000) (-1000) 1000))
(.fork 0 3
(.fork 2 3
(.fork 3 5
(.fork 0 1
(.fork 1 4
(G 4900 173388 (-51013) 85993 1678 (-870) 870 (-1000) 1000 (-1000) (-1000) 1000 450 450 1000 1000 1000)
(.fork 1 5
(G 4900 173388 (-51075) 85955 1774 (-870) 870 (-1000) 1000 (-1000) (-1000) 1000 450 450 1000 1000 1000)
(G 4900 173388 (-50602) 86202 2950 (-850) 850 (-1000) 1000 (-1000) (-1000) 1000 450 450 1000 1000 1000)))
(G 4900 173388 (-50873) 86077 1611 (-870) 870 (-1000) 1000 (-1000) (-1000) 1000 450 450 1000 1000 1000))
(G 4900 173388 (-51222) 85835 2937 (-850) 850 (-1000) 1000 (-1000) (-1000) 1000 450 450 1000 1000 1000))
(.fork 1 2
(G 4900 173388 (-50411) 86360 785 (-870) 870 (-1000) 1000 (-1000) (-1000) 1000 450 450 1000 1000 1000)
(.fork 0 1
(.fork 1 4
(G 4900 173388 (-50911) 86059 1365 (-870) 870 (-1000) 1000 (-1000) (-1000) 1000 450 450 1000 1000 1000)
(.fork 1 5
(G 4900 173388 (-50972) 86022 1457 (-870) 870 (-1000) 1000 (-1000) (-1000) 1000 450 450 1000 1000 1000)
(G 4900 173388 (-51024) 85947 3101 (-847) 847 (-1000) 1000 (-1000) (-1000) 1000 432 432 1000 1000 1000)))
(G 4900 173388 (-50772) 86142 1299 (-870) 870 (-1000) 1000 (-1000) (-1000) 1000 450 450 1000 1000 1000))))
(.fork 0 1
(.fork 1 2
(G 4900 173388 (-50281) 86436 826 (-870) 870 (-1000) 1000 (-1000) (-1000) 1000 450 450 1000 1000 1000)
(.fork 1 3
(G 4900 173388 (-50640) 86219 1337 (-870) 870 (-1000) 1000 (-1000) (-1000) 1000 450 450 1000 1000 1000)
(.fork 1 5
(G 4900 173388 (-50707) 86179 1427 (-870) 870 (-1000) 1000 (-1000) (-1000) 1000 450 450 1000 1000 1000)
(G 4900 173388 (-40072) 57429 71387 (-1000) 1000 (-1000) (-1000) 1000 (-1000) 1000 (-1000) (-1000) (-1000) (-1000) 1000))))
(G 4900 173388 (-49888) 86664 750 (-870) 870 (-1000) 1000 (-1000) (-1000) 1000 450 450 1000 1000 1000)))))
(G 4900 173388 (-38293) 58810 71240 (-1000) 1000 (-1000) (-1000) 1000 (-1000) 1000 (-1000) (-1000) (-1000) (-1000) 1000)))
(G 4900 173388 (-37301) 59818 70925 (-1000) 1000 (-1000) (-1000) 1000 (-1000) 1000 (-1000) (-1000) (-1000) (-1000) 1000)))
theorem k8357 : Valid (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (root ![0,1,4,3,2] 2) 5 0) 0 4) 4 1) 1 3) 2 3) 5 3) 0 3) 4 3) 1 3) 5 3) 3 2) 5 2) 2 3) 0 3) 4 3) 2 4) := sound (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (root ![0,1,4,3,2] 2) 5 0) 0 4) 4 1) 1 3) 2 3) 5 3) 0 3) 4 3) 1 3) 5 3) 3 2) 5 2) 2 3) 0 3) 4 3) 2 4) w8356 (by decide +kernel)
def w8358 : Proof := (G 4900 173388 (-36821) 59422 71507 (-1000) 1000 (-1000) (-1000) 1000 (-1000) 1000 (-1000) (-1000) (-1000) (-1000) 1000)
theorem k8359 : Valid (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (root ![0,1,4,3,2] 2) 5 0) 0 4) 4 1) 1 3) 2 3) 5 3) 0 3) 4 3) 1 3) 5 3) 3 2) 5 2) 2 3) 0 3) 4 3) 4 2) 0 2) 3 5) := sound (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (root ![0,1,4,3,2] 2) 5 0) 0 4) 4 1) 1 3) 2 3) 5 3) 0 3) 4 3) 1 3) 5 3) 3 2) 5 2) 2 3) 0 3) 4 3) 4 2) 0 2) 3 5) w8358 (by decide +kernel)
def w8360 : Proof := (.fork 1 4
(.fork 2 4
(G 5197 172876 (-37567) 59056 71422 1000 1000 1000 1000 1000 1000 1000 (-1000) (-1000) (-1000) (-1000) 1000)
(.fork 2 5
(G 5197 172876 (-37993) 58615 71560 1000 1000 1000 1000 1000 1000 1000 (-1000) (-1000) (-1000) (-1000) 1000)
(.fork 2 3
(G 5197 172876 (-38098) 58655 71471 1000 1000 1000 1000 1000 1000 1000 (-1000) (-1000) (-1000) (-1000) 1000)
(.fork 0 2
(.fork 1 2
(G 5339 172632 (-38092) 58491 71609 1000 1000 1000 1000 1000 1000 1000 (-1000) (-1000) (-1000) (-1000) 1000)
(G 5197 172876 (-38100) 58570 71540 1000 1000 1000 1000 1000 1000 1000 (-1000) (-1000) (-1000) (-1000) 1000))
(G 5197 172876 (-38096) 58618 71502 1000 1000 1000 1000 1000 1000 1000 (-1000) (-1000) (-1000) (-1000) 1000)))))
(.fork 1 2
(.fork 2 5
(G 5197 172876 (-38512) 58339 71508 (-1000) 1000 (-1000) (-1000) 1000 (-1000) 1000 (-1000) (-1000) (-1000) (-1000) 1000)
(.fork 2 3
(G 5197 172876 (-38540) 58359 71476 (-1000) 1000 (-1000) (-1000) 1000 (-1000) 1000 (-1000) (-1000) (-1000) (-1000) 1000)
(.fork 0 2
(.fork 2 4
(G 5197 172876 (-38533) 58282 71543 (-1000) 1000 (-1000) (-1000) 1000 (-1000) 1000 (-1000) (-1000) (-1000) (-1000) 1000)
(.fork 1 2
(G 5339 172632 (-38453) 58238 71622 (-1000) 1000 (-1000) (-1000) 1000 (-1000) 1000 (-1000) (-1000) (-1000) (-1000) 1000)
(G 5197 172876 (-38675) 58117 71600 (-1000) 1000 (-1000) (-1000) 1000 (-1000) 1000 (-1000) (-1000) (-1000) (-1000) 1000)))
(G 5197 172876 (-38544) 58318 71508 (-1000) 1000 (-1000) (-1000) 1000 (-1000) 1000 (-1000) (-1000) (-1000) (-1000) 1000))))
(G 4900 173388 (-38969) 58088 71465 (-1000) 1000 (-1000) (-1000) 1000 (-1000) 1000 (-1000) (-1000) (-1000) (-1000) 1000)))
theorem k8361 : Valid (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (root ![0,1,4,3,2] 2) 5 0) 0 4) 4 1) 1 3) 2 3) 5 3) 0 3) 4 3) 1 3) 5 3) 3 2) 5 2) 2 3) 0 3) 4 3) 4 2) 0 2) 5 3) 2 3) 0 3) 3 4) := sound (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (root ![0,1,4,3,2] 2) 5 0) 0 4) 4 1) 1 3) 2 3) 5 3) 0 3) 4 3) 1 3) 5 3) 3 2) 5 2) 2 3) 0 3) 4 3) 4 2) 0 2) 5 3) 2 3) 0 3) 3 4) w8360 (by decide +kernel)
def w8362 : Proof := (.fork 2 5
(G 5050 173129 (-50805) 1483 86120 (-880) (-1000) 880 1000 (-1000) (-1000) 1000 1000 1000 1000 410 410)
(.fork 0 2
(.fork 2 4
(G 5050 173129 (-49726) 86760 33 (-870) 870 (-1000) 1000 (-1000) (-1000) 1000 450 450 1000 1000 1000)
(.fork 1 2
(.fork 2 3
(G 5050 173129 (-50125) 86530 316 (-870) 870 (-1000) 1000 (-1000) (-1000) 1000 450 450 1000 1000 1000)
(.fork 2 5
(G 5124 173002 (-50183) 86497 4 (-870) 870 (-1000) 1000 (-1000) (-1000) 1000 450 450 1000 1000 1000)
(.fork 0 3
(.fork 2 4
(G 5124 173002 (-50092) 86547 597 (-860) 860 (-1000) 1000 (-1000) (-1000) 1000 450 450 1000 1000 1000)
(.fork 1 2
(.fork 2 3
(G 5124 173002 (-50292) 86430 742 (-860) 860 (-1000) 1000 (-1000) (-1000) 1000 450 450 1000 1000 1000)
(.fork 0 2
(.fork 2 5
(G 5161 172938 (-50733) 1754 86157 (-850) (-1000) 850 1000 (-1000) (-1000) 1000 1000 1000 1000 430 430)
(G 5161 172938 (-50545) 86272 1561 (-847) 847 (-1000) 1000 (-1000) (-1000) 1000 437 437 1000 1000 1000))
(G 5161 172938 (-50339) 86404 580 (-860) 860 (-1000) 1000 (-1000) (-1000) 1000 450 450 1000 1000 1000)))
(G 5124 173002 (-50194) 86486 774 (-860) 860 (-1000) 1000 (-1000) (-1000) 1000 450 450 1000 1000 1000)))
(.fork 0 2
(.fork 2 4
(G 5124 173002 (-50136) 86523 405 (-860) 860 (-1000) 1000 (-1000) (-1000) 1000 450 450 1000 1000 1000)
(.fork 1 2
(.fork 2 3
(G 5161 172938 (-50313) 86420 452 (-860) 860 (-1000) 1000 (-1000) (-1000) 1000 450 450 1000 1000 1000)
(.fork 2 5
(G 5161 172938 (-50698) 1763 86178 (-850) (-1000) 850 1000 (-1000) (-1000) 1000 1000 1000 1000 430 430)
(G 5161 172938 (-50520) 86288 1433 (-847) 847 (-1000) 1000 (-1000) (-1000) 1000 437 437 1000 1000 1000)))
(G 5124 173002 (-50239) 86462 581 (-860) 860 (-1000) 1000 (-1000) (-1000) 1000 450 450 1000 1000 1000)))
(G 5124 173002 (-50040) 86579 341 (-860) 860 (-1000) 1000 (-1000) (-1000) 1000 450 450 1000 1000 1000)))))
(G 5050 173129 (-49929) 86643 380 (-870) 870 (-1000) 1000 (-1000) (-1000) 1000 450 450 1000 1000 1000)))
(G 5050 173129 (-49535) 86870 (-90) (-870) 870 (-1000) 1000 (-1000) (-1000) 1000 450 450 1000 1000 1000)))
theorem k8363 : Valid (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (root ![0,1,4,3,2] 2) 5 0) 0 4) 4 1) 1 3) 2 3) 5 3) 0 3) 4 3) 1 3) 5 3) 3 2) 5 2) 2 3) 0 3) 4 3) 4 2) 0 2) 5 3) 2 3) 0 3) 4 3) 2 3) 3 5) 1 5) := sound (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (root ![0,1,4,3,2] 2) 5 0) 0 4) 4 1) 1 3) 2 3) 5 3) 0 3) 4 3) 1 3) 5 3) 3 2) 5 2) 2 3) 0 3) 4 3) 4 2) 0 2) 5 3) 2 3) 0 3) 4 3) 2 3) 3 5) 1 5) w8362 (by decide +kernel)
def w8364 : Proof := (.fork 1 4
(.fork 2 4
(G 5050 173129 (-50066) 86564 231 (-870) 870 (-1000) 1000 (-1000) (-1000) 1000 450 450 1000 1000 1000)
(.fork 2 5
(G 5050 173129 (-50270) 86444 577 (-870) 870 (-1000) 1000 (-1000) (-1000) 1000 450 450 1000 1000 1000)
(.fork 2 3
(G 5050 173129 (-50466) 86331 515 (-870) 870 (-1000) 1000 (-1000) (-1000) 1000 450 450 1000 1000 1000)
(.fork 1 2
(.fork 0 2
(.fork 2 4
(G 5124 173002 (-50331) 86408 632 (-860) 860 (-1000) 1000 (-1000) (-1000) 1000 450 450 1000 1000 1000)
(.fork 2 5
(G 5124 173002 (-50433) 86347 808 (-860) 860 (-1000) 1000 (-1000) (-1000) 1000 450 450 1000 1000 1000)
(.fork 2 3
(G 5124 173002 (-50531) 86290 777 (-860) 860 (-1000) 1000 (-1000) (-1000) 1000 450 450 1000 1000 1000)
(G 5124 173002 (-50608) 86233 1628 (-847) 847 (-1000) 1000 (-1000) (-1000) 1000 437 437 1000 1000 1000))))
(G 5050 173129 (-50317) 86415 805 (-860) 860 (-1000) 1000 (-1000) (-1000) 1000 450 450 1000 1000 1000))
(G 5050 173129 (-50258) 86449 826 (-860) 860 (-1000) 1000 (-1000) (-1000) 1000 450 450 1000 1000 1000)))))
(.fork 1 2
(.fork 2 5
(.fork 1 3
(G 5050 173129 (-50349) 86395 918 (-870) 870 (-1000) 1000 (-1000) (-1000) 1000 450 450 1000 1000 1000)
(G 5050 173129 (-39802) 57425 71541 (-1000) 1000 (-1000) (-1000) 1000 (-1000) 1000 (-1000) (-1000) (-1000) (-1000) 1000))
(.fork 2 3
(.fork 1 3
(G 5050 173129 (-50545) 86281 855 (-870) 870 (-1000) 1000 (-1000) (-1000) 1000 450 450 1000 1000 1000)
(G 5050 173129 (-50773) 86122 2253 (-850) 850 (-1000) 1000 (-1000) (-1000) 1000 430 430 1000 1000 1000))
(.fork 2 4
(G 5050 173129 (-50820) 86099 2065 (-850) 850 (-1000) 1000 (-1000) (-1000) 1000 430 430 1000 1000 1000)
(.fork 0 2
(.fork 1 2
(.fork 2 5
(.fork 1 5
(G 5124 173002 (-50459) 86330 964 (-860) 860 (-1000) 1000 (-1000) (-1000) 1000 450 450 1000 1000 1000)
(.fork 1 3
(G 5124 173002 (-50573) 86264 976 (-860) 860 (-1000) 1000 (-1000) (-1000) 1000 450 450 1000 1000 1000)
(G 5124 173002 (-50811) 2263 86100 (-847) (-1000) 847 1000 (-1000) (-1000) 1000 1000 1000 1000 433 433)))
(.fork 2 3
(.fork 1 3
(G 5124 173002 (-50571) 86265 949 (-860) 860 (-1000) 1000 (-1000) (-1000) 1000 450 450 1000 1000 1000)
(G 5124 173002 (-50810) 2237 86101 (-847) (-1000) 847 1000 (-1000) (-1000) 1000 1000 1000 1000 433 433))
(G 5124 173002 (-50730) 86159 1778 (-847) 847 (-1000) 1000 (-1000) (-1000) 1000 437 437 1000 1000 1000)))
(.fork 1 5
(.fork 2 5
(G 5087 173066 (-50501) 86305 1084 (-860) 860 (-1000) 1000 (-1000) (-1000) 1000 450 450 1000 1000 1000)
(.fork 2 3
(G 5087 173066 (-50615) 86238 1095 (-860) 860 (-1000) 1000 (-1000) (-1000) 1000 450 450 1000 1000 1000)
(G 5087 173066 (-50850) 2380 86073 (-847) (-1000) 847 1000 (-1000) (-1000) 1000 1000 1000 1000 433 433)))
(.fork 1 3
(.fork 2 3
(G 5087 173066 (-50644) 86220 1154 (-860) 860 (-1000) 1000 (-1000) (-1000) 1000 450 450 1000 1000 1000)
(G 5087 173066 (-50878) 2437 86055 (-847) (-1000) 847 1000 (-1000) (-1000) 1000 1000 1000 1000 433 433))
(G 5050 173129 (-51050) 85958 2272 (-847) 847 (-1000) 1000 (-1000) (-1000) 1000 432 432 1000 1000 1000))))
(G 5050 173129 (-50881) 86064 2047 (-850) 850 (-1000) 1000 (-1000) (-1000) 1000 430 430 1000 1000 1000)))))
(.fork 1 3
(.fork 2 3
(G 4975 173259 (-50461) 86327 1187 (-870) 870 (-1000) 1000 (-1000) (-1000) 1000 450 450 1000 1000 1000)
(G 4975 173259 (-39996) 71725 57060 (-1000) 1000 (-1000) (-1000) 1000 (-1000) (-1000) (-1000) 1000 1000 (-1000) (-1000)))
(G 4900 173388 (-40049) 57289 71513 (-1000) 1000 (-1000) (-1000) 1000 (-1000) 1000 (-1000) (-1000) (-1000) (-1000) 1000))))
theorem k8365 : Valid (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (root ![0,1,4,3,2] 2) 5 0) 0 4) 4 1) 1 3) 2 3) 5 3) 0 3) 4 3) 1 3) 5 3) 3 2) 5 2) 2 3) 0 3) 4 3) 4 2) 0 2) 5 3) 2 3) 0 3) 4 3) 2 3) 3 5) 5 1) 0 1) := sound (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (root ![0,1,4,3,2] 2) 5 0) 0 4) 4 1) 1 3) 2 3) 5 3) 0 3) 4 3) 1 3) 5 3) 3 2) 5 2) 2 3) 0 3) 4 3) 4 2) 0 2) 5 3) 2 3) 0 3) 4 3) 2 3) 3 5) 5 1) 0 1) w8364 (by decide +kernel)
def w8366 : Proof := (.fork 0 2
(.fork 2 4
(G 5050 173129 (-49999) 86603 61 (-870) 870 (-1000) 1000 (-1000) (-1000) 1000 450 450 1000 1000 1000)
(.fork 2 5
(G 5050 173129 (-50202) 86485 406 (-870) 870 (-1000) 1000 (-1000) (-1000) 1000 450 450 1000 1000 1000)
(.fork 2 3
(G 5050 173129 (-50398) 86371 344 (-870) 870 (-1000) 1000 (-1000) (-1000) 1000 450 450 1000 1000 1000)
(.fork 1 2
(.fork 0 3
(.fork 2 4
(G 5124 173002 (-50228) 86469 609 (-860) 860 (-1000) 1000 (-1000) (-1000) 1000 450 450 1000 1000 1000)
(.fork 2 5
(G 5124 173002 (-50330) 86408 786 (-860) 860 (-1000) 1000 (-1000) (-1000) 1000 450 450 1000 1000 1000)
(.fork 2 3
(G 5124 173002 (-50428) 86351 754 (-860) 860 (-1000) 1000 (-1000) (-1000) 1000 450 450 1000 1000 1000)
(.fork 0 2
(G 5124 173002 (-50588) 86245 1608 (-847) 847 (-1000) 1000 (-1000) (-1000) 1000 437 437 1000 1000 1000)
(G 5124 173002 (-50484) 86319 627 (-860) 860 (-1000) 1000 (-1000) (-1000) 1000 450 450 1000 1000 1000)))))
(.fork 0 2
(.fork 2 4
(G 5124 173002 (-50271) 86444 419 (-860) 860 (-1000) 1000 (-1000) (-1000) 1000 450 450 1000 1000 1000)
(.fork 2 5
(G 5124 173002 (-50374) 86384 594 (-860) 860 (-1000) 1000 (-1000) (-1000) 1000 450 450 1000 1000 1000)
(.fork 2 3
(G 5124 173002 (-50458) 86335 499 (-860) 860 (-1000) 1000 (-1000) (-1000) 1000 450 450 1000 1000 1000)
(G 5124 173002 (-50564) 86262 1480 (-847) 847 (-1000) 1000 (-1000) (-1000) 1000 437 437 1000 1000 1000))))
(G 5124 173002 (-50175) 86501 355 (-860) 860 (-1000) 1000 (-1000) (-1000) 1000 450 450 1000 1000 1000)))
(G 5050 173129 (-50189) 86491 655 (-860) 860 (-1000) 1000 (-1000) (-1000) 1000 450 450 1000 1000 1000)))))
(G 5050 173129 (-49807) 86714 (-61) (-870) 870 (-1000) 1000 (-1000) (-1000) 1000 450 450 1000 1000 1000))
theorem k8367 : Valid (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (root ![0,1,4,3,2] 2) 5 0) 0 4) 4 1) 1 3) 2 3) 5 3) 0 3) 4 3) 1 3) 5 3) 3 2) 5 2) 2 3) 0 3) 4 3) 4 2) 0 2) 5 3) 2 3) 0 3) 4 3) 2 3) 3 5) 5 1) 1 0) := sound (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (root ![0,1,4,3,2] 2) 5 0) 0 4) 4 1) 1 3) 2 3) 5 3) 0 3) 4 3) 1 3) 5 3) 3 2) 5 2) 2 3) 0 3) 4 3) 4 2) 0 2) 5 3) 2 3) 0 3) 4 3) 2 3) 3 5) 5 1) 1 0) w8366 (by decide +kernel)
theorem k8368 : Valid (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (root ![0,1,4,3,2] 2) 5 0) 0 4) 4 1) 1 3) 2 3) 5 3) 0 3) 4 3) 1 3) 5 3) 3 2) 5 2) 2 3) 0 3) 4 3) 4 2) 0 2) 5 3) 2 3) 0 3) 4 3) 2 3) 3 5) 5 1) := glue (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (root ![0,1,4,3,2] 2) 5 0) 0 4) 4 1) 1 3) 2 3) 5 3) 0 3) 4 3) 1 3) 5 3) 3 2) 5 2) 2 3) 0 3) 4 3) 4 2) 0 2) 5 3) 2 3) 0 3) 4 3) 2 3) 3 5) 5 1) 0 1 k8365 k8367 (by decide +kernel)
theorem k8369 : Valid (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (root ![0,1,4,3,2] 2) 5 0) 0 4) 4 1) 1 3) 2 3) 5 3) 0 3) 4 3) 1 3) 5 3) 3 2) 5 2) 2 3) 0 3) 4 3) 4 2) 0 2) 5 3) 2 3) 0 3) 4 3) 2 3) 3 5) := glue (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (root ![0,1,4,3,2] 2) 5 0) 0 4) 4 1) 1 3) 2 3) 5 3) 0 3) 4 3) 1 3) 5 3) 3 2) 5 2) 2 3) 0 3) 4 3) 4 2) 0 2) 5 3) 2 3) 0 3) 4 3) 2 3) 3 5) 1 5 k8363 k8368 (by decide +kernel)
def w8370 : Proof := (.fork 1 4
(.fork 2 4
(G 5050 173129 (-50390) 86376 215 (-870) 870 (-1000) 1000 (-1000) (-1000) 1000 450 450 1000 1000 1000)
(.fork 2 5
(G 5050 173129 (-50623) 86238 590 (-870) 870 (-1000) 1000 (-1000) (-1000) 1000 450 450 1000 1000 1000)
(.fork 2 3
(G 5050 173129 (-50441) 86341 931 (-860) 860 (-1000) 1000 (-1000) (-1000) 1000 450 450 1000 1000 1000)
(.fork 0 2
(.fork 1 2
(.fork 2 4
(G 5124 173002 (-50107) 86539 402 (-860) 860 (-1000) 1000 (-1000) (-1000) 1000 460 460 1000 1000 1000)
(.fork 2 5
(G 5124 173002 (-50609) 86244 815 (-860) 860 (-1000) 1000 (-1000) (-1000) 1000 450 450 1000 1000 1000)
(G 5124 173002 (-50683) 86189 1662 (-847) 847 (-1000) 1000 (-1000) (-1000) 1000 437 437 1000 1000 1000)))
(G 5050 173129 (-50482) 86319 795 (-860) 860 (-1000) 1000 (-1000) (-1000) 1000 450 450 1000 1000 1000))
(G 5050 173129 (-50473) 86324 879 (-860) 860 (-1000) 1000 (-1000) (-1000) 1000 450 450 1000 1000 1000)))))
(.fork 1 2
(.fork 2 5
(.fork 1 5
(G 5050 173129 (-50702) 86188 928 (-870) 870 (-1000) 1000 (-1000) (-1000) 1000 450 450 1000 1000 1000)
(G 5050 173129 (-50920) 86034 2315 (-850) 850 (-1000) 1000 (-1000) (-1000) 1000 430 430 1000 1000 1000))
(.fork 2 3
(G 5050 173129 (-50994) 85994 2158 (-850) 850 (-1000) 1000 (-1000) (-1000) 1000 430 430 1000 1000 1000)
(.fork 0 2
(.fork 2 4
(G 5050 173129 (-51041) 85969 2032 (-850) 850 (-1000) 1000 (-1000) (-1000) 1000 430 430 1000 1000 1000)
(.fork 1 2
(.fork 2 5
(.fork 1 5
(G 5124 173002 (-50649) 86219 986 (-860) 860 (-1000) 1000 (-1000) (-1000) 1000 450 450 1000 1000 1000)
(G 5124 173002 (-50869) 2410 86061 (-847) (-1000) 847 1000 (-1000) (-1000) 1000 1000 1000 1000 433 433))
(G 5124 173002 (-50804) 86114 1811 (-847) 847 (-1000) 1000 (-1000) (-1000) 1000 437 437 1000 1000 1000))
(.fork 1 5
(.fork 2 5
(G 5087 173066 (-50691) 86193 1105 (-860) 860 (-1000) 1000 (-1000) (-1000) 1000 450 450 1000 1000 1000)
(G 5087 173066 (-50972) 86008 2127 (-847) 847 (-1000) 1000 (-1000) (-1000) 1000 432 432 1000 1000 1000))
(G 5050 173129 (-51094) 85933 2221 (-847) 847 (-1000) 1000 (-1000) (-1000) 1000 432 432 1000 1000 1000))))
(G 5050 173129 (-51028) 85975 2110 (-850) 850 (-1000) 1000 (-1000) (-1000) 1000 430 430 1000 1000 1000))))
(.fork 1 5
(.fork 2 5
(G 4975 173259 (-50786) 86136 1164 (-870) 870 (-1000) 1000 (-1000) (-1000) 1000 450 450 1000 1000 1000)
(G 4975 173259 (-50797) 86096 2666 (-847) 847 (-1000) 1000 (-1000) (-1000) 1000 432 432 1000 1000 1000))
(G 4900 173388 (-50516) 86270 2365 (-850) 850 (-1000) 1000 (-1000) (-1000) 1000 450 450 1000 1000 1000))))
theorem k8371 : Valid (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (root ![0,1,4,3,2] 2) 5 0) 0 4) 4 1) 1 3) 2 3) 5 3) 0 3) 4 3) 1 3) 5 3) 3 2) 5 2) 2 3) 0 3) 4 3) 4 2) 0 2) 5 3) 2 3) 0 3) 4 3) 2 3) 5 3) 0 3) 3 4) := sound (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (root ![0,1,4,3,2] 2) 5 0) 0 4) 4 1) 1 3) 2 3) 5 3) 0 3) 4 3) 1 3) 5 3) 3 2) 5 2) 2 3) 0 3) 4 3) 4 2) 0 2) 5 3) 2 3) 0 3) 4 3) 2 3) 5 3) 0 3) 3 4) w8370 (by decide +kernel)
def w8372 : Proof := (.fork 3 5
(.fork 1 5
(.fork 2 5
(G 4975 173259 (-50918) 86053 1514 (-870) 870 (-1000) 1000 (-1000) (-1000) 1000 450 450 1000 1000 1000)
(.fork 0 3
(.fork 2 4
(G 4975 173259 (-50879) 86079 1353 (-870) 870 (-1000) 1000 (-1000) (-1000) 1000 460 460 1000 1000 1000)
(.fork 1 2
(.fork 2 3
(G 4975 173259 (-51026) 2553 85964 (-860) (-1000) 860 1000 (-1000) (-1000) 1000 1000 1000 1000 450 450)
(.fork 0 2
(.fork 2 5
(G 5013 173193 (-51142) 2326 85902 (-860) (-1000) 860 1000 (-1000) (-1000) 1000 1000 1000 1000 450 450)
(G 5013 173193 (-50905) 86033 2655 (-850) 850 (-1000) 1000 (-1000) (-1000) 1000 450 450 1000 1000 1000))
(G 5013 173193 (-51066) 2460 85943 (-860) (-1000) 860 1000 (-1000) (-1000) 1000 1000 1000 1000 450 450)))
(G 4975 173259 (-50901) 2555 86038 (-860) (-1000) 860 1000 (-1000) (-1000) 1000 1000 1000 1000 450 450)))
(.fork 0 2
(.fork 2 4
(G 4975 173259 (-50483) 86305 1715 (-860) 860 (-1000) 1000 (-1000) (-1000) 1000 460 460 1000 1000 1000)
(.fork 1 2
(.fork 2 3
(G 5013 173193 (-51030) 2473 85964 (-860) (-1000) 860 1000 (-1000) (-1000) 1000 1000 1000 1000 450 450)
(.fork 2 5
(G 5013 173193 (-51106) 2338 85923 (-860) (-1000) 860 1000 (-1000) (-1000) 1000 1000 1000 1000 450 450)
(G 5013 173193 (-50880) 86051 2523 (-850) 850 (-1000) 1000 (-1000) (-1000) 1000 450 450 1000 1000 1000)))
(G 4975 173259 (-50934) 2502 86020 (-860) (-1000) 860 1000 (-1000) (-1000) 1000 1000 1000 1000 450 450)))
(G 4975 173259 (-50385) 86363 1648 (-860) 860 (-1000) 1000 (-1000) (-1000) 1000 460 460 1000 1000 1000))))
(G 4900 173388 (-50669) 86169 2751 (-850) 850 (-1000) 1000 (-1000) (-1000) 1000 450 450 1000 1000 1000))
(G 4900 173388 (-51093) 85913 2908 (-850) 850 (-1000) 1000 (-1000) (-1000) 1000 450 450 1000 1000 1000))
theorem k8373 : Valid (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (root ![0,1,4,3,2] 2) 5 0) 0 4) 4 1) 1 3) 2 3) 5 3) 0 3) 4 3) 1 3) 5 3) 3 2) 5 2) 2 3) 0 3) 4 3) 4 2) 0 2) 5 3) 2 3) 0 3) 4 3) 2 3) 5 3) 0 3) 4 3) 2 3) := sound (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (root ![0,1,4,3,2] 2) 5 0) 0 4) 4 1) 1 3) 2 3) 5 3) 0 3) 4 3) 1 3) 5 3) 3 2) 5 2) 2 3) 0 3) 4 3) 4 2) 0 2) 5 3) 2 3) 0 3) 4 3) 2 3) 5 3) 0 3) 4 3) 2 3) w8372 (by decide +kernel)
def w8374 : Proof := (.fork 1 2
(.fork 2 5
(.fork 3 5
(.fork 1 5
(G 5050 173129 (-50746) 86160 1130 (-870) 870 (-1000) 1000 (-1000) (-1000) 1000 450 450 1000 1000 1000)
(G 5050 173129 (-50962) 86003 2516 (-850) 850 (-1000) 1000 (-1000) (-1000) 1000 430 430 1000 1000 1000))
(.fork 2 3
(.fork 0 3
(.fork 3 4
(G 5050 173129 (-51311) 85793 2583 (-850) 850 (-1000) 1000 (-1000) (-1000) 1000 430 430 1000 1000 1000)
(G 5050 173129 (-50866) 3029 86043 (-848) (-1000) 848 1000 (-1000) (-1000) 1000 1000 1000 1000 441 441))
(G 5050 173129 (-51215) 85852 2518 (-850) 850 (-1000) 1000 (-1000) (-1000) 1000 430 430 1000 1000 1000))
(G 5050 173129 (-51059) 85947 2484 (-850) 850 (-1000) 1000 (-1000) (-1000) 1000 430 430 1000 1000 1000)))
(.fork 2 4
(.fork 3 5
(G 5050 173129 (-51106) 85924 2296 (-850) 850 (-1000) 1000 (-1000) (-1000) 1000 430 430 1000 1000 1000)
(G 5050 173129 (-50627) 86214 2022 (-850) 850 (-1000) 1000 (-1000) (-1000) 1000 450 450 1000 1000 1000))
(.fork 0 2
(.fork 2 3
(.fork 3 5
(.fork 1 5
(.fork 2 5
(G 5087 173066 (-50757) 86152 1282 (-860) 860 (-1000) 1000 (-1000) (-1000) 1000 450 450 1000 1000 1000)
(G 5087 173066 (-50524) 86279 1824 (-850) 850 (-1000) 1000 (-1000) (-1000) 1000 450 450 1000 1000 1000))
(G 5050 173129 (-50637) 86211 1904 (-850) 850 (-1000) 1000 (-1000) (-1000) 1000 450 450 1000 1000 1000))
(G 5050 173129 (-50793) 86117 1989 (-850) 850 (-1000) 1000 (-1000) (-1000) 1000 450 450 1000 1000 1000))
(.fork 1 2
(.fork 2 5
(G 5124 173002 (-50789) 2090 86117 (-850) (-1000) 850 1000 (-1000) (-1000) 1000 1000 1000 1000 440 440)
(G 5124 173002 (-50924) 86041 1907 (-847) 847 (-1000) 1000 (-1000) (-1000) 1000 437 437 1000 1000 1000))
(.fork 1 5
(.fork 3 5
(.fork 2 5
(G 5087 173066 (-50713) 86179 1207 (-860) 860 (-1000) 1000 (-1000) (-1000) 1000 450 450 1000 1000 1000)
(G 5087 173066 (-50994) 85992 2229 (-847) 847 (-1000) 1000 (-1000) (-1000) 1000 432 432 1000 1000 1000))
(G 5087 173066 (-50922) 86037 2144 (-847) 847 (-1000) 1000 (-1000) (-1000) 1000 437 437 1000 1000 1000))
(G 5050 173129 (-50928) 86034 2092 (-848) 848 (-1000) 1000 (-1000) (-1000) 1000 441 441 1000 1000 1000))))
(.fork 3 5
(G 5050 173129 (-51140) 85905 2248 (-850) 850 (-1000) 1000 (-1000) (-1000) 1000 430 430 1000 1000 1000)
(G 5050 173129 (-50661) 86195 1972 (-850) 850 (-1000) 1000 (-1000) (-1000) 1000 450 450 1000 1000 1000)))))
(.fork 1 5
(.fork 3 5
(.fork 2 5
(G 4975 173259 (-50830) 86107 1367 (-870) 870 (-1000) 1000 (-1000) (-1000) 1000 450 450 1000 1000 1000)
(G 4975 173259 (-50676) 86170 2565 (-850) 850 (-1000) 1000 (-1000) (-1000) 1000 440 440 1000 1000 1000))
(.fork 0 3
(.fork 3 4
(G 4975 173259 (-50903) 86036 2582 (-850) 850 (-1000) 1000 (-1000) (-1000) 1000 440 440 1000 1000 1000)
(.fork 1 3
(.fork 3 5
(G 5013 173193 (-51067) 2941 85928 (-850) (-1000) 850 1000 (-1000) (-1000) 1000 1000 1000 1000 440 440)
(G 5013 173193 (-50909) 86036 2462 (-850) 850 (-1000) 1000 (-1000) (-1000) 1000 450 450 1000 1000 1000))
(G 4975 173259 (-50982) 3034 85974 (-850) (-1000) 850 1000 (-1000) (-1000) 1000 1000 1000 1000 440 440)))
(G 4975 173259 (-50806) 86095 2516 (-850) 850 (-1000) 1000 (-1000) (-1000) 1000 440 440 1000 1000 1000)))
(G 4900 173388 (-50757) 86123 2560 (-850) 850 (-1000) 1000 (-1000) (-1000) 1000 450 450 1000 1000 1000)))
theorem k8375 : Valid (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (root ![0,1,4,3,2] 2) 5 0) 0 4) 4 1) 1 3) 2 3) 5 3) 0 3) 4 3) 1 3) 5 3) 3 2) 5 2) 2 3) 0 3) 4 3) 4 2) 0 2) 5 3) 2 3) 0 3) 4 3) 2 3) 5 3) 0 3) 4 3) 3 2) := sound (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (root ![0,1,4,3,2] 2) 5 0) 0 4) 4 1) 1 3) 2 3) 5 3) 0 3) 4 3) 1 3) 5 3) 3 2) 5 2) 2 3) 0 3) 4 3) 4 2) 0 2) 5 3) 2 3) 0 3) 4 3) 2 3) 5 3) 0 3) 4 3) 3 2) w8374 (by decide +kernel)
theorem k8376 : Valid (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (root ![0,1,4,3,2] 2) 5 0) 0 4) 4 1) 1 3) 2 3) 5 3) 0 3) 4 3) 1 3) 5 3) 3 2) 5 2) 2 3) 0 3) 4 3) 4 2) 0 2) 5 3) 2 3) 0 3) 4 3) 2 3) 5 3) 0 3) 4 3) := glue (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (root ![0,1,4,3,2] 2) 5 0) 0 4) 4 1) 1 3) 2 3) 5 3) 0 3) 4 3) 1 3) 5 3) 3 2) 5 2) 2 3) 0 3) 4 3) 4 2) 0 2) 5 3) 2 3) 0 3) 4 3) 2 3) 5 3) 0 3) 4 3) 2 3 k8373 k8375 (by decide +kernel)
theorem k8377 : Valid (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (root ![0,1,4,3,2] 2) 5 0) 0 4) 4 1) 1 3) 2 3) 5 3) 0 3) 4 3) 1 3) 5 3) 3 2) 5 2) 2 3) 0 3) 4 3) 4 2) 0 2) 5 3) 2 3) 0 3) 4 3) 2 3) 5 3) 0 3) := glue (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (root ![0,1,4,3,2] 2) 5 0) 0 4) 4 1) 1 3) 2 3) 5 3) 0 3) 4 3) 1 3) 5 3) 3 2) 5 2) 2 3) 0 3) 4 3) 4 2) 0 2) 5 3) 2 3) 0 3) 4 3) 2 3) 5 3) 0 3) 3 4 k8371 k8376 (by decide +kernel)
def w8378 : Proof := (.fork 0 1
(.fork 1 4
(.fork 2 4
(G 5050 173129 (-50330) 86411 153 (-870) 870 (-1000) 1000 (-1000) (-1000) 1000 450 450 1000 1000 1000)
(.fork 2 5
(G 5050 173129 (-50562) 86274 527 (-870) 870 (-1000) 1000 (-1000) (-1000) 1000 450 450 1000 1000 1000)
(.fork 2 3
(G 5050 173129 (-50379) 86378 868 (-860) 860 (-1000) 1000 (-1000) (-1000) 1000 450 450 1000 1000 1000)
(.fork 1 2
(.fork 0 2
(.fork 2 4
(G 5124 173002 (-50077) 86557 369 (-860) 860 (-1000) 1000 (-1000) (-1000) 1000 460 460 1000 1000 1000)
(.fork 2 5
(G 5124 173002 (-50579) 86262 783 (-860) 860 (-1000) 1000 (-1000) (-1000) 1000 450 450 1000 1000 1000)
(G 5124 173002 (-50654) 86206 1631 (-847) 847 (-1000) 1000 (-1000) (-1000) 1000 437 437 1000 1000 1000)))
(G 5050 173129 (-50448) 86339 763 (-860) 860 (-1000) 1000 (-1000) (-1000) 1000 450 450 1000 1000 1000))
(G 5050 173129 (-50389) 86373 784 (-860) 860 (-1000) 1000 (-1000) (-1000) 1000 450 450 1000 1000 1000)))))
(.fork 1 2
(.fork 2 5
(.fork 1 5
(G 5050 173129 (-50642) 86224 865 (-870) 870 (-1000) 1000 (-1000) (-1000) 1000 450 450 1000 1000 1000)
(G 5050 173129 (-50863) 86069 2255 (-850) 850 (-1000) 1000 (-1000) (-1000) 1000 430 430 1000 1000 1000))
(.fork 2 3
(G 5050 173129 (-50935) 86030 2097 (-850) 850 (-1000) 1000 (-1000) (-1000) 1000 430 430 1000 1000 1000)
(.fork 2 4
(G 5050 173129 (-50947) 86025 2020 (-850) 850 (-1000) 1000 (-1000) (-1000) 1000 430 430 1000 1000 1000)
(.fork 0 2
(.fork 1 2
(.fork 2 5
(.fork 1 5
(G 5124 173002 (-50619) 86237 954 (-860) 860 (-1000) 1000 (-1000) (-1000) 1000 450 450 1000 1000 1000)
(G 5124 173002 (-50845) 2378 86076 (-847) (-1000) 847 1000 (-1000) (-1000) 1000 1000 1000 1000 433 433))
(G 5124 173002 (-50775) 86132 1780 (-847) 847 (-1000) 1000 (-1000) (-1000) 1000 437 437 1000 1000 1000))
(.fork 1 5
(.fork 2 5
(G 5087 173066 (-50661) 86211 1073 (-860) 860 (-1000) 1000 (-1000) (-1000) 1000 450 450 1000 1000 1000)
(G 5087 173066 (-50943) 86026 2097 (-847) 847 (-1000) 1000 (-1000) (-1000) 1000 432 432 1000 1000 1000))
(G 5050 173129 (-51065) 85951 2190 (-847) 847 (-1000) 1000 (-1000) (-1000) 1000 432 432 1000 1000 1000)))
(G 5050 173129 (-51008) 85989 2002 (-850) 850 (-1000) 1000 (-1000) (-1000) 1000 430 430 1000 1000 1000)))))
(.fork 1 5
(.fork 2 5
(G 4975 173259 (-50726) 86172 1101 (-870) 870 (-1000) 1000 (-1000) (-1000) 1000 450 450 1000 1000 1000)
(G 4975 173259 (-50740) 86132 2606 (-847) 847 (-1000) 1000 (-1000) (-1000) 1000 432 432 1000 1000 1000))
(G 4900 173388 (-50457) 86306 2302 (-850) 850 (-1000) 1000 (-1000) (-1000) 1000 450 450 1000 1000 1000))))
(.fork 0 2
(.fork 2 4
(G 5050 173129 (-50262) 86451 (-16) (-870) 870 (-1000) 1000 (-1000) (-1000) 1000 450 450 1000 1000 1000)
(.fork 2 5
(G 5050 173129 (-50495) 86314 358 (-870) 870 (-1000) 1000 (-1000) (-1000) 1000 450 450 1000 1000 1000)
(.fork 2 3
(G 5050 173129 (-50313) 86418 699 (-860) 860 (-1000) 1000 (-1000) (-1000) 1000 450 450 1000 1000 1000)
(.fork 1 2
(.fork 0 5
(.fork 2 4
(G 5124 173002 (-49973) 86618 347 (-860) 860 (-1000) 1000 (-1000) (-1000) 1000 460 460 1000 1000 1000)
(.fork 2 5
(G 5124 173002 (-50476) 86323 760 (-860) 860 (-1000) 1000 (-1000) (-1000) 1000 450 450 1000 1000 1000)
(.fork 0 2
(G 5124 173002 (-50634) 86218 1611 (-847) 847 (-1000) 1000 (-1000) (-1000) 1000 437 437 1000 1000 1000)
(G 5124 173002 (-50532) 86291 633 (-860) 860 (-1000) 1000 (-1000) (-1000) 1000 450 450 1000 1000 1000))))
(.fork 0 2
(.fork 2 4
(G 5124 173002 (-50017) 86593 154 (-860) 860 (-1000) 1000 (-1000) (-1000) 1000 460 460 1000 1000 1000)
(.fork 2 5
(G 5124 173002 (-50506) 86307 506 (-860) 860 (-1000) 1000 (-1000) (-1000) 1000 450 450 1000 1000 1000)
(G 5124 173002 (-50610) 86235 1484 (-847) 847 (-1000) 1000 (-1000) (-1000) 1000 437 437 1000 1000 1000)))
(G 5124 173002 (-49920) 86649 90 (-860) 860 (-1000) 1000 (-1000) (-1000) 1000 460 460 1000 1000 1000)))
(G 5050 173129 (-50320) 86415 614 (-860) 860 (-1000) 1000 (-1000) (-1000) 1000 450 450 1000 1000 1000)))))
(G 5050 173129 (-50070) 86562 (-138) (-870) 870 (-1000) 1000 (-1000) (-1000) 1000 450 450 1000 1000 1000)))
theorem k8379 : Valid (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (root ![0,1,4,3,2] 2) 5 0) 0 4) 4 1) 1 3) 2 3) 5 3) 0 3) 4 3) 1 3) 5 3) 3 2) 5 2) 2 3) 0 3) 4 3) 4 2) 0 2) 5 3) 2 3) 0 3) 4 3) 2 3) 5 3) 3 0) := sound (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (root ![0,1,4,3,2] 2) 5 0) 0 4) 4 1) 1 3) 2 3) 5 3) 0 3) 4 3) 1 3) 5 3) 3 2) 5 2) 2 3) 0 3) 4 3) 4 2) 0 2) 5 3) 2 3) 0 3) 4 3) 2 3) 5 3) 3 0) w8378 (by decide +kernel)
theorem k8380 : Valid (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (root ![0,1,4,3,2] 2) 5 0) 0 4) 4 1) 1 3) 2 3) 5 3) 0 3) 4 3) 1 3) 5 3) 3 2) 5 2) 2 3) 0 3) 4 3) 4 2) 0 2) 5 3) 2 3) 0 3) 4 3) 2 3) 5 3) := glue (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (root ![0,1,4,3,2] 2) 5 0) 0 4) 4 1) 1 3) 2 3) 5 3) 0 3) 4 3) 1 3) 5 3) 3 2) 5 2) 2 3) 0 3) 4 3) 4 2) 0 2) 5 3) 2 3) 0 3) 4 3) 2 3) 5 3) 0 3 k8377 k8379 (by decide +kernel)
theorem k8381 : Valid (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (root ![0,1,4,3,2] 2) 5 0) 0 4) 4 1) 1 3) 2 3) 5 3) 0 3) 4 3) 1 3) 5 3) 3 2) 5 2) 2 3) 0 3) 4 3) 4 2) 0 2) 5 3) 2 3) 0 3) 4 3) 2 3) := glue (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (root ![0,1,4,3,2] 2) 5 0) 0 4) 4 1) 1 3) 2 3) 5 3) 0 3) 4 3) 1 3) 5 3) 3 2) 5 2) 2 3) 0 3) 4 3) 4 2) 0 2) 5 3) 2 3) 0 3) 4 3) 2 3) 3 5 k8369 k8380 (by decide +kernel)
def w8382 : Proof := (G 5197 172876 (-38653) 58174 71566 (-1000) 1000 (-1000) (-1000) 1000 (-1000) 1000 (-1000) (-1000) (-1000) (-1000) 1000)
theorem k8383 : Valid (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (root ![0,1,4,3,2] 2) 5 0) 0 4) 4 1) 1 3) 2 3) 5 3) 0 3) 4 3) 1 3) 5 3) 3 2) 5 2) 2 3) 0 3) 4 3) 4 2) 0 2) 5 3) 2 3) 0 3) 4 3) 3 2) 1 2) 2 5) 3 5) := sound (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (root ![0,1,4,3,2] 2) 5 0) 0 4) 4 1) 1 3) 2 3) 5 3) 0 3) 4 3) 1 3) 5 3) 3 2) 5 2) 2 3) 0 3) 4 3) 4 2) 0 2) 5 3) 2 3) 0 3) 4 3) 3 2) 1 2) 2 5) 3 5) w8382 (by decide +kernel)
def w8384 : Proof := (G 5197 172876 (-39171) 58045 71389 (-1000) (-1000) 1000 (-1000) (-1000) 1000 1000 (-1000) (-1000) (-1000) 1000 (-1000))
theorem k8385 : Valid (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (root ![0,1,4,3,2] 2) 5 0) 0 4) 4 1) 1 3) 2 3) 5 3) 0 3) 4 3) 1 3) 5 3) 3 2) 5 2) 2 3) 0 3) 4 3) 4 2) 0 2) 5 3) 2 3) 0 3) 4 3) 3 2) 1 2) 2 5) 5 3) 0 3) 3 4) := sound (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (root ![0,1,4,3,2] 2) 5 0) 0 4) 4 1) 1 3) 2 3) 5 3) 0 3) 4 3) 1 3) 5 3) 3 2) 5 2) 2 3) 0 3) 4 3) 4 2) 0 2) 5 3) 2 3) 0 3) 4 3) 3 2) 1 2) 2 5) 5 3) 0 3) 3 4) w8384 (by decide +kernel)
def w8386 : Proof := (.fork 1 5
(G 5197 172876 (-51049) 1533 85975 (-860) (-1000) 860 1000 (-1000) (-1000) 1000 1000 1000 1000 410 410)
(.fork 2 4
(.fork 0 1
(.fork 1 4
(G 5197 172876 (-50326) 86413 267 (-860) 860 (-1000) 1000 (-1000) (-1000) 1000 440 440 1000 1000 1000)
(.fork 1 3
(G 5197 172876 (-50384) 86379 365 (-860) 860 (-1000) 1000 (-1000) (-1000) 1000 440 440 1000 1000 1000)
(G 5197 172876 (-39309) 57706 71588 (-1000) 1000 (-1000) (-1000) 1000 (-1000) 1000 (-1000) (-1000) (-1000) (-1000) 1000)))
(G 5197 172876 (-50954) 1464 86032 (-860) (-1000) 860 1000 (-1000) (-1000) 1000 1000 1000 1000 420 420))
(.fork 0 2
(.fork 1 2
(G 5197 172876 (-50500) 753 86309 (-860) (-1000) 860 1000 (-1000) (-1000) 1000 1000 1000 1000 430 430)
(.fork 0 1
(.fork 1 3
(G 5197 172876 (-50710) 797 86185 (-860) (-1000) 860 1000 (-1000) (-1000) 1000 1000 1000 1000 430 430)
(G 5197 172876 (-39287) 57695 71608 (-1000) 1000 (-1000) (-1000) 1000 (-1000) 1000 (-1000) (-1000) (-1000) (-1000) 1000))
(G 5197 172876 (-50607) 838 86245 (-860) (-1000) 860 1000 (-1000) (-1000) 1000 1000 1000 1000 430 430)))
(.fork 0 1
(.fork 1 2
(G 5197 172876 (-50630) 961 86230 (-860) (-1000) 860 1000 (-1000) (-1000) 1000 1000 1000 1000 430 430)
(.fork 1 3
(G 5197 172876 (-50733) 919 86170 (-860) (-1000) 860 1000 (-1000) (-1000) 1000 1000 1000 1000 430 430)
(G 5197 172876 (-39302) 57702 71595 (-1000) 1000 (-1000) (-1000) 1000 (-1000) 1000 (-1000) (-1000) (-1000) (-1000) 1000)))
(G 5197 172876 (-50938) 1340 86044 (-860) (-1000) 860 1000 (-1000) (-1000) 1000 1000 1000 1000 420 420)))))
theorem k8387 : Valid (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (root ![0,1,4,3,2] 2) 5 0) 0 4) 4 1) 1 3) 2 3) 5 3) 0 3) 4 3) 1 3) 5 3) 3 2) 5 2) 2 3) 0 3) 4 3) 4 2) 0 2) 5 3) 2 3) 0 3) 4 3) 3 2) 1 2) 2 5) 5 3) 0 3) 4 3) 2 3) 3 5) := sound (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (root ![0,1,4,3,2] 2) 5 0) 0 4) 4 1) 1 3) 2 3) 5 3) 0 3) 4 3) 1 3) 5 3) 3 2) 5 2) 2 3) 0 3) 4 3) 4 2) 0 2) 5 3) 2 3) 0 3) 4 3) 3 2) 1 2) 2 5) 5 3) 0 3) 4 3) 2 3) 3 5) w8386 (by decide +kernel)
def w8388 : Proof := (.fork 2 3
(.fork 0 3
(.fork 3 4
(.fork 1 4
(G 5197 172876 (-50577) 86266 322 (-860) 860 (-1000) 1000 (-1000) (-1000) 1000 440 440 1000 1000 1000)
(.fork 1 5
(G 5197 172876 (-50571) 1573 86256 (-850) (-1000) 850 1000 (-1000) (-1000) 1000 1000 1000 1000 430 430)
(G 5197 172876 (-50534) 86283 1217 (-847) 847 (-1000) 1000 (-1000) (-1000) 1000 432 432 1000 1000 1000)))
(.fork 3 5
(.fork 1 5
(G 5197 172876 (-51024) 1004 85998 (-860) (-1000) 860 1000 (-1000) (-1000) 1000 1000 1000 1000 430 430)
(G 5197 172876 (-50556) 86269 1317 (-847) 847 (-1000) 1000 (-1000) (-1000) 1000 432 432 1000 1000 1000))
(G 5197 172876 (-51024) 85993 1355 (-847) 847 (-1000) 1000 (-1000) (-1000) 1000 432 432 1000 1000 1000)))
(.fork 0 1
(.fork 1 4
(G 5197 172876 (-50547) 86284 291 (-860) 860 (-1000) 1000 (-1000) (-1000) 1000 440 440 1000 1000 1000)
(.fork 1 5
(G 5197 172876 (-50546) 1541 86271 (-850) (-1000) 850 1000 (-1000) (-1000) 1000 1000 1000 1000 430 430)
(G 5197 172876 (-50505) 86301 1186 (-847) 847 (-1000) 1000 (-1000) (-1000) 1000 432 432 1000 1000 1000)))
(G 5197 172876 (-50479) 86324 260 (-860) 860 (-1000) 1000 (-1000) (-1000) 1000 440 440 1000 1000 1000)))
(.fork 2 4
(.fork 0 1
(.fork 1 4
(G 5197 172876 (-50422) 86357 236 (-860) 860 (-1000) 1000 (-1000) (-1000) 1000 440 440 1000 1000 1000)
(.fork 1 2
(G 5197 172876 (-50468) 86330 272 (-860) 860 (-1000) 1000 (-1000) (-1000) 1000 440 440 1000 1000 1000)
(.fork 1 5
(G 5197 172876 (-50507) 1447 86296 (-850) (-1000) 850 1000 (-1000) (-1000) 1000 1000 1000 1000 430 430)
(G 5197 172876 (-50463) 86326 1160 (-847) 847 (-1000) 1000 (-1000) (-1000) 1000 432 432 1000 1000 1000))))
(G 5197 172876 (-50354) 86397 205 (-860) 860 (-1000) 1000 (-1000) (-1000) 1000 440 440 1000 1000 1000))
(.fork 0 2
(.fork 1 2
(G 5197 172876 (-50593) 723 86254 (-860) (-1000) 860 1000 (-1000) (-1000) 1000 1000 1000 1000 430 430)
(.fork 0 1
(.fork 1 4
(G 5197 172876 (-50784) 770 86141 (-860) (-1000) 860 1000 (-1000) (-1000) 1000 1000 1000 1000 430 430)
(.fork 1 5
(G 5197 172876 (-50890) 729 86080 (-860) (-1000) 860 1000 (-1000) (-1000) 1000 1000 1000 1000 430 430)
(G 5197 172876 (-50413) 86355 1176 (-847) 847 (-1000) 1000 (-1000) (-1000) 1000 432 432 1000 1000 1000)))
(G 5197 172876 (-50701) 807 86190 (-860) (-1000) 860 1000 (-1000) (-1000) 1000 1000 1000 1000 430 430)))
(.fork 0 1
(.fork 1 2
(G 5197 172876 (-50724) 930 86176 (-860) (-1000) 860 1000 (-1000) (-1000) 1000 1000 1000 1000 430 430)
(.fork 1 4
(G 5197 172876 (-50807) 892 86127 (-860) (-1000) 860 1000 (-1000) (-1000) 1000 1000 1000 1000 430 430)
(.fork 1 5
(G 5197 172876 (-50913) 851 86065 (-860) (-1000) 860 1000 (-1000) (-1000) 1000 1000 1000 1000 430 430)
(G 5197 172876 (-50445) 86336 1166 (-847) 847 (-1000) 1000 (-1000) (-1000) 1000 432 432 1000 1000 1000))))
(G 5197 172876 (-50317) 86419 213 (-860) 860 (-1000) 1000 (-1000) (-1000) 1000 440 440 1000 1000 1000)))))
theorem k8389 : Valid (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (root ![0,1,4,3,2] 2) 5 0) 0 4) 4 1) 1 3) 2 3) 5 3) 0 3) 4 3) 1 3) 5 3) 3 2) 5 2) 2 3) 0 3) 4 3) 4 2) 0 2) 5 3) 2 3) 0 3) 4 3) 3 2) 1 2) 2 5) 5 3) 0 3) 4 3) 2 3) 5 3) := sound (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (root ![0,1,4,3,2] 2) 5 0) 0 4) 4 1) 1 3) 2 3) 5 3) 0 3) 4 3) 1 3) 5 3) 3 2) 5 2) 2 3) 0 3) 4 3) 4 2) 0 2) 5 3) 2 3) 0 3) 4 3) 3 2) 1 2) 2 5) 5 3) 0 3) 4 3) 2 3) 5 3) w8388 (by decide +kernel)
theorem k8390 : Valid (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (root ![0,1,4,3,2] 2) 5 0) 0 4) 4 1) 1 3) 2 3) 5 3) 0 3) 4 3) 1 3) 5 3) 3 2) 5 2) 2 3) 0 3) 4 3) 4 2) 0 2) 5 3) 2 3) 0 3) 4 3) 3 2) 1 2) 2 5) 5 3) 0 3) 4 3) 2 3) := glue (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (root ![0,1,4,3,2] 2) 5 0) 0 4) 4 1) 1 3) 2 3) 5 3) 0 3) 4 3) 1 3) 5 3) 3 2) 5 2) 2 3) 0 3) 4 3) 4 2) 0 2) 5 3) 2 3) 0 3) 4 3) 3 2) 1 2) 2 5) 5 3) 0 3) 4 3) 2 3) 3 5 k8387 k8389 (by decide +kernel)
def w8391 : Proof := (.fork 1 2
(G 5197 172876 (-50695) 1201 86189 (-860) (-1000) 860 1000 (-1000) (-1000) 1000 1000 1000 1000 410 410)
(.fork 3 4
(G 5197 172876 (-39305) 57840 71482 (-1000) (-1000) 1000 (-1000) (-1000) 1000 1000 (-1000) (-1000) (-1000) 1000 (-1000))
(.fork 1 5
(G 5197 172876 (-50947) 1268 86039 (-860) (-1000) 860 1000 (-1000) (-1000) 1000 1000 1000 1000 410 410)
(.fork 1 3
(G 5197 172876 (-50809) 950 86125 (-860) (-1000) 860 1000 (-1000) (-1000) 1000 1000 1000 1000 420 420)
(G 5197 172876 (-39335) 57739 71547 (-1000) (-1000) 1000 (-1000) (-1000) 1000 1000 (-1000) (-1000) (-1000) 1000 (-1000))))))
theorem k8392 : Valid (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (root ![0,1,4,3,2] 2) 5 0) 0 4) 4 1) 1 3) 2 3) 5 3) 0 3) 4 3) 1 3) 5 3) 3 2) 5 2) 2 3) 0 3) 4 3) 4 2) 0 2) 5 3) 2 3) 0 3) 4 3) 3 2) 1 2) 2 5) 5 3) 0 3) 4 3) 3 2) := sound (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (root ![0,1,4,3,2] 2) 5 0) 0 4) 4 1) 1 3) 2 3) 5 3) 0 3) 4 3) 1 3) 5 3) 3 2) 5 2) 2 3) 0 3) 4 3) 4 2) 0 2) 5 3) 2 3) 0 3) 4 3) 3 2) 1 2) 2 5) 5 3) 0 3) 4 3) 3 2) w8391 (by decide +kernel)
theorem k8393 : Valid (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (root ![0,1,4,3,2] 2) 5 0) 0 4) 4 1) 1 3) 2 3) 5 3) 0 3) 4 3) 1 3) 5 3) 3 2) 5 2) 2 3) 0 3) 4 3) 4 2) 0 2) 5 3) 2 3) 0 3) 4 3) 3 2) 1 2) 2 5) 5 3) 0 3) 4 3) := glue (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (root ![0,1,4,3,2] 2) 5 0) 0 4) 4 1) 1 3) 2 3) 5 3) 0 3) 4 3) 1 3) 5 3) 3 2) 5 2) 2 3) 0 3) 4 3) 4 2) 0 2) 5 3) 2 3) 0 3) 4 3) 3 2) 1 2) 2 5) 5 3) 0 3) 4 3) 2 3 k8390 k8392 (by decide +kernel)
theorem k8394 : Valid (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (root ![0,1,4,3,2] 2) 5 0) 0 4) 4 1) 1 3) 2 3) 5 3) 0 3) 4 3) 1 3) 5 3) 3 2) 5 2) 2 3) 0 3) 4 3) 4 2) 0 2) 5 3) 2 3) 0 3) 4 3) 3 2) 1 2) 2 5) 5 3) 0 3) := glue (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (root ![0,1,4,3,2] 2) 5 0) 0 4) 4 1) 1 3) 2 3) 5 3) 0 3) 4 3) 1 3) 5 3) 3 2) 5 2) 2 3) 0 3) 4 3) 4 2) 0 2) 5 3) 2 3) 0 3) 4 3) 3 2) 1 2) 2 5) 5 3) 0 3) 3 4 k8385 k8393 (by decide +kernel)
def w8395 : Proof := (G 5197 172876 (-39112) 58167 71322 (-1000) (-1000) 1000 (-1000) (-1000) 1000 1000 (-1000) (-1000) (-1000) 1000 (-1000))
theorem k8396 : Valid (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (root ![0,1,4,3,2] 2) 5 0) 0 4) 4 1) 1 3) 2 3) 5 3) 0 3) 4 3) 1 3) 5 3) 3 2) 5 2) 2 3) 0 3) 4 3) 4 2) 0 2) 5 3) 2 3) 0 3) 4 3) 3 2) 1 2) 2 5) 5 3) 3 0) := sound (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (root ![0,1,4,3,2] 2) 5 0) 0 4) 4 1) 1 3) 2 3) 5 3) 0 3) 4 3) 1 3) 5 3) 3 2) 5 2) 2 3) 0 3) 4 3) 4 2) 0 2) 5 3) 2 3) 0 3) 4 3) 3 2) 1 2) 2 5) 5 3) 3 0) w8395 (by decide +kernel)
theorem k8397 : Valid (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (root ![0,1,4,3,2] 2) 5 0) 0 4) 4 1) 1 3) 2 3) 5 3) 0 3) 4 3) 1 3) 5 3) 3 2) 5 2) 2 3) 0 3) 4 3) 4 2) 0 2) 5 3) 2 3) 0 3) 4 3) 3 2) 1 2) 2 5) 5 3) := glue (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (root ![0,1,4,3,2] 2) 5 0) 0 4) 4 1) 1 3) 2 3) 5 3) 0 3) 4 3) 1 3) 5 3) 3 2) 5 2) 2 3) 0 3) 4 3) 4 2) 0 2) 5 3) 2 3) 0 3) 4 3) 3 2) 1 2) 2 5) 5 3) 0 3 k8394 k8396 (by decide +kernel)
theorem k8398 : Valid (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (root ![0,1,4,3,2] 2) 5 0) 0 4) 4 1) 1 3) 2 3) 5 3) 0 3) 4 3) 1 3) 5 3) 3 2) 5 2) 2 3) 0 3) 4 3) 4 2) 0 2) 5 3) 2 3) 0 3) 4 3) 3 2) 1 2) 2 5) := glue (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (root ![0,1,4,3,2] 2) 5 0) 0 4) 4 1) 1 3) 2 3) 5 3) 0 3) 4 3) 1 3) 5 3) 3 2) 5 2) 2 3) 0 3) 4 3) 4 2) 0 2) 5 3) 2 3) 0 3) 4 3) 3 2) 1 2) 2 5) 3 5 k8383 k8397 (by decide +kernel)
def w8399 : Proof := (.fork 0 3
(.fork 3 4
(G 5197 172876 (-39129) 58153 71324 (-1000) (-1000) 1000 (-1000) (-1000) 1000 1000 (-1000) (-1000) (-1000) 1000 (-1000))
(.fork 3 5
(.fork 1 5
(G 5197 172876 (-50792) 86140 335 (-860) 860 (-1000) 1000 (-1000) (-1000) 1000 410 410 1000 1000 1000)
(.fork 1 2
(G 5197 172876 (-50379) 86382 (-119) (-860) 860 (-1000) 1000 (-1000) (-1000) 1000 430 430 1000 1000 1000)
(.fork 3 4
(G 5197 172876 (-39334) 57864 71446 (-1000) (-1000) 1000 (-1000) (-1000) 1000 1000 (-1000) (-1000) (-1000) 1000 (-1000))
(.fork 1 3
(G 5197 172876 (-50489) 86318 156 (-860) 860 (-1000) 1000 (-1000) (-1000) 1000 430 430 1000 1000 1000)
(G 5197 172876 (-39314) 57793 71515 (-1000) (-1000) 1000 (-1000) (-1000) 1000 1000 (-1000) (-1000) (-1000) 1000 (-1000))))))
(.fork 2 3
(.fork 3 5
(.fork 4 5
(.fork 0 5
(.fork 1 5
(G 5233 172814 (-50251) 86457 17 (-860) 860 (-1000) 1000 (-1000) (-1000) 1000 440 440 1000 1000 1000)
(.fork 0 1
(G 5197 172876 (-50397) 86364 1173 (-847) 847 (-1000) 1000 (-1000) (-1000) 1000 427 427 1000 1000 1000)
(G 5215 172845 (-50338) 86403 810 (-850) 850 (-1000) 1000 (-1000) (-1000) 1000 430 430 1000 1000 1000)))
(.fork 0 1
(.fork 1 5
(G 5197 172876 (-50410) 86365 61 (-860) 860 (-1000) 1000 (-1000) (-1000) 1000 440 440 1000 1000 1000)
(G 5197 172876 (-50394) 86365 1187 (-847) 847 (-1000) 1000 (-1000) (-1000) 1000 427 427 1000 1000 1000))
(G 5197 172876 (-50361) 86393 27 (-860) 860 (-1000) 1000 (-1000) (-1000) 1000 440 440 1000 1000 1000)))
(G 5197 172876 (-50354) 86390 1069 (-847) 847 (-1000) 1000 (-1000) (-1000) 1000 427 427 1000 1000 1000))
(G 5197 172876 (-51008) 86007 1052 (-847) 847 (-1000) 1000 (-1000) (-1000) 1000 432 432 1000 1000 1000))
(.fork 1 2
(G 5197 172876 (-50132) 86525 (-392) (-860) 860 (-1000) 1000 (-1000) (-1000) 1000 440 440 1000 1000 1000)
(.fork 4 5
(.fork 0 5
(.fork 1 5
(G 5233 172814 (-50875) 1573 86077 (-850) (-1000) 850 1000 (-1000) (-1000) 1000 1000 1000 1000 410 410)
(.fork 1 2
(G 5233 172814 (-39295) 57821 71503 (-1000) (-1000) 1000 (-1000) (-1000) 1000 1000 (-1000) (-1000) (-1000) 1000 (-1000))
(.fork 1 3
(G 5233 172814 (-39338) 57774 71517 (-1000) (-1000) 1000 (-1000) (-1000) 1000 1000 (-1000) (-1000) (-1000) 1000 (-1000))
(.fork 0 1
(G 5197 172876 (-39307) 57689 71603 (-1000) 1000 (-1000) (-1000) 1000 (-1000) 1000 (-1000) (-1000) (-1000) (-1000) 1000)
(G 5215 172845 (-39366) 57739 71530 (-1000) (-1000) 1000 (-1000) (-1000) 1000 1000 (-1000) (-1000) (-1000) 1000 (-1000))))))
(.fork 0 1
(.fork 1 2
(G 5197 172876 (-50347) 86399 614 (-850) 850 (-1000) 1000 (-1000) (-1000) 1000 430 430 1000 1000 1000)
(.fork 1 5
(G 5197 172876 (-50385) 86376 733 (-850) 850 (-1000) 1000 (-1000) (-1000) 1000 430 430 1000 1000 1000)
(G 5197 172876 (-50358) 86387 1139 (-847) 847 (-1000) 1000 (-1000) (-1000) 1000 427 427 1000 1000 1000)))
(G 5197 172876 (-50310) 86423 (-129) (-860) 860 (-1000) 1000 (-1000) (-1000) 1000 440 440 1000 1000 1000)))
(G 5197 172876 (-50271) 86440 938 (-847) 847 (-1000) 1000 (-1000) (-1000) 1000 427 427 1000 1000 1000))))))
(G 5197 172876 (-39069) 58275 71257 (-1000) (-1000) 1000 (-1000) (-1000) 1000 1000 (-1000) (-1000) (-1000) 1000 (-1000)))
theorem k8400 : Valid (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (root ![0,1,4,3,2] 2) 5 0) 0 4) 4 1) 1 3) 2 3) 5 3) 0 3) 4 3) 1 3) 5 3) 3 2) 5 2) 2 3) 0 3) 4 3) 4 2) 0 2) 5 3) 2 3) 0 3) 4 3) 3 2) 1 2) 5 2) 2 4) := sound (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (root ![0,1,4,3,2] 2) 5 0) 0 4) 4 1) 1 3) 2 3) 5 3) 0 3) 4 3) 1 3) 5 3) 3 2) 5 2) 2 3) 0 3) 4 3) 4 2) 0 2) 5 3) 2 3) 0 3) 4 3) 3 2) 1 2) 5 2) 2 4) w8399 (by decide +kernel)
def w8401 : Proof := (.fork 2 5
(G 5268 172754 (-50541) 86288 (-47) (-860) 860 (-1000) 1000 (-1000) (-1000) 1000 410 410 1000 1000 1000)
(.fork 0 3
(.fork 2 4
(G 5268 172754 (-50111) 86537 (-480) (-860) 860 (-1000) 1000 (-1000) (-1000) 1000 430 430 1000 1000 1000)
(.fork 1 2
(.fork 2 3
(.fork 3 4
(G 5304 172692 (-50663) 86215 520 (-850) 850 (-1000) 1000 (-1000) (-1000) 1000 410 410 1000 1000 1000)
(.fork 3 5
(G 5304 172692 (-50628) 86 86237 (-860) (-1000) 860 1000 (-1000) (-1000) 1000 1000 1000 1000 420 420)
(.fork 0 3
(G 5268 172754 (-50679) 974 86201 (-850) (-1000) 850 1000 (-1000) (-1000) 1000 1000 1000 1000 410 410)
(.fork 0 2
(G 5286 172723 (-50347) (-51) 86401 (-860) (-1000) 860 1000 (-1000) (-1000) 1000 1000 1000 1000 430 430)
(G 5286 172723 (-38967) 57926 71597 (-1000) (-1000) 1000 (-1000) (-1000) 1000 1000 (-1000) (-1000) (-1000) 1000 (-1000))))))
(.fork 0 2
(L 1)
(.fork 0 3
(L 1)
(.fork 0 1
(L 1)
(G 5304 172692 (-38957) 57989 71552 (-1000) (-1000) 1000 (-1000) (-1000) 1000 1000 (-1000) (-1000) 1000 1000 1000)))))
(.fork 3 4
(G 5268 172754 (-38849) 57940 71650 (-1000) 1000 (-1000) (-1000) 1000 (-1000) 1000 (-1000) (-1000) (-1000) (-1000) 1000)
(G 5268 172754 (-50574) 204 86268 (-860) (-1000) 860 1000 (-1000) (-1000) 1000 1000 1000 1000 420 420))))
(.fork 0 2
(.fork 2 4
(G 5268 172754 (-38712) 58070 71619 (-1000) 1000 (-1000) (-1000) 1000 (-1000) 1000 (-1000) (-1000) (-1000) (-1000) 1000)
(.fork 1 2
(.fork 2 3
(.fork 1 3
(G 5304 172692 (-38940) 58017 71538 (-1000) (-1000) 1000 (-1000) (-1000) 1000 1000 (-1000) (-1000) 1000 1000 1000)
(L 1))
(L 1))
(G 5268 172754 (-38822) 57966 71644 (-1000) 1000 (-1000) (-1000) 1000 (-1000) 1000 (-1000) (-1000) (-1000) (-1000) 1000)))
(G 5268 172754 (-38651) 58127 71606 (-1000) 1000 (-1000) (-1000) 1000 (-1000) 1000 (-1000) (-1000) (-1000) (-1000) 1000))))
theorem k8402 : Valid (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (root ![0,1,4,3,2] 2) 5 0) 0 4) 4 1) 1 3) 2 3) 5 3) 0 3) 4 3) 1 3) 5 3) 3 2) 5 2) 2 3) 0 3) 4 3) 4 2) 0 2) 5 3) 2 3) 0 3) 4 3) 3 2) 1 2) 5 2) 4 2) 0 2) 2 3) 3 5) 1 5) := sound (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (root ![0,1,4,3,2] 2) 5 0) 0 4) 4 1) 1 3) 2 3) 5 3) 0 3) 4 3) 1 3) 5 3) 3 2) 5 2) 2 3) 0 3) 4 3) 4 2) 0 2) 5 3) 2 3) 0 3) 4 3) 3 2) 1 2) 5 2) 4 2) 0 2) 2 3) 3 5) 1 5) w8401 (by decide +kernel)
def w8403 : Proof := (.fork 1 4
(.fork 2 4
(G 5268 172754 (-49959) 86623 (-682) (-860) 860 (-1000) 1000 (-1000) (-1000) 1000 440 440 1000 1000 1000)
(.fork 2 5
(G 5268 172754 (-50762) 1088 86151 (-850) (-1000) 850 1000 (-1000) (-1000) 1000 1000 1000 1000 410 410)
(.fork 2 3
(G 5268 172754 (-50854) 1058 86097 (-850) (-1000) 850 1000 (-1000) (-1000) 1000 1000 1000 1000 410 410)
(.fork 1 2
(.fork 0 2
(L 1)
(G 5268 172754 (-50266) 86448 101 (-850) 850 (-1000) 1000 (-1000) (-1000) 1000 430 430 1000 1000 1000))
(G 5268 172754 (-50238) 86465 113 (-850) 850 (-1000) 1000 (-1000) (-1000) 1000 430 430 1000 1000 1000)))))
(.fork 1 2
(.fork 2 5
(.fork 1 3
(G 5268 172754 (-50813) 1123 86121 (-850) (-1000) 850 1000 (-1000) (-1000) 1000 1000 1000 1000 410 410)
(G 5268 172754 (-39098) 57786 71639 (-1000) 1000 (-1000) (-1000) 1000 (-1000) 1000 (-1000) (-1000) (-1000) (-1000) 1000))
(.fork 2 3
(.fork 1 3
(G 5268 172754 (-50904) 1093 86067 (-850) (-1000) 850 1000 (-1000) (-1000) 1000 1000 1000 1000 410 410)
(.fork 2 4
(G 5268 172754 (-39111) 57787 71631 (-1000) 1000 (-1000) (-1000) 1000 (-1000) 1000 (-1000) (-1000) (-1000) (-1000) 1000)
(.fork 0 2
(.fork 1 2
(G 5268 172754 (-50656) 734 86217 (-850) (-1000) 850 1000 (-1000) (-1000) 1000 1000 1000 1000 420 420)
(G 5268 172754 (-39156) 57730 71652 (-1000) 1000 (-1000) (-1000) 1000 (-1000) 1000 (-1000) (-1000) (-1000) (-1000) 1000))
(G 5268 172754 (-39118) 57773 71638 (-1000) 1000 (-1000) (-1000) 1000 (-1000) 1000 (-1000) (-1000) (-1000) (-1000) 1000))))
(.fork 2 4
(.fork 3 4
(G 5268 172754 (-39085) 57812 71625 (-1000) 1000 (-1000) (-1000) 1000 (-1000) 1000 (-1000) (-1000) (-1000) (-1000) 1000)
(.fork 0 3
(.fork 1 3
(G 5286 172723 (-50666) 691 86212 (-850) (-1000) 850 1000 (-1000) (-1000) 1000 1000 1000 1000 420 420)
(G 5268 172754 (-39130) 57755 71647 (-1000) 1000 (-1000) (-1000) 1000 (-1000) 1000 (-1000) (-1000) (-1000) (-1000) 1000))
(G 5268 172754 (-39092) 57798 71633 (-1000) 1000 (-1000) (-1000) 1000 (-1000) 1000 (-1000) (-1000) (-1000) (-1000) 1000)))
(.fork 0 2
(.fork 1 2
(L 1)
(.fork 1 5
(.fork 0 3
(.fork 3 4
(G 5286 172723 (-39111) 57754 71657 (-1000) 1000 (-1000) (-1000) 1000 (-1000) 1000 (-1000) (-1000) (-1000) (-1000) 1000)
(.fork 2 5
(G 5286 172723 (-50699) 576 86194 (-850) (-1000) 850 1000 (-1000) (-1000) 1000 1000 1000 1000 420 420)
(.fork 2 3
(G 5286 172723 (-50752) 582 86162 (-850) (-1000) 850 1000 (-1000) (-1000) 1000 1000 1000 1000 420 420)
(G 5286 172723 (-50405) 86365 628 (-845) 845 (-1000) 1000 (-1000) (-1000) 1000 426 426 1000 1000 1000))))
(G 5286 172723 (-39109) 57761 71653 (-1000) 1000 (-1000) (-1000) 1000 (-1000) 1000 (-1000) (-1000) (-1000) (-1000) 1000))
(.fork 1 3
(.fork 0 3
(.fork 3 4
(G 5286 172723 (-39143) 57735 71655 (-1000) 1000 (-1000) (-1000) 1000 (-1000) 1000 (-1000) (-1000) (-1000) (-1000) 1000)
(.fork 2 3
(G 5286 172723 (-50766) 611 86154 (-850) (-1000) 850 1000 (-1000) (-1000) 1000 1000 1000 1000 420 420)
(G 5286 172723 (-50419) 86357 657 (-845) 845 (-1000) 1000 (-1000) (-1000) 1000 426 426 1000 1000 1000)))
(G 5286 172723 (-39140) 57742 71651 (-1000) 1000 (-1000) (-1000) 1000 (-1000) 1000 (-1000) (-1000) (-1000) (-1000) 1000))
(G 5268 172754 (-50516) 86300 654 (-845) 845 (-1000) 1000 (-1000) (-1000) 1000 426 426 1000 1000 1000))))
(.fork 0 3
(.fork 1 3
(G 5286 172723 (-50699) 660 86192 (-850) (-1000) 850 1000 (-1000) (-1000) 1000 1000 1000 1000 420 420)
(G 5268 172754 (-39132) 57754 71646 (-1000) 1000 (-1000) (-1000) 1000 (-1000) 1000 (-1000) (-1000) (-1000) (-1000) 1000))
(G 5268 172754 (-39094) 57797 71632 (-1000) 1000 (-1000) (-1000) 1000 (-1000) 1000 (-1000) (-1000) (-1000) (-1000) 1000))))))
(.fork 1 3
(.fork 2 3
(G 5233 172814 (-50864) 1250 86089 (-850) (-1000) 850 1000 (-1000) (-1000) 1000 1000 1000 1000 410 410)
(G 5233 172814 (-39153) 57756 71633 (-1000) 1000 (-1000) (-1000) 1000 (-1000) 1000 (-1000) (-1000) (-1000) (-1000) 1000))
(G 5197 172876 (-39225) 57716 71626 (-1000) 1000 (-1000) (-1000) 1000 (-1000) 1000 (-1000) (-1000) (-1000) (-1000) 1000))))
theorem k8404 : Valid (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (root ![0,1,4,3,2] 2) 5 0) 0 4) 4 1) 1 3) 2 3) 5 3) 0 3) 4 3) 1 3) 5 3) 3 2) 5 2) 2 3) 0 3) 4 3) 4 2) 0 2) 5 3) 2 3) 0 3) 4 3) 3 2) 1 2) 5 2) 4 2) 0 2) 2 3) 3 5) 5 1) 0 1) := sound (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (root ![0,1,4,3,2] 2) 5 0) 0 4) 4 1) 1 3) 2 3) 5 3) 0 3) 4 3) 1 3) 5 3) 3 2) 5 2) 2 3) 0 3) 4 3) 4 2) 0 2) 5 3) 2 3) 0 3) 4 3) 3 2) 1 2) 5 2) 4 2) 0 2) 2 3) 3 5) 5 1) 0 1) w8403 (by decide +kernel)
def w8405 : Proof := (.fork 0 3
(.fork 2 4
(G 5268 172754 (-49859) 86681 (-706) (-860) 860 (-1000) 1000 (-1000) (-1000) 1000 440 440 1000 1000 1000)
(.fork 2 5
(G 5268 172754 (-50682) 86202 685 (-850) 850 (-1000) 1000 (-1000) (-1000) 1000 410 410 1000 1000 1000)
(.fork 2 3
(G 5268 172754 (-50409) 86364 430 (-850) 850 (-1000) 1000 (-1000) (-1000) 1000 420 420 1000 1000 1000)
(.fork 0 2
(.fork 1 2
(L 1)
(G 5268 172754 (-50217) 86477 89 (-850) 850 (-1000) 1000 (-1000) (-1000) 1000 430 430 1000 1000 1000))
(G 5268 172754 (-50089) 86551 78 (-850) 850 (-1000) 1000 (-1000) (-1000) 1000 430 430 1000 1000 1000)))))
(.fork 0 2
(.fork 2 4
(G 5268 172754 (-38761) 58062 71599 (-1000) 1000 (-1000) (-1000) 1000 (-1000) 1000 (-1000) (-1000) (-1000) (-1000) 1000)
(.fork 2 5
(G 5268 172754 (-38870) 57958 71623 (-1000) 1000 (-1000) (-1000) 1000 (-1000) 1000 (-1000) (-1000) (-1000) (-1000) 1000)
(.fork 1 2
(.fork 2 3
(G 5304 172692 (-50085) 86553 (-89) (-850) 850 (-1000) 1000 (-1000) (-1000) 1000 430 430 1000 1000 1000)
(L 1))
(G 5268 172754 (-38885) 57959 71615 (-1000) 1000 (-1000) (-1000) 1000 (-1000) 1000 (-1000) (-1000) (-1000) (-1000) 1000))))
(G 5268 172754 (-38699) 58119 71586 (-1000) 1000 (-1000) (-1000) 1000 (-1000) 1000 (-1000) (-1000) (-1000) (-1000) 1000)))
theorem k8406 : Valid (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (root ![0,1,4,3,2] 2) 5 0) 0 4) 4 1) 1 3) 2 3) 5 3) 0 3) 4 3) 1 3) 5 3) 3 2) 5 2) 2 3) 0 3) 4 3) 4 2) 0 2) 5 3) 2 3) 0 3) 4 3) 3 2) 1 2) 5 2) 4 2) 0 2) 2 3) 3 5) 5 1) 1 0) := sound (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (root ![0,1,4,3,2] 2) 5 0) 0 4) 4 1) 1 3) 2 3) 5 3) 0 3) 4 3) 1 3) 5 3) 3 2) 5 2) 2 3) 0 3) 4 3) 4 2) 0 2) 5 3) 2 3) 0 3) 4 3) 3 2) 1 2) 5 2) 4 2) 0 2) 2 3) 3 5) 5 1) 1 0) w8405 (by decide +kernel)
theorem k8407 : Valid (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (root ![0,1,4,3,2] 2) 5 0) 0 4) 4 1) 1 3) 2 3) 5 3) 0 3) 4 3) 1 3) 5 3) 3 2) 5 2) 2 3) 0 3) 4 3) 4 2) 0 2) 5 3) 2 3) 0 3) 4 3) 3 2) 1 2) 5 2) 4 2) 0 2) 2 3) 3 5) 5 1) := glue (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (root ![0,1,4,3,2] 2) 5 0) 0 4) 4 1) 1 3) 2 3) 5 3) 0 3) 4 3) 1 3) 5 3) 3 2) 5 2) 2 3) 0 3) 4 3) 4 2) 0 2) 5 3) 2 3) 0 3) 4 3) 3 2) 1 2) 5 2) 4 2) 0 2) 2 3) 3 5) 5 1) 0 1 k8404 k8406 (by decide +kernel)
theorem k8408 : Valid (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (root ![0,1,4,3,2] 2) 5 0) 0 4) 4 1) 1 3) 2 3) 5 3) 0 3) 4 3) 1 3) 5 3) 3 2) 5 2) 2 3) 0 3) 4 3) 4 2) 0 2) 5 3) 2 3) 0 3) 4 3) 3 2) 1 2) 5 2) 4 2) 0 2) 2 3) 3 5) := glue (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (root ![0,1,4,3,2] 2) 5 0) 0 4) 4 1) 1 3) 2 3) 5 3) 0 3) 4 3) 1 3) 5 3) 3 2) 5 2) 2 3) 0 3) 4 3) 4 2) 0 2) 5 3) 2 3) 0 3) 4 3) 3 2) 1 2) 5 2) 4 2) 0 2) 2 3) 3 5) 1 5 k8402 k8407 (by decide +kernel)
def w8409 : Proof := (.fork 1 4
(.fork 2 4
(G 5268 172754 (-50118) 86531 (-685) (-860) 860 (-1000) 1000 (-1000) (-1000) 1000 440 440 1000 1000 1000)
(.fork 2 5
(G 5268 172754 (-50913) 1224 86060 (-850) (-1000) 850 1000 (-1000) (-1000) 1000 1000 1000 1000 410 410)
(.fork 2 3
(G 5268 172754 (-50327) 86413 168 (-850) 850 (-1000) 1000 (-1000) (-1000) 1000 430 430 1000 1000 1000)
(.fork 0 2
(.fork 1 2
(L 1)
(G 5268 172754 (-50347) 86401 98 (-850) 850 (-1000) 1000 (-1000) (-1000) 1000 430 430 1000 1000 1000))
(G 5268 172754 (-50342) 86404 141 (-850) 850 (-1000) 1000 (-1000) (-1000) 1000 430 430 1000 1000 1000)))))
(.fork 1 2
(.fork 2 5
(.fork 1 5
(G 5268 172754 (-50964) 1259 86030 (-850) (-1000) 850 1000 (-1000) (-1000) 1000 1000 1000 1000 410 410)
(.fork 1 4
(G 5268 172754 (-50706) 1038 86185 (-850) (-1000) 850 1000 (-1000) (-1000) 1000 1000 1000 1000 420 420)
(.fork 2 3
(G 5268 172754 (-50464) 86331 645 (-847) 847 (-1000) 1000 (-1000) (-1000) 1000 427 427 1000 1000 1000)
(.fork 0 2
(.fork 1 2
(G 5268 172754 (-50740) 837 86167 (-850) (-1000) 850 1000 (-1000) (-1000) 1000 1000 1000 1000 420 420)
(G 5268 172754 (-50463) 86331 669 (-847) 847 (-1000) 1000 (-1000) (-1000) 1000 427 427 1000 1000 1000))
(G 5268 172754 (-50446) 86341 649 (-847) 847 (-1000) 1000 (-1000) (-1000) 1000 427 427 1000 1000 1000)))))
(.fork 2 3
(.fork 1 4
(G 5268 172754 (-50734) 1026 86169 (-850) (-1000) 850 1000 (-1000) (-1000) 1000 1000 1000 1000 420 420)
(.fork 3 5
(.fork 0 5
(.fork 1 5
(G 5268 172754 (-50768) 825 86151 (-850) (-1000) 850 1000 (-1000) (-1000) 1000 1000 1000 1000 420 420)
(G 5268 172754 (-50498) 86311 592 (-847) 847 (-1000) 1000 (-1000) (-1000) 1000 427 427 1000 1000 1000))
(G 5268 172754 (-50482) 86321 572 (-847) 847 (-1000) 1000 (-1000) (-1000) 1000 427 427 1000 1000 1000))
(G 5268 172754 (-50500) 86310 567 (-847) 847 (-1000) 1000 (-1000) (-1000) 1000 427 427 1000 1000 1000)))
(.fork 0 2
(.fork 2 4
(.fork 1 4
(G 5268 172754 (-50764) 827 86153 (-850) (-1000) 850 1000 (-1000) (-1000) 1000 1000 1000 1000 420 420)
(.fork 1 5
(G 5268 172754 (-50819) 748 86121 (-850) (-1000) 850 1000 (-1000) (-1000) 1000 1000 1000 1000 420 420)
(G 5268 172754 (-50552) 86280 514 (-847) 847 (-1000) 1000 (-1000) (-1000) 1000 427 427 1000 1000 1000)))
(.fork 1 2
(L 1)
(.fork 1 5
(.fork 2 5
(G 5286 172723 (-50811) 667 86127 (-850) (-1000) 850 1000 (-1000) (-1000) 1000 1000 1000 1000 420 420)
(G 5286 172723 (-50478) 86323 583 (-845) 845 (-1000) 1000 (-1000) (-1000) 1000 426 426 1000 1000 1000))
(G 5268 172754 (-50538) 86287 631 (-845) 845 (-1000) 1000 (-1000) (-1000) 1000 426 426 1000 1000 1000))))
(.fork 1 4
(G 5268 172754 (-50758) 933 86155 (-850) (-1000) 850 1000 (-1000) (-1000) 1000 1000 1000 1000 420 420)
(.fork 0 5
(.fork 1 5
(G 5268 172754 (-50802) 794 86131 (-850) (-1000) 850 1000 (-1000) (-1000) 1000 1000 1000 1000 420 420)
(G 5268 172754 (-50531) 86292 561 (-847) 847 (-1000) 1000 (-1000) (-1000) 1000 427 427 1000 1000 1000))
(G 5268 172754 (-50514) 86302 541 (-847) 847 (-1000) 1000 (-1000) (-1000) 1000 427 427 1000 1000 1000))))))
(.fork 1 5
(.fork 2 5
(G 5233 172814 (-51001) 1371 86006 (-850) (-1000) 850 1000 (-1000) (-1000) 1000 1000 1000 1000 410 410)
(.fork 0 2
(G 5233 172814 (-39291) 57738 71572 (-1000) (-1000) 1000 (-1000) (-1000) 1000 1000 (-1000) (-1000) (-1000) 1000 (-1000))
(G 5233 172814 (-50760) 1167 86152 (-850) (-1000) 850 1000 (-1000) (-1000) 1000 1000 1000 1000 420 420)))
(G 5197 172876 (-50517) 86296 955 (-845) 845 (-1000) 1000 (-1000) (-1000) 1000 426 426 1000 1000 1000))))
theorem k8410 : Valid (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (root ![0,1,4,3,2] 2) 5 0) 0 4) 4 1) 1 3) 2 3) 5 3) 0 3) 4 3) 1 3) 5 3) 3 2) 5 2) 2 3) 0 3) 4 3) 4 2) 0 2) 5 3) 2 3) 0 3) 4 3) 3 2) 1 2) 5 2) 4 2) 0 2) 2 3) 5 3) 0 3) 3 4) := sound (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (root ![0,1,4,3,2] 2) 5 0) 0 4) 4 1) 1 3) 2 3) 5 3) 0 3) 4 3) 1 3) 5 3) 3 2) 5 2) 2 3) 0 3) 4 3) 4 2) 0 2) 5 3) 2 3) 0 3) 4 3) 3 2) 1 2) 5 2) 4 2) 0 2) 2 3) 5 3) 0 3) 3 4) w8409 (by decide +kernel)
def w8411 : Proof := (.fork 1 5
(.fork 2 5
(G 5233 172814 (-50714) 1196 86178 (-850) (-1000) 850 1000 (-1000) (-1000) 1000 1000 1000 1000 420 420)
(.fork 0 3
(.fork 2 4
(G 5233 172814 (-50499) 86307 966 (-847) 847 (-1000) 1000 (-1000) (-1000) 1000 427 427 1000 1000 1000)
(.fork 1 2
(.fork 2 3
(G 5233 172814 (-50613) 951 86240 (-850) (-1000) 850 1000 (-1000) (-1000) 1000 1000 1000 1000 430 430)
(.fork 0 2
(.fork 2 5
(G 5251 172783 (-50668) 842 86209 (-850) (-1000) 850 1000 (-1000) (-1000) 1000 1000 1000 1000 430 430)
(G 5251 172783 (-50628) 86233 879 (-847) 847 (-1000) 1000 (-1000) (-1000) 1000 432 432 1000 1000 1000))
(G 5251 172783 (-50632) 905 86230 (-850) (-1000) 850 1000 (-1000) (-1000) 1000 1000 1000 1000 430 430)))
(G 5233 172814 (-50553) 950 86276 (-850) (-1000) 850 1000 (-1000) (-1000) 1000 1000 1000 1000 430 430)))
(.fork 0 2
(.fork 2 4
(G 5233 172814 (-50520) 86296 872 (-847) 847 (-1000) 1000 (-1000) (-1000) 1000 427 427 1000 1000 1000)
(.fork 1 2
(.fork 2 3
(G 5251 172783 (-50615) 908 86240 (-850) (-1000) 850 1000 (-1000) (-1000) 1000 1000 1000 1000 430 430)
(.fork 2 5
(G 5251 172783 (-50651) 845 86219 (-850) (-1000) 850 1000 (-1000) (-1000) 1000 1000 1000 1000 430 430)
(G 5251 172783 (-50650) 86220 829 (-847) 847 (-1000) 1000 (-1000) (-1000) 1000 432 432 1000 1000 1000)))
(G 5233 172814 (-50568) 922 86267 (-850) (-1000) 850 1000 (-1000) (-1000) 1000 1000 1000 1000 430 430)))
(G 5233 172814 (-50834) 1225 86107 (-850) (-1000) 850 1000 (-1000) (-1000) 1000 1000 1000 1000 420 420))))
(.fork 0 1
(.fork 1 4
(.fork 2 4
(G 5233 172814 (-50399) 86367 844 (-847) 847 (-1000) 1000 (-1000) (-1000) 1000 432 432 1000 1000 1000)
(.fork 2 5
(G 5233 172814 (-50631) 1004 86229 (-850) (-1000) 850 1000 (-1000) (-1000) 1000 1000 1000 1000 430 430)
(.fork 2 3
(G 5233 172814 (-50691) 1004 86194 (-850) (-1000) 850 1000 (-1000) (-1000) 1000 1000 1000 1000 430 430)
(G 5233 172814 (-50564) 86269 1010 (-845) 845 (-1000) 1000 (-1000) (-1000) 1000 430 430 1000 1000 1000))))
(.fork 1 2
(.fork 2 5
(G 5233 172814 (-50489) 86313 982 (-847) 847 (-1000) 1000 (-1000) (-1000) 1000 432 432 1000 1000 1000)
(.fork 2 3
(G 5233 172814 (-50551) 86277 982 (-847) 847 (-1000) 1000 (-1000) (-1000) 1000 432 432 1000 1000 1000)
(G 5233 172814 (-50678) 1244 86199 (-845) (-1000) 845 1000 (-1000) (-1000) 1000 1000 1000 1000 428 428)))
(G 5197 172876 (-50549) 86277 1051 (-847) 847 (-1000) 1000 (-1000) (-1000) 1000 432 432 1000 1000 1000)))
(.fork 0 3
(.fork 2 4
(G 5233 172814 (-50363) 86388 848 (-847) 847 (-1000) 1000 (-1000) (-1000) 1000 432 432 1000 1000 1000)
(.fork 2 5
(G 5233 172814 (-50598) 1007 86248 (-850) (-1000) 850 1000 (-1000) (-1000) 1000 1000 1000 1000 430 430)
(.fork 2 3
(G 5233 172814 (-50659) 1008 86213 (-850) (-1000) 850 1000 (-1000) (-1000) 1000 1000 1000 1000 430 430)
(G 5233 172814 (-50602) 86245 1057 (-845) 845 (-1000) 1000 (-1000) (-1000) 1000 428 428 1000 1000 1000))))
(G 5233 172814 (-50451) 86335 947 (-845) 845 (-1000) 1000 (-1000) (-1000) 1000 428 428 1000 1000 1000))))
theorem k8412 : Valid (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (root ![0,1,4,3,2] 2) 5 0) 0 4) 4 1) 1 3) 2 3) 5 3) 0 3) 4 3) 1 3) 5 3) 3 2) 5 2) 2 3) 0 3) 4 3) 4 2) 0 2) 5 3) 2 3) 0 3) 4 3) 3 2) 1 2) 5 2) 4 2) 0 2) 2 3) 5 3) 0 3) 4 3) 2 3) 3 5) := sound (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (root ![0,1,4,3,2] 2) 5 0) 0 4) 4 1) 1 3) 2 3) 5 3) 0 3) 4 3) 1 3) 5 3) 3 2) 5 2) 2 3) 0 3) 4 3) 4 2) 0 2) 5 3) 2 3) 0 3) 4 3) 3 2) 1 2) 5 2) 4 2) 0 2) 2 3) 5 3) 0 3) 4 3) 2 3) 3 5) w8411 (by decide +kernel)
def w8413 : Proof := (.fork 0 3
(.fork 3 4
(.fork 1 4
(.fork 2 4
(G 5233 172814 (-50505) 86305 870 (-847) 847 (-1000) 1000 (-1000) (-1000) 1000 432 432 1000 1000 1000)
(.fork 2 5
(G 5233 172814 (-50742) 1113 86163 (-850) (-1000) 850 1000 (-1000) (-1000) 1000 1000 1000 1000 430 430)
(G 5233 172814 (-50622) 86234 1052 (-845) 845 (-1000) 1000 (-1000) (-1000) 1000 430 430 1000 1000 1000)))
(.fork 1 2
(.fork 2 5
(G 5233 172814 (-50609) 86242 1024 (-847) 847 (-1000) 1000 (-1000) (-1000) 1000 432 432 1000 1000 1000)
(G 5233 172814 (-50728) 1352 86167 (-845) (-1000) 845 1000 (-1000) (-1000) 1000 1000 1000 1000 428 428))
(G 5197 172876 (-50655) 86214 1077 (-847) 847 (-1000) 1000 (-1000) (-1000) 1000 432 432 1000 1000 1000)))
(.fork 2 3
(.fork 3 5
(.fork 1 5
(G 5215 172845 (-50681) 86198 1192 (-847) 847 (-1000) 1000 (-1000) (-1000) 1000 432 432 1000 1000 1000)
(G 5197 172876 (-50570) 86264 1092 (-847) 847 (-1000) 1000 (-1000) (-1000) 1000 437 437 1000 1000 1000))
(G 5197 172876 (-50660) 86210 1151 (-847) 847 (-1000) 1000 (-1000) (-1000) 1000 437 437 1000 1000 1000))
(.fork 1 2
(.fork 2 5
(G 5233 172814 (-50638) 1198 86223 (-847) (-1000) 847 1000 (-1000) (-1000) 1000 1000 1000 1000 433 433)
(G 5233 172814 (-50741) 86162 1174 (-845) 845 (-1000) 1000 (-1000) (-1000) 1000 430 430 1000 1000 1000))
(.fork 1 5
(G 5215 172845 (-50688) 86194 1129 (-847) 847 (-1000) 1000 (-1000) (-1000) 1000 432 432 1000 1000 1000)
(G 5197 172876 (-50754) 86153 1285 (-845) 845 (-1000) 1000 (-1000) (-1000) 1000 430 430 1000 1000 1000)))))
(.fork 0 1
(.fork 1 4
(.fork 2 4
(G 5233 172814 (-50476) 86322 839 (-847) 847 (-1000) 1000 (-1000) (-1000) 1000 432 432 1000 1000 1000)
(.fork 2 5
(G 5233 172814 (-50716) 1081 86178 (-850) (-1000) 850 1000 (-1000) (-1000) 1000 1000 1000 1000 430 430)
(G 5233 172814 (-50594) 86251 1021 (-845) 845 (-1000) 1000 (-1000) (-1000) 1000 430 430 1000 1000 1000)))
(.fork 1 2
(.fork 2 5
(G 5233 172814 (-50580) 86259 992 (-847) 847 (-1000) 1000 (-1000) (-1000) 1000 432 432 1000 1000 1000)
(G 5233 172814 (-50703) 1321 86183 (-845) (-1000) 845 1000 (-1000) (-1000) 1000 1000 1000 1000 428 428))
(G 5197 172876 (-50627) 86231 1046 (-847) 847 (-1000) 1000 (-1000) (-1000) 1000 432 432 1000 1000 1000)))
(.fork 0 5
(.fork 2 4
(G 5233 172814 (-50440) 86343 844 (-847) 847 (-1000) 1000 (-1000) (-1000) 1000 432 432 1000 1000 1000)
(.fork 2 5
(G 5233 172814 (-50683) 1085 86197 (-850) (-1000) 850 1000 (-1000) (-1000) 1000 1000 1000 1000 430 430)
(G 5233 172814 (-50632) 86228 1068 (-845) 845 (-1000) 1000 (-1000) (-1000) 1000 428 428 1000 1000 1000)))
(G 5233 172814 (-50528) 86291 942 (-845) 845 (-1000) 1000 (-1000) (-1000) 1000 428 428 1000 1000 1000))))
theorem k8414 : Valid (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (root ![0,1,4,3,2] 2) 5 0) 0 4) 4 1) 1 3) 2 3) 5 3) 0 3) 4 3) 1 3) 5 3) 3 2) 5 2) 2 3) 0 3) 4 3) 4 2) 0 2) 5 3) 2 3) 0 3) 4 3) 3 2) 1 2) 5 2) 4 2) 0 2) 2 3) 5 3) 0 3) 4 3) 2 3) 5 3) := sound (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (root ![0,1,4,3,2] 2) 5 0) 0 4) 4 1) 1 3) 2 3) 5 3) 0 3) 4 3) 1 3) 5 3) 3 2) 5 2) 2 3) 0 3) 4 3) 4 2) 0 2) 5 3) 2 3) 0 3) 4 3) 3 2) 1 2) 5 2) 4 2) 0 2) 2 3) 5 3) 0 3) 4 3) 2 3) 5 3) w8413 (by decide +kernel)
theorem k8415 : Valid (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (root ![0,1,4,3,2] 2) 5 0) 0 4) 4 1) 1 3) 2 3) 5 3) 0 3) 4 3) 1 3) 5 3) 3 2) 5 2) 2 3) 0 3) 4 3) 4 2) 0 2) 5 3) 2 3) 0 3) 4 3) 3 2) 1 2) 5 2) 4 2) 0 2) 2 3) 5 3) 0 3) 4 3) 2 3) := glue (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (root ![0,1,4,3,2] 2) 5 0) 0 4) 4 1) 1 3) 2 3) 5 3) 0 3) 4 3) 1 3) 5 3) 3 2) 5 2) 2 3) 0 3) 4 3) 4 2) 0 2) 5 3) 2 3) 0 3) 4 3) 3 2) 1 2) 5 2) 4 2) 0 2) 2 3) 5 3) 0 3) 4 3) 2 3) 3 5 k8412 k8414 (by decide +kernel)
def w8416 : Proof := (.fork 2 5
(.fork 3 5
(.fork 1 5
(G 5268 172754 (-50999) 1225 86009 (-850) (-1000) 850 1000 (-1000) (-1000) 1000 1000 1000 1000 410 410)
(.fork 2 4
(G 5268 172754 (-50441) 86344 711 (-847) 847 (-1000) 1000 (-1000) (-1000) 1000 427 427 1000 1000 1000)
(.fork 0 2
(.fork 1 2
(G 5268 172754 (-50726) 838 86175 (-850) (-1000) 850 1000 (-1000) (-1000) 1000 1000 1000 1000 420 420)
(G 5268 172754 (-50439) 86344 736 (-847) 847 (-1000) 1000 (-1000) (-1000) 1000 427 427 1000 1000 1000))
(G 5268 172754 (-50423) 86354 716 (-847) 847 (-1000) 1000 (-1000) (-1000) 1000 427 427 1000 1000 1000))))
(.fork 2 3
(.fork 0 3
(.fork 3 4
(G 5268 172754 (-50596) 86252 754 (-847) 847 (-1000) 1000 (-1000) (-1000) 1000 427 427 1000 1000 1000)
(.fork 3 5
(G 5268 172754 (-50597) 927 86250 (-847) (-1000) 847 1000 (-1000) (-1000) 1000 1000 1000 1000 428 428)
(G 5268 172754 (-50616) 86239 899 (-845) 845 (-1000) 1000 (-1000) (-1000) 1000 428 428 1000 1000 1000)))
(G 5268 172754 (-50549) 86280 723 (-847) 847 (-1000) 1000 (-1000) (-1000) 1000 427 427 1000 1000 1000))
(.fork 2 4
(G 5268 172754 (-50488) 86316 696 (-847) 847 (-1000) 1000 (-1000) (-1000) 1000 427 427 1000 1000 1000)
(.fork 0 2
(.fork 1 2
(G 5268 172754 (-50772) 823 86149 (-850) (-1000) 850 1000 (-1000) (-1000) 1000 1000 1000 1000 420 420)
(G 5268 172754 (-50487) 86317 720 (-847) 847 (-1000) 1000 (-1000) (-1000) 1000 427 427 1000 1000 1000))
(G 5268 172754 (-50470) 86327 700 (-847) 847 (-1000) 1000 (-1000) (-1000) 1000 427 427 1000 1000 1000)))))
(.fork 2 4
(.fork 3 5
(.fork 4 5
(.fork 0 5
(.fork 1 5
(G 5286 172723 (-50781) 780 86144 (-850) (-1000) 850 1000 (-1000) (-1000) 1000 1000 1000 1000 420 420)
(G 5268 172754 (-50509) 86305 627 (-847) 847 (-1000) 1000 (-1000) (-1000) 1000 427 427 1000 1000 1000))
(G 5268 172754 (-50492) 86314 607 (-847) 847 (-1000) 1000 (-1000) (-1000) 1000 427 427 1000 1000 1000))
(G 5268 172754 (-50510) 86304 603 (-847) 847 (-1000) 1000 (-1000) (-1000) 1000 427 427 1000 1000 1000))
(G 5268 172754 (-50499) 86309 744 (-845) 845 (-1000) 1000 (-1000) (-1000) 1000 428 428 1000 1000 1000))
(.fork 0 2
(.fork 2 3
(.fork 3 5
(.fork 1 5
(.fork 2 5
(G 5286 172723 (-50850) 687 86104 (-850) (-1000) 850 1000 (-1000) (-1000) 1000 1000 1000 1000 420 420)
(G 5286 172723 (-50524) 86295 684 (-845) 845 (-1000) 1000 (-1000) (-1000) 1000 426 426 1000 1000 1000))
(G 5268 172754 (-50503) 86308 680 (-845) 845 (-1000) 1000 (-1000) (-1000) 1000 428 428 1000 1000 1000))
(G 5268 172754 (-50578) 86263 723 (-845) 845 (-1000) 1000 (-1000) (-1000) 1000 428 428 1000 1000 1000))
(.fork 1 2
(L 1)
(.fork 1 5
(.fork 3 5
(.fork 2 5
(G 5286 172723 (-50829) 651 86116 (-850) (-1000) 850 1000 (-1000) (-1000) 1000 1000 1000 1000 420 420)
(G 5286 172723 (-50489) 86316 631 (-845) 845 (-1000) 1000 (-1000) (-1000) 1000 426 426 1000 1000 1000))
(G 5286 172723 (-50544) 86284 637 (-845) 845 (-1000) 1000 (-1000) (-1000) 1000 426 426 1000 1000 1000))
(G 5268 172754 (-50560) 86274 656 (-845) 845 (-1000) 1000 (-1000) (-1000) 1000 427 427 1000 1000 1000))))
(.fork 3 5
(.fork 0 5
(.fork 1 5
(G 5286 172723 (-50814) 749 86124 (-850) (-1000) 850 1000 (-1000) (-1000) 1000 1000 1000 1000 420 420)
(G 5268 172754 (-50541) 86286 596 (-847) 847 (-1000) 1000 (-1000) (-1000) 1000 427 427 1000 1000 1000))
(G 5268 172754 (-50525) 86296 576 (-847) 847 (-1000) 1000 (-1000) (-1000) 1000 427 427 1000 1000 1000))
(G 5268 172754 (-50514) 86300 718 (-845) 845 (-1000) 1000 (-1000) (-1000) 1000 428 428 1000 1000 1000)))))
theorem k8417 : Valid (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (root ![0,1,4,3,2] 2) 5 0) 0 4) 4 1) 1 3) 2 3) 5 3) 0 3) 4 3) 1 3) 5 3) 3 2) 5 2) 2 3) 0 3) 4 3) 4 2) 0 2) 5 3) 2 3) 0 3) 4 3) 3 2) 1 2) 5 2) 4 2) 0 2) 2 3) 5 3) 0 3) 4 3) 3 2) 1 2) := sound (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (root ![0,1,4,3,2] 2) 5 0) 0 4) 4 1) 1 3) 2 3) 5 3) 0 3) 4 3) 1 3) 5 3) 3 2) 5 2) 2 3) 0 3) 4 3) 4 2) 0 2) 5 3) 2 3) 0 3) 4 3) 3 2) 1 2) 5 2) 4 2) 0 2) 2 3) 5 3) 0 3) 4 3) 3 2) 1 2) w8416 (by decide +kernel)
def w8418 : Proof := (.fork 1 5
(.fork 3 5
(.fork 2 5
(G 5233 172814 (-50672) 1123 86204 (-850) (-1000) 850 1000 (-1000) (-1000) 1000 1000 1000 1000 420 420)
(.fork 0 2
(.fork 2 4
(G 5233 172814 (-50830) 1085 86111 (-850) (-1000) 850 1000 (-1000) (-1000) 1000 1000 1000 1000 420 420)
(.fork 1 2
(G 5251 172783 (-50574) 86264 823 (-847) 847 (-1000) 1000 (-1000) (-1000) 1000 427 427 1000 1000 1000)
(G 5233 172814 (-50873) 1017 86087 (-850) (-1000) 850 1000 (-1000) (-1000) 1000 1000 1000 1000 420 420)))
(G 5233 172814 (-50796) 1134 86131 (-850) (-1000) 850 1000 (-1000) (-1000) 1000 1000 1000 1000 420 420)))
(.fork 0 3
(.fork 3 4
(.fork 2 4
(G 5233 172814 (-50541) 86284 826 (-847) 847 (-1000) 1000 (-1000) (-1000) 1000 427 427 1000 1000 1000)
(.fork 1 2
(G 5251 172783 (-50634) 86230 811 (-847) 847 (-1000) 1000 (-1000) (-1000) 1000 427 427 1000 1000 1000)
(G 5233 172814 (-50571) 86266 888 (-847) 847 (-1000) 1000 (-1000) (-1000) 1000 427 427 1000 1000 1000)))
(.fork 1 3
(.fork 3 5
(G 5251 172783 (-50658) 86215 876 (-847) 847 (-1000) 1000 (-1000) (-1000) 1000 427 427 1000 1000 1000)
(G 5251 172783 (-50561) 86272 913 (-845) 845 (-1000) 1000 (-1000) (-1000) 1000 430 430 1000 1000 1000))
(.fork 1 2
(G 5251 172783 (-50645) 86222 874 (-847) 847 (-1000) 1000 (-1000) (-1000) 1000 427 427 1000 1000 1000)
(G 5233 172814 (-50591) 857 86254 (-850) (-1000) 850 1000 (-1000) (-1000) 1000 1000 1000 1000 430 430))))
(.fork 0 2
(.fork 2 4
(G 5233 172814 (-50888) 1130 86076 (-850) (-1000) 850 1000 (-1000) (-1000) 1000 1000 1000 1000 420 420)
(.fork 1 2
(G 5251 172783 (-50619) 86239 796 (-847) 847 (-1000) 1000 (-1000) (-1000) 1000 427 427 1000 1000 1000)
(G 5233 172814 (-50930) 1062 86052 (-850) (-1000) 850 1000 (-1000) (-1000) 1000 1000 1000 1000 420 420)))
(G 5233 172814 (-50853) 1179 86096 (-850) (-1000) 850 1000 (-1000) (-1000) 1000 1000 1000 1000 420 420))))
(.fork 0 1
(.fork 1 4
(G 5233 172814 (-50552) 86276 975 (-845) 845 (-1000) 1000 (-1000) (-1000) 1000 428 428 1000 1000 1000)
(.fork 1 3
(G 5233 172814 (-50637) 1197 86223 (-845) (-1000) 845 1000 (-1000) (-1000) 1000 1000 1000 1000 428 428)
(G 5197 172876 (-39438) 57569 71627 (-1000) 1000 (-1000) (-1000) 1000 (-1000) 1000 (-1000) (-1000) (-1000) (-1000) 1000)))
(G 5233 172814 (-50504) 86305 916 (-845) 845 (-1000) 1000 (-1000) (-1000) 1000 428 428 1000 1000 1000)))
theorem k8419 : Valid (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (root ![0,1,4,3,2] 2) 5 0) 0 4) 4 1) 1 3) 2 3) 5 3) 0 3) 4 3) 1 3) 5 3) 3 2) 5 2) 2 3) 0 3) 4 3) 4 2) 0 2) 5 3) 2 3) 0 3) 4 3) 3 2) 1 2) 5 2) 4 2) 0 2) 2 3) 5 3) 0 3) 4 3) 3 2) 2 1) := sound (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (root ![0,1,4,3,2] 2) 5 0) 0 4) 4 1) 1 3) 2 3) 5 3) 0 3) 4 3) 1 3) 5 3) 3 2) 5 2) 2 3) 0 3) 4 3) 4 2) 0 2) 5 3) 2 3) 0 3) 4 3) 3 2) 1 2) 5 2) 4 2) 0 2) 2 3) 5 3) 0 3) 4 3) 3 2) 2 1) w8418 (by decide +kernel)
theorem k8420 : Valid (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (root ![0,1,4,3,2] 2) 5 0) 0 4) 4 1) 1 3) 2 3) 5 3) 0 3) 4 3) 1 3) 5 3) 3 2) 5 2) 2 3) 0 3) 4 3) 4 2) 0 2) 5 3) 2 3) 0 3) 4 3) 3 2) 1 2) 5 2) 4 2) 0 2) 2 3) 5 3) 0 3) 4 3) 3 2) := glue (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (root ![0,1,4,3,2] 2) 5 0) 0 4) 4 1) 1 3) 2 3) 5 3) 0 3) 4 3) 1 3) 5 3) 3 2) 5 2) 2 3) 0 3) 4 3) 4 2) 0 2) 5 3) 2 3) 0 3) 4 3) 3 2) 1 2) 5 2) 4 2) 0 2) 2 3) 5 3) 0 3) 4 3) 3 2) 1 2 k8417 k8419 (by decide +kernel)
theorem k8421 : Valid (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (root ![0,1,4,3,2] 2) 5 0) 0 4) 4 1) 1 3) 2 3) 5 3) 0 3) 4 3) 1 3) 5 3) 3 2) 5 2) 2 3) 0 3) 4 3) 4 2) 0 2) 5 3) 2 3) 0 3) 4 3) 3 2) 1 2) 5 2) 4 2) 0 2) 2 3) 5 3) 0 3) 4 3) := glue (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (root ![0,1,4,3,2] 2) 5 0) 0 4) 4 1) 1 3) 2 3) 5 3) 0 3) 4 3) 1 3) 5 3) 3 2) 5 2) 2 3) 0 3) 4 3) 4 2) 0 2) 5 3) 2 3) 0 3) 4 3) 3 2) 1 2) 5 2) 4 2) 0 2) 2 3) 5 3) 0 3) 4 3) 2 3 k8415 k8420 (by decide +kernel)
theorem k8422 : Valid (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (root ![0,1,4,3,2] 2) 5 0) 0 4) 4 1) 1 3) 2 3) 5 3) 0 3) 4 3) 1 3) 5 3) 3 2) 5 2) 2 3) 0 3) 4 3) 4 2) 0 2) 5 3) 2 3) 0 3) 4 3) 3 2) 1 2) 5 2) 4 2) 0 2) 2 3) 5 3) 0 3) := glue (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (root ![0,1,4,3,2] 2) 5 0) 0 4) 4 1) 1 3) 2 3) 5 3) 0 3) 4 3) 1 3) 5 3) 3 2) 5 2) 2 3) 0 3) 4 3) 4 2) 0 2) 5 3) 2 3) 0 3) 4 3) 3 2) 1 2) 5 2) 4 2) 0 2) 2 3) 5 3) 0 3) 3 4 k8410 k8421 (by decide +kernel)
def w8423 : Proof := (.fork 1 4
(.fork 2 4
(G 5268 172754 (-50088) 86549 (-717) (-860) 860 (-1000) 1000 (-1000) (-1000) 1000 440 440 1000 1000 1000)
(.fork 2 5
(G 5268 172754 (-50889) 1193 86075 (-850) (-1000) 850 1000 (-1000) (-1000) 1000 1000 1000 1000 410 410)
(.fork 2 3
(G 5268 172754 (-50296) 86431 137 (-850) 850 (-1000) 1000 (-1000) (-1000) 1000 430 430 1000 1000 1000)
(.fork 1 2
(.fork 0 2
(L 1)
(G 5268 172754 (-50330) 86411 82 (-850) 850 (-1000) 1000 (-1000) (-1000) 1000 430 430 1000 1000 1000))
(G 5268 172754 (-50301) 86428 94 (-850) 850 (-1000) 1000 (-1000) (-1000) 1000 430 430 1000 1000 1000)))))
(.fork 1 2
(.fork 2 5
(.fork 1 5
(G 5268 172754 (-50940) 1228 86044 (-850) (-1000) 850 1000 (-1000) (-1000) 1000 1000 1000 1000 410 410)
(.fork 0 1
(.fork 1 4
(G 5268 172754 (-50732) 972 86170 (-850) (-1000) 850 1000 (-1000) (-1000) 1000 1000 1000 1000 420 420)
(.fork 2 3
(G 5268 172754 (-50480) 86321 645 (-847) 847 (-1000) 1000 (-1000) (-1000) 1000 427 427 1000 1000 1000)
(.fork 1 2
(G 5268 172754 (-50775) 833 86146 (-850) (-1000) 850 1000 (-1000) (-1000) 1000 1000 1000 1000 420 420)
(G 5268 172754 (-50497) 86311 665 (-847) 847 (-1000) 1000 (-1000) (-1000) 1000 427 427 1000 1000 1000))))
(G 5268 172754 (-50684) 1005 86198 (-850) (-1000) 850 1000 (-1000) (-1000) 1000 1000 1000 1000 420 420)))
(.fork 2 3
(.fork 0 1
(.fork 1 4
(G 5268 172754 (-50761) 960 86154 (-850) (-1000) 850 1000 (-1000) (-1000) 1000 1000 1000 1000 420 420)
(.fork 3 5
(.fork 1 5
(G 5268 172754 (-50804) 820 86129 (-850) (-1000) 850 1000 (-1000) (-1000) 1000 1000 1000 1000 420 420)
(G 5268 172754 (-50531) 86292 587 (-847) 847 (-1000) 1000 (-1000) (-1000) 1000 427 427 1000 1000 1000))
(G 5268 172754 (-50515) 86301 567 (-847) 847 (-1000) 1000 (-1000) (-1000) 1000 427 427 1000 1000 1000)))
(G 5268 172754 (-50713) 993 86182 (-850) (-1000) 850 1000 (-1000) (-1000) 1000 1000 1000 1000 420 420))
(.fork 2 4
(.fork 0 1
(.fork 1 4
(G 5268 172754 (-50767) 853 86151 (-850) (-1000) 850 1000 (-1000) (-1000) 1000 1000 1000 1000 420 420)
(.fork 1 5
(G 5268 172754 (-50822) 775 86120 (-850) (-1000) 850 1000 (-1000) (-1000) 1000 1000 1000 1000 420 420)
(G 5268 172754 (-50552) 86280 541 (-847) 847 (-1000) 1000 (-1000) (-1000) 1000 427 427 1000 1000 1000)))
(G 5268 172754 (-50719) 886 86179 (-850) (-1000) 850 1000 (-1000) (-1000) 1000 1000 1000 1000 420 420))
(.fork 0 2
(.fork 1 2
(L 1)
(.fork 1 5
(.fork 2 5
(G 5286 172723 (-50798) 651 86134 (-850) (-1000) 850 1000 (-1000) (-1000) 1000 1000 1000 1000 420 420)
(G 5286 172723 (-50463) 86331 567 (-845) 845 (-1000) 1000 (-1000) (-1000) 1000 426 426 1000 1000 1000))
(G 5268 172754 (-50524) 86296 615 (-845) 845 (-1000) 1000 (-1000) (-1000) 1000 426 426 1000 1000 1000)))
(.fork 0 1
(.fork 1 5
(G 5268 172754 (-50808) 732 86128 (-850) (-1000) 850 1000 (-1000) (-1000) 1000 1000 1000 1000 420 420)
(G 5268 172754 (-50536) 86289 499 (-847) 847 (-1000) 1000 (-1000) (-1000) 1000 427 427 1000 1000 1000))
(G 5268 172754 (-50756) 810 86158 (-850) (-1000) 850 1000 (-1000) (-1000) 1000 1000 1000 1000 420 420))))))
(.fork 1 5
(.fork 2 5
(G 5233 172814 (-50977) 1340 86021 (-850) (-1000) 850 1000 (-1000) (-1000) 1000 1000 1000 1000 410 410)
(.fork 2 3
(G 5233 172814 (-50736) 1135 86166 (-850) (-1000) 850 1000 (-1000) (-1000) 1000 1000 1000 1000 420 420)
(G 5233 172814 (-39197) 57739 71623 (-1000) 1000 (-1000) (-1000) 1000 (-1000) 1000 (-1000) (-1000) (-1000) (-1000) 1000)))
(G 5197 172876 (-50488) 86314 924 (-845) 845 (-1000) 1000 (-1000) (-1000) 1000 426 426 1000 1000 1000))))
theorem k8424 : Valid (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (root ![0,1,4,3,2] 2) 5 0) 0 4) 4 1) 1 3) 2 3) 5 3) 0 3) 4 3) 1 3) 5 3) 3 2) 5 2) 2 3) 0 3) 4 3) 4 2) 0 2) 5 3) 2 3) 0 3) 4 3) 3 2) 1 2) 5 2) 4 2) 0 2) 2 3) 5 3) 3 0) 0 1) := sound (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (root ![0,1,4,3,2] 2) 5 0) 0 4) 4 1) 1 3) 2 3) 5 3) 0 3) 4 3) 1 3) 5 3) 3 2) 5 2) 2 3) 0 3) 4 3) 4 2) 0 2) 5 3) 2 3) 0 3) 4 3) 3 2) 1 2) 5 2) 4 2) 0 2) 2 3) 5 3) 3 0) 0 1) w8423 (by decide +kernel)
def w8425 : Proof := (.fork 0 5
(.fork 2 4
(G 5268 172754 (-49988) 86606 (-741) (-860) 860 (-1000) 1000 (-1000) (-1000) 1000 440 440 1000 1000 1000)
(.fork 2 5
(G 5268 172754 (-50454) 86337 438 (-850) 850 (-1000) 1000 (-1000) (-1000) 1000 420 420 1000 1000 1000)
(.fork 0 2
(.fork 2 3
(G 5268 172754 (-50277) 86442 114 (-850) 850 (-1000) 1000 (-1000) (-1000) 1000 430 430 1000 1000 1000)
(.fork 1 2
(L 1)
(G 5268 172754 (-50280) 86440 71 (-850) 850 (-1000) 1000 (-1000) (-1000) 1000 430 430 1000 1000 1000)))
(G 5268 172754 (-50135) 86524 87 (-850) 850 (-1000) 1000 (-1000) (-1000) 1000 430 430 1000 1000 1000))))
(.fork 0 2
(.fork 2 4
(G 5268 172754 (-50029) 86581 (-925) (-860) 860 (-1000) 1000 (-1000) (-1000) 1000 440 440 1000 1000 1000)
(.fork 2 5
(G 5268 172754 (-50110) 86539 (-36) (-850) 850 (-1000) 1000 (-1000) (-1000) 1000 430 430 1000 1000 1000)
(.fork 2 3
(G 5268 172754 (-50244) 86461 217 (-847) 847 (-1000) 1000 (-1000) (-1000) 1000 427 427 1000 1000 1000)
(.fork 1 2
(L 1)
(G 5268 172754 (-50248) 86459 174 (-847) 847 (-1000) 1000 (-1000) (-1000) 1000 427 427 1000 1000 1000)))))
(G 5268 172754 (-49935) 86635 (-986) (-860) 860 (-1000) 1000 (-1000) (-1000) 1000 440 440 1000 1000 1000)))
theorem k8426 : Valid (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (root ![0,1,4,3,2] 2) 5 0) 0 4) 4 1) 1 3) 2 3) 5 3) 0 3) 4 3) 1 3) 5 3) 3 2) 5 2) 2 3) 0 3) 4 3) 4 2) 0 2) 5 3) 2 3) 0 3) 4 3) 3 2) 1 2) 5 2) 4 2) 0 2) 2 3) 5 3) 3 0) 1 0) := sound (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (root ![0,1,4,3,2] 2) 5 0) 0 4) 4 1) 1 3) 2 3) 5 3) 0 3) 4 3) 1 3) 5 3) 3 2) 5 2) 2 3) 0 3) 4 3) 4 2) 0 2) 5 3) 2 3) 0 3) 4 3) 3 2) 1 2) 5 2) 4 2) 0 2) 2 3) 5 3) 3 0) 1 0) w8425 (by decide +kernel)
theorem k8427 : Valid (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (root ![0,1,4,3,2] 2) 5 0) 0 4) 4 1) 1 3) 2 3) 5 3) 0 3) 4 3) 1 3) 5 3) 3 2) 5 2) 2 3) 0 3) 4 3) 4 2) 0 2) 5 3) 2 3) 0 3) 4 3) 3 2) 1 2) 5 2) 4 2) 0 2) 2 3) 5 3) 3 0) := glue (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (root ![0,1,4,3,2] 2) 5 0) 0 4) 4 1) 1 3) 2 3) 5 3) 0 3) 4 3) 1 3) 5 3) 3 2) 5 2) 2 3) 0 3) 4 3) 4 2) 0 2) 5 3) 2 3) 0 3) 4 3) 3 2) 1 2) 5 2) 4 2) 0 2) 2 3) 5 3) 3 0) 0 1 k8424 k8426 (by decide +kernel)
theorem k8428 : Valid (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (root ![0,1,4,3,2] 2) 5 0) 0 4) 4 1) 1 3) 2 3) 5 3) 0 3) 4 3) 1 3) 5 3) 3 2) 5 2) 2 3) 0 3) 4 3) 4 2) 0 2) 5 3) 2 3) 0 3) 4 3) 3 2) 1 2) 5 2) 4 2) 0 2) 2 3) 5 3) := glue (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (root ![0,1,4,3,2] 2) 5 0) 0 4) 4 1) 1 3) 2 3) 5 3) 0 3) 4 3) 1 3) 5 3) 3 2) 5 2) 2 3) 0 3) 4 3) 4 2) 0 2) 5 3) 2 3) 0 3) 4 3) 3 2) 1 2) 5 2) 4 2) 0 2) 2 3) 5 3) 0 3 k8422 k8427 (by decide +kernel)
theorem k8429 : Valid (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (root ![0,1,4,3,2] 2) 5 0) 0 4) 4 1) 1 3) 2 3) 5 3) 0 3) 4 3) 1 3) 5 3) 3 2) 5 2) 2 3) 0 3) 4 3) 4 2) 0 2) 5 3) 2 3) 0 3) 4 3) 3 2) 1 2) 5 2) 4 2) 0 2) 2 3) := glue (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (root ![0,1,4,3,2] 2) 5 0) 0 4) 4 1) 1 3) 2 3) 5 3) 0 3) 4 3) 1 3) 5 3) 3 2) 5 2) 2 3) 0 3) 4 3) 4 2) 0 2) 5 3) 2 3) 0 3) 4 3) 3 2) 1 2) 5 2) 4 2) 0 2) 2 3) 3 5 k8408 k8428 (by decide +kernel)
def w8430 : Proof := (.fork 1 2
(.fork 3 5
(G 5339 172632 (-38524) 58156 71650 (-1000) 1000 (-1000) (-1000) 1000 (-1000) 1000 (-1000) (-1000) (-1000) (-1000) 1000)
(.fork 2 4
(.fork 0 3
(.fork 3 4
(G 5339 172632 (-38657) 58097 71627 (-1000) 1000 (-1000) (-1000) 1000 (-1000) 1000 (-1000) (-1000) (-1000) (-1000) 1000)
(L 1))
(G 5339 172632 (-38595) 58154 71614 (-1000) 1000 (-1000) (-1000) 1000 (-1000) 1000 (-1000) (-1000) (-1000) (-1000) 1000))
(.fork 0 2
(L 1)
(.fork 0 3
(L 1)
(G 5339 172632 (-38597) 58133 71629 (-1000) 1000 (-1000) (-1000) 1000 (-1000) 1000 (-1000) (-1000) (-1000) (-1000) 1000)))))
(.fork 1 5
(.fork 3 5
(G 5268 172754 (-38627) 58101 71639 (-1000) 1000 (-1000) (-1000) 1000 (-1000) 1000 (-1000) (-1000) (-1000) (-1000) 1000)
(.fork 0 3
(.fork 3 4
(G 5268 172754 (-38761) 58021 71632 (-1000) 1000 (-1000) (-1000) 1000 (-1000) 1000 (-1000) (-1000) (-1000) (-1000) 1000)
(.fork 1 3
(L 1)
(G 5268 172754 (-38871) 57917 71656 (-1000) 1000 (-1000) (-1000) 1000 (-1000) 1000 (-1000) (-1000) (-1000) (-1000) 1000)))
(G 5268 172754 (-38700) 58078 71619 (-1000) 1000 (-1000) (-1000) 1000 (-1000) 1000 (-1000) (-1000) (-1000) (-1000) 1000)))
(.fork 0 1
(.fork 1 4
(.fork 3 4
(G 5268 172754 (-38853) 57988 71609 (-1000) 1000 (-1000) (-1000) 1000 (-1000) 1000 (-1000) (-1000) (-1000) (-1000) 1000)
(.fork 3 5
(G 5268 172754 (-38962) 57885 71633 (-1000) 1000 (-1000) (-1000) 1000 (-1000) 1000 (-1000) (-1000) (-1000) (-1000) 1000)
(.fork 1 3
(.fork 0 3
(L 1)
(G 5268 172754 (-38986) 57869 71633 (-1000) 1000 (-1000) (-1000) 1000 (-1000) 1000 (-1000) (-1000) (-1000) (-1000) 1000))
(G 5268 172754 (-38977) 57885 71625 (-1000) 1000 (-1000) (-1000) 1000 (-1000) 1000 (-1000) (-1000) (-1000) (-1000) 1000))))
(.fork 1 3
(.fork 3 5
(G 5268 172754 (-39065) 57805 71641 (-1000) 1000 (-1000) (-1000) 1000 (-1000) 1000 (-1000) (-1000) (-1000) (-1000) 1000)
(.fork 3 4
(G 5268 172754 (-39080) 57805 71633 (-1000) 1000 (-1000) (-1000) 1000 (-1000) 1000 (-1000) (-1000) (-1000) (-1000) 1000)
(.fork 0 3
(.fork 1 2
(L 1)
(.fork 1 3
(L 1)
(.fork 1 5
(G 5286 172723 (-39129) 57745 71656 (-1000) 1000 (-1000) (-1000) 1000 (-1000) 1000 (-1000) (-1000) (-1000) (-1000) 1000)
(G 5268 172754 (-57597) 71694 39274 (-1000) 1000 (-1000) (-1000) (-1000) 1000 (-1000) (-1000) 1000 1000 (-1000) (-1000)))))
(G 5268 172754 (-39089) 57790 71641 (-1000) 1000 (-1000) (-1000) 1000 (-1000) 1000 (-1000) (-1000) (-1000) (-1000) 1000))))
(G 5197 172876 (-39171) 57748 71630 (-1000) 1000 (-1000) (-1000) 1000 (-1000) 1000 (-1000) (-1000) (-1000) (-1000) 1000)))
(.fork 0 3
(.fork 3 4
(G 5268 172754 (-38810) 58013 71612 (-1000) 1000 (-1000) (-1000) 1000 (-1000) 1000 (-1000) (-1000) (-1000) (-1000) 1000)
(.fork 3 5
(G 5268 172754 (-38919) 57910 71636 (-1000) 1000 (-1000) (-1000) 1000 (-1000) 1000 (-1000) (-1000) (-1000) (-1000) 1000)
(.fork 1 3
(L 1)
(G 5268 172754 (-38934) 57910 71628 (-1000) 1000 (-1000) (-1000) 1000 (-1000) 1000 (-1000) (-1000) (-1000) (-1000) 1000))))
(G 5268 172754 (-38749) 58070 71599 (-1000) 1000 (-1000) (-1000) 1000 (-1000) 1000 (-1000) (-1000) (-1000) (-1000) 1000)))))
theorem k8431 : Valid (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (root ![0,1,4,3,2] 2) 5 0) 0 4) 4 1) 1 3) 2 3) 5 3) 0 3) 4 3) 1 3) 5 3) 3 2) 5 2) 2 3) 0 3) 4 3) 4 2) 0 2) 5 3) 2 3) 0 3) 4 3) 3 2) 1 2) 5 2) 4 2) 0 2) 3 2) := sound (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (root ![0,1,4,3,2] 2) 5 0) 0 4) 4 1) 1 3) 2 3) 5 3) 0 3) 4 3) 1 3) 5 3) 3 2) 5 2) 2 3) 0 3) 4 3) 4 2) 0 2) 5 3) 2 3) 0 3) 4 3) 3 2) 1 2) 5 2) 4 2) 0 2) 3 2) w8430 (by decide +kernel)
theorem k8432 : Valid (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (root ![0,1,4,3,2] 2) 5 0) 0 4) 4 1) 1 3) 2 3) 5 3) 0 3) 4 3) 1 3) 5 3) 3 2) 5 2) 2 3) 0 3) 4 3) 4 2) 0 2) 5 3) 2 3) 0 3) 4 3) 3 2) 1 2) 5 2) 4 2) 0 2) := glue (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (root ![0,1,4,3,2] 2) 5 0) 0 4) 4 1) 1 3) 2 3) 5 3) 0 3) 4 3) 1 3) 5 3) 3 2) 5 2) 2 3) 0 3) 4 3) 4 2) 0 2) 5 3) 2 3) 0 3) 4 3) 3 2) 1 2) 5 2) 4 2) 0 2) 2 3 k8429 k8431 (by decide +kernel)
def w8433 : Proof := (.fork 0 3
(.fork 3 5
(.fork 1 5
(G 5197 172876 (-50677) 86208 111 (-860) 860 (-1000) 1000 (-1000) (-1000) 1000 410 410 1000 1000 1000)
(.fork 1 2
(G 5197 172876 (-50257) 86453 (-350) (-860) 860 (-1000) 1000 (-1000) (-1000) 1000 430 430 1000 1000 1000)
(.fork 1 4
(G 5197 172876 (-50382) 86381 (-205) (-860) 860 (-1000) 1000 (-1000) (-1000) 1000 430 430 1000 1000 1000)
(.fork 1 3
(G 5197 172876 (-50527) 86296 63 (-860) 860 (-1000) 1000 (-1000) (-1000) 1000 430 430 1000 1000 1000)
(G 5197 172876 (-39302) 57801 71515 (-1000) (-1000) 1000 (-1000) (-1000) 1000 1000 (-1000) (-1000) (-1000) 1000 (-1000))))))
(.fork 2 3
(.fork 3 4
(.fork 1 4
(G 5197 172876 (-50162) 86508 (-449) (-860) 860 (-1000) 1000 (-1000) (-1000) 1000 440 440 1000 1000 1000)
(.fork 0 5
(.fork 1 5
(G 5233 172814 (-50944) 1511 86038 (-850) (-1000) 850 1000 (-1000) (-1000) 1000 1000 1000 1000 410 410)
(.fork 1 4
(G 5233 172814 (-50370) 86386 530 (-850) 850 (-1000) 1000 (-1000) (-1000) 1000 430 430 1000 1000 1000)
(.fork 0 1
(G 5197 172876 (-50384) 86375 850 (-847) 847 (-1000) 1000 (-1000) (-1000) 1000 432 432 1000 1000 1000)
(G 5215 172845 (-50414) 86360 665 (-850) 850 (-1000) 1000 (-1000) (-1000) 1000 430 430 1000 1000 1000))))
(.fork 0 1
(.fork 1 4
(G 5197 172876 (-50412) 86362 552 (-850) 850 (-1000) 1000 (-1000) (-1000) 1000 430 430 1000 1000 1000)
(.fork 1 5
(G 5197 172876 (-50451) 86338 672 (-850) 850 (-1000) 1000 (-1000) (-1000) 1000 430 430 1000 1000 1000)
(G 5197 172876 (-50417) 86357 841 (-847) 847 (-1000) 1000 (-1000) (-1000) 1000 432 432 1000 1000 1000)))
(G 5197 172876 (-50375) 86385 (-190) (-860) 860 (-1000) 1000 (-1000) (-1000) 1000 440 440 1000 1000 1000))))
(.fork 3 5
(.fork 0 5
(.fork 1 5
(G 5233 172814 (-50317) 86419 (-46) (-860) 860 (-1000) 1000 (-1000) (-1000) 1000 440 440 1000 1000 1000)
(.fork 0 1
(G 5197 172876 (-50374) 86380 933 (-847) 847 (-1000) 1000 (-1000) (-1000) 1000 432 432 1000 1000 1000)
(G 5215 172845 (-50404) 86365 747 (-850) 850 (-1000) 1000 (-1000) (-1000) 1000 430 430 1000 1000 1000)))
(.fork 0 1
(.fork 1 5
(G 5197 172876 (-50476) 86326 (-1) (-860) 860 (-1000) 1000 (-1000) (-1000) 1000 440 440 1000 1000 1000)
(G 5197 172876 (-50406) 86362 923 (-847) 847 (-1000) 1000 (-1000) (-1000) 1000 432 432 1000 1000 1000))
(G 5197 172876 (-50427) 86355 (-35) (-860) 860 (-1000) 1000 (-1000) (-1000) 1000 440 440 1000 1000 1000)))
(G 5197 172876 (-51013) 86004 998 (-847) 847 (-1000) 1000 (-1000) (-1000) 1000 432 432 1000 1000 1000)))
(.fork 1 2
(G 5197 172876 (-50006) 86597 (-627) (-860) 860 (-1000) 1000 (-1000) (-1000) 1000 440 440 1000 1000 1000)
(.fork 1 4
(G 5197 172876 (-50132) 86525 (-480) (-860) 860 (-1000) 1000 (-1000) (-1000) 1000 440 440 1000 1000 1000)
(.fork 0 5
(.fork 1 5
(G 5233 172814 (-50920) 1480 86052 (-850) (-1000) 850 1000 (-1000) (-1000) 1000 1000 1000 1000 410 410)
(.fork 1 2
(G 5233 172814 (-51044) 1517 85978 (-850) (-1000) 850 1000 (-1000) (-1000) 1000 1000 1000 1000 410 410)
(.fork 1 4
(G 5233 172814 (-50402) 86367 572 (-850) 850 (-1000) 1000 (-1000) (-1000) 1000 430 430 1000 1000 1000)
(.fork 0 1
(G 5197 172876 (-50416) 86356 893 (-847) 847 (-1000) 1000 (-1000) (-1000) 1000 432 432 1000 1000 1000)
(G 5215 172845 (-50446) 86340 707 (-850) 850 (-1000) 1000 (-1000) (-1000) 1000 430 430 1000 1000 1000)))))
(.fork 0 1
(.fork 1 2
(G 5197 172876 (-50382) 86379 521 (-850) 850 (-1000) 1000 (-1000) (-1000) 1000 430 430 1000 1000 1000)
(.fork 1 4
(G 5197 172876 (-50444) 86343 594 (-850) 850 (-1000) 1000 (-1000) (-1000) 1000 430 430 1000 1000 1000)
(.fork 1 5
(G 5197 172876 (-50483) 86319 714 (-850) 850 (-1000) 1000 (-1000) (-1000) 1000 430 430 1000 1000 1000)
(G 5197 172876 (-50449) 86337 883 (-847) 847 (-1000) 1000 (-1000) (-1000) 1000 432 432 1000 1000 1000))))
(G 5197 172876 (-50345) 86402 (-222) (-860) 860 (-1000) 1000 (-1000) (-1000) 1000 440 440 1000 1000 1000)))))))
(G 5197 172876 (-39010) 58227 71329 (-1000) (-1000) 1000 (-1000) (-1000) 1000 1000 (-1000) (-1000) (-1000) 1000 (-1000)))
theorem k8434 : Valid (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (root ![0,1,4,3,2] 2) 5 0) 0 4) 4 1) 1 3) 2 3) 5 3) 0 3) 4 3) 1 3) 5 3) 3 2) 5 2) 2 3) 0 3) 4 3) 4 2) 0 2) 5 3) 2 3) 0 3) 4 3) 3 2) 1 2) 5 2) 4 2) 2 0) := sound (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (root ![0,1,4,3,2] 2) 5 0) 0 4) 4 1) 1 3) 2 3) 5 3) 0 3) 4 3) 1 3) 5 3) 3 2) 5 2) 2 3) 0 3) 4 3) 4 2) 0 2) 5 3) 2 3) 0 3) 4 3) 3 2) 1 2) 5 2) 4 2) 2 0) w8433 (by decide +kernel)
theorem k8435 : Valid (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (root ![0,1,4,3,2] 2) 5 0) 0 4) 4 1) 1 3) 2 3) 5 3) 0 3) 4 3) 1 3) 5 3) 3 2) 5 2) 2 3) 0 3) 4 3) 4 2) 0 2) 5 3) 2 3) 0 3) 4 3) 3 2) 1 2) 5 2) 4 2) := glue (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (root ![0,1,4,3,2] 2) 5 0) 0 4) 4 1) 1 3) 2 3) 5 3) 0 3) 4 3) 1 3) 5 3) 3 2) 5 2) 2 3) 0 3) 4 3) 4 2) 0 2) 5 3) 2 3) 0 3) 4 3) 3 2) 1 2) 5 2) 4 2) 0 2 k8432 k8434 (by decide +kernel)
theorem k8436 : Valid (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (root ![0,1,4,3,2] 2) 5 0) 0 4) 4 1) 1 3) 2 3) 5 3) 0 3) 4 3) 1 3) 5 3) 3 2) 5 2) 2 3) 0 3) 4 3) 4 2) 0 2) 5 3) 2 3) 0 3) 4 3) 3 2) 1 2) 5 2) := glue (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (root ![0,1,4,3,2] 2) 5 0) 0 4) 4 1) 1 3) 2 3) 5 3) 0 3) 4 3) 1 3) 5 3) 3 2) 5 2) 2 3) 0 3) 4 3) 4 2) 0 2) 5 3) 2 3) 0 3) 4 3) 3 2) 1 2) 5 2) 2 4 k8400 k8435 (by decide +kernel)
theorem k8437 : Valid (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (root ![0,1,4,3,2] 2) 5 0) 0 4) 4 1) 1 3) 2 3) 5 3) 0 3) 4 3) 1 3) 5 3) 3 2) 5 2) 2 3) 0 3) 4 3) 4 2) 0 2) 5 3) 2 3) 0 3) 4 3) 3 2) 1 2) := glue (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (root ![0,1,4,3,2] 2) 5 0) 0 4) 4 1) 1 3) 2 3) 5 3) 0 3) 4 3) 1 3) 5 3) 3 2) 5 2) 2 3) 0 3) 4 3) 4 2) 0 2) 5 3) 2 3) 0 3) 4 3) 3 2) 1 2) 2 5 k8398 k8436 (by decide +kernel)
def w8438 : Proof := (.fork 3 4
(G 5050 173129 (-38886) 58086 71511 (-1000) 1000 (-1000) (-1000) 1000 (-1000) 1000 (-1000) (-1000) (-1000) (-1000) 1000)
(.fork 3 5
(.fork 2 5
(.fork 0 1
(.fork 4 5
(G 5050 173129 (-38971) 71784 57692 (-1000) 1000 (-1000) (-1000) 1000 (-1000) (-1000) (-1000) 1000 1000 (-1000) (-1000))
(G 5050 173129 (-50384) 86367 1474 (-860) 860 (-1000) 1000 (-1000) (-1000) 1000 410 410 1000 1000 1000))
(G 5124 173002 (-39161) 58110 71341 (-1000) (-1000) 1000 (-1000) (-1000) 1000 1000 (-1000) (-1000) 1000 1000 1000))
(.fork 0 3
(.fork 2 3
(G 5050 173129 (-50610) 86236 1413 (-860) 860 (-1000) 1000 (-1000) (-1000) 1000 410 410 1000 1000 1000)
(G 5050 173129 (-39217) 57771 71585 (-1000) 1000 (-1000) (-1000) 1000 (-1000) 1000 (-1000) (-1000) (-1000) (-1000) 1000))
(G 5050 173129 (-39057) 57947 71531 (-1000) 1000 (-1000) (-1000) 1000 (-1000) 1000 (-1000) (-1000) (-1000) (-1000) 1000)))
(.fork 0 3
(.fork 1 3
(.fork 3 5
(.fork 2 5
(G 5124 173002 (-50094) 86548 (-147) (-870) 870 (-1000) 1000 (-1000) (-1000) 1000 450 450 1000 1000 1000)
(.fork 0 2
(.fork 2 4
(G 5124 173002 (-50400) 86369 542 (-860) 860 (-1000) 1000 (-1000) (-1000) 1000 440 440 1000 1000 1000)
(.fork 1 2
(.fork 2 3
(G 5161 172938 (-51184) 1956 85886 (-850) (-1000) 850 1000 (-1000) (-1000) 1000 1000 1000 1000 410 410)
(G 5161 172938 (-39478) 57569 71605 (-1000) 1000 (-1000) (-1000) 1000 (-1000) 1000 (-1000) (-1000) (-1000) (-1000) 1000))
(G 5124 173002 (-51155) 2104 85899 (-850) (-1000) 850 1000 (-1000) (-1000) 1000 1000 1000 1000 410 410)))
(G 5124 173002 (-50332) 86409 510 (-860) 860 (-1000) 1000 (-1000) (-1000) 1000 440 440 1000 1000 1000)))
(.fork 0 3
(.fork 3 4
(.fork 2 4
(G 5124 173002 (-50179) 86498 309 (-860) 860 (-1000) 1000 (-1000) (-1000) 1000 450 450 1000 1000 1000)
(.fork 1 2
(.fork 2 5
(G 5161 172938 (-50596) 1674 86239 (-850) (-1000) 850 1000 (-1000) (-1000) 1000 1000 1000 1000 430 430)
(G 5161 172938 (-50560) 86267 1317 (-847) 847 (-1000) 1000 (-1000) (-1000) 1000 432 432 1000 1000 1000))
(G 5124 173002 (-50935) 2027 86032 (-850) (-1000) 850 1000 (-1000) (-1000) 1000 1000 1000 1000 420 420)))
(.fork 1 2
(.fork 3 5
(.fork 2 5
(G 5161 172938 (-50633) 1638 86219 (-850) (-1000) 850 1000 (-1000) (-1000) 1000 1000 1000 1000 430 430)
(G 5161 172938 (-50582) 86253 1417 (-847) 847 (-1000) 1000 (-1000) (-1000) 1000 432 432 1000 1000 1000))
(G 5161 172938 (-50557) 86268 1361 (-847) 847 (-1000) 1000 (-1000) (-1000) 1000 436 436 1000 1000 1000))
(.fork 1 3
(.fork 3 5
(G 5161 172938 (-50675) 1711 86192 (-850) (-1000) 850 1000 (-1000) (-1000) 1000 1000 1000 1000 430 430)
(G 5161 172938 (-50492) 86305 1450 (-847) 847 (-1000) 1000 (-1000) (-1000) 1000 437 437 1000 1000 1000))
(G 5124 173002 (-50619) 1834 86223 (-850) (-1000) 850 1000 (-1000) (-1000) 1000 1000 1000 1000 430 430))))
(.fork 0 2
(.fork 2 4
(G 5124 173002 (-50149) 86516 277 (-860) 860 (-1000) 1000 (-1000) (-1000) 1000 450 450 1000 1000 1000)
(.fork 1 2
(.fork 2 5
(G 5161 172938 (-50940) 1845 86033 (-850) (-1000) 850 1000 (-1000) (-1000) 1000 1000 1000 1000 420 420)
(G 5161 172938 (-50531) 86284 1286 (-847) 847 (-1000) 1000 (-1000) (-1000) 1000 432 432 1000 1000 1000))
(G 5124 173002 (-50911) 1996 86047 (-850) (-1000) 850 1000 (-1000) (-1000) 1000 1000 1000 1000 420 420)))
(G 5124 173002 (-50081) 86555 245 (-860) 860 (-1000) 1000 (-1000) (-1000) 1000 450 450 1000 1000 1000))))
(.fork 1 2
(.fork 2 5
(G 5124 173002 (-50098) 86546 (-93) (-870) 870 (-1000) 1000 (-1000) (-1000) 1000 450 450 1000 1000 1000)
(G 5124 173002 (-39531) 57670 71495 (-1000) (-1000) 1000 (-1000) (-1000) 1000 1000 (-1000) (-1000) (-1000) 1000 (-1000)))
(G 5050 173129 (-50012) 86595 187 (-870) 870 (-1000) 1000 (-1000) (-1000) 1000 450 450 1000 1000 1000)))
(.fork 0 2
(.fork 1 2
(.fork 2 5
(G 5124 173002 (-50046) 86575 (-345) (-870) 870 (-1000) 1000 (-1000) (-1000) 1000 450 450 1000 1000 1000)
(G 5124 173002 (-39481) 57785 71430 (-1000) (-1000) 1000 (-1000) (-1000) 1000 1000 (-1000) (-1000) (-1000) 1000 (-1000)))
(G 5050 173129 (-49961) 86625 (-66) (-870) 870 (-1000) 1000 (-1000) (-1000) 1000 450 450 1000 1000 1000))
(G 5050 173129 (-49779) 86729 (-376) (-870) 870 (-1000) 1000 (-1000) (-1000) 1000 450 450 1000 1000 1000)))))
theorem k8439 : Valid (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (root ![0,1,4,3,2] 2) 5 0) 0 4) 4 1) 1 3) 2 3) 5 3) 0 3) 4 3) 1 3) 5 3) 3 2) 5 2) 2 3) 0 3) 4 3) 4 2) 0 2) 5 3) 2 3) 0 3) 4 3) 3 2) 2 1) 1 5) := sound (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (root ![0,1,4,3,2] 2) 5 0) 0 4) 4 1) 1 3) 2 3) 5 3) 0 3) 4 3) 1 3) 5 3) 3 2) 5 2) 2 3) 0 3) 4 3) 4 2) 0 2) 5 3) 2 3) 0 3) 4 3) 3 2) 2 1) 1 5) w8438 (by decide +kernel)
def w8440 : Proof := (.fork 0 1
(.fork 1 4
(.fork 3 4
(G 5050 173129 (-39319) 57829 71483 (-1000) 1000 (-1000) (-1000) 1000 (-1000) 1000 (-1000) (-1000) (-1000) (-1000) 1000)
(.fork 3 5
(G 5050 173129 (-39535) 57623 71530 (-1000) 1000 (-1000) (-1000) 1000 (-1000) 1000 (-1000) (-1000) (-1000) (-1000) 1000)
(.fork 1 3
(.fork 0 3
(.fork 3 4
(G 5124 173002 (-50725) 86164 1624 (-847) 847 (-1000) 1000 (-1000) (-1000) 1000 427 427 1000 1000 1000)
(.fork 2 5
(.fork 3 5
(G 5124 173002 (-50764) 2065 86132 (-850) (-1000) 850 1000 (-1000) (-1000) 1000 1000 1000 1000 430 430)
(G 5124 173002 (-50567) 86258 1582 (-847) 847 (-1000) 1000 (-1000) (-1000) 1000 437 437 1000 1000 1000))
(G 5124 173002 (-50548) 86269 1600 (-845) 845 (-1000) 1000 (-1000) (-1000) 1000 436 436 1000 1000 1000)))
(G 5050 173129 (-39583) 57592 71529 (-1000) 1000 (-1000) (-1000) 1000 (-1000) 1000 (-1000) (-1000) (-1000) (-1000) 1000))
(G 5050 173129 (-39565) 57622 71514 (-1000) 1000 (-1000) (-1000) 1000 (-1000) 1000 (-1000) (-1000) (-1000) (-1000) 1000))))
(.fork 1 3
(.fork 3 5
(G 5050 173129 (-39737) 57464 71546 (-1000) 1000 (-1000) (-1000) 1000 (-1000) 1000 (-1000) (-1000) (-1000) (-1000) 1000)
(.fork 3 4
(G 5050 173129 (-39767) 57464 71530 (-1000) 1000 (-1000) (-1000) 1000 (-1000) 1000 (-1000) (-1000) (-1000) (-1000) 1000)
(.fork 0 3
(.fork 1 2
(.fork 2 5
(.fork 3 5
(G 5124 173002 (-50871) 2045 86070 (-850) (-1000) 850 1000 (-1000) (-1000) 1000 1000 1000 1000 430 430)
(G 5124 173002 (-50662) 86200 1700 (-847) 847 (-1000) 1000 (-1000) (-1000) 1000 437 437 1000 1000 1000))
(G 5124 173002 (-50643) 86211 1718 (-845) 845 (-1000) 1000 (-1000) (-1000) 1000 436 436 1000 1000 1000))
(.fork 1 3
(.fork 3 5
(G 5124 173002 (-50807) 2236 86102 (-847) (-1000) 847 1000 (-1000) (-1000) 1000 1000 1000 1000 432 432)
(G 5124 173002 (-50801) 86117 1768 (-847) 847 (-1000) 1000 (-1000) (-1000) 1000 437 437 1000 1000 1000))
(G 5050 173129 (-50777) 86129 1875 (-850) 850 (-1000) 1000 (-1000) (-1000) 1000 440 440 1000 1000 1000)))
(G 5050 173129 (-39785) 57433 71544 (-1000) 1000 (-1000) (-1000) 1000 (-1000) 1000 (-1000) (-1000) (-1000) (-1000) 1000))))
(G 4900 173388 (-39944) 57351 71522 (-1000) 1000 (-1000) (-1000) 1000 (-1000) 1000 (-1000) (-1000) (-1000) (-1000) 1000)))
(.fork 3 4
(G 5050 173129 (-39113) 57991 71464 (-1000) 1000 (-1000) (-1000) 1000 (-1000) 1000 (-1000) (-1000) (-1000) (-1000) 1000)
(.fork 3 5
(G 5050 173129 (-39331) 57785 71513 (-1000) 1000 (-1000) (-1000) 1000 (-1000) 1000 (-1000) (-1000) (-1000) (-1000) 1000)
(.fork 0 3
(.fork 1 2
(.fork 0 3
(.fork 3 4
(G 5124 173002 (-50668) 86200 1511 (-847) 847 (-1000) 1000 (-1000) (-1000) 1000 427 427 1000 1000 1000)
(.fork 2 5
(.fork 3 5
(G 5124 173002 (-50710) 1949 86167 (-850) (-1000) 850 1000 (-1000) (-1000) 1000 1000 1000 1000 430 430)
(G 5124 173002 (-50508) 86295 1466 (-847) 847 (-1000) 1000 (-1000) (-1000) 1000 437 437 1000 1000 1000))
(G 5124 173002 (-50490) 86305 1485 (-845) 845 (-1000) 1000 (-1000) (-1000) 1000 436 436 1000 1000 1000)))
(G 5124 173002 (-50573) 86257 1448 (-847) 847 (-1000) 1000 (-1000) (-1000) 1000 427 427 1000 1000 1000))
(.fork 1 3
(.fork 0 3
(.fork 3 4
(G 5124 173002 (-50344) 86402 409 (-860) 860 (-1000) 1000 (-1000) (-1000) 1000 450 450 1000 1000 1000)
(.fork 3 5
(G 5124 173002 (-50447) 86341 585 (-860) 860 (-1000) 1000 (-1000) (-1000) 1000 450 450 1000 1000 1000)
(G 5124 173002 (-50554) 86268 1470 (-847) 847 (-1000) 1000 (-1000) (-1000) 1000 437 437 1000 1000 1000)))
(G 5124 173002 (-50248) 86458 346 (-860) 860 (-1000) 1000 (-1000) (-1000) 1000 450 450 1000 1000 1000))
(G 5050 173129 (-50237) 86464 519 (-860) 860 (-1000) 1000 (-1000) (-1000) 1000 450 450 1000 1000 1000)))
(.fork 0 2
(.fork 1 3
(G 5124 173002 (-39562) 57820 71356 (-1000) (-1000) 1000 (-1000) (-1000) 1000 1000 (-1000) (-1000) (-1000) 1000 (-1000))
(G 5050 173129 (-39405) 57739 71509 (-1000) 1000 (-1000) (-1000) 1000 (-1000) 1000 (-1000) (-1000) (-1000) (-1000) 1000))
(G 5050 173129 (-50214) 86478 (-435) (-870) 870 (-1000) 1000 (-1000) (-1000) 1000 450 450 1000 1000 1000))))))
theorem k8441 : Valid (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (root ![0,1,4,3,2] 2) 5 0) 0 4) 4 1) 1 3) 2 3) 5 3) 0 3) 4 3) 1 3) 5 3) 3 2) 5 2) 2 3) 0 3) 4 3) 4 2) 0 2) 5 3) 2 3) 0 3) 4 3) 3 2) 2 1) 5 1) := sound (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (root ![0,1,4,3,2] 2) 5 0) 0 4) 4 1) 1 3) 2 3) 5 3) 0 3) 4 3) 1 3) 5 3) 3 2) 5 2) 2 3) 0 3) 4 3) 4 2) 0 2) 5 3) 2 3) 0 3) 4 3) 3 2) 2 1) 5 1) w8440 (by decide +kernel)
theorem k8442 : Valid (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (root ![0,1,4,3,2] 2) 5 0) 0 4) 4 1) 1 3) 2 3) 5 3) 0 3) 4 3) 1 3) 5 3) 3 2) 5 2) 2 3) 0 3) 4 3) 4 2) 0 2) 5 3) 2 3) 0 3) 4 3) 3 2) 2 1) := glue (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (root ![0,1,4,3,2] 2) 5 0) 0 4) 4 1) 1 3) 2 3) 5 3) 0 3) 4 3) 1 3) 5 3) 3 2) 5 2) 2 3) 0 3) 4 3) 4 2) 0 2) 5 3) 2 3) 0 3) 4 3) 3 2) 2 1) 1 5 k8439 k8441 (by decide +kernel)
theorem k8443 : Valid (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (root ![0,1,4,3,2] 2) 5 0) 0 4) 4 1) 1 3) 2 3) 5 3) 0 3) 4 3) 1 3) 5 3) 3 2) 5 2) 2 3) 0 3) 4 3) 4 2) 0 2) 5 3) 2 3) 0 3) 4 3) 3 2) := glue (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (root ![0,1,4,3,2] 2) 5 0) 0 4) 4 1) 1 3) 2 3) 5 3) 0 3) 4 3) 1 3) 5 3) 3 2) 5 2) 2 3) 0 3) 4 3) 4 2) 0 2) 5 3) 2 3) 0 3) 4 3) 3 2) 1 2 k8437 k8442 (by decide +kernel)
theorem k8444 : Valid (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (root ![0,1,4,3,2] 2) 5 0) 0 4) 4 1) 1 3) 2 3) 5 3) 0 3) 4 3) 1 3) 5 3) 3 2) 5 2) 2 3) 0 3) 4 3) 4 2) 0 2) 5 3) 2 3) 0 3) 4 3) := glue (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (root ![0,1,4,3,2] 2) 5 0) 0 4) 4 1) 1 3) 2 3) 5 3) 0 3) 4 3) 1 3) 5 3) 3 2) 5 2) 2 3) 0 3) 4 3) 4 2) 0 2) 5 3) 2 3) 0 3) 4 3) 2 3 k8381 k8443 (by decide +kernel)
theorem k8445 : Valid (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (root ![0,1,4,3,2] 2) 5 0) 0 4) 4 1) 1 3) 2 3) 5 3) 0 3) 4 3) 1 3) 5 3) 3 2) 5 2) 2 3) 0 3) 4 3) 4 2) 0 2) 5 3) 2 3) 0 3) := glue (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (root ![0,1,4,3,2] 2) 5 0) 0 4) 4 1) 1 3) 2 3) 5 3) 0 3) 4 3) 1 3) 5 3) 3 2) 5 2) 2 3) 0 3) 4 3) 4 2) 0 2) 5 3) 2 3) 0 3) 3 4 k8361 k8444 (by decide +kernel)
def w8446 : Proof := (.fork 0 1
(.fork 1 4
(.fork 2 4
(G 5197 172876 (-37551) 59065 71422 1000 1000 1000 1000 1000 1000 1000 (-1000) (-1000) (-1000) (-1000) 1000)
(.fork 2 5
(G 5197 172876 (-37978) 58624 71560 1000 1000 1000 1000 1000 1000 1000 (-1000) (-1000) (-1000) (-1000) 1000)
(.fork 2 3
(G 5197 172876 (-38079) 58668 71471 1000 1000 1000 1000 1000 1000 1000 (-1000) (-1000) (-1000) (-1000) 1000)
(.fork 1 2
(.fork 0 2
(G 5339 172632 (-38084) 58495 71610 1000 1000 1000 1000 1000 1000 1000 (-1000) (-1000) (-1000) (-1000) 1000)
(G 5197 172876 (-38085) 58582 71538 1000 1000 1000 1000 1000 1000 1000 (-1000) (-1000) (-1000) (-1000) 1000))
(G 5197 172876 (-38083) 58619 71508 1000 1000 1000 1000 1000 1000 1000 (-1000) (-1000) (-1000) (-1000) 1000)))))
(.fork 1 2
(.fork 2 5
(G 5197 172876 (-38479) 58362 71507 (-1000) 1000 (-1000) (-1000) 1000 (-1000) 1000 (-1000) (-1000) (-1000) (-1000) 1000)
(.fork 2 3
(G 5197 172876 (-38507) 58385 71474 (-1000) 1000 (-1000) (-1000) 1000 (-1000) 1000 (-1000) (-1000) (-1000) (-1000) 1000)
(.fork 2 4
(G 5197 172876 (-38496) 58349 71508 (-1000) 1000 (-1000) (-1000) 1000 (-1000) 1000 (-1000) (-1000) (-1000) (-1000) 1000)
(.fork 0 2
(.fork 1 2
(G 5339 172632 (-38437) 58250 71621 (-1000) 1000 (-1000) (-1000) 1000 (-1000) 1000 (-1000) (-1000) (-1000) (-1000) 1000)
(G 5197 172876 (-38659) 58129 71599 (-1000) 1000 (-1000) (-1000) 1000 (-1000) 1000 (-1000) (-1000) (-1000) (-1000) 1000))
(G 5197 172876 (-38516) 58297 71540 (-1000) 1000 (-1000) (-1000) 1000 (-1000) 1000 (-1000) (-1000) (-1000) (-1000) 1000)))))
(G 4900 173388 (-38936) 58111 71464 (-1000) 1000 (-1000) (-1000) 1000 (-1000) 1000 (-1000) (-1000) (-1000) (-1000) 1000)))
(.fork 0 2
(.fork 2 4
(G 5197 172876 (-37314) 59212 71426 1000 1000 1000 1000 1000 1000 1000 (-1000) (-1000) (-1000) (-1000) 1000)
(.fork 2 5
(G 5197 172876 (-37742) 58770 71566 1000 1000 1000 1000 1000 1000 1000 (-1000) (-1000) (-1000) (-1000) 1000)
(.fork 2 3
(G 5197 172876 (-37843) 58814 71476 1000 1000 1000 1000 1000 1000 1000 (-1000) (-1000) (-1000) (-1000) 1000)
(.fork 1 2
(G 5339 172632 (-37842) 58682 71585 1000 1000 1000 1000 1000 1000 1000 (-1000) (-1000) (-1000) (-1000) 1000)
(G 5197 172876 (-37844) 58769 71512 1000 1000 1000 1000 1000 1000 1000 (-1000) (-1000) (-1000) (-1000) 1000)))))
(G 5197 172876 (-37058) 59451 71360 1000 1000 1000 1000 1000 1000 1000 (-1000) (-1000) (-1000) (-1000) 1000)))
theorem k8447 : Valid (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (root ![0,1,4,3,2] 2) 5 0) 0 4) 4 1) 1 3) 2 3) 5 3) 0 3) 4 3) 1 3) 5 3) 3 2) 5 2) 2 3) 0 3) 4 3) 4 2) 0 2) 5 3) 2 3) 3 0) := sound (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (root ![0,1,4,3,2] 2) 5 0) 0 4) 4 1) 1 3) 2 3) 5 3) 0 3) 4 3) 1 3) 5 3) 3 2) 5 2) 2 3) 0 3) 4 3) 4 2) 0 2) 5 3) 2 3) 3 0) w8446 (by decide +kernel)
theorem k8448 : Valid (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (root ![0,1,4,3,2] 2) 5 0) 0 4) 4 1) 1 3) 2 3) 5 3) 0 3) 4 3) 1 3) 5 3) 3 2) 5 2) 2 3) 0 3) 4 3) 4 2) 0 2) 5 3) 2 3) := glue (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (root ![0,1,4,3,2] 2) 5 0) 0 4) 4 1) 1 3) 2 3) 5 3) 0 3) 4 3) 1 3) 5 3) 3 2) 5 2) 2 3) 0 3) 4 3) 4 2) 0 2) 5 3) 2 3) 0 3 k8445 k8447 (by decide +kernel)
def w8449 : Proof := (.fork 1 2
(.fork 2 5
(.fork 3 5
(G 5197 172876 (-37089) 59249 71512 (-1000) 1000 (-1000) (-1000) 1000 (-1000) 1000 (-1000) (-1000) (-1000) (-1000) 1000)
(G 5339 172632 (-37764) 72234 57933 (-1000) 1000 (-1000) (-1000) 1000 (-1000) 1000 1000 1000 1000 (-1000) (-1000)))
(G 5478 172393 (-37250) 72283 58204 (-1000) 1000 (-1000) (-1000) 1000 (-1000) 1000 1000 1000 1000 (-1000) (-1000)))
(.fork 0 1
(.fork 1 4
(.fork 3 4
(G 5197 172876 (-37534) 59073 71425 (-1000) 1000 (-1000) (-1000) 1000 (-1000) 1000 (-1000) (-1000) (-1000) (-1000) 1000)
(.fork 3 5
(G 5197 172876 (-38008) 58635 71536 (-1000) 1000 (-1000) (-1000) 1000 (-1000) 1000 (-1000) (-1000) (-1000) (-1000) 1000)
(.fork 1 3
(.fork 0 3
(G 5339 172632 (-38080) 58451 71648 1000 1000 1000 1000 1000 1000 1000 (-1000) (-1000) (-1000) (-1000) 1000)
(G 5197 172876 (-38040) 58614 71535 (-1000) 1000 (-1000) (-1000) 1000 (-1000) 1000 (-1000) (-1000) (-1000) (-1000) 1000))
(G 5197 172876 (-38021) 58666 71503 (-1000) 1000 (-1000) (-1000) 1000 (-1000) 1000 (-1000) (-1000) (-1000) (-1000) 1000))))
(.fork 1 3
(.fork 3 5
(G 5197 172876 (-38457) 58293 71575 (-1000) 1000 (-1000) (-1000) 1000 (-1000) 1000 (-1000) (-1000) (-1000) (-1000) 1000)
(.fork 3 4
(G 5197 172876 (-38470) 58325 71543 (-1000) 1000 (-1000) (-1000) 1000 (-1000) 1000 (-1000) (-1000) (-1000) (-1000) 1000)
(.fork 0 3
(.fork 1 3
(G 5339 172632 (-38409) 58226 71655 (-1000) 1000 (-1000) (-1000) 1000 (-1000) 1000 (-1000) (-1000) (-1000) (-1000) 1000)
(G 5197 172876 (-38632) 58105 71633 (-1000) 1000 (-1000) (-1000) 1000 (-1000) 1000 (-1000) (-1000) (-1000) (-1000) 1000))
(G 5197 172876 (-38489) 58273 71574 (-1000) 1000 (-1000) (-1000) 1000 (-1000) 1000 (-1000) (-1000) (-1000) (-1000) 1000))))
(G 4900 173388 (-38915) 58043 71531 (-1000) 1000 (-1000) (-1000) 1000 (-1000) 1000 (-1000) (-1000) (-1000) (-1000) 1000)))
(.fork 0 3
(.fork 3 4
(G 5197 172876 (-37325) 59195 71434 (-1000) 1000 (-1000) (-1000) 1000 (-1000) 1000 (-1000) (-1000) (-1000) (-1000) 1000)
(.fork 3 5
(G 5197 172876 (-37801) 58756 71546 (-1000) 1000 (-1000) (-1000) 1000 (-1000) 1000 (-1000) (-1000) (-1000) (-1000) 1000)
(.fork 1 3
(G 5339 172632 (-37838) 58638 71623 1000 1000 1000 1000 1000 1000 1000 (-1000) (-1000) (-1000) (-1000) 1000)
(G 5197 172876 (-37813) 58789 71512 (-1000) 1000 (-1000) (-1000) 1000 (-1000) 1000 (-1000) (-1000) (-1000) (-1000) 1000))))
(G 5197 172876 (-37075) 59428 71370 (-1000) 1000 (-1000) (-1000) 1000 (-1000) 1000 (-1000) (-1000) (-1000) (-1000) 1000))))
theorem k8450 : Valid (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (root ![0,1,4,3,2] 2) 5 0) 0 4) 4 1) 1 3) 2 3) 5 3) 0 3) 4 3) 1 3) 5 3) 3 2) 5 2) 2 3) 0 3) 4 3) 4 2) 0 2) 5 3) 3 2) := sound (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (root ![0,1,4,3,2] 2) 5 0) 0 4) 4 1) 1 3) 2 3) 5 3) 0 3) 4 3) 1 3) 5 3) 3 2) 5 2) 2 3) 0 3) 4 3) 4 2) 0 2) 5 3) 3 2) w8449 (by decide +kernel)
theorem k8451 : Valid (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (root ![0,1,4,3,2] 2) 5 0) 0 4) 4 1) 1 3) 2 3) 5 3) 0 3) 4 3) 1 3) 5 3) 3 2) 5 2) 2 3) 0 3) 4 3) 4 2) 0 2) 5 3) := glue (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (root ![0,1,4,3,2] 2) 5 0) 0 4) 4 1) 1 3) 2 3) 5 3) 0 3) 4 3) 1 3) 5 3) 3 2) 5 2) 2 3) 0 3) 4 3) 4 2) 0 2) 5 3) 2 3 k8448 k8450 (by decide +kernel)
theorem k8452 : Valid (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (root ![0,1,4,3,2] 2) 5 0) 0 4) 4 1) 1 3) 2 3) 5 3) 0 3) 4 3) 1 3) 5 3) 3 2) 5 2) 2 3) 0 3) 4 3) 4 2) 0 2) := glue (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (root ![0,1,4,3,2] 2) 5 0) 0 4) 4 1) 1 3) 2 3) 5 3) 0 3) 4 3) 1 3) 5 3) 3 2) 5 2) 2 3) 0 3) 4 3) 4 2) 0 2) 3 5 k8359 k8451 (by decide +kernel)
def w8453 : Proof := (.fork 3 5
(G 4900 173388 (-36791) 59789 71216 (-1000) 1000 (-1000) (-1000) 1000 (-1000) 1000 (-1000) (-1000) (-1000) (-1000) 1000)
(.fork 0 3
(.fork 2 3
(.fork 3 4
(G 4900 173388 (-38301) 58726 71304 (-1000) 1000 (-1000) (-1000) 1000 (-1000) 1000 (-1000) (-1000) (-1000) (-1000) 1000)
(.fork 3 5
(.fork 0 3
(.fork 1 5
(G 4975 173259 (-50773) 2168 86124 (-880) (-1000) 880 1000 (-1000) (-1000) 1000 1000 1000 1000 410 410)
(.fork 1 2
(G 4975 173259 (-49620) 86821 241 (-870) 870 (-1000) 1000 (-1000) (-1000) 1000 450 450 1000 1000 1000)
(.fork 1 4
(G 4975 173259 (-49874) 86674 532 (-870) 870 (-1000) 1000 (-1000) (-1000) 1000 450 450 1000 1000 1000)
(.fork 0 1
(.fork 1 3
(G 4938 173322 (-50441) 86338 1228 (-870) 870 (-1000) 1000 (-1000) (-1000) 1000 450 450 1000 1000 1000)
(G 4900 173388 (-39982) 57369 71486 (-1000) 1000 (-1000) (-1000) 1000 (-1000) 1000 (-1000) (-1000) (-1000) (-1000) 1000))
(G 4938 173322 (-50116) 86529 1035 (-870) 870 (-1000) 1000 (-1000) (-1000) 1000 450 450 1000 1000 1000)))))
(G 4900 173388 (-38884) 58302 71336 (-1000) 1000 (-1000) (-1000) 1000 (-1000) 1000 (-1000) (-1000) (-1000) (-1000) 1000))
(.fork 0 3
(.fork 2 3
(.fork 3 4
(.fork 1 4
(G 4900 173388 (-50474) 86324 681 (-870) 870 (-1000) 1000 (-1000) (-1000) 1000 450 450 1000 1000 1000)
(.fork 0 1
(.fork 1 5
(G 4900 173388 (-50905) 86064 1290 (-870) 870 (-1000) 1000 (-1000) (-1000) 1000 450 450 1000 1000 1000)
(G 4900 173388 (-50440) 86312 2462 (-850) 850 (-1000) 1000 (-1000) (-1000) 1000 450 450 1000 1000 1000))
(G 4900 173388 (-50837) 86106 1200 (-870) 870 (-1000) 1000 (-1000) (-1000) 1000 450 450 1000 1000 1000)))
(.fork 3 5
(.fork 0 1
(.fork 1 5
(G 4900 173388 (-51009) 85997 1607 (-870) 870 (-1000) 1000 (-1000) (-1000) 1000 450 450 1000 1000 1000)
(G 4900 173388 (-50538) 86245 2784 (-850) 850 (-1000) 1000 (-1000) (-1000) 1000 450 450 1000 1000 1000))
(G 4900 173388 (-50939) 86040 1513 (-870) 870 (-1000) 1000 (-1000) (-1000) 1000 450 450 1000 1000 1000))
(G 4900 173388 (-51201) 85851 2848 (-850) 850 (-1000) 1000 (-1000) (-1000) 1000 450 450 1000 1000 1000)))
(.fork 1 2
(G 4900 173388 (-50160) 86509 330 (-870) 870 (-1000) 1000 (-1000) (-1000) 1000 450 450 1000 1000 1000)
(.fork 1 4
(G 4900 173388 (-50415) 86359 619 (-870) 870 (-1000) 1000 (-1000) (-1000) 1000 450 450 1000 1000 1000)
(.fork 0 1
(.fork 1 5
(G 4900 173388 (-50845) 86100 1228 (-870) 870 (-1000) 1000 (-1000) (-1000) 1000 450 450 1000 1000 1000)
(G 4900 173388 (-50382) 86347 2399 (-850) 850 (-1000) 1000 (-1000) (-1000) 1000 450 450 1000 1000 1000))
(G 4900 173388 (-50777) 86142 1138 (-870) 870 (-1000) 1000 (-1000) (-1000) 1000 450 450 1000 1000 1000)))))
(.fork 0 1
(.fork 1 2
(G 4900 173388 (-50035) 86581 375 (-870) 870 (-1000) 1000 (-1000) (-1000) 1000 450 450 1000 1000 1000)
(.fork 1 4
(G 4900 173388 (-50289) 86433 662 (-870) 870 (-1000) 1000 (-1000) (-1000) 1000 450 450 1000 1000 1000)
(.fork 1 3
(G 4900 173388 (-50650) 86216 1177 (-870) 870 (-1000) 1000 (-1000) (-1000) 1000 450 450 1000 1000 1000)
(.fork 1 5
(G 4900 173388 (-50717) 86176 1266 (-870) 870 (-1000) 1000 (-1000) (-1000) 1000 450 450 1000 1000 1000)
(G 4900 173388 (-40046) 57409 71418 (-1000) 1000 (-1000) (-1000) 1000 (-1000) 1000 (-1000) (-1000) (-1000) (-1000) 1000)))))
(G 4900 173388 (-49649) 86804 305 (-870) 870 (-1000) 1000 (-1000) (-1000) 1000 450 450 1000 1000 1000)))))
(G 4900 173388 (-37819) 59097 71255 (-1000) 1000 (-1000) (-1000) 1000 (-1000) 1000 (-1000) (-1000) (-1000) (-1000) 1000))
(G 4900 173388 (-37316) 59649 71060 (-1000) 1000 (-1000) (-1000) 1000 (-1000) 1000 (-1000) (-1000) (-1000) (-1000) 1000)))
theorem k8454 : Valid (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (root ![0,1,4,3,2] 2) 5 0) 0 4) 4 1) 1 3) 2 3) 5 3) 0 3) 4 3) 1 3) 5 3) 3 2) 5 2) 2 3) 0 3) 4 3) 4 2) 2 0) := sound (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (root ![0,1,4,3,2] 2) 5 0) 0 4) 4 1) 1 3) 2 3) 5 3) 0 3) 4 3) 1 3) 5 3) 3 2) 5 2) 2 3) 0 3) 4 3) 4 2) 2 0) w8453 (by decide +kernel)
theorem k8455 : Valid (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (root ![0,1,4,3,2] 2) 5 0) 0 4) 4 1) 1 3) 2 3) 5 3) 0 3) 4 3) 1 3) 5 3) 3 2) 5 2) 2 3) 0 3) 4 3) 4 2) := glue (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (root ![0,1,4,3,2] 2) 5 0) 0 4) 4 1) 1 3) 2 3) 5 3) 0 3) 4 3) 1 3) 5 3) 3 2) 5 2) 2 3) 0 3) 4 3) 4 2) 0 2 k8452 k8454 (by decide +kernel)
theorem k8456 : Valid (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (root ![0,1,4,3,2] 2) 5 0) 0 4) 4 1) 1 3) 2 3) 5 3) 0 3) 4 3) 1 3) 5 3) 3 2) 5 2) 2 3) 0 3) 4 3) := glue (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (root ![0,1,4,3,2] 2) 5 0) 0 4) 4 1) 1 3) 2 3) 5 3) 0 3) 4 3) 1 3) 5 3) 3 2) 5 2) 2 3) 0 3) 4 3) 2 4 k8357 k8455 (by decide +kernel)
theorem k8457 : Valid (split (split (split (split (split (split (split (split (split (split (split (split (split (split (root ![0,1,4,3,2] 2) 5 0) 0 4) 4 1) 1 3) 2 3) 5 3) 0 3) 4 3) 1 3) 5 3) 3 2) 5 2) 2 3) 0 3) := glue (split (split (split (split (split (split (split (split (split (split (split (split (split (split (root ![0,1,4,3,2] 2) 5 0) 0 4) 4 1) 1 3) 2 3) 5 3) 0 3) 4 3) 1 3) 5 3) 3 2) 5 2) 2 3) 0 3) 3 4 k8355 k8456 (by decide +kernel)
def w8458 : Proof := (G 4900 173388 (-36633) 60396 70784 (-1000) 1000 (-1000) (-1000) 1000 (-1000) 1000 (-1000) (-1000) (-1000) (-1000) 1000)
theorem k8459 : Valid (split (split (split (split (split (split (split (split (split (split (split (split (split (split (root ![0,1,4,3,2] 2) 5 0) 0 4) 4 1) 1 3) 2 3) 5 3) 0 3) 4 3) 1 3) 5 3) 3 2) 5 2) 2 3) 3 0) := sound (split (split (split (split (split (split (split (split (split (split (split (split (split (split (root ![0,1,4,3,2] 2) 5 0) 0 4) 4 1) 1 3) 2 3) 5 3) 0 3) 4 3) 1 3) 5 3) 3 2) 5 2) 2 3) 3 0) w8458 (by decide +kernel)
theorem k8460 : Valid (split (split (split (split (split (split (split (split (split (split (split (split (split (root ![0,1,4,3,2] 2) 5 0) 0 4) 4 1) 1 3) 2 3) 5 3) 0 3) 4 3) 1 3) 5 3) 3 2) 5 2) 2 3) := glue (split (split (split (split (split (split (split (split (split (split (split (split (split (root ![0,1,4,3,2] 2) 5 0) 0 4) 4 1) 1 3) 2 3) 5 3) 0 3) 4 3) 1 3) 5 3) 3 2) 5 2) 2 3) 0 3 k8457 k8459 (by decide +kernel)
def w8461 : Proof := (G 4900 173388 (-36456) 59945 71257 (-1000) 1000 (-1000) (-1000) 1000 (-1000) 1000 (-1000) (-1000) (-1000) (-1000) 1000)
theorem k8462 : Valid (split (split (split (split (split (split (split (split (split (split (split (split (split (root ![0,1,4,3,2] 2) 5 0) 0 4) 4 1) 1 3) 2 3) 5 3) 0 3) 4 3) 1 3) 5 3) 3 2) 5 2) 3 2) := sound (split (split (split (split (split (split (split (split (split (split (split (split (split (root ![0,1,4,3,2] 2) 5 0) 0 4) 4 1) 1 3) 2 3) 5 3) 0 3) 4 3) 1 3) 5 3) 3 2) 5 2) 3 2) w8461 (by decide +kernel)
theorem k8463 : Valid (split (split (split (split (split (split (split (split (split (split (split (split (root ![0,1,4,3,2] 2) 5 0) 0 4) 4 1) 1 3) 2 3) 5 3) 0 3) 4 3) 1 3) 5 3) 3 2) 5 2) := glue (split (split (split (split (split (split (split (split (split (split (split (split (root ![0,1,4,3,2] 2) 5 0) 0 4) 4 1) 1 3) 2 3) 5 3) 0 3) 4 3) 1 3) 5 3) 3 2) 5 2) 2 3 k8460 k8462 (by decide +kernel)
theorem k8464 : Valid (split (split (split (split (split (split (split (split (split (split (split (root ![0,1,4,3,2] 2) 5 0) 0 4) 4 1) 1 3) 2 3) 5 3) 0 3) 4 3) 1 3) 5 3) 3 2) := glue (split (split (split (split (split (split (split (split (split (split (split (root ![0,1,4,3,2] 2) 5 0) 0 4) 4 1) 1 3) 2 3) 5 3) 0 3) 4 3) 1 3) 5 3) 3 2) 2 5 k8353 k8463 (by decide +kernel)
def w8467 : Proof := (G 4900 173388 (-36450) 59436 71685 (-1000) 1000 (-1000) (-1000) 1000 (-1000) 1000 (-1000) (-1000) (-1000) (-1000) 1000)
theorem k8468 : Valid (split (split (split (split (split (split (split (split (split (root ![0,1,4,3,2] 2) 5 0) 0 4) 4 1) 1 3) 2 3) 5 3) 0 3) 4 3) 3 1) := sound (split (split (split (split (split (split (split (split (split (root ![0,1,4,3,2] 2) 5 0) 0 4) 4 1) 1 3) 2 3) 5 3) 0 3) 4 3) 3 1) w8467 (by decide +kernel)
def w8471 : Proof := (G 4900 173388 (-22985) 70457 67139 (-1000) 1000 (-1000) (-1000) 1000 (-1000) 1000 (-1000) (-1000) 1000 1000 1000)
theorem k8472 : Valid (split (split (split (split (split (split (split (root ![0,1,4,3,2] 2) 5 0) 0 4) 4 1) 1 3) 2 3) 5 3) 3 0) := sound (split (split (split (split (split (split (split (root ![0,1,4,3,2] 2) 5 0) 0 4) 4 1) 1 3) 2 3) 5 3) 3 0) w8471 (by decide +kernel)
def w8475 : Proof := (.fork 2 5
(G 6929 169909 (-16225) 76135 62771 (-1000) 1000 (-1000) (-1000) 1000 (-1000) 1000 1000 1000 1000 (-1000) (-1000))
(.fork 2 4
(G 6929 169909 (-17435) 77284 61018 (-1000) 1000 (-1000) (-1000) 1000 (-1000) 1000 1000 1000 1000 (-1000) (-1000))
(.fork 0 2
(.fork 2 3
(G 6929 169909 (-15453) 73987 65476 (-1000) 1000 (-1000) (-1000) 1000 (-1000) 1000 1000 1000 1000 (-1000) (-1000))
(.fork 1 2
(G 8487 167262 (-9838) 78695 60912 (-800) 800 (-1000) (-800) 1000 (-800) 1000 1000 1000 1000 (-1000) (-1000))
(G 6929 169909 (-13114) 73917 66062 (-1000) 1000 (-1000) (-1000) 1000 (-1000) 1000 1000 1000 1000 (-1000) (-1000))))
(G 6929 169909 (-15915) 76295 62656 (-1000) 1000 (-1000) (-1000) 1000 (-1000) 1000 1000 1000 1000 (-1000) (-1000)))))
theorem k8476 : Valid (split (split (split (split (split (root ![0,1,4,3,2] 2) 5 0) 0 4) 4 1) 1 3) 3 2) := sound (split (split (split (split (split (root ![0,1,4,3,2] 2) 5 0) 0 4) 4 1) 1 3) 3 2) w8475 (by decide +kernel)
def w8478 : Proof := (.fork 1 5
(.fork 2 5
(G 6929 169909 (-15554) 78180 60382 (-1000) 1000 (-1000) (-1000) 1000 (-1000) 1000 1000 1000 1000 (-1000) (-1000))
(.fork 2 4
(G 6929 169909 (-14515) 78102 60741 (-1000) 1000 (-1000) (-1000) 1000 (-1000) 1000 1000 1000 1000 (-1000) (-1000))
(.fork 0 2
(.fork 2 3
(G 6929 169909 (-10771) 73777 66640 (-1000) 1000 (-1000) (-1000) 1000 (-1000) 1000 1000 1000 1000 (-1000) (-1000))
(G 8487 167262 (-7180) 78682 61299 (-800) 800 (-1000) (-800) 1000 (-800) 1000 1000 1000 1000 (-1000) (-1000)))
(G 6929 169909 (-14444) 77840 61092 (-1000) 1000 (-1000) (-1000) 1000 (-1000) 1000 1000 1000 1000 (-1000) (-1000)))))
(.fork 1 4
(.fork 2 4
(G 6929 169909 (-14243) 78334 60506 (-1000) 1000 (-1000) (-1000) 1000 (-1000) 1000 1000 1000 1000 (-1000) (-1000))
(.fork 0 2
(.fork 2 3
(G 6929 169909 (-12157) 75095 64907 (-1000) 1000 (-1000) (-1000) 1000 (-1000) 1000 1000 1000 1000 (-1000) (-1000))
(G 8487 167262 (-8557) 79008 60701 (-800) 800 (-1000) (-800) 1000 (-800) 1000 1000 1000 1000 (-1000) (-1000)))
(G 6929 169909 (-13235) 77646 61611 (-1000) 1000 (-1000) (-1000) 1000 (-1000) 1000 1000 1000 1000 (-1000) (-1000))))
(.fork 0 1
(.fork 1 3
(.fork 2 3
(G 6929 169909 (-13053) 73960 66027 (-1000) 1000 (-1000) (-1000) 1000 (-1000) 1000 1000 1000 1000 (-1000) (-1000))
(G 8487 167262 (-9792) 78789 60798 (-800) 800 (-1000) (-800) 1000 (-800) 1000 1000 1000 1000 (-1000) (-1000)))
(.fork 1 5
(G 8487 167262 (-7236) 78880 61038 (-800) 800 (-1000) (-800) 1000 (-800) 1000 1000 1000 1000 (-1000) (-1000))
(G 8487 167262 (-60640) 79156 7558 (-1000) 1000 (-1000) (-1000) (-800) 800 (-800) (-1000) 800 1000 (-1000) (-1000))))
(.fork 0 2
(.fork 2 3
(G 6929 169909 (-12116) 75145 64857 (-1000) 1000 (-1000) (-1000) 1000 (-1000) 1000 1000 1000 1000 (-1000) (-1000))
(G 8487 167262 (-8489) 78998 60723 (-800) 800 (-1000) (-800) 1000 (-800) 1000 1000 1000 1000 (-1000) (-1000)))
(G 6929 169909 (-13168) 77682 61581 (-1000) 1000 (-1000) (-1000) 1000 (-1000) 1000 1000 1000 1000 (-1000) (-1000))))))
theorem k8479 : Valid (split (split (split (split (root ![0,1,4,3,2] 2) 5 0) 0 4) 4 1) 3 1) := sound (split (split (split (split (root ![0,1,4,3,2] 2) 5 0) 0 4) 4 1) 3 1) w8478 (by decide +kernel)
def w8482 : Proof := (G 4900 173388 (-23096) 74140 63007 (-1000) 1000 (-1000) (-1000) 1000 (-1000) 1000 1000 1000 1000 (-1000) (-1000))
theorem k8483 : Valid (split (split (split (split (split (split (root ![0,1,4,3,2] 2) 5 0) 4 0) 0 3) 1 3) 2 3) 3 5) := sound (split (split (split (split (split (split (root ![0,1,4,3,2] 2) 5 0) 4 0) 0 3) 1 3) 2 3) 3 5) w8482 (by decide +kernel)
def w8484 : Proof := (G 4900 173388 (-26235) 67355 69101 (-1000) 1000 (-1000) (-1000) 1000 (-1000) 1000 (-1000) (-1000) 1000 1000 1000)
theorem k8485 : Valid (split (split (split (split (split (split (split (root ![0,1,4,3,2] 2) 5 0) 4 0) 0 3) 1 3) 2 3) 5 3) 3 4) := sound (split (split (split (split (split (split (split (root ![0,1,4,3,2] 2) 5 0) 4 0) 0 3) 1 3) 2 3) 5 3) 3 4) w8484 (by decide +kernel)
def w8486 : Proof := (G 3464 175871 (-38645) 58323 71449 (-1000) (-1000) 1000 (-1000) (-1000) 1000 1000 (-1000) (-1000) (-1000) 1000 (-1000))
theorem k8487 : Valid (split (split (split (split (split (split (split (split (split (root ![0,1,4,3,2] 2) 5 0) 4 0) 0 3) 1 3) 2 3) 5 3) 4 3) 1 3) 3 5) := sound (split (split (split (split (split (split (split (split (split (root ![0,1,4,3,2] 2) 5 0) 4 0) 0 3) 1 3) 2 3) 5 3) 4 3) 1 3) 3 5) w8486 (by decide +kernel)
end Tetra.Far.Fast
