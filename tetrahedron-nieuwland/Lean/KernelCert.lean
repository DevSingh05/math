import KernelPart000
import KernelPart001
import KernelPart002
import KernelPart003
import KernelPart004
import KernelPart005
import KernelPart006
import KernelPart007
import KernelPart008
import KernelPart009
import KernelPart010
import KernelPart011
import KernelPart012
import KernelPart013
import KernelPart014
import KernelPart015
import KernelPart016
import KernelPart017
import KernelPart018
import KernelPart019
import KernelPart020
import KernelPart021
import KernelPart022
import KernelPart023
import KernelPart024
import KernelPart025
import KernelPart026
import KernelPart027
import KernelPart028
import KernelPart029
import KernelPart030
import KernelPart031
import KernelPart032
import KernelPart033
import KernelPart034
import KernelPart035
import KernelPart036
import KernelPart037
import KernelPart038
import KernelPart039
import KernelPart040
import KernelPart041
import KernelPart042
import KernelPart043
import KernelPart044
import KernelPart045
import KernelPart046
import KernelPart047
import KernelPart048
import KernelPart049
import KernelPart050
import KernelPart051
import KernelPart052
import KernelPart053
import KernelPart054
import KernelPart055
import KernelPart056
import KernelPart057
import KernelPart058
import KernelPart059
import KernelPart060
import KernelPart061
import KernelPart062
import KernelPart063
import KernelPart064
import KernelPart065
import KernelPart066
import KernelPart067
import KernelPart068
import KernelPart069
import KernelPart070
import KernelPart071
import KernelPart072
import KernelPart073
import KernelPart074
import KernelPart075
import KernelPart076
namespace Tetra.Far.Fast
set_option maxHeartbeats 2000000
set_option maxRecDepth 8192
theorem k657 : Valid (root ![0,1,4,3,2] 0) := glue (root ![0,1,4,3,2] 0) 0 5 k528 k656 (by decide +kernel)
theorem k1429 : Valid (split (root ![0,2,4,1,3] 0) 5 2) := glue (split (root ![0,2,4,1,3] 0) 5 2) 0 3 k1273 k1428 (by decide +kernel)
theorem k1430 : Valid (root ![0,2,4,1,3] 0) := glue (root ![0,2,4,1,3] 0) 2 5 k1217 k1429 (by decide +kernel)
theorem k2033 : Valid (split (split (root ![0,3,4,1,2] 0) 2 5) 0 5) := glue (split (split (root ![0,3,4,1,2] 0) 2 5) 0 5) 1 5 k1847 k2032 (by decide +kernel)
theorem k2239 : Valid (split (split (split (split (root ![0,3,4,1,2] 0) 2 5) 5 0) 0 3) 1 4) := glue (split (split (split (split (root ![0,3,4,1,2] 0) 2 5) 5 0) 0 3) 1 4) 3 5 k2146 k2238 (by decide +kernel)
theorem k2242 : Valid (split (split (split (root ![0,3,4,1,2] 0) 2 5) 5 0) 0 3) := glue (split (split (split (root ![0,3,4,1,2] 0) 2 5) 5 0) 0 3) 1 4 k2239 k2241 (by decide +kernel)
theorem k2398 : Valid (split (split (root ![0,3,4,1,2] 0) 2 5) 5 0) := glue (split (split (root ![0,3,4,1,2] 0) 2 5) 5 0) 0 3 k2242 k2397 (by decide +kernel)
theorem k2399 : Valid (split (root ![0,3,4,1,2] 0) 2 5) := glue (split (root ![0,3,4,1,2] 0) 2 5) 0 5 k2033 k2398 (by decide +kernel)
theorem k2653 : Valid (split (split (split (root ![0,3,4,1,2] 0) 5 2) 0 3) 1 4) := glue (split (split (split (root ![0,3,4,1,2] 0) 5 2) 0 3) 1 4) 2 4 k2518 k2652 (by decide +kernel)
theorem k2683 : Valid (split (split (root ![0,3,4,1,2] 0) 5 2) 0 3) := glue (split (split (root ![0,3,4,1,2] 0) 5 2) 0 3) 1 4 k2653 k2682 (by decide +kernel)
theorem k2859 : Valid (split (split (split (split (split (split (root ![0,3,4,1,2] 0) 5 2) 3 0) 0 4) 1 4) 2 4) 3 4) := glue (split (split (split (split (split (split (root ![0,3,4,1,2] 0) 5 2) 3 0) 0 4) 1 4) 2 4) 3 4) 4 5 k2733 k2858 (by decide +kernel)
theorem k2910 : Valid (split (split (split (split (split (root ![0,3,4,1,2] 0) 5 2) 3 0) 0 4) 1 4) 2 4) := glue (split (split (split (split (split (root ![0,3,4,1,2] 0) 5 2) 3 0) 0 4) 1 4) 2 4) 3 4 k2859 k2909 (by decide +kernel)
theorem k3027 : Valid (split (split (split (split (root ![0,3,4,1,2] 0) 5 2) 3 0) 0 4) 1 4) := glue (split (split (split (split (root ![0,3,4,1,2] 0) 5 2) 3 0) 0 4) 1 4) 2 4 k2910 k3026 (by decide +kernel)
theorem k3036 : Valid (split (split (split (root ![0,3,4,1,2] 0) 5 2) 3 0) 0 4) := glue (split (split (split (root ![0,3,4,1,2] 0) 5 2) 3 0) 0 4) 1 4 k3027 k3035 (by decide +kernel)
theorem k3048 : Valid (split (split (root ![0,3,4,1,2] 0) 5 2) 3 0) := glue (split (split (root ![0,3,4,1,2] 0) 5 2) 3 0) 0 4 k3036 k3047 (by decide +kernel)
theorem k3049 : Valid (split (root ![0,3,4,1,2] 0) 5 2) := glue (split (root ![0,3,4,1,2] 0) 5 2) 0 3 k2683 k3048 (by decide +kernel)
theorem k3050 : Valid (root ![0,3,4,1,2] 0) := glue (root ![0,3,4,1,2] 0) 2 5 k2399 k3049 (by decide +kernel)
theorem k3340 : Valid (root ![0,3,4,1,2] 1) := glue (root ![0,3,4,1,2] 1) 2 5 k3232 k3339 (by decide +kernel)
theorem k4163 : Valid (split (split (split (root ![0,2,4,3,1] 0) 2 5) 0 5) 1 5) := glue (split (split (split (root ![0,2,4,3,1] 0) 2 5) 0 5) 1 5) 3 5 k3986 k4162 (by decide +kernel)
theorem k4411 : Valid (split (split (split (split (root ![0,2,4,3,1] 0) 2 5) 0 5) 5 1) 1 4) := glue (split (split (split (split (root ![0,2,4,3,1] 0) 2 5) 0 5) 5 1) 1 4) 0 3 k4306 k4410 (by decide +kernel)
theorem k4414 : Valid (split (split (split (root ![0,2,4,3,1] 0) 2 5) 0 5) 5 1) := glue (split (split (split (root ![0,2,4,3,1] 0) 2 5) 0 5) 5 1) 1 4 k4411 k4413 (by decide +kernel)
theorem k4415 : Valid (split (split (root ![0,2,4,3,1] 0) 2 5) 0 5) := glue (split (split (root ![0,2,4,3,1] 0) 2 5) 0 5) 1 5 k4163 k4414 (by decide +kernel)
theorem k4731 : Valid (split (split (split (split (split (split (root ![0,2,4,3,1] 0) 2 5) 5 0) 0 4) 1 4) 5 3) 3 4) := glue (split (split (split (split (split (split (root ![0,2,4,3,1] 0) 2 5) 5 0) 0 4) 1 4) 5 3) 3 4) 4 5 k4599 k4730 (by decide +kernel)
theorem k4803 : Valid (split (split (split (split (split (root ![0,2,4,3,1] 0) 2 5) 5 0) 0 4) 1 4) 5 3) := glue (split (split (split (split (split (root ![0,2,4,3,1] 0) 2 5) 5 0) 0 4) 1 4) 5 3) 3 4 k4731 k4802 (by decide +kernel)
theorem k4804 : Valid (split (split (split (split (root ![0,2,4,3,1] 0) 2 5) 5 0) 0 4) 1 4) := glue (split (split (split (split (root ![0,2,4,3,1] 0) 2 5) 5 0) 0 4) 1 4) 3 5 k4525 k4803 (by decide +kernel)
theorem k4807 : Valid (split (split (split (root ![0,2,4,3,1] 0) 2 5) 5 0) 0 4) := glue (split (split (split (root ![0,2,4,3,1] 0) 2 5) 5 0) 0 4) 1 4 k4804 k4806 (by decide +kernel)
theorem k4813 : Valid (split (split (root ![0,2,4,3,1] 0) 2 5) 5 0) := glue (split (split (root ![0,2,4,3,1] 0) 2 5) 5 0) 0 4 k4807 k4812 (by decide +kernel)
theorem k4814 : Valid (split (root ![0,2,4,3,1] 0) 2 5) := glue (split (root ![0,2,4,3,1] 0) 2 5) 0 5 k4415 k4813 (by decide +kernel)
theorem k4922 : Valid (root ![0,2,4,3,1] 0) := glue (root ![0,2,4,3,1] 0) 2 5 k4814 k4921 (by decide +kernel)
theorem k5226 : Valid (split (split (split (split (root ![0,2,4,3,1] 1) 2 5) 0 5) 1 5) 5 3) := glue (split (split (split (split (root ![0,2,4,3,1] 1) 2 5) 0 5) 1 5) 5 3) 0 3 k5151 k5225 (by decide +kernel)
theorem k5227 : Valid (split (split (split (root ![0,2,4,3,1] 1) 2 5) 0 5) 1 5) := glue (split (split (split (root ![0,2,4,3,1] 1) 2 5) 0 5) 1 5) 3 5 k4999 k5226 (by decide +kernel)
theorem k5293 : Valid (split (split (root ![0,2,4,3,1] 1) 2 5) 0 5) := glue (split (split (root ![0,2,4,3,1] 1) 2 5) 0 5) 1 5 k5227 k5292 (by decide +kernel)
theorem k5350 : Valid (split (root ![0,2,4,3,1] 1) 2 5) := glue (split (root ![0,2,4,3,1] 1) 2 5) 0 5 k5293 k5349 (by decide +kernel)
theorem k5362 : Valid (root ![0,2,4,3,1] 1) := glue (root ![0,2,4,3,1] 1) 2 5 k5350 k5361 (by decide +kernel)
theorem k5798 : Valid (split (split (split (root ![0,3,4,2,1] 0) 2 5) 0 5) 1 5) := glue (split (split (split (root ![0,3,4,2,1] 0) 2 5) 0 5) 1 5) 3 5 k5609 k5797 (by decide +kernel)
theorem k6025 : Valid (split (split (split (split (root ![0,3,4,2,1] 0) 2 5) 0 5) 5 1) 1 4) := glue (split (split (split (split (root ![0,3,4,2,1] 0) 2 5) 0 5) 5 1) 1 4) 0 3 k5884 k6024 (by decide +kernel)
theorem k6028 : Valid (split (split (split (root ![0,3,4,2,1] 0) 2 5) 0 5) 5 1) := glue (split (split (split (root ![0,3,4,2,1] 0) 2 5) 0 5) 5 1) 1 4 k6025 k6027 (by decide +kernel)
theorem k6029 : Valid (split (split (root ![0,3,4,2,1] 0) 2 5) 0 5) := glue (split (split (root ![0,3,4,2,1] 0) 2 5) 0 5) 1 5 k5798 k6028 (by decide +kernel)
theorem k6238 : Valid (split (split (root ![0,3,4,2,1] 0) 2 5) 5 0) := glue (split (split (root ![0,3,4,2,1] 0) 2 5) 5 0) 0 3 k6136 k6237 (by decide +kernel)
theorem k6239 : Valid (split (root ![0,3,4,2,1] 0) 2 5) := glue (split (root ![0,3,4,2,1] 0) 2 5) 0 5 k6029 k6238 (by decide +kernel)
theorem k6341 : Valid (root ![0,3,4,2,1] 0) := glue (root ![0,3,4,2,1] 0) 2 5 k6239 k6340 (by decide +kernel)
theorem k6559 : Valid (split (split (root ![0,3,4,2,1] 1) 2 5) 0 5) := glue (split (split (root ![0,3,4,2,1] 1) 2 5) 0 5) 3 5 k6511 k6558 (by decide +kernel)
theorem k6607 : Valid (split (root ![0,3,4,2,1] 1) 2 5) := glue (split (root ![0,3,4,2,1] 1) 2 5) 0 5 k6559 k6606 (by decide +kernel)
theorem k6610 : Valid (root ![0,3,4,2,1] 1) := glue (root ![0,3,4,2,1] 1) 2 5 k6607 k6609 (by decide +kernel)
theorem k7053 : Valid (split (split (split (split (split (root ![1,2,3,4,0] 0) 1 5) 2 5) 0 5) 3 5) 4 2) := glue (split (split (split (split (split (root ![1,2,3,4,0] 0) 1 5) 2 5) 0 5) 3 5) 4 2) 1 5 k6900 k7052 (by decide +kernel)
theorem k7054 : Valid (split (split (split (split (root ![1,2,3,4,0] 0) 1 5) 2 5) 0 5) 3 5) := glue (split (split (split (split (root ![1,2,3,4,0] 0) 1 5) 2 5) 0 5) 3 5) 2 4 k6844 k7053 (by decide +kernel)
theorem k7308 : Valid (split (split (split (split (root ![1,2,3,4,0] 0) 1 5) 2 5) 0 5) 5 3) := glue (split (split (split (split (root ![1,2,3,4,0] 0) 1 5) 2 5) 0 5) 5 3) 2 4 k7173 k7307 (by decide +kernel)
theorem k7309 : Valid (split (split (split (root ![1,2,3,4,0] 0) 1 5) 2 5) 0 5) := glue (split (split (split (root ![1,2,3,4,0] 0) 1 5) 2 5) 0 5) 3 5 k7054 k7308 (by decide +kernel)
theorem k7333 : Valid (split (split (root ![1,2,3,4,0] 0) 1 5) 2 5) := glue (split (split (root ![1,2,3,4,0] 0) 1 5) 2 5) 0 5 k7309 k7332 (by decide +kernel)
theorem k7369 : Valid (split (root ![1,2,3,4,0] 0) 1 5) := glue (split (root ![1,2,3,4,0] 0) 1 5) 2 5 k7333 k7368 (by decide +kernel)
theorem k7426 : Valid (root ![1,2,3,4,0] 0) := glue (root ![1,2,3,4,0] 0) 1 5 k7369 k7425 (by decide +kernel)
theorem k7748 : Valid (split (split (split (split (split (root ![1,2,4,3,0] 0) 1 5) 2 5) 0 5) 3 5) 0 4) := glue (split (split (split (split (split (root ![1,2,4,3,0] 0) 1 5) 2 5) 0 5) 3 5) 0 4) 1 4 k7619 k7747 (by decide +kernel)
theorem k8079 : Valid (split (split (split (split (split (split (split (root ![1,2,4,3,0] 0) 1 5) 2 5) 0 5) 3 5) 4 0) 5 1) 0 3) := glue (split (split (split (split (split (split (split (root ![1,2,4,3,0] 0) 1 5) 2 5) 0 5) 3 5) 4 0) 5 1) 0 3) 1 3 k7998 k8078 (by decide +kernel)
theorem k8187 : Valid (split (split (split (split (split (split (root ![1,2,4,3,0] 0) 1 5) 2 5) 0 5) 3 5) 4 0) 5 1) := glue (split (split (split (split (split (split (root ![1,2,4,3,0] 0) 1 5) 2 5) 0 5) 3 5) 4 0) 5 1) 0 3 k8079 k8186 (by decide +kernel)
theorem k8188 : Valid (split (split (split (split (split (root ![1,2,4,3,0] 0) 1 5) 2 5) 0 5) 3 5) 4 0) := glue (split (split (split (split (split (root ![1,2,4,3,0] 0) 1 5) 2 5) 0 5) 3 5) 4 0) 1 5 k7900 k8187 (by decide +kernel)
theorem k8189 : Valid (split (split (split (split (root ![1,2,4,3,0] 0) 1 5) 2 5) 0 5) 3 5) := glue (split (split (split (split (root ![1,2,4,3,0] 0) 1 5) 2 5) 0 5) 3 5) 0 4 k7748 k8188 (by decide +kernel)
theorem k8404 : Valid (split (split (split (split (split (root ![1,2,4,3,0] 0) 1 5) 2 5) 0 5) 5 3) 0 4) := glue (split (split (split (split (split (root ![1,2,4,3,0] 0) 1 5) 2 5) 0 5) 5 3) 0 4) 1 4 k8254 k8403 (by decide +kernel)
theorem k8592 : Valid (split (split (split (split (split (split (root ![1,2,4,3,0] 0) 1 5) 2 5) 0 5) 5 3) 4 0) 0 3) := glue (split (split (split (split (split (split (root ![1,2,4,3,0] 0) 1 5) 2 5) 0 5) 5 3) 4 0) 0 3) 1 3 k8562 k8591 (by decide +kernel)
theorem k8688 : Valid (split (split (split (split (split (root ![1,2,4,3,0] 0) 1 5) 2 5) 0 5) 5 3) 4 0) := glue (split (split (split (split (split (root ![1,2,4,3,0] 0) 1 5) 2 5) 0 5) 5 3) 4 0) 0 3 k8592 k8687 (by decide +kernel)
theorem k8689 : Valid (split (split (split (split (root ![1,2,4,3,0] 0) 1 5) 2 5) 0 5) 5 3) := glue (split (split (split (split (root ![1,2,4,3,0] 0) 1 5) 2 5) 0 5) 5 3) 0 4 k8404 k8688 (by decide +kernel)
theorem k8690 : Valid (split (split (split (root ![1,2,4,3,0] 0) 1 5) 2 5) 0 5) := glue (split (split (split (root ![1,2,4,3,0] 0) 1 5) 2 5) 0 5) 3 5 k8189 k8689 (by decide +kernel)
theorem k8720 : Valid (split (split (root ![1,2,4,3,0] 0) 1 5) 2 5) := glue (split (split (root ![1,2,4,3,0] 0) 1 5) 2 5) 0 5 k8690 k8719 (by decide +kernel)
theorem k8741 : Valid (split (root ![1,2,4,3,0] 0) 1 5) := glue (split (root ![1,2,4,3,0] 0) 1 5) 2 5 k8720 k8740 (by decide +kernel)
theorem k8768 : Valid (root ![1,2,4,3,0] 0) := glue (root ![1,2,4,3,0] 0) 1 5 k8741 k8767 (by decide +kernel)
theorem k9081 : Valid (split (split (split (split (split (root ![1,2,4,3,0] 1) 2 5) 0 5) 1 5) 5 3) 0 4) := glue (split (split (split (split (split (root ![1,2,4,3,0] 1) 2 5) 0 5) 1 5) 5 3) 0 4) 3 4 k8970 k9080 (by decide +kernel)
theorem k9156 : Valid (split (split (split (split (root ![1,2,4,3,0] 1) 2 5) 0 5) 1 5) 5 3) := glue (split (split (split (split (root ![1,2,4,3,0] 1) 2 5) 0 5) 1 5) 5 3) 0 4 k9081 k9155 (by decide +kernel)
theorem k9157 : Valid (split (split (split (root ![1,2,4,3,0] 1) 2 5) 0 5) 1 5) := glue (split (split (split (root ![1,2,4,3,0] 1) 2 5) 0 5) 1 5) 3 5 k8914 k9156 (by decide +kernel)
theorem k9178 : Valid (split (split (root ![1,2,4,3,0] 1) 2 5) 0 5) := glue (split (split (root ![1,2,4,3,0] 1) 2 5) 0 5) 1 5 k9157 k9177 (by decide +kernel)
theorem k9205 : Valid (split (root ![1,2,4,3,0] 1) 2 5) := glue (split (root ![1,2,4,3,0] 1) 2 5) 0 5 k9178 k9204 (by decide +kernel)
theorem k9217 : Valid (root ![1,2,4,3,0] 1) := glue (root ![1,2,4,3,0] 1) 2 5 k9205 k9216 (by decide +kernel)
theorem k9507 : Valid (split (split (split (split (root ![1,3,2,4,0] 0) 1 5) 2 5) 0 5) 3 5) := glue (split (split (split (split (root ![1,3,2,4,0] 0) 1 5) 2 5) 0 5) 3 5) 2 4 k9399 k9506 (by decide +kernel)
theorem k9510 : Valid (split (split (split (root ![1,3,2,4,0] 0) 1 5) 2 5) 0 5) := glue (split (split (split (root ![1,3,2,4,0] 0) 1 5) 2 5) 0 5) 3 5 k9507 k9509 (by decide +kernel)
theorem k9522 : Valid (split (split (root ![1,3,2,4,0] 0) 1 5) 2 5) := glue (split (split (root ![1,3,2,4,0] 0) 1 5) 2 5) 0 5 k9510 k9521 (by decide +kernel)
theorem k9525 : Valid (split (root ![1,3,2,4,0] 0) 1 5) := glue (split (root ![1,3,2,4,0] 0) 1 5) 2 5 k9522 k9524 (by decide +kernel)
theorem k9552 : Valid (root ![1,3,2,4,0] 0) := glue (root ![1,3,2,4,0] 0) 1 5 k9525 k9551 (by decide +kernel)
theorem k9982 : Valid (split (split (split (split (split (split (root ![1,3,4,2,0] 0) 1 5) 2 5) 0 5) 3 5) 4 0) 1 5) := glue (split (split (split (split (split (split (root ![1,3,4,2,0] 0) 1 5) 2 5) 0 5) 3 5) 4 0) 1 5) 2 5 k9832 k9981 (by decide +kernel)
theorem k10024 : Valid (split (split (split (split (split (root ![1,3,4,2,0] 0) 1 5) 2 5) 0 5) 3 5) 4 0) := glue (split (split (split (split (split (root ![1,3,4,2,0] 0) 1 5) 2 5) 0 5) 3 5) 4 0) 1 5 k9982 k10023 (by decide +kernel)
theorem k10025 : Valid (split (split (split (split (root ![1,3,4,2,0] 0) 1 5) 2 5) 0 5) 3 5) := glue (split (split (split (split (root ![1,3,4,2,0] 0) 1 5) 2 5) 0 5) 3 5) 0 4 k9812 k10024 (by decide +kernel)
theorem k10028 : Valid (split (split (split (root ![1,3,4,2,0] 0) 1 5) 2 5) 0 5) := glue (split (split (split (root ![1,3,4,2,0] 0) 1 5) 2 5) 0 5) 3 5 k10025 k10027 (by decide +kernel)
theorem k10055 : Valid (split (split (root ![1,3,4,2,0] 0) 1 5) 2 5) := glue (split (split (root ![1,3,4,2,0] 0) 1 5) 2 5) 0 5 k10028 k10054 (by decide +kernel)
theorem k10058 : Valid (split (root ![1,3,4,2,0] 0) 1 5) := glue (split (root ![1,3,4,2,0] 0) 1 5) 2 5 k10055 k10057 (by decide +kernel)
theorem k10079 : Valid (root ![1,3,4,2,0] 0) := glue (root ![1,3,4,2,0] 0) 1 5 k10058 k10078 (by decide +kernel)
end Tetra.Far.Fast
namespace Tetra.Far
open Fast
set_option maxHeartbeats 10000000
set_option maxRecDepth 8192
theorem roots_valid : ∀ s ∈ roots, Valid s :=
  by
  have H0 := nilRoot
  have H1 := consRoot k10454 H0
  have H2 := consRoot k10452 H1
  have H3 := consRoot k10450 H2
  have H4 := consRoot k10430 H3
  have H5 := consRoot k10419 H4
  have H6 := consRoot k10297 H5
  have H7 := consRoot k10295 H6
  have H8 := consRoot k10293 H7
  have H9 := consRoot k10270 H8
  have H10 := consRoot k10079 H9
  have H11 := consRoot k9726 H10
  have H12 := consRoot k9724 H11
  have H13 := consRoot k9722 H12
  have H14 := consRoot k9720 H13
  have H15 := consRoot k9718 H14
  have H16 := consRoot k9560 H15
  have H17 := consRoot k9558 H16
  have H18 := consRoot k9556 H17
  have H19 := consRoot k9554 H18
  have H20 := consRoot k9552 H19
  have H21 := consRoot k9292 H20
  have H22 := consRoot k9290 H21
  have H23 := consRoot k9288 H22
  have H24 := consRoot k9217 H23
  have H25 := consRoot k8768 H24
  have H26 := consRoot k7545 H25
  have H27 := consRoot k7543 H26
  have H28 := consRoot k7541 H27
  have H29 := consRoot k7491 H28
  have H30 := consRoot k7426 H29
  have H31 := consRoot k6692 H30
  have H32 := consRoot k6690 H31
  have H33 := consRoot k6688 H32
  have H34 := consRoot k6674 H33
  have H35 := consRoot k6672 H34
  have H36 := consRoot k6655 H35
  have H37 := consRoot k6653 H36
  have H38 := consRoot k6651 H37
  have H39 := consRoot k6610 H38
  have H40 := consRoot k6341 H39
  have H41 := consRoot k5511 H40
  have H42 := consRoot k5509 H41
  have H43 := consRoot k5507 H42
  have H44 := consRoot k5505 H43
  have H45 := consRoot k5503 H44
  have H46 := consRoot k5486 H45
  have H47 := consRoot k5484 H46
  have H48 := consRoot k5482 H47
  have H49 := consRoot k5480 H48
  have H50 := consRoot k5478 H49
  have H51 := consRoot k5461 H50
  have H52 := consRoot k5459 H51
  have H53 := consRoot k5457 H52
  have H54 := consRoot k5362 H53
  have H55 := consRoot k4922 H54
  have H56 := consRoot k3948 H55
  have H57 := consRoot k3946 H56
  have H58 := consRoot k3944 H57
  have H59 := consRoot k3900 H58
  have H60 := consRoot k3835 H59
  have H61 := consRoot k3752 H60
  have H62 := consRoot k3750 H61
  have H63 := consRoot k3745 H62
  have H64 := consRoot k3692 H63
  have H65 := consRoot k3549 H64
  have H66 := consRoot k3430 H65
  have H67 := consRoot k3422 H66
  have H68 := consRoot k3408 H67
  have H69 := consRoot k3340 H68
  have H70 := consRoot k3050 H69
  have H71 := consRoot k1782 H70
  have H72 := consRoot k1777 H71
  have H73 := consRoot k1766 H72
  have H74 := consRoot k1746 H73
  have H75 := consRoot k1714 H74
  have H76 := consRoot k1670 H75
  have H77 := consRoot k1662 H76
  have H78 := consRoot k1624 H77
  have H79 := consRoot k1601 H78
  have H80 := consRoot k1545 H79
  have H81 := consRoot k1498 H80
  have H82 := consRoot k1493 H81
  have H83 := consRoot k1482 H82
  have H84 := consRoot k1465 H83
  have H85 := consRoot k1430 H84
  have H86 := consRoot k1113 H85
  have H87 := consRoot k1102 H86
  have H88 := consRoot k1055 H87
  have H89 := consRoot k1038 H88
  have H90 := consRoot k985 H89
  have H91 := consRoot k926 H90
  have H92 := consRoot k924 H91
  have H93 := consRoot k922 H92
  have H94 := consRoot k920 H93
  have H95 := consRoot k918 H94
  have H96 := consRoot k910 H95
  have H97 := consRoot k908 H96
  have H98 := consRoot k906 H97
  have H99 := consRoot k904 H98
  have H100 := consRoot k902 H99
  have H101 := consRoot k891 H100
  have H102 := consRoot k889 H101
  have H103 := consRoot k887 H102
  have H104 := consRoot k885 H103
  have H105 := consRoot k883 H104
  have H106 := consRoot k875 H105
  have H107 := consRoot k867 H106
  have H108 := consRoot k865 H107
  have H109 := consRoot k863 H108
  have H110 := consRoot k861 H109
  have H111 := consRoot k853 H110
  have H112 := consRoot k851 H111
  have H113 := consRoot k849 H112
  have H114 := consRoot k847 H113
  have H115 := consRoot k845 H114
  have H116 := consRoot k834 H115
  have H117 := consRoot k823 H116
  have H118 := consRoot k791 H117
  have H119 := consRoot k786 H118
  have H120 := consRoot k778 H119
  have H121 := consRoot k764 H120
  have H122 := consRoot k762 H121
  have H123 := consRoot k760 H122
  have H124 := consRoot k686 H123
  have H125 := consRoot k657 H124
  have H126 := consRoot k439 H125
  have H127 := consRoot k437 H126
  have H128 := consRoot k435 H127
  have H129 := consRoot k367 H128
  have H130 := consRoot k335 H129
  have H131 := consRoot k291 H130
  have H132 := consRoot k289 H131
  have H133 := consRoot k287 H132
  have H134 := consRoot k285 H133
  have H135 := consRoot k283 H134
  have H136 := consRoot k134 H135
  have H137 := consRoot k123 H136
  have H138 := consRoot k121 H137
  have H139 := consRoot k119 H138
  have H140 := consRoot k117 H139
  have H141 := consRoot k106 H140
  have H142 := consRoot k104 H141
  have H143 := consRoot k102 H142
  have H144 := consRoot k100 H143
  have H145 := consRoot k92 H144
  have H146 := consRoot k81 H145
  have H147 := consRoot k67 H146
  have H148 := consRoot k44 H147
  have H149 := consRoot k30 H148
  have H150 := consRoot k19 H149
  exact H150
#print axioms roots_valid
end Tetra.Far
