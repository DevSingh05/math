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
import KernelPart077
import KernelPart078
import KernelPart079
import KernelPart080
import KernelPart081
import KernelPart082
import KernelPart083
import KernelPart084
import KernelPart085
import KernelPart086
import KernelPart087
import KernelPart088
import KernelPart089
import KernelPart090
import KernelPart091
import KernelPart092
import KernelPart093
import KernelPart094
import KernelPart095
import KernelPart096
import KernelPart097
import KernelPart098
import KernelPart099
import KernelPart100
import KernelPart101
import KernelPart102
import KernelPart103
import KernelPart104
import KernelPart105
import KernelPart106
import KernelPart107
import KernelPart108
import KernelPart109
import KernelPart110
import KernelPart111
import KernelPart112
import KernelPart113
import KernelPart114
import KernelPart115
import KernelPart116
import KernelPart117
import KernelPart118
import KernelPart119
import KernelPart120
import KernelPart121
import KernelPart122
import KernelPart123
import KernelPart124
import KernelPart125
import KernelPart126
import KernelPart127
import KernelPart128
import KernelPart129
import KernelPart130
import KernelPart131
import KernelPart132
import KernelPart133
import KernelPart134
import KernelPart135
import KernelPart136
import KernelPart137
import KernelPart138
import KernelPart139
import KernelPart140
import KernelPart141
import KernelPart142
import KernelPart143
import KernelPart144
import KernelPart145
import KernelPart146
import KernelPart147
import KernelPart148
import KernelPart149
import KernelPart150
import KernelPart151
import KernelPart152
import KernelPart153
import KernelPart154
import KernelPart155
import KernelPart156
import KernelPart157
import KernelPart158
import KernelPart159
import KernelPart160
import KernelPart161
import KernelPart162
import KernelPart163
import KernelPart164
import KernelPart165
import KernelPart166
import KernelPart167
import KernelPart168
import KernelPart169
import KernelPart170
import KernelPart171
import KernelPart172
import KernelPart173
import KernelPart174
import KernelPart175
import KernelPart176
import KernelPart177
import KernelPart178
import KernelPart179
import KernelPart180
import KernelPart181
import KernelPart182
import KernelPart183
import KernelPart184
import KernelPart185
import KernelPart186
import KernelPart187
import KernelPart188
import KernelPart189
import KernelPart190
import KernelPart191
import KernelPart192
import KernelPart193
import KernelPart194
import KernelPart195
import KernelPart196
import KernelPart197
import KernelPart198
import KernelPart199
import KernelPart200
import KernelPart201
import KernelPart202
import KernelPart203
import KernelPart204
import KernelPart205
import KernelPart206
import KernelPart207
import KernelPart208
import KernelPart209
import KernelPart210
import KernelPart211
import KernelPart212
import KernelPart213
import KernelPart214
import KernelPart215
import KernelPart216
import KernelPart217
import KernelPart218
import KernelPart219
import KernelPart220
namespace Tetra.Far.Fast
set_option maxHeartbeats 5000000
set_option maxRecDepth 8192
theorem k360 : Valid (root ![0,1,2,3,4] 1) := glue (root ![0,1,2,3,4] 1) 0 4 k213 k359 (by decide +kernel)
theorem k704 : Valid (root ![0,1,2,3,4] 2) := glue (root ![0,1,2,3,4] 2) 0 4 k506 k703 (by decide +kernel)
theorem k1134 : Valid (split (split (root ![0,1,2,3,4] 3) 0 4) 4 1) := glue (split (split (root ![0,1,2,3,4] 3) 0 4) 4 1) 1 5 k969 k1133 (by decide +kernel)
theorem k1135 : Valid (split (root ![0,1,2,3,4] 3) 0 4) := glue (split (root ![0,1,2,3,4] 3) 0 4) 1 4 k880 k1134 (by decide +kernel)
theorem k1318 : Valid (root ![0,1,2,3,4] 3) := glue (root ![0,1,2,3,4] 3) 0 4 k1135 k1317 (by decide +kernel)
theorem k2059 : Valid (root ![0,1,3,2,4] 2) := glue (root ![0,1,3,2,4] 2) 0 4 k1840 k2058 (by decide +kernel)
theorem k2474 : Valid (split (split (root ![0,1,3,2,4] 3) 0 4) 4 1) := glue (split (split (root ![0,1,3,2,4] 3) 0 4) 4 1) 1 5 k2315 k2473 (by decide +kernel)
theorem k2475 : Valid (split (root ![0,1,3,2,4] 3) 0 4) := glue (split (root ![0,1,3,2,4] 3) 0 4) 1 4 k2229 k2474 (by decide +kernel)
theorem k2649 : Valid (root ![0,1,3,2,4] 3) := glue (root ![0,1,3,2,4] 3) 0 4 k2475 k2648 (by decide +kernel)
theorem k3905 : Valid (split (split (root ![0,1,3,4,2] 2) 0 5) 5 1) := glue (split (split (root ![0,1,3,4,2] 2) 0 5) 5 1) 1 4 k3620 k3904 (by decide +kernel)
theorem k3906 : Valid (split (root ![0,1,3,4,2] 2) 0 5) := glue (split (root ![0,1,3,4,2] 2) 0 5) 1 5 k3417 k3905 (by decide +kernel)
theorem k4490 : Valid (split (root ![0,1,3,4,2] 2) 5 0) := glue (split (root ![0,1,3,4,2] 2) 5 0) 0 4 k4220 k4489 (by decide +kernel)
theorem k4491 : Valid (root ![0,1,3,4,2] 2) := glue (root ![0,1,3,4,2] 2) 0 5 k3906 k4490 (by decide +kernel)
theorem k4933 : Valid (split (split (split (split (split (root ![0,1,4,3,2] 0) 5 0) 0 4) 1 4) 2 4) 5 3) := glue (split (split (split (split (split (root ![0,1,4,3,2] 0) 5 0) 0 4) 1 4) 2 4) 5 3) 3 4 k4783 k4932 (by decide +kernel)
theorem k4934 : Valid (split (split (split (split (root ![0,1,4,3,2] 0) 5 0) 0 4) 1 4) 2 4) := glue (split (split (split (split (root ![0,1,4,3,2] 0) 5 0) 0 4) 1 4) 2 4) 3 5 k4643 k4933 (by decide +kernel)
theorem k4967 : Valid (split (split (split (root ![0,1,4,3,2] 0) 5 0) 0 4) 1 4) := glue (split (split (split (root ![0,1,4,3,2] 0) 5 0) 0 4) 1 4) 2 4 k4934 k4966 (by decide +kernel)
theorem k5009 : Valid (split (split (root ![0,1,4,3,2] 0) 5 0) 0 4) := glue (split (split (root ![0,1,4,3,2] 0) 5 0) 0 4) 1 4 k4967 k5008 (by decide +kernel)
theorem k5141 : Valid (split (root ![0,1,4,3,2] 0) 5 0) := glue (split (root ![0,1,4,3,2] 0) 5 0) 0 4 k5009 k5140 (by decide +kernel)
theorem k5142 : Valid (root ![0,1,4,3,2] 0) := glue (root ![0,1,4,3,2] 0) 0 5 k4605 k5141 (by decide +kernel)
theorem k6015 : Valid (split (split (root ![0,1,4,3,2] 2) 0 5) 5 1) := glue (split (split (root ![0,1,4,3,2] 2) 0 5) 5 1) 1 4 k5715 k6014 (by decide +kernel)
theorem k6016 : Valid (split (root ![0,1,4,3,2] 2) 0 5) := glue (split (root ![0,1,4,3,2] 2) 0 5) 1 5 k5575 k6015 (by decide +kernel)
theorem k6617 : Valid (split (split (split (split (split (split (split (split (split (split (split (root ![0,1,4,3,2] 2) 5 0) 4 0) 0 3) 1 3) 2 3) 5 3) 4 3) 1 3) 5 3) 0 3) 2 3) := glue (split (split (split (split (split (split (split (split (split (split (split (root ![0,1,4,3,2] 2) 5 0) 4 0) 0 3) 1 3) 2 3) 5 3) 4 3) 1 3) 5 3) 0 3) 2 3) 3 4 k6413 k6616 (by decide +kernel)
theorem k6818 : Valid (split (split (split (split (split (split (split (split (split (split (root ![0,1,4,3,2] 2) 5 0) 4 0) 0 3) 1 3) 2 3) 5 3) 4 3) 1 3) 5 3) 0 3) := glue (split (split (split (split (split (split (split (split (split (split (root ![0,1,4,3,2] 2) 5 0) 4 0) 0 3) 1 3) 2 3) 5 3) 4 3) 1 3) 5 3) 0 3) 2 3 k6617 k6817 (by decide +kernel)
theorem k6821 : Valid (split (split (split (split (split (split (split (split (split (root ![0,1,4,3,2] 2) 5 0) 4 0) 0 3) 1 3) 2 3) 5 3) 4 3) 1 3) 5 3) := glue (split (split (split (split (split (split (split (split (split (root ![0,1,4,3,2] 2) 5 0) 4 0) 0 3) 1 3) 2 3) 5 3) 4 3) 1 3) 5 3) 0 3 k6818 k6820 (by decide +kernel)
theorem k6822 : Valid (split (split (split (split (split (split (split (split (root ![0,1,4,3,2] 2) 5 0) 4 0) 0 3) 1 3) 2 3) 5 3) 4 3) 1 3) := glue (split (split (split (split (split (split (split (split (root ![0,1,4,3,2] 2) 5 0) 4 0) 0 3) 1 3) 2 3) 5 3) 4 3) 1 3) 3 5 k6327 k6821 (by decide +kernel)
theorem k6825 : Valid (split (split (split (split (split (split (split (root ![0,1,4,3,2] 2) 5 0) 4 0) 0 3) 1 3) 2 3) 5 3) 4 3) := glue (split (split (split (split (split (split (split (root ![0,1,4,3,2] 2) 5 0) 4 0) 0 3) 1 3) 2 3) 5 3) 4 3) 1 3 k6822 k6824 (by decide +kernel)
theorem k6826 : Valid (split (split (split (split (split (split (root ![0,1,4,3,2] 2) 5 0) 4 0) 0 3) 1 3) 2 3) 5 3) := glue (split (split (split (split (split (split (root ![0,1,4,3,2] 2) 5 0) 4 0) 0 3) 1 3) 2 3) 5 3) 3 4 k6325 k6825 (by decide +kernel)
theorem k6827 : Valid (split (split (split (split (split (root ![0,1,4,3,2] 2) 5 0) 4 0) 0 3) 1 3) 2 3) := glue (split (split (split (split (split (root ![0,1,4,3,2] 2) 5 0) 4 0) 0 3) 1 3) 2 3) 3 5 k6323 k6826 (by decide +kernel)
theorem k6830 : Valid (split (split (split (split (root ![0,1,4,3,2] 2) 5 0) 4 0) 0 3) 1 3) := glue (split (split (split (split (root ![0,1,4,3,2] 2) 5 0) 4 0) 0 3) 1 3) 2 3 k6827 k6829 (by decide +kernel)
theorem k6833 : Valid (split (split (split (root ![0,1,4,3,2] 2) 5 0) 4 0) 0 3) := glue (split (split (split (root ![0,1,4,3,2] 2) 5 0) 4 0) 0 3) 1 3 k6830 k6832 (by decide +kernel)
theorem k6836 : Valid (split (split (root ![0,1,4,3,2] 2) 5 0) 4 0) := glue (split (split (root ![0,1,4,3,2] 2) 5 0) 4 0) 0 3 k6833 k6835 (by decide +kernel)
theorem k6837 : Valid (split (root ![0,1,4,3,2] 2) 5 0) := glue (split (root ![0,1,4,3,2] 2) 5 0) 0 4 k6321 k6836 (by decide +kernel)
theorem k6838 : Valid (root ![0,1,4,3,2] 2) := glue (root ![0,1,4,3,2] 2) 0 5 k6016 k6837 (by decide +kernel)
theorem k7552 : Valid (split (root ![0,2,1,3,4] 2) 4 0) := glue (split (root ![0,2,1,3,4] 2) 4 0) 0 3 k7405 k7551 (by decide +kernel)
theorem k7553 : Valid (root ![0,2,1,3,4] 2) := glue (root ![0,2,1,3,4] 2) 0 4 k7349 k7552 (by decide +kernel)
theorem k7965 : Valid (split (split (root ![0,2,1,3,4] 3) 0 4) 4 1) := glue (split (split (root ![0,2,1,3,4] 3) 0 4) 4 1) 1 5 k7809 k7964 (by decide +kernel)
theorem k7966 : Valid (split (root ![0,2,1,3,4] 3) 0 4) := glue (split (root ![0,2,1,3,4] 3) 0 4) 1 4 k7729 k7965 (by decide +kernel)
theorem k8178 : Valid (split (root ![0,2,1,3,4] 3) 4 0) := glue (split (root ![0,2,1,3,4] 3) 4 0) 0 5 k8079 k8177 (by decide +kernel)
theorem k8179 : Valid (root ![0,2,1,3,4] 3) := glue (root ![0,2,1,3,4] 3) 0 4 k7966 k8178 (by decide +kernel)
theorem k8878 : Valid (root ![0,3,1,2,4] 2) := glue (root ![0,3,1,2,4] 2) 0 4 k8719 k8877 (by decide +kernel)
theorem k9278 : Valid (split (split (root ![0,3,1,2,4] 3) 0 4) 4 1) := glue (split (split (root ![0,3,1,2,4] 3) 0 4) 4 1) 1 5 k9128 k9277 (by decide +kernel)
theorem k9279 : Valid (split (root ![0,3,1,2,4] 3) 0 4) := glue (split (root ![0,3,1,2,4] 3) 0 4) 1 4 k9048 k9278 (by decide +kernel)
theorem k9491 : Valid (split (root ![0,3,1,2,4] 3) 4 0) := glue (split (root ![0,3,1,2,4] 3) 4 0) 0 5 k9386 k9490 (by decide +kernel)
theorem k9492 : Valid (root ![0,3,1,2,4] 3) := glue (root ![0,3,1,2,4] 3) 0 4 k9279 k9491 (by decide +kernel)
theorem k10515 : Valid (root ![0,2,3,1,4] 1) := glue (root ![0,2,3,1,4] 1) 0 4 k10332 k10514 (by decide +kernel)
theorem k11074 : Valid (split (root ![0,2,3,1,4] 3) 0 4) := glue (split (root ![0,2,3,1,4] 3) 0 4) 1 4 k10918 k11073 (by decide +kernel)
theorem k11209 : Valid (root ![0,2,3,1,4] 3) := glue (root ![0,2,3,1,4] 3) 0 4 k11074 k11208 (by decide +kernel)
theorem k11632 : Valid (split (root ![0,2,4,1,3] 0) 5 2) := glue (split (root ![0,2,4,1,3] 0) 5 2) 0 3 k11422 k11631 (by decide +kernel)
theorem k11633 : Valid (root ![0,2,4,1,3] 0) := glue (root ![0,2,4,1,3] 0) 2 5 k11357 k11632 (by decide +kernel)
theorem k12690 : Valid (split (root ![0,3,2,1,4] 3) 0 4) := glue (split (root ![0,3,2,1,4] 3) 0 4) 1 4 k12534 k12689 (by decide +kernel)
theorem k12819 : Valid (root ![0,3,2,1,4] 3) := glue (root ![0,3,2,1,4] 3) 0 4 k12690 k12818 (by decide +kernel)
theorem k13493 : Valid (split (split (root ![0,3,4,1,2] 0) 2 5) 0 5) := glue (split (split (root ![0,3,4,1,2] 0) 2 5) 0 5) 1 5 k13304 k13492 (by decide +kernel)
theorem k13873 : Valid (split (split (root ![0,3,4,1,2] 0) 2 5) 5 0) := glue (split (split (root ![0,3,4,1,2] 0) 2 5) 5 0) 0 3 k13723 k13872 (by decide +kernel)
theorem k13874 : Valid (split (root ![0,3,4,1,2] 0) 2 5) := glue (split (root ![0,3,4,1,2] 0) 2 5) 0 5 k13493 k13873 (by decide +kernel)
theorem k14110 : Valid (split (split (split (split (split (root ![0,3,4,1,2] 0) 5 2) 0 3) 1 4) 2 4) 3 5) := glue (split (split (split (split (split (root ![0,3,4,1,2] 0) 5 2) 0 3) 1 4) 2 4) 3 5) 0 4 k14059 k14109 (by decide +kernel)
theorem k14137 : Valid (split (split (split (split (root ![0,3,4,1,2] 0) 5 2) 0 3) 1 4) 2 4) := glue (split (split (split (split (root ![0,3,4,1,2] 0) 5 2) 0 3) 1 4) 2 4) 3 5 k14110 k14136 (by decide +kernel)
theorem k14412 : Valid (split (split (split (split (root ![0,3,4,1,2] 0) 5 2) 0 3) 1 4) 4 2) := glue (split (split (split (split (root ![0,3,4,1,2] 0) 5 2) 0 3) 1 4) 4 2) 3 5 k14382 k14411 (by decide +kernel)
theorem k14413 : Valid (split (split (split (root ![0,3,4,1,2] 0) 5 2) 0 3) 1 4) := glue (split (split (split (root ![0,3,4,1,2] 0) 5 2) 0 3) 1 4) 2 4 k14137 k14412 (by decide +kernel)
theorem k14470 : Valid (split (split (root ![0,3,4,1,2] 0) 5 2) 0 3) := glue (split (split (root ![0,3,4,1,2] 0) 5 2) 0 3) 1 4 k14413 k14469 (by decide +kernel)
theorem k14703 : Valid (split (split (split (split (split (split (root ![0,3,4,1,2] 0) 5 2) 3 0) 0 4) 1 4) 2 4) 3 4) := glue (split (split (split (split (split (split (root ![0,3,4,1,2] 0) 5 2) 3 0) 0 4) 1 4) 2 4) 3 4) 4 5 k14529 k14702 (by decide +kernel)
theorem k14763 : Valid (split (split (split (split (split (root ![0,3,4,1,2] 0) 5 2) 3 0) 0 4) 1 4) 2 4) := glue (split (split (split (split (split (root ![0,3,4,1,2] 0) 5 2) 3 0) 0 4) 1 4) 2 4) 3 4 k14703 k14762 (by decide +kernel)
theorem k14868 : Valid (split (split (split (split (root ![0,3,4,1,2] 0) 5 2) 3 0) 0 4) 1 4) := glue (split (split (split (split (root ![0,3,4,1,2] 0) 5 2) 3 0) 0 4) 1 4) 2 4 k14763 k14867 (by decide +kernel)
theorem k14898 : Valid (split (split (split (root ![0,3,4,1,2] 0) 5 2) 3 0) 0 4) := glue (split (split (split (root ![0,3,4,1,2] 0) 5 2) 3 0) 0 4) 1 4 k14868 k14897 (by decide +kernel)
theorem k14982 : Valid (split (split (root ![0,3,4,1,2] 0) 5 2) 3 0) := glue (split (split (root ![0,3,4,1,2] 0) 5 2) 3 0) 0 4 k14898 k14981 (by decide +kernel)
theorem k14983 : Valid (split (root ![0,3,4,1,2] 0) 5 2) := glue (split (root ![0,3,4,1,2] 0) 5 2) 0 3 k14470 k14982 (by decide +kernel)
theorem k14984 : Valid (root ![0,3,4,1,2] 0) := glue (root ![0,3,4,1,2] 0) 2 5 k13874 k14983 (by decide +kernel)
theorem k15385 : Valid (root ![0,3,4,1,2] 1) := glue (root ![0,3,4,1,2] 1) 2 5 k15118 k15384 (by decide +kernel)
theorem k15765 : Valid (root ![0,4,3,1,2] 0) := glue (root ![0,4,3,1,2] 0) 2 5 k15606 k15764 (by decide +kernel)
theorem k16091 : Valid (root ![0,4,3,1,2] 1) := glue (root ![0,4,3,1,2] 1) 2 5 k15875 k16090 (by decide +kernel)
theorem k17338 : Valid (split (split (root ![0,2,3,4,1] 2) 0 5) 5 1) := glue (split (split (root ![0,2,3,4,1] 2) 0 5) 5 1) 1 4 k17086 k17337 (by decide +kernel)
theorem k17339 : Valid (split (root ![0,2,3,4,1] 2) 0 5) := glue (split (root ![0,2,3,4,1] 2) 0 5) 1 5 k16910 k17338 (by decide +kernel)
theorem k17824 : Valid (split (root ![0,2,3,4,1] 2) 5 0) := glue (split (root ![0,2,3,4,1] 2) 5 0) 0 4 k17629 k17823 (by decide +kernel)
theorem k17825 : Valid (root ![0,2,3,4,1] 2) := glue (root ![0,2,3,4,1] 2) 0 5 k17339 k17824 (by decide +kernel)
theorem k18217 : Valid (split (split (split (split (split (split (split (root ![0,2,4,3,1] 0) 2 5) 0 5) 1 5) 5 3) 0 3) 1 3) 3 4) := glue (split (split (split (split (split (split (split (root ![0,2,4,3,1] 0) 2 5) 0 5) 1 5) 5 3) 0 3) 1 3) 3 4) 0 4 k18046 k18216 (by decide +kernel)
theorem k18409 : Valid (split (split (split (split (split (split (root ![0,2,4,3,1] 0) 2 5) 0 5) 1 5) 5 3) 0 3) 1 3) := glue (split (split (split (split (split (split (root ![0,2,4,3,1] 0) 2 5) 0 5) 1 5) 5 3) 0 3) 1 3) 3 4 k18217 k18408 (by decide +kernel)
theorem k18472 : Valid (split (split (split (split (split (root ![0,2,4,3,1] 0) 2 5) 0 5) 1 5) 5 3) 0 3) := glue (split (split (split (split (split (root ![0,2,4,3,1] 0) 2 5) 0 5) 1 5) 5 3) 0 3) 1 3 k18409 k18471 (by decide +kernel)
theorem k18655 : Valid (split (split (split (split (root ![0,2,4,3,1] 0) 2 5) 0 5) 1 5) 5 3) := glue (split (split (split (split (root ![0,2,4,3,1] 0) 2 5) 0 5) 1 5) 5 3) 0 3 k18472 k18654 (by decide +kernel)
theorem k18656 : Valid (split (split (split (root ![0,2,4,3,1] 0) 2 5) 0 5) 1 5) := glue (split (split (split (root ![0,2,4,3,1] 0) 2 5) 0 5) 1 5) 3 5 k17936 k18655 (by decide +kernel)
theorem k19018 : Valid (split (split (split (split (split (root ![0,2,4,3,1] 0) 2 5) 0 5) 5 1) 1 4) 0 3) := glue (split (split (split (split (split (root ![0,2,4,3,1] 0) 2 5) 0 5) 5 1) 1 4) 0 3) 3 4 k18832 k19017 (by decide +kernel)
theorem k19225 : Valid (split (split (split (split (root ![0,2,4,3,1] 0) 2 5) 0 5) 5 1) 1 4) := glue (split (split (split (split (root ![0,2,4,3,1] 0) 2 5) 0 5) 5 1) 1 4) 0 3 k19018 k19224 (by decide +kernel)
theorem k19228 : Valid (split (split (split (root ![0,2,4,3,1] 0) 2 5) 0 5) 5 1) := glue (split (split (split (root ![0,2,4,3,1] 0) 2 5) 0 5) 5 1) 1 4 k19225 k19227 (by decide +kernel)
theorem k19229 : Valid (split (split (root ![0,2,4,3,1] 0) 2 5) 0 5) := glue (split (split (root ![0,2,4,3,1] 0) 2 5) 0 5) 1 5 k18656 k19228 (by decide +kernel)
theorem k19682 : Valid (split (split (split (split (split (split (split (split (root ![0,2,4,3,1] 0) 2 5) 5 0) 0 4) 1 4) 5 3) 3 4) 5 4) 2 4) := glue (split (split (split (split (split (split (split (split (root ![0,2,4,3,1] 0) 2 5) 5 0) 0 4) 1 4) 5 3) 3 4) 5 4) 2 4) 0 4 k19604 k19681 (by decide +kernel)
theorem k19754 : Valid (split (split (split (split (split (split (split (root ![0,2,4,3,1] 0) 2 5) 5 0) 0 4) 1 4) 5 3) 3 4) 5 4) := glue (split (split (split (split (split (split (split (root ![0,2,4,3,1] 0) 2 5) 5 0) 0 4) 1 4) 5 3) 3 4) 5 4) 2 4 k19682 k19753 (by decide +kernel)
theorem k19755 : Valid (split (split (split (split (split (split (root ![0,2,4,3,1] 0) 2 5) 5 0) 0 4) 1 4) 5 3) 3 4) := glue (split (split (split (split (split (split (root ![0,2,4,3,1] 0) 2 5) 5 0) 0 4) 1 4) 5 3) 3 4) 4 5 k19455 k19754 (by decide +kernel)
theorem k20044 : Valid (split (split (split (split (split (split (split (split (split (split (root ![0,2,4,3,1] 0) 2 5) 5 0) 0 4) 1 4) 5 3) 4 3) 1 3) 0 3) 2 3) 5 3) := glue (split (split (split (split (split (split (split (split (split (split (root ![0,2,4,3,1] 0) 2 5) 5 0) 0 4) 1 4) 5 3) 4 3) 1 3) 0 3) 2 3) 5 3) 3 4 k19981 k20043 (by decide +kernel)
theorem k20045 : Valid (split (split (split (split (split (split (split (split (split (root ![0,2,4,3,1] 0) 2 5) 5 0) 0 4) 1 4) 5 3) 4 3) 1 3) 0 3) 2 3) := glue (split (split (split (split (split (split (split (split (split (root ![0,2,4,3,1] 0) 2 5) 5 0) 0 4) 1 4) 5 3) 4 3) 1 3) 0 3) 2 3) 3 5 k19817 k20044 (by decide +kernel)
theorem k20078 : Valid (split (split (split (split (split (split (split (split (root ![0,2,4,3,1] 0) 2 5) 5 0) 0 4) 1 4) 5 3) 4 3) 1 3) 0 3) := glue (split (split (split (split (split (split (split (split (root ![0,2,4,3,1] 0) 2 5) 5 0) 0 4) 1 4) 5 3) 4 3) 1 3) 0 3) 2 3 k20045 k20077 (by decide +kernel)
theorem k20138 : Valid (split (split (split (split (split (split (split (root ![0,2,4,3,1] 0) 2 5) 5 0) 0 4) 1 4) 5 3) 4 3) 1 3) := glue (split (split (split (split (split (split (split (root ![0,2,4,3,1] 0) 2 5) 5 0) 0 4) 1 4) 5 3) 4 3) 1 3) 0 3 k20078 k20137 (by decide +kernel)
theorem k20222 : Valid (split (split (split (split (split (split (root ![0,2,4,3,1] 0) 2 5) 5 0) 0 4) 1 4) 5 3) 4 3) := glue (split (split (split (split (split (split (root ![0,2,4,3,1] 0) 2 5) 5 0) 0 4) 1 4) 5 3) 4 3) 1 3 k20138 k20221 (by decide +kernel)
theorem k20223 : Valid (split (split (split (split (split (root ![0,2,4,3,1] 0) 2 5) 5 0) 0 4) 1 4) 5 3) := glue (split (split (split (split (split (root ![0,2,4,3,1] 0) 2 5) 5 0) 0 4) 1 4) 5 3) 3 4 k19755 k20222 (by decide +kernel)
theorem k20224 : Valid (split (split (split (split (root ![0,2,4,3,1] 0) 2 5) 5 0) 0 4) 1 4) := glue (split (split (split (split (root ![0,2,4,3,1] 0) 2 5) 5 0) 0 4) 1 4) 3 5 k19348 k20223 (by decide +kernel)
theorem k20257 : Valid (split (split (split (root ![0,2,4,3,1] 0) 2 5) 5 0) 0 4) := glue (split (split (split (root ![0,2,4,3,1] 0) 2 5) 5 0) 0 4) 1 4 k20224 k20256 (by decide +kernel)
theorem k20350 : Valid (split (split (root ![0,2,4,3,1] 0) 2 5) 5 0) := glue (split (split (root ![0,2,4,3,1] 0) 2 5) 5 0) 0 4 k20257 k20349 (by decide +kernel)
theorem k20351 : Valid (split (root ![0,2,4,3,1] 0) 2 5) := glue (split (root ![0,2,4,3,1] 0) 2 5) 0 5 k19229 k20350 (by decide +kernel)
theorem k20725 : Valid (split (split (split (split (root ![0,2,4,3,1] 0) 5 2) 0 4) 1 4) 2 4) := glue (split (split (split (split (root ![0,2,4,3,1] 0) 5 2) 0 4) 1 4) 2 4) 3 4 k20527 k20724 (by decide +kernel)
theorem k20737 : Valid (split (split (split (root ![0,2,4,3,1] 0) 5 2) 0 4) 1 4) := glue (split (split (split (root ![0,2,4,3,1] 0) 5 2) 0 4) 1 4) 2 4 k20725 k20736 (by decide +kernel)
theorem k20770 : Valid (split (split (root ![0,2,4,3,1] 0) 5 2) 0 4) := glue (split (split (root ![0,2,4,3,1] 0) 5 2) 0 4) 1 4 k20737 k20769 (by decide +kernel)
theorem k20884 : Valid (split (root ![0,2,4,3,1] 0) 5 2) := glue (split (root ![0,2,4,3,1] 0) 5 2) 0 4 k20770 k20883 (by decide +kernel)
theorem k20885 : Valid (root ![0,2,4,3,1] 0) := glue (root ![0,2,4,3,1] 0) 2 5 k20351 k20884 (by decide +kernel)
theorem k21297 : Valid (split (split (split (split (root ![0,2,4,3,1] 1) 2 5) 0 5) 1 5) 5 3) := glue (split (split (split (split (root ![0,2,4,3,1] 1) 2 5) 0 5) 1 5) 5 3) 0 3 k21228 k21296 (by decide +kernel)
theorem k21298 : Valid (split (split (split (root ![0,2,4,3,1] 1) 2 5) 0 5) 1 5) := glue (split (split (split (root ![0,2,4,3,1] 1) 2 5) 0 5) 1 5) 3 5 k21007 k21297 (by decide +kernel)
theorem k21409 : Valid (split (split (root ![0,2,4,3,1] 1) 2 5) 0 5) := glue (split (split (root ![0,2,4,3,1] 1) 2 5) 0 5) 1 5 k21298 k21408 (by decide +kernel)
theorem k21556 : Valid (split (root ![0,2,4,3,1] 1) 2 5) := glue (split (root ![0,2,4,3,1] 1) 2 5) 0 5 k21409 k21555 (by decide +kernel)
theorem k21679 : Valid (root ![0,2,4,3,1] 1) := glue (root ![0,2,4,3,1] 1) 2 5 k21556 k21678 (by decide +kernel)
theorem k22563 : Valid (split (split (split (split (split (split (split (split (split (split (split (split (root ![0,2,4,3,1] 2) 0 5) 5 1) 4 1) 1 3) 2 3) 0 3) 5 3) 4 3) 0 3) 5 3) 1 3) 3 2) := glue (split (split (split (split (split (split (split (split (split (split (split (split (root ![0,2,4,3,1] 2) 0 5) 5 1) 4 1) 1 3) 2 3) 0 3) 5 3) 4 3) 0 3) 5 3) 1 3) 3 2) 2 5 k22371 k22562 (by decide +kernel)
theorem k22564 : Valid (split (split (split (split (split (split (split (split (split (split (split (root ![0,2,4,3,1] 2) 0 5) 5 1) 4 1) 1 3) 2 3) 0 3) 5 3) 4 3) 0 3) 5 3) 1 3) := glue (split (split (split (split (split (split (split (split (split (split (split (root ![0,2,4,3,1] 2) 0 5) 5 1) 4 1) 1 3) 2 3) 0 3) 5 3) 4 3) 0 3) 5 3) 1 3) 2 3 k22225 k22563 (by decide +kernel)
theorem k22567 : Valid (split (split (split (split (split (split (split (split (split (split (root ![0,2,4,3,1] 2) 0 5) 5 1) 4 1) 1 3) 2 3) 0 3) 5 3) 4 3) 0 3) 5 3) := glue (split (split (split (split (split (split (split (split (split (split (root ![0,2,4,3,1] 2) 0 5) 5 1) 4 1) 1 3) 2 3) 0 3) 5 3) 4 3) 0 3) 5 3) 1 3 k22564 k22566 (by decide +kernel)
theorem k22568 : Valid (split (split (split (split (split (split (split (split (split (root ![0,2,4,3,1] 2) 0 5) 5 1) 4 1) 1 3) 2 3) 0 3) 5 3) 4 3) 0 3) := glue (split (split (split (split (split (split (split (split (split (root ![0,2,4,3,1] 2) 0 5) 5 1) 4 1) 1 3) 2 3) 0 3) 5 3) 4 3) 0 3) 3 5 k22040 k22567 (by decide +kernel)
theorem k22571 : Valid (split (split (split (split (split (split (split (split (root ![0,2,4,3,1] 2) 0 5) 5 1) 4 1) 1 3) 2 3) 0 3) 5 3) 4 3) := glue (split (split (split (split (split (split (split (split (root ![0,2,4,3,1] 2) 0 5) 5 1) 4 1) 1 3) 2 3) 0 3) 5 3) 4 3) 0 3 k22568 k22570 (by decide +kernel)
theorem k22572 : Valid (split (split (split (split (split (split (split (root ![0,2,4,3,1] 2) 0 5) 5 1) 4 1) 1 3) 2 3) 0 3) 5 3) := glue (split (split (split (split (split (split (split (root ![0,2,4,3,1] 2) 0 5) 5 1) 4 1) 1 3) 2 3) 0 3) 5 3) 3 4 k22038 k22571 (by decide +kernel)
theorem k22573 : Valid (split (split (split (split (split (split (root ![0,2,4,3,1] 2) 0 5) 5 1) 4 1) 1 3) 2 3) 0 3) := glue (split (split (split (split (split (split (root ![0,2,4,3,1] 2) 0 5) 5 1) 4 1) 1 3) 2 3) 0 3) 3 5 k22036 k22572 (by decide +kernel)
theorem k22576 : Valid (split (split (split (split (split (root ![0,2,4,3,1] 2) 0 5) 5 1) 4 1) 1 3) 2 3) := glue (split (split (split (split (split (root ![0,2,4,3,1] 2) 0 5) 5 1) 4 1) 1 3) 2 3) 0 3 k22573 k22575 (by decide +kernel)
theorem k22579 : Valid (split (split (split (split (root ![0,2,4,3,1] 2) 0 5) 5 1) 4 1) 1 3) := glue (split (split (split (split (root ![0,2,4,3,1] 2) 0 5) 5 1) 4 1) 1 3) 2 3 k22576 k22578 (by decide +kernel)
theorem k22582 : Valid (split (split (split (root ![0,2,4,3,1] 2) 0 5) 5 1) 4 1) := glue (split (split (split (root ![0,2,4,3,1] 2) 0 5) 5 1) 4 1) 1 3 k22579 k22581 (by decide +kernel)
theorem k22583 : Valid (split (split (root ![0,2,4,3,1] 2) 0 5) 5 1) := glue (split (split (root ![0,2,4,3,1] 2) 0 5) 5 1) 1 4 k22034 k22582 (by decide +kernel)
theorem k22584 : Valid (split (root ![0,2,4,3,1] 2) 0 5) := glue (split (root ![0,2,4,3,1] 2) 0 5) 1 5 k21873 k22583 (by decide +kernel)
theorem k23038 : Valid (split (split (split (split (split (split (split (split (split (split (root ![0,2,4,3,1] 2) 5 0) 0 4) 4 1) 1 3) 2 3) 5 3) 0 3) 4 3) 5 3) 1 3) := glue (split (split (split (split (split (split (split (split (split (split (root ![0,2,4,3,1] 2) 5 0) 0 4) 4 1) 1 3) 2 3) 5 3) 0 3) 4 3) 5 3) 1 3) 2 3 k22852 k23037 (by decide +kernel)
theorem k23041 : Valid (split (split (split (split (split (split (split (split (split (root ![0,2,4,3,1] 2) 5 0) 0 4) 4 1) 1 3) 2 3) 5 3) 0 3) 4 3) 5 3) := glue (split (split (split (split (split (split (split (split (split (root ![0,2,4,3,1] 2) 5 0) 0 4) 4 1) 1 3) 2 3) 5 3) 0 3) 4 3) 5 3) 1 3 k23038 k23040 (by decide +kernel)
theorem k23042 : Valid (split (split (split (split (split (split (split (split (root ![0,2,4,3,1] 2) 5 0) 0 4) 4 1) 1 3) 2 3) 5 3) 0 3) 4 3) := glue (split (split (split (split (split (split (split (split (root ![0,2,4,3,1] 2) 5 0) 0 4) 4 1) 1 3) 2 3) 5 3) 0 3) 4 3) 3 5 k22703 k23041 (by decide +kernel)
theorem k23043 : Valid (split (split (split (split (split (split (split (root ![0,2,4,3,1] 2) 5 0) 0 4) 4 1) 1 3) 2 3) 5 3) 0 3) := glue (split (split (split (split (split (split (split (root ![0,2,4,3,1] 2) 5 0) 0 4) 4 1) 1 3) 2 3) 5 3) 0 3) 3 4 k22701 k23042 (by decide +kernel)
theorem k23046 : Valid (split (split (split (split (split (split (root ![0,2,4,3,1] 2) 5 0) 0 4) 4 1) 1 3) 2 3) 5 3) := glue (split (split (split (split (split (split (root ![0,2,4,3,1] 2) 5 0) 0 4) 4 1) 1 3) 2 3) 5 3) 0 3 k23043 k23045 (by decide +kernel)
theorem k23047 : Valid (split (split (split (split (split (root ![0,2,4,3,1] 2) 5 0) 0 4) 4 1) 1 3) 2 3) := glue (split (split (split (split (split (root ![0,2,4,3,1] 2) 5 0) 0 4) 4 1) 1 3) 2 3) 3 5 k22699 k23046 (by decide +kernel)
theorem k23050 : Valid (split (split (split (split (root ![0,2,4,3,1] 2) 5 0) 0 4) 4 1) 1 3) := glue (split (split (split (split (root ![0,2,4,3,1] 2) 5 0) 0 4) 4 1) 1 3) 2 3 k23047 k23049 (by decide +kernel)
theorem k23053 : Valid (split (split (split (root ![0,2,4,3,1] 2) 5 0) 0 4) 4 1) := glue (split (split (split (root ![0,2,4,3,1] 2) 5 0) 0 4) 4 1) 1 3 k23050 k23052 (by decide +kernel)
theorem k23054 : Valid (split (split (root ![0,2,4,3,1] 2) 5 0) 0 4) := glue (split (split (root ![0,2,4,3,1] 2) 5 0) 0 4) 1 4 k22697 k23053 (by decide +kernel)
theorem k23356 : Valid (split (split (split (split (split (split (split (split (split (split (split (root ![0,2,4,3,1] 2) 5 0) 4 0) 0 3) 1 3) 2 3) 5 3) 4 3) 5 3) 0 3) 1 3) 2 3) := glue (split (split (split (split (split (split (split (split (split (split (split (root ![0,2,4,3,1] 2) 5 0) 4 0) 0 3) 1 3) 2 3) 5 3) 4 3) 5 3) 0 3) 1 3) 2 3) 3 4 k23140 k23355 (by decide +kernel)
theorem k23599 : Valid (split (split (split (split (split (split (split (split (split (split (root ![0,2,4,3,1] 2) 5 0) 4 0) 0 3) 1 3) 2 3) 5 3) 4 3) 5 3) 0 3) 1 3) := glue (split (split (split (split (split (split (split (split (split (split (root ![0,2,4,3,1] 2) 5 0) 4 0) 0 3) 1 3) 2 3) 5 3) 4 3) 5 3) 0 3) 1 3) 2 3 k23356 k23598 (by decide +kernel)
theorem k23602 : Valid (split (split (split (split (split (split (split (split (split (root ![0,2,4,3,1] 2) 5 0) 4 0) 0 3) 1 3) 2 3) 5 3) 4 3) 5 3) 0 3) := glue (split (split (split (split (split (split (split (split (split (root ![0,2,4,3,1] 2) 5 0) 4 0) 0 3) 1 3) 2 3) 5 3) 4 3) 5 3) 0 3) 1 3 k23599 k23601 (by decide +kernel)
theorem k23605 : Valid (split (split (split (split (split (split (split (split (root ![0,2,4,3,1] 2) 5 0) 4 0) 0 3) 1 3) 2 3) 5 3) 4 3) 5 3) := glue (split (split (split (split (split (split (split (split (root ![0,2,4,3,1] 2) 5 0) 4 0) 0 3) 1 3) 2 3) 5 3) 4 3) 5 3) 0 3 k23602 k23604 (by decide +kernel)
theorem k23606 : Valid (split (split (split (split (split (split (split (root ![0,2,4,3,1] 2) 5 0) 4 0) 0 3) 1 3) 2 3) 5 3) 4 3) := glue (split (split (split (split (split (split (split (root ![0,2,4,3,1] 2) 5 0) 4 0) 0 3) 1 3) 2 3) 5 3) 4 3) 3 5 k23060 k23605 (by decide +kernel)
theorem k23607 : Valid (split (split (split (split (split (split (root ![0,2,4,3,1] 2) 5 0) 4 0) 0 3) 1 3) 2 3) 5 3) := glue (split (split (split (split (split (split (root ![0,2,4,3,1] 2) 5 0) 4 0) 0 3) 1 3) 2 3) 5 3) 3 4 k23058 k23606 (by decide +kernel)
theorem k23608 : Valid (split (split (split (split (split (root ![0,2,4,3,1] 2) 5 0) 4 0) 0 3) 1 3) 2 3) := glue (split (split (split (split (split (root ![0,2,4,3,1] 2) 5 0) 4 0) 0 3) 1 3) 2 3) 3 5 k23056 k23607 (by decide +kernel)
theorem k23611 : Valid (split (split (split (split (root ![0,2,4,3,1] 2) 5 0) 4 0) 0 3) 1 3) := glue (split (split (split (split (root ![0,2,4,3,1] 2) 5 0) 4 0) 0 3) 1 3) 2 3 k23608 k23610 (by decide +kernel)
theorem k23614 : Valid (split (split (split (root ![0,2,4,3,1] 2) 5 0) 4 0) 0 3) := glue (split (split (split (root ![0,2,4,3,1] 2) 5 0) 4 0) 0 3) 1 3 k23611 k23613 (by decide +kernel)
theorem k23617 : Valid (split (split (root ![0,2,4,3,1] 2) 5 0) 4 0) := glue (split (split (root ![0,2,4,3,1] 2) 5 0) 4 0) 0 3 k23614 k23616 (by decide +kernel)
theorem k23618 : Valid (split (root ![0,2,4,3,1] 2) 5 0) := glue (split (root ![0,2,4,3,1] 2) 5 0) 0 4 k23054 k23617 (by decide +kernel)
theorem k23619 : Valid (root ![0,2,4,3,1] 2) := glue (root ![0,2,4,3,1] 2) 0 5 k22584 k23618 (by decide +kernel)
theorem k24518 : Valid (split (split (split (root ![0,3,4,2,1] 0) 2 5) 0 5) 1 5) := glue (split (split (split (root ![0,3,4,2,1] 0) 2 5) 0 5) 1 5) 3 5 k24401 k24517 (by decide +kernel)
theorem k24779 : Valid (split (split (root ![0,3,4,2,1] 0) 2 5) 0 5) := glue (split (split (root ![0,3,4,2,1] 0) 2 5) 0 5) 1 5 k24518 k24778 (by decide +kernel)
theorem k24965 : Valid (split (root ![0,3,4,2,1] 0) 2 5) := glue (split (root ![0,3,4,2,1] 0) 2 5) 0 5 k24779 k24964 (by decide +kernel)
theorem k25073 : Valid (root ![0,3,4,2,1] 0) := glue (root ![0,3,4,2,1] 0) 2 5 k24965 k25072 (by decide +kernel)
theorem k25351 : Valid (split (root ![0,3,4,2,1] 1) 2 5) := glue (split (root ![0,3,4,2,1] 1) 2 5) 0 5 k25339 k25350 (by decide +kernel)
theorem k25363 : Valid (root ![0,3,4,2,1] 1) := glue (root ![0,3,4,2,1] 1) 2 5 k25351 k25362 (by decide +kernel)
theorem k26400 : Valid (split (split (split (split (root ![1,2,3,4,0] 0) 1 5) 2 5) 0 5) 5 3) := glue (split (split (split (split (root ![1,2,3,4,0] 0) 1 5) 2 5) 0 5) 5 3) 2 4 k26142 k26399 (by decide +kernel)
theorem k26401 : Valid (split (split (split (root ![1,2,3,4,0] 0) 1 5) 2 5) 0 5) := glue (split (split (split (root ![1,2,3,4,0] 0) 1 5) 2 5) 0 5) 3 5 k25900 k26400 (by decide +kernel)
theorem k26503 : Valid (split (split (root ![1,2,3,4,0] 0) 1 5) 2 5) := glue (split (split (root ![1,2,3,4,0] 0) 1 5) 2 5) 0 5 k26401 k26502 (by decide +kernel)
theorem k26575 : Valid (split (root ![1,2,3,4,0] 0) 1 5) := glue (split (root ![1,2,3,4,0] 0) 1 5) 2 5 k26503 k26574 (by decide +kernel)
theorem k27203 : Valid (split (split (split (split (split (split (split (split (split (split (split (split (split (split (root ![1,2,3,4,0] 0) 5 1) 4 1) 3 0) 0 2) 2 1) 5 1) 0 1) 3 1) 4 1) 2 1) 3 1) 5 1) 4 1) 0 1) := glue (split (split (split (split (split (split (split (split (split (split (split (split (split (split (root ![1,2,3,4,0] 0) 5 1) 4 1) 3 0) 0 2) 2 1) 5 1) 0 1) 3 1) 4 1) 2 1) 3 1) 5 1) 4 1) 0 1) 2 4 k27077 k27202 (by decide +kernel)
theorem k27218 : Valid (split (split (split (split (split (split (split (split (split (split (split (split (split (root ![1,2,3,4,0] 0) 5 1) 4 1) 3 0) 0 2) 2 1) 5 1) 0 1) 3 1) 4 1) 2 1) 3 1) 5 1) 4 1) := glue (split (split (split (split (split (split (split (split (split (split (split (split (split (root ![1,2,3,4,0] 0) 5 1) 4 1) 3 0) 0 2) 2 1) 5 1) 0 1) 3 1) 4 1) 2 1) 3 1) 5 1) 4 1) 0 1 k27203 k27217 (by decide +kernel)
theorem k27219 : Valid (split (split (split (split (split (split (split (split (split (split (split (split (root ![1,2,3,4,0] 0) 5 1) 4 1) 3 0) 0 2) 2 1) 5 1) 0 1) 3 1) 4 1) 2 1) 3 1) 5 1) := glue (split (split (split (split (split (split (split (split (split (split (split (split (root ![1,2,3,4,0] 0) 5 1) 4 1) 3 0) 0 2) 2 1) 5 1) 0 1) 3 1) 4 1) 2 1) 3 1) 5 1) 1 4 k26952 k27218 (by decide +kernel)
theorem k27220 : Valid (split (split (split (split (split (split (split (split (split (split (split (root ![1,2,3,4,0] 0) 5 1) 4 1) 3 0) 0 2) 2 1) 5 1) 0 1) 3 1) 4 1) 2 1) 3 1) := glue (split (split (split (split (split (split (split (split (split (split (split (root ![1,2,3,4,0] 0) 5 1) 4 1) 3 0) 0 2) 2 1) 5 1) 0 1) 3 1) 4 1) 2 1) 3 1) 1 5 k26950 k27219 (by decide +kernel)
theorem k27221 : Valid (split (split (split (split (split (split (split (split (split (split (root ![1,2,3,4,0] 0) 5 1) 4 1) 3 0) 0 2) 2 1) 5 1) 0 1) 3 1) 4 1) 2 1) := glue (split (split (split (split (split (split (split (split (split (split (root ![1,2,3,4,0] 0) 5 1) 4 1) 3 0) 0 2) 2 1) 5 1) 0 1) 3 1) 4 1) 2 1) 1 3 k26948 k27220 (by decide +kernel)
theorem k27222 : Valid (split (split (split (split (split (split (split (split (split (root ![1,2,3,4,0] 0) 5 1) 4 1) 3 0) 0 2) 2 1) 5 1) 0 1) 3 1) 4 1) := glue (split (split (split (split (split (split (split (split (split (root ![1,2,3,4,0] 0) 5 1) 4 1) 3 0) 0 2) 2 1) 5 1) 0 1) 3 1) 4 1) 1 2 k26946 k27221 (by decide +kernel)
theorem k27223 : Valid (split (split (split (split (split (split (split (split (root ![1,2,3,4,0] 0) 5 1) 4 1) 3 0) 0 2) 2 1) 5 1) 0 1) 3 1) := glue (split (split (split (split (split (split (split (split (root ![1,2,3,4,0] 0) 5 1) 4 1) 3 0) 0 2) 2 1) 5 1) 0 1) 3 1) 1 4 k26944 k27222 (by decide +kernel)
theorem k27224 : Valid (split (split (split (split (split (split (split (root ![1,2,3,4,0] 0) 5 1) 4 1) 3 0) 0 2) 2 1) 5 1) 0 1) := glue (split (split (split (split (split (split (split (root ![1,2,3,4,0] 0) 5 1) 4 1) 3 0) 0 2) 2 1) 5 1) 0 1) 1 3 k26942 k27223 (by decide +kernel)
theorem k27227 : Valid (split (split (split (split (split (split (root ![1,2,3,4,0] 0) 5 1) 4 1) 3 0) 0 2) 2 1) 5 1) := glue (split (split (split (split (split (split (root ![1,2,3,4,0] 0) 5 1) 4 1) 3 0) 0 2) 2 1) 5 1) 0 1 k27224 k27226 (by decide +kernel)
theorem k27228 : Valid (split (split (split (split (split (root ![1,2,3,4,0] 0) 5 1) 4 1) 3 0) 0 2) 2 1) := glue (split (split (split (split (split (root ![1,2,3,4,0] 0) 5 1) 4 1) 3 0) 0 2) 2 1) 1 5 k26940 k27227 (by decide +kernel)
theorem k27229 : Valid (split (split (split (split (root ![1,2,3,4,0] 0) 5 1) 4 1) 3 0) 0 2) := glue (split (split (split (split (root ![1,2,3,4,0] 0) 5 1) 4 1) 3 0) 0 2) 1 2 k26938 k27228 (by decide +kernel)
theorem k27663 : Valid (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (root ![1,2,3,4,0] 0) 5 1) 4 1) 3 0) 2 0) 0 4) 5 1) 2 1) 3 1) 4 1) 0 1) 3 1) 5 1) 4 1) 0 1) 2 1) 3 1) 1 5) := glue (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (root ![1,2,3,4,0] 0) 5 1) 4 1) 3 0) 2 0) 0 4) 5 1) 2 1) 3 1) 4 1) 0 1) 3 1) 5 1) 4 1) 0 1) 2 1) 3 1) 1 5) 2 4 k27510 k27662 (by decide +kernel)
theorem k27959 : Valid (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (root ![1,2,3,4,0] 0) 5 1) 4 1) 3 0) 2 0) 0 4) 5 1) 2 1) 3 1) 4 1) 0 1) 3 1) 5 1) 4 1) 0 1) 2 1) 3 1) 5 1) 1 4) 2 4) := glue (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (root ![1,2,3,4,0] 0) 5 1) 4 1) 3 0) 2 0) 0 4) 5 1) 2 1) 3 1) 4 1) 0 1) 3 1) 5 1) 4 1) 0 1) 2 1) 3 1) 5 1) 1 4) 2 4) 3 4 k27860 k27958 (by decide +kernel)
theorem k28255 : Valid (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (root ![1,2,3,4,0] 0) 5 1) 4 1) 3 0) 2 0) 0 4) 5 1) 2 1) 3 1) 4 1) 0 1) 3 1) 5 1) 4 1) 0 1) 2 1) 3 1) 5 1) 1 4) 4 2) := glue (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (root ![1,2,3,4,0] 0) 5 1) 4 1) 3 0) 2 0) 0 4) 5 1) 2 1) 3 1) 4 1) 0 1) 3 1) 5 1) 4 1) 0 1) 2 1) 3 1) 5 1) 1 4) 4 2) 1 2 k28123 k28254 (by decide +kernel)
theorem k28256 : Valid (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (root ![1,2,3,4,0] 0) 5 1) 4 1) 3 0) 2 0) 0 4) 5 1) 2 1) 3 1) 4 1) 0 1) 3 1) 5 1) 4 1) 0 1) 2 1) 3 1) 5 1) 1 4) := glue (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (root ![1,2,3,4,0] 0) 5 1) 4 1) 3 0) 2 0) 0 4) 5 1) 2 1) 3 1) 4 1) 0 1) 3 1) 5 1) 4 1) 0 1) 2 1) 3 1) 5 1) 1 4) 2 4 k27959 k28255 (by decide +kernel)
theorem k28484 : Valid (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (root ![1,2,3,4,0] 0) 5 1) 4 1) 3 0) 2 0) 0 4) 5 1) 2 1) 3 1) 4 1) 0 1) 3 1) 5 1) 4 1) 0 1) 2 1) 3 1) 5 1) := glue (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (root ![1,2,3,4,0] 0) 5 1) 4 1) 3 0) 2 0) 0 4) 5 1) 2 1) 3 1) 4 1) 0 1) 3 1) 5 1) 4 1) 0 1) 2 1) 3 1) 5 1) 1 4 k28256 k28483 (by decide +kernel)
theorem k28485 : Valid (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (root ![1,2,3,4,0] 0) 5 1) 4 1) 3 0) 2 0) 0 4) 5 1) 2 1) 3 1) 4 1) 0 1) 3 1) 5 1) 4 1) 0 1) 2 1) 3 1) := glue (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (root ![1,2,3,4,0] 0) 5 1) 4 1) 3 0) 2 0) 0 4) 5 1) 2 1) 3 1) 4 1) 0 1) 3 1) 5 1) 4 1) 0 1) 2 1) 3 1) 1 5 k27663 k28484 (by decide +kernel)
theorem k28486 : Valid (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (root ![1,2,3,4,0] 0) 5 1) 4 1) 3 0) 2 0) 0 4) 5 1) 2 1) 3 1) 4 1) 0 1) 3 1) 5 1) 4 1) 0 1) 2 1) := glue (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (root ![1,2,3,4,0] 0) 5 1) 4 1) 3 0) 2 0) 0 4) 5 1) 2 1) 3 1) 4 1) 0 1) 3 1) 5 1) 4 1) 0 1) 2 1) 1 3 k27412 k28485 (by decide +kernel)
theorem k28487 : Valid (split (split (split (split (split (split (split (split (split (split (split (split (split (split (root ![1,2,3,4,0] 0) 5 1) 4 1) 3 0) 2 0) 0 4) 5 1) 2 1) 3 1) 4 1) 0 1) 3 1) 5 1) 4 1) 0 1) := glue (split (split (split (split (split (split (split (split (split (split (split (split (split (split (root ![1,2,3,4,0] 0) 5 1) 4 1) 3 0) 2 0) 0 4) 5 1) 2 1) 3 1) 4 1) 0 1) 3 1) 5 1) 4 1) 0 1) 1 2 k27245 k28486 (by decide +kernel)
theorem k28490 : Valid (split (split (split (split (split (split (split (split (split (split (split (split (split (root ![1,2,3,4,0] 0) 5 1) 4 1) 3 0) 2 0) 0 4) 5 1) 2 1) 3 1) 4 1) 0 1) 3 1) 5 1) 4 1) := glue (split (split (split (split (split (split (split (split (split (split (split (split (split (root ![1,2,3,4,0] 0) 5 1) 4 1) 3 0) 2 0) 0 4) 5 1) 2 1) 3 1) 4 1) 0 1) 3 1) 5 1) 4 1) 0 1 k28487 k28489 (by decide +kernel)
theorem k28491 : Valid (split (split (split (split (split (split (split (split (split (split (split (split (root ![1,2,3,4,0] 0) 5 1) 4 1) 3 0) 2 0) 0 4) 5 1) 2 1) 3 1) 4 1) 0 1) 3 1) 5 1) := glue (split (split (split (split (split (split (split (split (split (split (split (split (root ![1,2,3,4,0] 0) 5 1) 4 1) 3 0) 2 0) 0 4) 5 1) 2 1) 3 1) 4 1) 0 1) 3 1) 5 1) 1 4 k27243 k28490 (by decide +kernel)
theorem k28492 : Valid (split (split (split (split (split (split (split (split (split (split (split (root ![1,2,3,4,0] 0) 5 1) 4 1) 3 0) 2 0) 0 4) 5 1) 2 1) 3 1) 4 1) 0 1) 3 1) := glue (split (split (split (split (split (split (split (split (split (split (split (root ![1,2,3,4,0] 0) 5 1) 4 1) 3 0) 2 0) 0 4) 5 1) 2 1) 3 1) 4 1) 0 1) 3 1) 1 5 k27241 k28491 (by decide +kernel)
theorem k28493 : Valid (split (split (split (split (split (split (split (split (split (split (root ![1,2,3,4,0] 0) 5 1) 4 1) 3 0) 2 0) 0 4) 5 1) 2 1) 3 1) 4 1) 0 1) := glue (split (split (split (split (split (split (split (split (split (split (root ![1,2,3,4,0] 0) 5 1) 4 1) 3 0) 2 0) 0 4) 5 1) 2 1) 3 1) 4 1) 0 1) 1 3 k27239 k28492 (by decide +kernel)
theorem k28496 : Valid (split (split (split (split (split (split (split (split (split (root ![1,2,3,4,0] 0) 5 1) 4 1) 3 0) 2 0) 0 4) 5 1) 2 1) 3 1) 4 1) := glue (split (split (split (split (split (split (split (split (split (root ![1,2,3,4,0] 0) 5 1) 4 1) 3 0) 2 0) 0 4) 5 1) 2 1) 3 1) 4 1) 0 1 k28493 k28495 (by decide +kernel)
theorem k28497 : Valid (split (split (split (split (split (split (split (split (root ![1,2,3,4,0] 0) 5 1) 4 1) 3 0) 2 0) 0 4) 5 1) 2 1) 3 1) := glue (split (split (split (split (split (split (split (split (root ![1,2,3,4,0] 0) 5 1) 4 1) 3 0) 2 0) 0 4) 5 1) 2 1) 3 1) 1 4 k27237 k28496 (by decide +kernel)
theorem k28498 : Valid (split (split (split (split (split (split (split (root ![1,2,3,4,0] 0) 5 1) 4 1) 3 0) 2 0) 0 4) 5 1) 2 1) := glue (split (split (split (split (split (split (split (root ![1,2,3,4,0] 0) 5 1) 4 1) 3 0) 2 0) 0 4) 5 1) 2 1) 1 3 k27235 k28497 (by decide +kernel)
theorem k28499 : Valid (split (split (split (split (split (split (root ![1,2,3,4,0] 0) 5 1) 4 1) 3 0) 2 0) 0 4) 5 1) := glue (split (split (split (split (split (split (root ![1,2,3,4,0] 0) 5 1) 4 1) 3 0) 2 0) 0 4) 5 1) 1 2 k27233 k28498 (by decide +kernel)
theorem k28500 : Valid (split (split (split (split (split (root ![1,2,3,4,0] 0) 5 1) 4 1) 3 0) 2 0) 0 4) := glue (split (split (split (split (split (root ![1,2,3,4,0] 0) 5 1) 4 1) 3 0) 2 0) 0 4) 1 5 k27231 k28499 (by decide +kernel)
theorem k28841 : Valid (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (root ![1,2,3,4,0] 0) 5 1) 4 1) 3 0) 2 0) 4 0) 0 5) 5 1) 0 1) 2 1) 3 1) 4 1) 3 1) 5 1) 4 1) 0 1) 2 1) 3 1) := glue (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (root ![1,2,3,4,0] 0) 5 1) 4 1) 3 0) 2 0) 4 0) 0 5) 5 1) 0 1) 2 1) 3 1) 4 1) 3 1) 5 1) 4 1) 0 1) 2 1) 3 1) 1 5 k28682 k28840 (by decide +kernel)
theorem k28842 : Valid (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (root ![1,2,3,4,0] 0) 5 1) 4 1) 3 0) 2 0) 4 0) 0 5) 5 1) 0 1) 2 1) 3 1) 4 1) 3 1) 5 1) 4 1) 0 1) 2 1) := glue (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (root ![1,2,3,4,0] 0) 5 1) 4 1) 3 0) 2 0) 4 0) 0 5) 5 1) 0 1) 2 1) 3 1) 4 1) 3 1) 5 1) 4 1) 0 1) 2 1) 1 3 k28599 k28841 (by decide +kernel)
theorem k28843 : Valid (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (root ![1,2,3,4,0] 0) 5 1) 4 1) 3 0) 2 0) 4 0) 0 5) 5 1) 0 1) 2 1) 3 1) 4 1) 3 1) 5 1) 4 1) 0 1) := glue (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (root ![1,2,3,4,0] 0) 5 1) 4 1) 3 0) 2 0) 4 0) 0 5) 5 1) 0 1) 2 1) 3 1) 4 1) 3 1) 5 1) 4 1) 0 1) 1 2 k28516 k28842 (by decide +kernel)
theorem k28846 : Valid (split (split (split (split (split (split (split (split (split (split (split (split (split (split (root ![1,2,3,4,0] 0) 5 1) 4 1) 3 0) 2 0) 4 0) 0 5) 5 1) 0 1) 2 1) 3 1) 4 1) 3 1) 5 1) 4 1) := glue (split (split (split (split (split (split (split (split (split (split (split (split (split (split (root ![1,2,3,4,0] 0) 5 1) 4 1) 3 0) 2 0) 4 0) 0 5) 5 1) 0 1) 2 1) 3 1) 4 1) 3 1) 5 1) 4 1) 0 1 k28843 k28845 (by decide +kernel)
theorem k28847 : Valid (split (split (split (split (split (split (split (split (split (split (split (split (split (root ![1,2,3,4,0] 0) 5 1) 4 1) 3 0) 2 0) 4 0) 0 5) 5 1) 0 1) 2 1) 3 1) 4 1) 3 1) 5 1) := glue (split (split (split (split (split (split (split (split (split (split (split (split (split (root ![1,2,3,4,0] 0) 5 1) 4 1) 3 0) 2 0) 4 0) 0 5) 5 1) 0 1) 2 1) 3 1) 4 1) 3 1) 5 1) 1 4 k28514 k28846 (by decide +kernel)
theorem k28848 : Valid (split (split (split (split (split (split (split (split (split (split (split (split (root ![1,2,3,4,0] 0) 5 1) 4 1) 3 0) 2 0) 4 0) 0 5) 5 1) 0 1) 2 1) 3 1) 4 1) 3 1) := glue (split (split (split (split (split (split (split (split (split (split (split (split (root ![1,2,3,4,0] 0) 5 1) 4 1) 3 0) 2 0) 4 0) 0 5) 5 1) 0 1) 2 1) 3 1) 4 1) 3 1) 1 5 k28512 k28847 (by decide +kernel)
theorem k28849 : Valid (split (split (split (split (split (split (split (split (split (split (split (root ![1,2,3,4,0] 0) 5 1) 4 1) 3 0) 2 0) 4 0) 0 5) 5 1) 0 1) 2 1) 3 1) 4 1) := glue (split (split (split (split (split (split (split (split (split (split (split (root ![1,2,3,4,0] 0) 5 1) 4 1) 3 0) 2 0) 4 0) 0 5) 5 1) 0 1) 2 1) 3 1) 4 1) 1 3 k28510 k28848 (by decide +kernel)
theorem k28850 : Valid (split (split (split (split (split (split (split (split (split (split (root ![1,2,3,4,0] 0) 5 1) 4 1) 3 0) 2 0) 4 0) 0 5) 5 1) 0 1) 2 1) 3 1) := glue (split (split (split (split (split (split (split (split (split (split (root ![1,2,3,4,0] 0) 5 1) 4 1) 3 0) 2 0) 4 0) 0 5) 5 1) 0 1) 2 1) 3 1) 1 4 k28508 k28849 (by decide +kernel)
theorem k28851 : Valid (split (split (split (split (split (split (split (split (split (root ![1,2,3,4,0] 0) 5 1) 4 1) 3 0) 2 0) 4 0) 0 5) 5 1) 0 1) 2 1) := glue (split (split (split (split (split (split (split (split (split (root ![1,2,3,4,0] 0) 5 1) 4 1) 3 0) 2 0) 4 0) 0 5) 5 1) 0 1) 2 1) 1 3 k28506 k28850 (by decide +kernel)
theorem k28852 : Valid (split (split (split (split (split (split (split (split (root ![1,2,3,4,0] 0) 5 1) 4 1) 3 0) 2 0) 4 0) 0 5) 5 1) 0 1) := glue (split (split (split (split (split (split (split (split (root ![1,2,3,4,0] 0) 5 1) 4 1) 3 0) 2 0) 4 0) 0 5) 5 1) 0 1) 1 2 k28504 k28851 (by decide +kernel)
theorem k28855 : Valid (split (split (split (split (split (split (split (root ![1,2,3,4,0] 0) 5 1) 4 1) 3 0) 2 0) 4 0) 0 5) 5 1) := glue (split (split (split (split (split (split (split (root ![1,2,3,4,0] 0) 5 1) 4 1) 3 0) 2 0) 4 0) 0 5) 5 1) 0 1 k28852 k28854 (by decide +kernel)
theorem k28856 : Valid (split (split (split (split (split (split (root ![1,2,3,4,0] 0) 5 1) 4 1) 3 0) 2 0) 4 0) 0 5) := glue (split (split (split (split (split (split (root ![1,2,3,4,0] 0) 5 1) 4 1) 3 0) 2 0) 4 0) 0 5) 1 5 k28502 k28855 (by decide +kernel)
theorem k29212 : Valid (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (root ![1,2,3,4,0] 0) 5 1) 4 1) 3 0) 2 0) 4 0) 5 0) 0 1) 3 1) 5 1) 2 1) 4 1) 0 1) 3 1) 5 1) 2 1) 4 1) 0 1) 1 3) 3 0) := glue (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (root ![1,2,3,4,0] 0) 5 1) 4 1) 3 0) 2 0) 4 0) 5 0) 0 1) 3 1) 5 1) 2 1) 4 1) 0 1) 3 1) 5 1) 2 1) 4 1) 0 1) 1 3) 3 0) 2 4 k29068 k29211 (by decide +kernel)
theorem k29213 : Valid (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (root ![1,2,3,4,0] 0) 5 1) 4 1) 3 0) 2 0) 4 0) 5 0) 0 1) 3 1) 5 1) 2 1) 4 1) 0 1) 3 1) 5 1) 2 1) 4 1) 0 1) 1 3) := glue (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (root ![1,2,3,4,0] 0) 5 1) 4 1) 3 0) 2 0) 4 0) 5 0) 0 1) 3 1) 5 1) 2 1) 4 1) 0 1) 3 1) 5 1) 2 1) 4 1) 0 1) 1 3) 0 3 k28946 k29212 (by decide +kernel)
theorem k29464 : Valid (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (root ![1,2,3,4,0] 0) 5 1) 4 1) 3 0) 2 0) 4 0) 5 0) 0 1) 3 1) 5 1) 2 1) 4 1) 0 1) 3 1) 5 1) 2 1) 4 1) 0 1) 3 1) := glue (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (root ![1,2,3,4,0] 0) 5 1) 4 1) 3 0) 2 0) 4 0) 5 0) 0 1) 3 1) 5 1) 2 1) 4 1) 0 1) 3 1) 5 1) 2 1) 4 1) 0 1) 3 1) 1 5 k29353 k29463 (by decide +kernel)
theorem k29465 : Valid (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (root ![1,2,3,4,0] 0) 5 1) 4 1) 3 0) 2 0) 4 0) 5 0) 0 1) 3 1) 5 1) 2 1) 4 1) 0 1) 3 1) 5 1) 2 1) 4 1) 0 1) := glue (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (root ![1,2,3,4,0] 0) 5 1) 4 1) 3 0) 2 0) 4 0) 5 0) 0 1) 3 1) 5 1) 2 1) 4 1) 0 1) 3 1) 5 1) 2 1) 4 1) 0 1) 1 3 k29213 k29464 (by decide +kernel)
theorem k29825 : Valid (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (root ![1,2,3,4,0] 0) 5 1) 4 1) 3 0) 2 0) 4 0) 5 0) 0 1) 3 1) 5 1) 2 1) 4 1) 0 1) 3 1) 5 1) 2 1) 4 1) 1 0) 3 0) 2 0) := glue (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (root ![1,2,3,4,0] 0) 5 1) 4 1) 3 0) 2 0) 4 0) 5 0) 0 1) 3 1) 5 1) 2 1) 4 1) 0 1) 3 1) 5 1) 2 1) 4 1) 1 0) 3 0) 2 0) 0 4 k29639 k29824 (by decide +kernel)
theorem k29826 : Valid (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (root ![1,2,3,4,0] 0) 5 1) 4 1) 3 0) 2 0) 4 0) 5 0) 0 1) 3 1) 5 1) 2 1) 4 1) 0 1) 3 1) 5 1) 2 1) 4 1) 1 0) 3 0) := glue (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (root ![1,2,3,4,0] 0) 5 1) 4 1) 3 0) 2 0) 4 0) 5 0) 0 1) 3 1) 5 1) 2 1) 4 1) 0 1) 3 1) 5 1) 2 1) 4 1) 1 0) 3 0) 0 2 k29544 k29825 (by decide +kernel)
theorem k29827 : Valid (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (root ![1,2,3,4,0] 0) 5 1) 4 1) 3 0) 2 0) 4 0) 5 0) 0 1) 3 1) 5 1) 2 1) 4 1) 0 1) 3 1) 5 1) 2 1) 4 1) 1 0) := glue (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (root ![1,2,3,4,0] 0) 5 1) 4 1) 3 0) 2 0) 4 0) 5 0) 0 1) 3 1) 5 1) 2 1) 4 1) 0 1) 3 1) 5 1) 2 1) 4 1) 1 0) 0 3 k29518 k29826 (by decide +kernel)
theorem k29828 : Valid (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (root ![1,2,3,4,0] 0) 5 1) 4 1) 3 0) 2 0) 4 0) 5 0) 0 1) 3 1) 5 1) 2 1) 4 1) 0 1) 3 1) 5 1) 2 1) 4 1) := glue (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (root ![1,2,3,4,0] 0) 5 1) 4 1) 3 0) 2 0) 4 0) 5 0) 0 1) 3 1) 5 1) 2 1) 4 1) 0 1) 3 1) 5 1) 2 1) 4 1) 0 1 k29465 k29827 (by decide +kernel)
theorem k29829 : Valid (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (root ![1,2,3,4,0] 0) 5 1) 4 1) 3 0) 2 0) 4 0) 5 0) 0 1) 3 1) 5 1) 2 1) 4 1) 0 1) 3 1) 5 1) 2 1) := glue (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (root ![1,2,3,4,0] 0) 5 1) 4 1) 3 0) 2 0) 4 0) 5 0) 0 1) 3 1) 5 1) 2 1) 4 1) 0 1) 3 1) 5 1) 2 1) 1 4 k28872 k29828 (by decide +kernel)
theorem k29830 : Valid (split (split (split (split (split (split (split (split (split (split (split (split (split (split (root ![1,2,3,4,0] 0) 5 1) 4 1) 3 0) 2 0) 4 0) 5 0) 0 1) 3 1) 5 1) 2 1) 4 1) 0 1) 3 1) 5 1) := glue (split (split (split (split (split (split (split (split (split (split (split (split (split (split (root ![1,2,3,4,0] 0) 5 1) 4 1) 3 0) 2 0) 4 0) 5 0) 0 1) 3 1) 5 1) 2 1) 4 1) 0 1) 3 1) 5 1) 1 2 k28870 k29829 (by decide +kernel)
theorem k29831 : Valid (split (split (split (split (split (split (split (split (split (split (split (split (split (root ![1,2,3,4,0] 0) 5 1) 4 1) 3 0) 2 0) 4 0) 5 0) 0 1) 3 1) 5 1) 2 1) 4 1) 0 1) 3 1) := glue (split (split (split (split (split (split (split (split (split (split (split (split (split (root ![1,2,3,4,0] 0) 5 1) 4 1) 3 0) 2 0) 4 0) 5 0) 0 1) 3 1) 5 1) 2 1) 4 1) 0 1) 3 1) 1 5 k28868 k29830 (by decide +kernel)
theorem k29832 : Valid (split (split (split (split (split (split (split (split (split (split (split (split (root ![1,2,3,4,0] 0) 5 1) 4 1) 3 0) 2 0) 4 0) 5 0) 0 1) 3 1) 5 1) 2 1) 4 1) 0 1) := glue (split (split (split (split (split (split (split (split (split (split (split (split (root ![1,2,3,4,0] 0) 5 1) 4 1) 3 0) 2 0) 4 0) 5 0) 0 1) 3 1) 5 1) 2 1) 4 1) 0 1) 1 3 k28866 k29831 (by decide +kernel)
theorem k29835 : Valid (split (split (split (split (split (split (split (split (split (split (split (root ![1,2,3,4,0] 0) 5 1) 4 1) 3 0) 2 0) 4 0) 5 0) 0 1) 3 1) 5 1) 2 1) 4 1) := glue (split (split (split (split (split (split (split (split (split (split (split (root ![1,2,3,4,0] 0) 5 1) 4 1) 3 0) 2 0) 4 0) 5 0) 0 1) 3 1) 5 1) 2 1) 4 1) 0 1 k29832 k29834 (by decide +kernel)
theorem k29836 : Valid (split (split (split (split (split (split (split (split (split (split (root ![1,2,3,4,0] 0) 5 1) 4 1) 3 0) 2 0) 4 0) 5 0) 0 1) 3 1) 5 1) 2 1) := glue (split (split (split (split (split (split (split (split (split (split (root ![1,2,3,4,0] 0) 5 1) 4 1) 3 0) 2 0) 4 0) 5 0) 0 1) 3 1) 5 1) 2 1) 1 4 k28864 k29835 (by decide +kernel)
theorem k29837 : Valid (split (split (split (split (split (split (split (split (split (root ![1,2,3,4,0] 0) 5 1) 4 1) 3 0) 2 0) 4 0) 5 0) 0 1) 3 1) 5 1) := glue (split (split (split (split (split (split (split (split (split (root ![1,2,3,4,0] 0) 5 1) 4 1) 3 0) 2 0) 4 0) 5 0) 0 1) 3 1) 5 1) 1 2 k28862 k29836 (by decide +kernel)
theorem k29838 : Valid (split (split (split (split (split (split (split (split (root ![1,2,3,4,0] 0) 5 1) 4 1) 3 0) 2 0) 4 0) 5 0) 0 1) 3 1) := glue (split (split (split (split (split (split (split (split (root ![1,2,3,4,0] 0) 5 1) 4 1) 3 0) 2 0) 4 0) 5 0) 0 1) 3 1) 1 5 k28860 k29837 (by decide +kernel)
theorem k29839 : Valid (split (split (split (split (split (split (split (root ![1,2,3,4,0] 0) 5 1) 4 1) 3 0) 2 0) 4 0) 5 0) 0 1) := glue (split (split (split (split (split (split (split (root ![1,2,3,4,0] 0) 5 1) 4 1) 3 0) 2 0) 4 0) 5 0) 0 1) 1 3 k28858 k29838 (by decide +kernel)
theorem k29842 : Valid (split (split (split (split (split (split (root ![1,2,3,4,0] 0) 5 1) 4 1) 3 0) 2 0) 4 0) 5 0) := glue (split (split (split (split (split (split (root ![1,2,3,4,0] 0) 5 1) 4 1) 3 0) 2 0) 4 0) 5 0) 0 1 k29839 k29841 (by decide +kernel)
theorem k29843 : Valid (split (split (split (split (split (root ![1,2,3,4,0] 0) 5 1) 4 1) 3 0) 2 0) 4 0) := glue (split (split (split (split (split (root ![1,2,3,4,0] 0) 5 1) 4 1) 3 0) 2 0) 4 0) 0 5 k28856 k29842 (by decide +kernel)
theorem k29844 : Valid (split (split (split (split (root ![1,2,3,4,0] 0) 5 1) 4 1) 3 0) 2 0) := glue (split (split (split (split (root ![1,2,3,4,0] 0) 5 1) 4 1) 3 0) 2 0) 0 4 k28500 k29843 (by decide +kernel)
theorem k29845 : Valid (split (split (split (root ![1,2,3,4,0] 0) 5 1) 4 1) 3 0) := glue (split (split (split (root ![1,2,3,4,0] 0) 5 1) 4 1) 3 0) 0 2 k27229 k29844 (by decide +kernel)
theorem k29846 : Valid (split (split (root ![1,2,3,4,0] 0) 5 1) 4 1) := glue (split (split (root ![1,2,3,4,0] 0) 5 1) 4 1) 0 3 k26936 k29845 (by decide +kernel)
theorem k29847 : Valid (split (root ![1,2,3,4,0] 0) 5 1) := glue (split (root ![1,2,3,4,0] 0) 5 1) 1 4 k26649 k29846 (by decide +kernel)
theorem k29848 : Valid (root ![1,2,3,4,0] 0) := glue (root ![1,2,3,4,0] 0) 1 5 k26575 k29847 (by decide +kernel)
theorem k30721 : Valid (split (split (root ![1,2,3,4,0] 2) 0 5) 5 1) := glue (split (split (root ![1,2,3,4,0] 2) 0 5) 5 1) 1 4 k30454 k30720 (by decide +kernel)
theorem k30722 : Valid (split (root ![1,2,3,4,0] 2) 0 5) := glue (split (root ![1,2,3,4,0] 2) 0 5) 1 5 k30284 k30721 (by decide +kernel)
theorem k31490 : Valid (split (split (split (split (split (split (split (split (split (split (split (root ![1,2,3,4,0] 2) 5 0) 4 0) 0 3) 1 3) 2 3) 5 3) 4 3) 1 3) 5 3) 0 3) 3 2) := glue (split (split (split (split (split (split (split (split (split (split (split (root ![1,2,3,4,0] 2) 5 0) 4 0) 0 3) 1 3) 2 3) 5 3) 4 3) 1 3) 5 3) 0 3) 3 2) 2 5 k31319 k31489 (by decide +kernel)
theorem k31491 : Valid (split (split (split (split (split (split (split (split (split (split (root ![1,2,3,4,0] 2) 5 0) 4 0) 0 3) 1 3) 2 3) 5 3) 4 3) 1 3) 5 3) 0 3) := glue (split (split (split (split (split (split (split (split (split (split (root ![1,2,3,4,0] 2) 5 0) 4 0) 0 3) 1 3) 2 3) 5 3) 4 3) 1 3) 5 3) 0 3) 2 3 k31242 k31490 (by decide +kernel)
theorem k31494 : Valid (split (split (split (split (split (split (split (split (split (root ![1,2,3,4,0] 2) 5 0) 4 0) 0 3) 1 3) 2 3) 5 3) 4 3) 1 3) 5 3) := glue (split (split (split (split (split (split (split (split (split (root ![1,2,3,4,0] 2) 5 0) 4 0) 0 3) 1 3) 2 3) 5 3) 4 3) 1 3) 5 3) 0 3 k31491 k31493 (by decide +kernel)
theorem k31495 : Valid (split (split (split (split (split (split (split (split (root ![1,2,3,4,0] 2) 5 0) 4 0) 0 3) 1 3) 2 3) 5 3) 4 3) 1 3) := glue (split (split (split (split (split (split (split (split (root ![1,2,3,4,0] 2) 5 0) 4 0) 0 3) 1 3) 2 3) 5 3) 4 3) 1 3) 3 5 k31060 k31494 (by decide +kernel)
theorem k31498 : Valid (split (split (split (split (split (split (split (root ![1,2,3,4,0] 2) 5 0) 4 0) 0 3) 1 3) 2 3) 5 3) 4 3) := glue (split (split (split (split (split (split (split (root ![1,2,3,4,0] 2) 5 0) 4 0) 0 3) 1 3) 2 3) 5 3) 4 3) 1 3 k31495 k31497 (by decide +kernel)
theorem k31499 : Valid (split (split (split (split (split (split (root ![1,2,3,4,0] 2) 5 0) 4 0) 0 3) 1 3) 2 3) 5 3) := glue (split (split (split (split (split (split (root ![1,2,3,4,0] 2) 5 0) 4 0) 0 3) 1 3) 2 3) 5 3) 3 4 k31058 k31498 (by decide +kernel)
theorem k31500 : Valid (split (split (split (split (split (root ![1,2,3,4,0] 2) 5 0) 4 0) 0 3) 1 3) 2 3) := glue (split (split (split (split (split (root ![1,2,3,4,0] 2) 5 0) 4 0) 0 3) 1 3) 2 3) 3 5 k31056 k31499 (by decide +kernel)
theorem k31503 : Valid (split (split (split (split (root ![1,2,3,4,0] 2) 5 0) 4 0) 0 3) 1 3) := glue (split (split (split (split (root ![1,2,3,4,0] 2) 5 0) 4 0) 0 3) 1 3) 2 3 k31500 k31502 (by decide +kernel)
theorem k31506 : Valid (split (split (split (root ![1,2,3,4,0] 2) 5 0) 4 0) 0 3) := glue (split (split (split (root ![1,2,3,4,0] 2) 5 0) 4 0) 0 3) 1 3 k31503 k31505 (by decide +kernel)
theorem k31509 : Valid (split (split (root ![1,2,3,4,0] 2) 5 0) 4 0) := glue (split (split (root ![1,2,3,4,0] 2) 5 0) 4 0) 0 3 k31506 k31508 (by decide +kernel)
theorem k31510 : Valid (split (root ![1,2,3,4,0] 2) 5 0) := glue (split (root ![1,2,3,4,0] 2) 5 0) 0 4 k31054 k31509 (by decide +kernel)
theorem k31511 : Valid (root ![1,2,3,4,0] 2) := glue (root ![1,2,3,4,0] 2) 0 5 k30722 k31510 (by decide +kernel)
theorem k31986 : Valid (split (split (split (split (split (split (split (split (root ![1,2,4,3,0] 0) 1 5) 2 5) 0 5) 3 5) 0 4) 4 1) 1 5) 5 2) := glue (split (split (split (split (split (split (split (split (root ![1,2,4,3,0] 0) 1 5) 2 5) 0 5) 3 5) 0 4) 4 1) 1 5) 5 2) 4 5 k31875 k31985 (by decide +kernel)
theorem k31987 : Valid (split (split (split (split (split (split (split (root ![1,2,4,3,0] 0) 1 5) 2 5) 0 5) 3 5) 0 4) 4 1) 1 5) := glue (split (split (split (split (split (split (split (root ![1,2,4,3,0] 0) 1 5) 2 5) 0 5) 3 5) 0 4) 4 1) 1 5) 2 5 k31753 k31986 (by decide +kernel)
theorem k32233 : Valid (split (split (split (split (split (split (root ![1,2,4,3,0] 0) 1 5) 2 5) 0 5) 3 5) 0 4) 4 1) := glue (split (split (split (split (split (split (root ![1,2,4,3,0] 0) 1 5) 2 5) 0 5) 3 5) 0 4) 4 1) 1 5 k31987 k32232 (by decide +kernel)
theorem k32234 : Valid (split (split (split (split (split (root ![1,2,4,3,0] 0) 1 5) 2 5) 0 5) 3 5) 0 4) := glue (split (split (split (split (split (root ![1,2,4,3,0] 0) 1 5) 2 5) 0 5) 3 5) 0 4) 1 4 k31751 k32233 (by decide +kernel)
theorem k32637 : Valid (split (split (split (split (split (split (split (split (root ![1,2,4,3,0] 0) 1 5) 2 5) 0 5) 3 5) 4 0) 5 1) 0 3) 1 3) := glue (split (split (split (split (split (split (split (split (root ![1,2,4,3,0] 0) 1 5) 2 5) 0 5) 3 5) 4 0) 5 1) 0 3) 1 3) 3 4 k32478 k32636 (by decide +kernel)
theorem k32724 : Valid (split (split (split (split (split (split (split (root ![1,2,4,3,0] 0) 1 5) 2 5) 0 5) 3 5) 4 0) 5 1) 0 3) := glue (split (split (split (split (split (split (split (root ![1,2,4,3,0] 0) 1 5) 2 5) 0 5) 3 5) 4 0) 5 1) 0 3) 1 3 k32637 k32723 (by decide +kernel)
theorem k32862 : Valid (split (split (split (split (split (split (root ![1,2,4,3,0] 0) 1 5) 2 5) 0 5) 3 5) 4 0) 5 1) := glue (split (split (split (split (split (split (root ![1,2,4,3,0] 0) 1 5) 2 5) 0 5) 3 5) 4 0) 5 1) 0 3 k32724 k32861 (by decide +kernel)
theorem k32863 : Valid (split (split (split (split (split (root ![1,2,4,3,0] 0) 1 5) 2 5) 0 5) 3 5) 4 0) := glue (split (split (split (split (split (root ![1,2,4,3,0] 0) 1 5) 2 5) 0 5) 3 5) 4 0) 1 5 k32359 k32862 (by decide +kernel)
theorem k32864 : Valid (split (split (split (split (root ![1,2,4,3,0] 0) 1 5) 2 5) 0 5) 3 5) := glue (split (split (split (split (root ![1,2,4,3,0] 0) 1 5) 2 5) 0 5) 3 5) 0 4 k32234 k32863 (by decide +kernel)
theorem k33291 : Valid (split (split (split (split (split (split (split (root ![1,2,4,3,0] 0) 1 5) 2 5) 0 5) 5 3) 0 4) 1 4) 4 3) := glue (split (split (split (split (split (split (split (root ![1,2,4,3,0] 0) 1 5) 2 5) 0 5) 5 3) 0 4) 1 4) 4 3) 0 3 k33096 k33290 (by decide +kernel)
theorem k33292 : Valid (split (split (split (split (split (split (root ![1,2,4,3,0] 0) 1 5) 2 5) 0 5) 5 3) 0 4) 1 4) := glue (split (split (split (split (split (split (root ![1,2,4,3,0] 0) 1 5) 2 5) 0 5) 5 3) 0 4) 1 4) 3 4 k32932 k33291 (by decide +kernel)
theorem k33684 : Valid (split (split (split (split (split (split (split (root ![1,2,4,3,0] 0) 1 5) 2 5) 0 5) 5 3) 0 4) 4 1) 1 3) := glue (split (split (split (split (split (split (split (root ![1,2,4,3,0] 0) 1 5) 2 5) 0 5) 5 3) 0 4) 4 1) 1 3) 0 3 k33465 k33683 (by decide +kernel)
theorem k33780 : Valid (split (split (split (split (split (split (root ![1,2,4,3,0] 0) 1 5) 2 5) 0 5) 5 3) 0 4) 4 1) := glue (split (split (split (split (split (split (root ![1,2,4,3,0] 0) 1 5) 2 5) 0 5) 5 3) 0 4) 4 1) 1 3 k33684 k33779 (by decide +kernel)
theorem k33781 : Valid (split (split (split (split (split (root ![1,2,4,3,0] 0) 1 5) 2 5) 0 5) 5 3) 0 4) := glue (split (split (split (split (split (root ![1,2,4,3,0] 0) 1 5) 2 5) 0 5) 5 3) 0 4) 1 4 k33292 k33780 (by decide +kernel)
theorem k34322 : Valid (split (split (split (split (split (split (split (split (split (root ![1,2,4,3,0] 0) 1 5) 2 5) 0 5) 5 3) 4 0) 0 3) 1 3) 4 3) 2 3) := glue (split (split (split (split (split (split (split (split (split (root ![1,2,4,3,0] 0) 1 5) 2 5) 0 5) 5 3) 4 0) 0 3) 1 3) 4 3) 2 3) 3 5 k34121 k34321 (by decide +kernel)
theorem k34361 : Valid (split (split (split (split (split (split (split (split (root ![1,2,4,3,0] 0) 1 5) 2 5) 0 5) 5 3) 4 0) 0 3) 1 3) 4 3) := glue (split (split (split (split (split (split (split (split (root ![1,2,4,3,0] 0) 1 5) 2 5) 0 5) 5 3) 4 0) 0 3) 1 3) 4 3) 2 3 k34322 k34360 (by decide +kernel)
theorem k34362 : Valid (split (split (split (split (split (split (split (root ![1,2,4,3,0] 0) 1 5) 2 5) 0 5) 5 3) 4 0) 0 3) 1 3) := glue (split (split (split (split (split (split (split (root ![1,2,4,3,0] 0) 1 5) 2 5) 0 5) 5 3) 4 0) 0 3) 1 3) 3 4 k33975 k34361 (by decide +kernel)
theorem k34512 : Valid (split (split (split (split (split (split (root ![1,2,4,3,0] 0) 1 5) 2 5) 0 5) 5 3) 4 0) 0 3) := glue (split (split (split (split (split (split (root ![1,2,4,3,0] 0) 1 5) 2 5) 0 5) 5 3) 4 0) 0 3) 1 3 k34362 k34511 (by decide +kernel)
theorem k34608 : Valid (split (split (split (split (split (root ![1,2,4,3,0] 0) 1 5) 2 5) 0 5) 5 3) 4 0) := glue (split (split (split (split (split (root ![1,2,4,3,0] 0) 1 5) 2 5) 0 5) 5 3) 4 0) 0 3 k34512 k34607 (by decide +kernel)
theorem k34609 : Valid (split (split (split (split (root ![1,2,4,3,0] 0) 1 5) 2 5) 0 5) 5 3) := glue (split (split (split (split (root ![1,2,4,3,0] 0) 1 5) 2 5) 0 5) 5 3) 0 4 k33781 k34608 (by decide +kernel)
theorem k34610 : Valid (split (split (split (root ![1,2,4,3,0] 0) 1 5) 2 5) 0 5) := glue (split (split (split (root ![1,2,4,3,0] 0) 1 5) 2 5) 0 5) 3 5 k32864 k34609 (by decide +kernel)
theorem k34679 : Valid (split (split (root ![1,2,4,3,0] 0) 1 5) 2 5) := glue (split (split (root ![1,2,4,3,0] 0) 1 5) 2 5) 0 5 k34610 k34678 (by decide +kernel)
theorem k34751 : Valid (split (root ![1,2,4,3,0] 0) 1 5) := glue (split (root ![1,2,4,3,0] 0) 1 5) 2 5 k34679 k34750 (by decide +kernel)
theorem k35303 : Valid (split (split (split (root ![1,2,4,3,0] 0) 5 1) 4 1) 3 0) := glue (split (split (split (root ![1,2,4,3,0] 0) 5 1) 4 1) 3 0) 0 2 k35072 k35302 (by decide +kernel)
theorem k35304 : Valid (split (split (root ![1,2,4,3,0] 0) 5 1) 4 1) := glue (split (split (root ![1,2,4,3,0] 0) 5 1) 4 1) 0 3 k34899 k35303 (by decide +kernel)
theorem k35305 : Valid (split (root ![1,2,4,3,0] 0) 5 1) := glue (split (root ![1,2,4,3,0] 0) 5 1) 1 4 k34786 k35304 (by decide +kernel)
theorem k35306 : Valid (root ![1,2,4,3,0] 0) := glue (root ![1,2,4,3,0] 0) 1 5 k34751 k35305 (by decide +kernel)
theorem k35676 : Valid (split (split (split (split (split (root ![1,2,4,3,0] 1) 2 5) 0 5) 1 5) 5 3) 0 4) := glue (split (split (split (split (split (root ![1,2,4,3,0] 1) 2 5) 0 5) 1 5) 5 3) 0 4) 1 4 k35634 k35675 (by decide +kernel)
theorem k35712 : Valid (split (split (split (split (root ![1,2,4,3,0] 1) 2 5) 0 5) 1 5) 5 3) := glue (split (split (split (split (root ![1,2,4,3,0] 1) 2 5) 0 5) 1 5) 5 3) 0 4 k35676 k35711 (by decide +kernel)
theorem k35713 : Valid (split (split (split (root ![1,2,4,3,0] 1) 2 5) 0 5) 1 5) := glue (split (split (split (root ![1,2,4,3,0] 1) 2 5) 0 5) 1 5) 3 5 k35419 k35712 (by decide +kernel)
theorem k35824 : Valid (split (split (root ![1,2,4,3,0] 1) 2 5) 0 5) := glue (split (split (root ![1,2,4,3,0] 1) 2 5) 0 5) 1 5 k35713 k35823 (by decide +kernel)
theorem k35941 : Valid (split (root ![1,2,4,3,0] 1) 2 5) := glue (split (root ![1,2,4,3,0] 1) 2 5) 0 5 k35824 k35940 (by decide +kernel)
theorem k36046 : Valid (root ![1,2,4,3,0] 1) := glue (root ![1,2,4,3,0] 1) 2 5 k35941 k36045 (by decide +kernel)
theorem k36900 : Valid (split (split (split (split (split (split (split (split (split (split (split (split (root ![1,2,4,3,0] 2) 0 5) 5 1) 4 1) 1 3) 2 3) 0 3) 5 3) 4 3) 0 3) 5 3) 1 3) 3 2) := glue (split (split (split (split (split (split (split (split (split (split (split (split (root ![1,2,4,3,0] 2) 0 5) 5 1) 4 1) 1 3) 2 3) 0 3) 5 3) 4 3) 0 3) 5 3) 1 3) 3 2) 2 5 k36711 k36899 (by decide +kernel)
theorem k36901 : Valid (split (split (split (split (split (split (split (split (split (split (split (root ![1,2,4,3,0] 2) 0 5) 5 1) 4 1) 1 3) 2 3) 0 3) 5 3) 4 3) 0 3) 5 3) 1 3) := glue (split (split (split (split (split (split (split (split (split (split (split (root ![1,2,4,3,0] 2) 0 5) 5 1) 4 1) 1 3) 2 3) 0 3) 5 3) 4 3) 0 3) 5 3) 1 3) 2 3 k36610 k36900 (by decide +kernel)
theorem k36904 : Valid (split (split (split (split (split (split (split (split (split (split (root ![1,2,4,3,0] 2) 0 5) 5 1) 4 1) 1 3) 2 3) 0 3) 5 3) 4 3) 0 3) 5 3) := glue (split (split (split (split (split (split (split (split (split (split (root ![1,2,4,3,0] 2) 0 5) 5 1) 4 1) 1 3) 2 3) 0 3) 5 3) 4 3) 0 3) 5 3) 1 3 k36901 k36903 (by decide +kernel)
theorem k36905 : Valid (split (split (split (split (split (split (split (split (split (root ![1,2,4,3,0] 2) 0 5) 5 1) 4 1) 1 3) 2 3) 0 3) 5 3) 4 3) 0 3) := glue (split (split (split (split (split (split (split (split (split (root ![1,2,4,3,0] 2) 0 5) 5 1) 4 1) 1 3) 2 3) 0 3) 5 3) 4 3) 0 3) 3 5 k36446 k36904 (by decide +kernel)
theorem k36908 : Valid (split (split (split (split (split (split (split (split (root ![1,2,4,3,0] 2) 0 5) 5 1) 4 1) 1 3) 2 3) 0 3) 5 3) 4 3) := glue (split (split (split (split (split (split (split (split (root ![1,2,4,3,0] 2) 0 5) 5 1) 4 1) 1 3) 2 3) 0 3) 5 3) 4 3) 0 3 k36905 k36907 (by decide +kernel)
theorem k36909 : Valid (split (split (split (split (split (split (split (root ![1,2,4,3,0] 2) 0 5) 5 1) 4 1) 1 3) 2 3) 0 3) 5 3) := glue (split (split (split (split (split (split (split (root ![1,2,4,3,0] 2) 0 5) 5 1) 4 1) 1 3) 2 3) 0 3) 5 3) 3 4 k36444 k36908 (by decide +kernel)
theorem k36910 : Valid (split (split (split (split (split (split (root ![1,2,4,3,0] 2) 0 5) 5 1) 4 1) 1 3) 2 3) 0 3) := glue (split (split (split (split (split (split (root ![1,2,4,3,0] 2) 0 5) 5 1) 4 1) 1 3) 2 3) 0 3) 3 5 k36442 k36909 (by decide +kernel)
theorem k36913 : Valid (split (split (split (split (split (root ![1,2,4,3,0] 2) 0 5) 5 1) 4 1) 1 3) 2 3) := glue (split (split (split (split (split (root ![1,2,4,3,0] 2) 0 5) 5 1) 4 1) 1 3) 2 3) 0 3 k36910 k36912 (by decide +kernel)
theorem k36916 : Valid (split (split (split (split (root ![1,2,4,3,0] 2) 0 5) 5 1) 4 1) 1 3) := glue (split (split (split (split (root ![1,2,4,3,0] 2) 0 5) 5 1) 4 1) 1 3) 2 3 k36913 k36915 (by decide +kernel)
theorem k36919 : Valid (split (split (split (root ![1,2,4,3,0] 2) 0 5) 5 1) 4 1) := glue (split (split (split (root ![1,2,4,3,0] 2) 0 5) 5 1) 4 1) 1 3 k36916 k36918 (by decide +kernel)
theorem k36920 : Valid (split (split (root ![1,2,4,3,0] 2) 0 5) 5 1) := glue (split (split (root ![1,2,4,3,0] 2) 0 5) 5 1) 1 4 k36440 k36919 (by decide +kernel)
theorem k36921 : Valid (split (root ![1,2,4,3,0] 2) 0 5) := glue (split (root ![1,2,4,3,0] 2) 0 5) 1 5 k36297 k36920 (by decide +kernel)
theorem k37303 : Valid (split (split (split (split (split (split (split (split (split (split (root ![1,2,4,3,0] 2) 5 0) 0 4) 4 1) 1 3) 2 3) 5 3) 0 3) 4 3) 5 3) 1 3) := glue (split (split (split (split (split (split (split (split (split (split (root ![1,2,4,3,0] 2) 5 0) 0 4) 4 1) 1 3) 2 3) 5 3) 0 3) 4 3) 5 3) 1 3) 2 3 k37150 k37302 (by decide +kernel)
theorem k37306 : Valid (split (split (split (split (split (split (split (split (split (root ![1,2,4,3,0] 2) 5 0) 0 4) 4 1) 1 3) 2 3) 5 3) 0 3) 4 3) 5 3) := glue (split (split (split (split (split (split (split (split (split (root ![1,2,4,3,0] 2) 5 0) 0 4) 4 1) 1 3) 2 3) 5 3) 0 3) 4 3) 5 3) 1 3 k37303 k37305 (by decide +kernel)
theorem k37307 : Valid (split (split (split (split (split (split (split (split (root ![1,2,4,3,0] 2) 5 0) 0 4) 4 1) 1 3) 2 3) 5 3) 0 3) 4 3) := glue (split (split (split (split (split (split (split (split (root ![1,2,4,3,0] 2) 5 0) 0 4) 4 1) 1 3) 2 3) 5 3) 0 3) 4 3) 3 5 k37040 k37306 (by decide +kernel)
theorem k37308 : Valid (split (split (split (split (split (split (split (root ![1,2,4,3,0] 2) 5 0) 0 4) 4 1) 1 3) 2 3) 5 3) 0 3) := glue (split (split (split (split (split (split (split (root ![1,2,4,3,0] 2) 5 0) 0 4) 4 1) 1 3) 2 3) 5 3) 0 3) 3 4 k37038 k37307 (by decide +kernel)
theorem k37311 : Valid (split (split (split (split (split (split (root ![1,2,4,3,0] 2) 5 0) 0 4) 4 1) 1 3) 2 3) 5 3) := glue (split (split (split (split (split (split (root ![1,2,4,3,0] 2) 5 0) 0 4) 4 1) 1 3) 2 3) 5 3) 0 3 k37308 k37310 (by decide +kernel)
theorem k37312 : Valid (split (split (split (split (split (root ![1,2,4,3,0] 2) 5 0) 0 4) 4 1) 1 3) 2 3) := glue (split (split (split (split (split (root ![1,2,4,3,0] 2) 5 0) 0 4) 4 1) 1 3) 2 3) 3 5 k37036 k37311 (by decide +kernel)
theorem k37315 : Valid (split (split (split (split (root ![1,2,4,3,0] 2) 5 0) 0 4) 4 1) 1 3) := glue (split (split (split (split (root ![1,2,4,3,0] 2) 5 0) 0 4) 4 1) 1 3) 2 3 k37312 k37314 (by decide +kernel)
theorem k37318 : Valid (split (split (split (root ![1,2,4,3,0] 2) 5 0) 0 4) 4 1) := glue (split (split (split (root ![1,2,4,3,0] 2) 5 0) 0 4) 4 1) 1 3 k37315 k37317 (by decide +kernel)
theorem k37319 : Valid (split (split (root ![1,2,4,3,0] 2) 5 0) 0 4) := glue (split (split (root ![1,2,4,3,0] 2) 5 0) 0 4) 1 4 k37034 k37318 (by decide +kernel)
theorem k37555 : Valid (split (split (split (split (split (split (split (split (split (split (split (root ![1,2,4,3,0] 2) 5 0) 4 0) 0 3) 1 3) 2 3) 5 3) 4 3) 5 3) 0 3) 1 3) 2 3) := glue (split (split (split (split (split (split (split (split (split (split (split (root ![1,2,4,3,0] 2) 5 0) 4 0) 0 3) 1 3) 2 3) 5 3) 4 3) 5 3) 0 3) 1 3) 2 3) 3 4 k37354 k37554 (by decide +kernel)
theorem k37848 : Valid (split (split (split (split (split (split (split (split (split (split (split (root ![1,2,4,3,0] 2) 5 0) 4 0) 0 3) 1 3) 2 3) 5 3) 4 3) 5 3) 0 3) 1 3) 3 2) := glue (split (split (split (split (split (split (split (split (split (split (split (root ![1,2,4,3,0] 2) 5 0) 4 0) 0 3) 1 3) 2 3) 5 3) 4 3) 5 3) 0 3) 1 3) 3 2) 2 5 k37665 k37847 (by decide +kernel)
theorem k37849 : Valid (split (split (split (split (split (split (split (split (split (split (root ![1,2,4,3,0] 2) 5 0) 4 0) 0 3) 1 3) 2 3) 5 3) 4 3) 5 3) 0 3) 1 3) := glue (split (split (split (split (split (split (split (split (split (split (root ![1,2,4,3,0] 2) 5 0) 4 0) 0 3) 1 3) 2 3) 5 3) 4 3) 5 3) 0 3) 1 3) 2 3 k37555 k37848 (by decide +kernel)
theorem k37852 : Valid (split (split (split (split (split (split (split (split (split (root ![1,2,4,3,0] 2) 5 0) 4 0) 0 3) 1 3) 2 3) 5 3) 4 3) 5 3) 0 3) := glue (split (split (split (split (split (split (split (split (split (root ![1,2,4,3,0] 2) 5 0) 4 0) 0 3) 1 3) 2 3) 5 3) 4 3) 5 3) 0 3) 1 3 k37849 k37851 (by decide +kernel)
theorem k37855 : Valid (split (split (split (split (split (split (split (split (root ![1,2,4,3,0] 2) 5 0) 4 0) 0 3) 1 3) 2 3) 5 3) 4 3) 5 3) := glue (split (split (split (split (split (split (split (split (root ![1,2,4,3,0] 2) 5 0) 4 0) 0 3) 1 3) 2 3) 5 3) 4 3) 5 3) 0 3 k37852 k37854 (by decide +kernel)
theorem k37856 : Valid (split (split (split (split (split (split (split (root ![1,2,4,3,0] 2) 5 0) 4 0) 0 3) 1 3) 2 3) 5 3) 4 3) := glue (split (split (split (split (split (split (split (root ![1,2,4,3,0] 2) 5 0) 4 0) 0 3) 1 3) 2 3) 5 3) 4 3) 3 5 k37325 k37855 (by decide +kernel)
theorem k37857 : Valid (split (split (split (split (split (split (root ![1,2,4,3,0] 2) 5 0) 4 0) 0 3) 1 3) 2 3) 5 3) := glue (split (split (split (split (split (split (root ![1,2,4,3,0] 2) 5 0) 4 0) 0 3) 1 3) 2 3) 5 3) 3 4 k37323 k37856 (by decide +kernel)
theorem k37858 : Valid (split (split (split (split (split (root ![1,2,4,3,0] 2) 5 0) 4 0) 0 3) 1 3) 2 3) := glue (split (split (split (split (split (root ![1,2,4,3,0] 2) 5 0) 4 0) 0 3) 1 3) 2 3) 3 5 k37321 k37857 (by decide +kernel)
theorem k37861 : Valid (split (split (split (split (root ![1,2,4,3,0] 2) 5 0) 4 0) 0 3) 1 3) := glue (split (split (split (split (root ![1,2,4,3,0] 2) 5 0) 4 0) 0 3) 1 3) 2 3 k37858 k37860 (by decide +kernel)
theorem k37864 : Valid (split (split (split (root ![1,2,4,3,0] 2) 5 0) 4 0) 0 3) := glue (split (split (split (root ![1,2,4,3,0] 2) 5 0) 4 0) 0 3) 1 3 k37861 k37863 (by decide +kernel)
theorem k37867 : Valid (split (split (root ![1,2,4,3,0] 2) 5 0) 4 0) := glue (split (split (root ![1,2,4,3,0] 2) 5 0) 4 0) 0 3 k37864 k37866 (by decide +kernel)
theorem k37868 : Valid (split (root ![1,2,4,3,0] 2) 5 0) := glue (split (root ![1,2,4,3,0] 2) 5 0) 0 4 k37319 k37867 (by decide +kernel)
theorem k37869 : Valid (root ![1,2,4,3,0] 2) := glue (root ![1,2,4,3,0] 2) 0 5 k36921 k37868 (by decide +kernel)
theorem k38234 : Valid (split (split (split (split (split (split (split (split (split (split (split (split (split (root ![1,3,2,4,0] 0) 5 1) 4 1) 0 3) 3 1) 2 1) 0 1) 5 1) 4 1) 3 1) 5 1) 4 1) 2 1) 0 1) := glue (split (split (split (split (split (split (split (split (split (split (split (split (split (root ![1,3,2,4,0] 0) 5 1) 4 1) 0 3) 3 1) 2 1) 0 1) 5 1) 4 1) 3 1) 5 1) 4 1) 2 1) 0 1) 1 3 k38081 k38233 (by decide +kernel)
theorem k38261 : Valid (split (split (split (split (split (split (split (split (split (split (split (split (root ![1,3,2,4,0] 0) 5 1) 4 1) 0 3) 3 1) 2 1) 0 1) 5 1) 4 1) 3 1) 5 1) 4 1) 2 1) := glue (split (split (split (split (split (split (split (split (split (split (split (split (root ![1,3,2,4,0] 0) 5 1) 4 1) 0 3) 3 1) 2 1) 0 1) 5 1) 4 1) 3 1) 5 1) 4 1) 2 1) 0 1 k38234 k38260 (by decide +kernel)
theorem k38262 : Valid (split (split (split (split (split (split (split (split (split (split (split (root ![1,3,2,4,0] 0) 5 1) 4 1) 0 3) 3 1) 2 1) 0 1) 5 1) 4 1) 3 1) 5 1) 4 1) := glue (split (split (split (split (split (split (split (split (split (split (split (root ![1,3,2,4,0] 0) 5 1) 4 1) 0 3) 3 1) 2 1) 0 1) 5 1) 4 1) 3 1) 5 1) 4 1) 1 2 k37992 k38261 (by decide +kernel)
theorem k38263 : Valid (split (split (split (split (split (split (split (split (split (split (root ![1,3,2,4,0] 0) 5 1) 4 1) 0 3) 3 1) 2 1) 0 1) 5 1) 4 1) 3 1) 5 1) := glue (split (split (split (split (split (split (split (split (split (split (root ![1,3,2,4,0] 0) 5 1) 4 1) 0 3) 3 1) 2 1) 0 1) 5 1) 4 1) 3 1) 5 1) 1 4 k37990 k38262 (by decide +kernel)
theorem k38264 : Valid (split (split (split (split (split (split (split (split (split (root ![1,3,2,4,0] 0) 5 1) 4 1) 0 3) 3 1) 2 1) 0 1) 5 1) 4 1) 3 1) := glue (split (split (split (split (split (split (split (split (split (root ![1,3,2,4,0] 0) 5 1) 4 1) 0 3) 3 1) 2 1) 0 1) 5 1) 4 1) 3 1) 1 5 k37988 k38263 (by decide +kernel)
theorem k38265 : Valid (split (split (split (split (split (split (split (split (root ![1,3,2,4,0] 0) 5 1) 4 1) 0 3) 3 1) 2 1) 0 1) 5 1) 4 1) := glue (split (split (split (split (split (split (split (split (root ![1,3,2,4,0] 0) 5 1) 4 1) 0 3) 3 1) 2 1) 0 1) 5 1) 4 1) 1 3 k37986 k38264 (by decide +kernel)
theorem k38266 : Valid (split (split (split (split (split (split (split (root ![1,3,2,4,0] 0) 5 1) 4 1) 0 3) 3 1) 2 1) 0 1) 5 1) := glue (split (split (split (split (split (split (split (root ![1,3,2,4,0] 0) 5 1) 4 1) 0 3) 3 1) 2 1) 0 1) 5 1) 1 4 k37984 k38265 (by decide +kernel)
theorem k38267 : Valid (split (split (split (split (split (split (root ![1,3,2,4,0] 0) 5 1) 4 1) 0 3) 3 1) 2 1) 0 1) := glue (split (split (split (split (split (split (root ![1,3,2,4,0] 0) 5 1) 4 1) 0 3) 3 1) 2 1) 0 1) 1 5 k37982 k38266 (by decide +kernel)
theorem k38270 : Valid (split (split (split (split (split (root ![1,3,2,4,0] 0) 5 1) 4 1) 0 3) 3 1) 2 1) := glue (split (split (split (split (split (root ![1,3,2,4,0] 0) 5 1) 4 1) 0 3) 3 1) 2 1) 0 1 k38267 k38269 (by decide +kernel)
theorem k38271 : Valid (split (split (split (split (root ![1,3,2,4,0] 0) 5 1) 4 1) 0 3) 3 1) := glue (split (split (split (split (root ![1,3,2,4,0] 0) 5 1) 4 1) 0 3) 3 1) 1 2 k37980 k38270 (by decide +kernel)
theorem k38272 : Valid (split (split (split (root ![1,3,2,4,0] 0) 5 1) 4 1) 0 3) := glue (split (split (split (root ![1,3,2,4,0] 0) 5 1) 4 1) 0 3) 1 3 k37978 k38271 (by decide +kernel)
theorem k38527 : Valid (split (split (split (split (split (split (split (split (split (split (split (split (split (split (root ![1,3,2,4,0] 0) 5 1) 4 1) 3 0) 0 2) 2 1) 3 1) 5 1) 4 1) 0 1) 2 1) 5 1) 3 1) 4 1) 0 1) := glue (split (split (split (split (split (split (split (split (split (split (split (split (split (split (root ![1,3,2,4,0] 0) 5 1) 4 1) 3 0) 0 2) 2 1) 3 1) 5 1) 4 1) 0 1) 2 1) 5 1) 3 1) 4 1) 0 1) 2 4 k38428 k38526 (by decide +kernel)
theorem k38554 : Valid (split (split (split (split (split (split (split (split (split (split (split (split (split (root ![1,3,2,4,0] 0) 5 1) 4 1) 3 0) 0 2) 2 1) 3 1) 5 1) 4 1) 0 1) 2 1) 5 1) 3 1) 4 1) := glue (split (split (split (split (split (split (split (split (split (split (split (split (split (root ![1,3,2,4,0] 0) 5 1) 4 1) 3 0) 0 2) 2 1) 3 1) 5 1) 4 1) 0 1) 2 1) 5 1) 3 1) 4 1) 0 1 k38527 k38553 (by decide +kernel)
theorem k38555 : Valid (split (split (split (split (split (split (split (split (split (split (split (split (root ![1,3,2,4,0] 0) 5 1) 4 1) 3 0) 0 2) 2 1) 3 1) 5 1) 4 1) 0 1) 2 1) 5 1) 3 1) := glue (split (split (split (split (split (split (split (split (split (split (split (split (root ![1,3,2,4,0] 0) 5 1) 4 1) 3 0) 0 2) 2 1) 3 1) 5 1) 4 1) 0 1) 2 1) 5 1) 3 1) 1 4 k38318 k38554 (by decide +kernel)
theorem k38556 : Valid (split (split (split (split (split (split (split (split (split (split (split (root ![1,3,2,4,0] 0) 5 1) 4 1) 3 0) 0 2) 2 1) 3 1) 5 1) 4 1) 0 1) 2 1) 5 1) := glue (split (split (split (split (split (split (split (split (split (split (split (root ![1,3,2,4,0] 0) 5 1) 4 1) 3 0) 0 2) 2 1) 3 1) 5 1) 4 1) 0 1) 2 1) 5 1) 1 3 k38289 k38555 (by decide +kernel)
theorem k38557 : Valid (split (split (split (split (split (split (split (split (split (split (root ![1,3,2,4,0] 0) 5 1) 4 1) 3 0) 0 2) 2 1) 3 1) 5 1) 4 1) 0 1) 2 1) := glue (split (split (split (split (split (split (split (split (split (split (root ![1,3,2,4,0] 0) 5 1) 4 1) 3 0) 0 2) 2 1) 3 1) 5 1) 4 1) 0 1) 2 1) 1 5 k38284 k38556 (by decide +kernel)
theorem k38558 : Valid (split (split (split (split (split (split (split (split (split (root ![1,3,2,4,0] 0) 5 1) 4 1) 3 0) 0 2) 2 1) 3 1) 5 1) 4 1) 0 1) := glue (split (split (split (split (split (split (split (split (split (root ![1,3,2,4,0] 0) 5 1) 4 1) 3 0) 0 2) 2 1) 3 1) 5 1) 4 1) 0 1) 1 2 k38282 k38557 (by decide +kernel)
theorem k38561 : Valid (split (split (split (split (split (split (split (split (root ![1,3,2,4,0] 0) 5 1) 4 1) 3 0) 0 2) 2 1) 3 1) 5 1) 4 1) := glue (split (split (split (split (split (split (split (split (root ![1,3,2,4,0] 0) 5 1) 4 1) 3 0) 0 2) 2 1) 3 1) 5 1) 4 1) 0 1 k38558 k38560 (by decide +kernel)
theorem k38562 : Valid (split (split (split (split (split (split (split (root ![1,3,2,4,0] 0) 5 1) 4 1) 3 0) 0 2) 2 1) 3 1) 5 1) := glue (split (split (split (split (split (split (split (root ![1,3,2,4,0] 0) 5 1) 4 1) 3 0) 0 2) 2 1) 3 1) 5 1) 1 4 k38280 k38561 (by decide +kernel)
theorem k38563 : Valid (split (split (split (split (split (split (root ![1,3,2,4,0] 0) 5 1) 4 1) 3 0) 0 2) 2 1) 3 1) := glue (split (split (split (split (split (split (root ![1,3,2,4,0] 0) 5 1) 4 1) 3 0) 0 2) 2 1) 3 1) 1 5 k38278 k38562 (by decide +kernel)
theorem k38564 : Valid (split (split (split (split (split (root ![1,3,2,4,0] 0) 5 1) 4 1) 3 0) 0 2) 2 1) := glue (split (split (split (split (split (root ![1,3,2,4,0] 0) 5 1) 4 1) 3 0) 0 2) 2 1) 1 3 k38276 k38563 (by decide +kernel)
theorem k38565 : Valid (split (split (split (split (root ![1,3,2,4,0] 0) 5 1) 4 1) 3 0) 0 2) := glue (split (split (split (split (root ![1,3,2,4,0] 0) 5 1) 4 1) 3 0) 0 2) 1 2 k38274 k38564 (by decide +kernel)
theorem k39239 : Valid (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (root ![1,3,2,4,0] 0) 5 1) 4 1) 3 0) 2 0) 4 0) 5 0) 0 1) 3 1) 5 1) 2 1) 4 1) 0 1) 3 1) 5 1) 2 1) 4 1) 1 0) 3 0) 2 0) 4 0) 5 0) := glue (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (root ![1,3,2,4,0] 0) 5 1) 4 1) 3 0) 2 0) 4 0) 5 0) 0 1) 3 1) 5 1) 2 1) 4 1) 0 1) 3 1) 5 1) 2 1) 4 1) 1 0) 3 0) 2 0) 4 0) 5 0) 0 1 k39131 k39238 (by decide +kernel)
theorem k39240 : Valid (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (root ![1,3,2,4,0] 0) 5 1) 4 1) 3 0) 2 0) 4 0) 5 0) 0 1) 3 1) 5 1) 2 1) 4 1) 0 1) 3 1) 5 1) 2 1) 4 1) 1 0) 3 0) 2 0) 4 0) := glue (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (root ![1,3,2,4,0] 0) 5 1) 4 1) 3 0) 2 0) 4 0) 5 0) 0 1) 3 1) 5 1) 2 1) 4 1) 0 1) 3 1) 5 1) 2 1) 4 1) 1 0) 3 0) 2 0) 4 0) 0 5 k38982 k39239 (by decide +kernel)
theorem k39241 : Valid (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (root ![1,3,2,4,0] 0) 5 1) 4 1) 3 0) 2 0) 4 0) 5 0) 0 1) 3 1) 5 1) 2 1) 4 1) 0 1) 3 1) 5 1) 2 1) 4 1) 1 0) 3 0) 2 0) := glue (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (root ![1,3,2,4,0] 0) 5 1) 4 1) 3 0) 2 0) 4 0) 5 0) 0 1) 3 1) 5 1) 2 1) 4 1) 0 1) 3 1) 5 1) 2 1) 4 1) 1 0) 3 0) 2 0) 0 4 k38908 k39240 (by decide +kernel)
theorem k39242 : Valid (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (root ![1,3,2,4,0] 0) 5 1) 4 1) 3 0) 2 0) 4 0) 5 0) 0 1) 3 1) 5 1) 2 1) 4 1) 0 1) 3 1) 5 1) 2 1) 4 1) 1 0) 3 0) := glue (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (root ![1,3,2,4,0] 0) 5 1) 4 1) 3 0) 2 0) 4 0) 5 0) 0 1) 3 1) 5 1) 2 1) 4 1) 0 1) 3 1) 5 1) 2 1) 4 1) 1 0) 3 0) 0 2 k38855 k39241 (by decide +kernel)
theorem k39243 : Valid (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (root ![1,3,2,4,0] 0) 5 1) 4 1) 3 0) 2 0) 4 0) 5 0) 0 1) 3 1) 5 1) 2 1) 4 1) 0 1) 3 1) 5 1) 2 1) 4 1) 1 0) := glue (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (root ![1,3,2,4,0] 0) 5 1) 4 1) 3 0) 2 0) 4 0) 5 0) 0 1) 3 1) 5 1) 2 1) 4 1) 0 1) 3 1) 5 1) 2 1) 4 1) 1 0) 0 3 k38808 k39242 (by decide +kernel)
theorem k39244 : Valid (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (root ![1,3,2,4,0] 0) 5 1) 4 1) 3 0) 2 0) 4 0) 5 0) 0 1) 3 1) 5 1) 2 1) 4 1) 0 1) 3 1) 5 1) 2 1) 4 1) := glue (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (root ![1,3,2,4,0] 0) 5 1) 4 1) 3 0) 2 0) 4 0) 5 0) 0 1) 3 1) 5 1) 2 1) 4 1) 0 1) 3 1) 5 1) 2 1) 4 1) 0 1 k38800 k39243 (by decide +kernel)
theorem k39245 : Valid (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (root ![1,3,2,4,0] 0) 5 1) 4 1) 3 0) 2 0) 4 0) 5 0) 0 1) 3 1) 5 1) 2 1) 4 1) 0 1) 3 1) 5 1) 2 1) := glue (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (root ![1,3,2,4,0] 0) 5 1) 4 1) 3 0) 2 0) 4 0) 5 0) 0 1) 3 1) 5 1) 2 1) 4 1) 0 1) 3 1) 5 1) 2 1) 1 4 k38795 k39244 (by decide +kernel)
theorem k39246 : Valid (split (split (split (split (split (split (split (split (split (split (split (split (split (split (root ![1,3,2,4,0] 0) 5 1) 4 1) 3 0) 2 0) 4 0) 5 0) 0 1) 3 1) 5 1) 2 1) 4 1) 0 1) 3 1) 5 1) := glue (split (split (split (split (split (split (split (split (split (split (split (split (split (split (root ![1,3,2,4,0] 0) 5 1) 4 1) 3 0) 2 0) 4 0) 5 0) 0 1) 3 1) 5 1) 2 1) 4 1) 0 1) 3 1) 5 1) 1 2 k38784 k39245 (by decide +kernel)
theorem k39247 : Valid (split (split (split (split (split (split (split (split (split (split (split (split (split (root ![1,3,2,4,0] 0) 5 1) 4 1) 3 0) 2 0) 4 0) 5 0) 0 1) 3 1) 5 1) 2 1) 4 1) 0 1) 3 1) := glue (split (split (split (split (split (split (split (split (split (split (split (split (split (root ![1,3,2,4,0] 0) 5 1) 4 1) 3 0) 2 0) 4 0) 5 0) 0 1) 3 1) 5 1) 2 1) 4 1) 0 1) 3 1) 1 5 k38767 k39246 (by decide +kernel)
theorem k39248 : Valid (split (split (split (split (split (split (split (split (split (split (split (split (root ![1,3,2,4,0] 0) 5 1) 4 1) 3 0) 2 0) 4 0) 5 0) 0 1) 3 1) 5 1) 2 1) 4 1) 0 1) := glue (split (split (split (split (split (split (split (split (split (split (split (split (root ![1,3,2,4,0] 0) 5 1) 4 1) 3 0) 2 0) 4 0) 5 0) 0 1) 3 1) 5 1) 2 1) 4 1) 0 1) 1 3 k38765 k39247 (by decide +kernel)
theorem k39251 : Valid (split (split (split (split (split (split (split (split (split (split (split (root ![1,3,2,4,0] 0) 5 1) 4 1) 3 0) 2 0) 4 0) 5 0) 0 1) 3 1) 5 1) 2 1) 4 1) := glue (split (split (split (split (split (split (split (split (split (split (split (root ![1,3,2,4,0] 0) 5 1) 4 1) 3 0) 2 0) 4 0) 5 0) 0 1) 3 1) 5 1) 2 1) 4 1) 0 1 k39248 k39250 (by decide +kernel)
theorem k39252 : Valid (split (split (split (split (split (split (split (split (split (split (root ![1,3,2,4,0] 0) 5 1) 4 1) 3 0) 2 0) 4 0) 5 0) 0 1) 3 1) 5 1) 2 1) := glue (split (split (split (split (split (split (split (split (split (split (root ![1,3,2,4,0] 0) 5 1) 4 1) 3 0) 2 0) 4 0) 5 0) 0 1) 3 1) 5 1) 2 1) 1 4 k38763 k39251 (by decide +kernel)
theorem k39253 : Valid (split (split (split (split (split (split (split (split (split (root ![1,3,2,4,0] 0) 5 1) 4 1) 3 0) 2 0) 4 0) 5 0) 0 1) 3 1) 5 1) := glue (split (split (split (split (split (split (split (split (split (root ![1,3,2,4,0] 0) 5 1) 4 1) 3 0) 2 0) 4 0) 5 0) 0 1) 3 1) 5 1) 1 2 k38761 k39252 (by decide +kernel)
theorem k39254 : Valid (split (split (split (split (split (split (split (split (root ![1,3,2,4,0] 0) 5 1) 4 1) 3 0) 2 0) 4 0) 5 0) 0 1) 3 1) := glue (split (split (split (split (split (split (split (split (root ![1,3,2,4,0] 0) 5 1) 4 1) 3 0) 2 0) 4 0) 5 0) 0 1) 3 1) 1 5 k38759 k39253 (by decide +kernel)
theorem k39255 : Valid (split (split (split (split (split (split (split (root ![1,3,2,4,0] 0) 5 1) 4 1) 3 0) 2 0) 4 0) 5 0) 0 1) := glue (split (split (split (split (split (split (split (root ![1,3,2,4,0] 0) 5 1) 4 1) 3 0) 2 0) 4 0) 5 0) 0 1) 1 3 k38757 k39254 (by decide +kernel)
theorem k39258 : Valid (split (split (split (split (split (split (root ![1,3,2,4,0] 0) 5 1) 4 1) 3 0) 2 0) 4 0) 5 0) := glue (split (split (split (split (split (split (root ![1,3,2,4,0] 0) 5 1) 4 1) 3 0) 2 0) 4 0) 5 0) 0 1 k39255 k39257 (by decide +kernel)
theorem k39259 : Valid (split (split (split (split (split (root ![1,3,2,4,0] 0) 5 1) 4 1) 3 0) 2 0) 4 0) := glue (split (split (split (split (split (root ![1,3,2,4,0] 0) 5 1) 4 1) 3 0) 2 0) 4 0) 0 5 k38755 k39258 (by decide +kernel)
theorem k39260 : Valid (split (split (split (split (root ![1,3,2,4,0] 0) 5 1) 4 1) 3 0) 2 0) := glue (split (split (split (split (root ![1,3,2,4,0] 0) 5 1) 4 1) 3 0) 2 0) 0 4 k38696 k39259 (by decide +kernel)
theorem k39261 : Valid (split (split (split (root ![1,3,2,4,0] 0) 5 1) 4 1) 3 0) := glue (split (split (split (root ![1,3,2,4,0] 0) 5 1) 4 1) 3 0) 0 2 k38565 k39260 (by decide +kernel)
theorem k39262 : Valid (split (split (root ![1,3,2,4,0] 0) 5 1) 4 1) := glue (split (split (root ![1,3,2,4,0] 0) 5 1) 4 1) 0 3 k38272 k39261 (by decide +kernel)
theorem k39263 : Valid (split (root ![1,3,2,4,0] 0) 5 1) := glue (split (root ![1,3,2,4,0] 0) 5 1) 1 4 k37976 k39262 (by decide +kernel)
theorem k39264 : Valid (root ![1,3,2,4,0] 0) := glue (root ![1,3,2,4,0] 0) 1 5 k37974 k39263 (by decide +kernel)
theorem k40093 : Valid (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (root ![1,4,2,3,0] 0) 5 1) 4 1) 3 0) 2 0) 4 0) 5 0) 0 1) 3 1) 5 1) 2 1) 4 1) 0 1) 3 1) 5 1) 2 1) 4 1) 1 0) 3 0) 2 0) 4 0) := glue (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (root ![1,4,2,3,0] 0) 5 1) 4 1) 3 0) 2 0) 4 0) 5 0) 0 1) 3 1) 5 1) 2 1) 4 1) 0 1) 3 1) 5 1) 2 1) 4 1) 1 0) 3 0) 2 0) 4 0) 0 5 k39886 k40092 (by decide +kernel)
theorem k40094 : Valid (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (root ![1,4,2,3,0] 0) 5 1) 4 1) 3 0) 2 0) 4 0) 5 0) 0 1) 3 1) 5 1) 2 1) 4 1) 0 1) 3 1) 5 1) 2 1) 4 1) 1 0) 3 0) 2 0) := glue (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (root ![1,4,2,3,0] 0) 5 1) 4 1) 3 0) 2 0) 4 0) 5 0) 0 1) 3 1) 5 1) 2 1) 4 1) 0 1) 3 1) 5 1) 2 1) 4 1) 1 0) 3 0) 2 0) 0 4 k39860 k40093 (by decide +kernel)
theorem k40095 : Valid (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (root ![1,4,2,3,0] 0) 5 1) 4 1) 3 0) 2 0) 4 0) 5 0) 0 1) 3 1) 5 1) 2 1) 4 1) 0 1) 3 1) 5 1) 2 1) 4 1) 1 0) 3 0) := glue (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (root ![1,4,2,3,0] 0) 5 1) 4 1) 3 0) 2 0) 4 0) 5 0) 0 1) 3 1) 5 1) 2 1) 4 1) 0 1) 3 1) 5 1) 2 1) 4 1) 1 0) 3 0) 0 2 k39858 k40094 (by decide +kernel)
theorem k40096 : Valid (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (root ![1,4,2,3,0] 0) 5 1) 4 1) 3 0) 2 0) 4 0) 5 0) 0 1) 3 1) 5 1) 2 1) 4 1) 0 1) 3 1) 5 1) 2 1) 4 1) 1 0) := glue (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (root ![1,4,2,3,0] 0) 5 1) 4 1) 3 0) 2 0) 4 0) 5 0) 0 1) 3 1) 5 1) 2 1) 4 1) 0 1) 3 1) 5 1) 2 1) 4 1) 1 0) 0 3 k39856 k40095 (by decide +kernel)
theorem k40097 : Valid (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (root ![1,4,2,3,0] 0) 5 1) 4 1) 3 0) 2 0) 4 0) 5 0) 0 1) 3 1) 5 1) 2 1) 4 1) 0 1) 3 1) 5 1) 2 1) 4 1) := glue (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (root ![1,4,2,3,0] 0) 5 1) 4 1) 3 0) 2 0) 4 0) 5 0) 0 1) 3 1) 5 1) 2 1) 4 1) 0 1) 3 1) 5 1) 2 1) 4 1) 0 1 k39854 k40096 (by decide +kernel)
theorem k40098 : Valid (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (root ![1,4,2,3,0] 0) 5 1) 4 1) 3 0) 2 0) 4 0) 5 0) 0 1) 3 1) 5 1) 2 1) 4 1) 0 1) 3 1) 5 1) 2 1) := glue (split (split (split (split (split (split (split (split (split (split (split (split (split (split (split (root ![1,4,2,3,0] 0) 5 1) 4 1) 3 0) 2 0) 4 0) 5 0) 0 1) 3 1) 5 1) 2 1) 4 1) 0 1) 3 1) 5 1) 2 1) 1 4 k39840 k40097 (by decide +kernel)
theorem k40099 : Valid (split (split (split (split (split (split (split (split (split (split (split (split (split (split (root ![1,4,2,3,0] 0) 5 1) 4 1) 3 0) 2 0) 4 0) 5 0) 0 1) 3 1) 5 1) 2 1) 4 1) 0 1) 3 1) 5 1) := glue (split (split (split (split (split (split (split (split (split (split (split (split (split (split (root ![1,4,2,3,0] 0) 5 1) 4 1) 3 0) 2 0) 4 0) 5 0) 0 1) 3 1) 5 1) 2 1) 4 1) 0 1) 3 1) 5 1) 1 2 k39832 k40098 (by decide +kernel)
theorem k40100 : Valid (split (split (split (split (split (split (split (split (split (split (split (split (split (root ![1,4,2,3,0] 0) 5 1) 4 1) 3 0) 2 0) 4 0) 5 0) 0 1) 3 1) 5 1) 2 1) 4 1) 0 1) 3 1) := glue (split (split (split (split (split (split (split (split (split (split (split (split (split (root ![1,4,2,3,0] 0) 5 1) 4 1) 3 0) 2 0) 4 0) 5 0) 0 1) 3 1) 5 1) 2 1) 4 1) 0 1) 3 1) 1 5 k39824 k40099 (by decide +kernel)
theorem k40101 : Valid (split (split (split (split (split (split (split (split (split (split (split (split (root ![1,4,2,3,0] 0) 5 1) 4 1) 3 0) 2 0) 4 0) 5 0) 0 1) 3 1) 5 1) 2 1) 4 1) 0 1) := glue (split (split (split (split (split (split (split (split (split (split (split (split (root ![1,4,2,3,0] 0) 5 1) 4 1) 3 0) 2 0) 4 0) 5 0) 0 1) 3 1) 5 1) 2 1) 4 1) 0 1) 1 3 k39822 k40100 (by decide +kernel)
theorem k40104 : Valid (split (split (split (split (split (split (split (split (split (split (split (root ![1,4,2,3,0] 0) 5 1) 4 1) 3 0) 2 0) 4 0) 5 0) 0 1) 3 1) 5 1) 2 1) 4 1) := glue (split (split (split (split (split (split (split (split (split (split (split (root ![1,4,2,3,0] 0) 5 1) 4 1) 3 0) 2 0) 4 0) 5 0) 0 1) 3 1) 5 1) 2 1) 4 1) 0 1 k40101 k40103 (by decide +kernel)
theorem k40105 : Valid (split (split (split (split (split (split (split (split (split (split (root ![1,4,2,3,0] 0) 5 1) 4 1) 3 0) 2 0) 4 0) 5 0) 0 1) 3 1) 5 1) 2 1) := glue (split (split (split (split (split (split (split (split (split (split (root ![1,4,2,3,0] 0) 5 1) 4 1) 3 0) 2 0) 4 0) 5 0) 0 1) 3 1) 5 1) 2 1) 1 4 k39820 k40104 (by decide +kernel)
theorem k40106 : Valid (split (split (split (split (split (split (split (split (split (root ![1,4,2,3,0] 0) 5 1) 4 1) 3 0) 2 0) 4 0) 5 0) 0 1) 3 1) 5 1) := glue (split (split (split (split (split (split (split (split (split (root ![1,4,2,3,0] 0) 5 1) 4 1) 3 0) 2 0) 4 0) 5 0) 0 1) 3 1) 5 1) 1 2 k39818 k40105 (by decide +kernel)
theorem k40107 : Valid (split (split (split (split (split (split (split (split (root ![1,4,2,3,0] 0) 5 1) 4 1) 3 0) 2 0) 4 0) 5 0) 0 1) 3 1) := glue (split (split (split (split (split (split (split (split (root ![1,4,2,3,0] 0) 5 1) 4 1) 3 0) 2 0) 4 0) 5 0) 0 1) 3 1) 1 5 k39816 k40106 (by decide +kernel)
theorem k40108 : Valid (split (split (split (split (split (split (split (root ![1,4,2,3,0] 0) 5 1) 4 1) 3 0) 2 0) 4 0) 5 0) 0 1) := glue (split (split (split (split (split (split (split (root ![1,4,2,3,0] 0) 5 1) 4 1) 3 0) 2 0) 4 0) 5 0) 0 1) 1 3 k39814 k40107 (by decide +kernel)
theorem k40111 : Valid (split (split (split (split (split (split (root ![1,4,2,3,0] 0) 5 1) 4 1) 3 0) 2 0) 4 0) 5 0) := glue (split (split (split (split (split (split (root ![1,4,2,3,0] 0) 5 1) 4 1) 3 0) 2 0) 4 0) 5 0) 0 1 k40108 k40110 (by decide +kernel)
theorem k40112 : Valid (split (split (split (split (split (root ![1,4,2,3,0] 0) 5 1) 4 1) 3 0) 2 0) 4 0) := glue (split (split (split (split (split (root ![1,4,2,3,0] 0) 5 1) 4 1) 3 0) 2 0) 4 0) 0 5 k39812 k40111 (by decide +kernel)
theorem k40113 : Valid (split (split (split (split (root ![1,4,2,3,0] 0) 5 1) 4 1) 3 0) 2 0) := glue (split (split (split (split (root ![1,4,2,3,0] 0) 5 1) 4 1) 3 0) 2 0) 0 4 k39753 k40112 (by decide +kernel)
theorem k40114 : Valid (split (split (split (root ![1,4,2,3,0] 0) 5 1) 4 1) 3 0) := glue (split (split (split (root ![1,4,2,3,0] 0) 5 1) 4 1) 3 0) 0 2 k39664 k40113 (by decide +kernel)
theorem k40115 : Valid (split (split (root ![1,4,2,3,0] 0) 5 1) 4 1) := glue (split (split (root ![1,4,2,3,0] 0) 5 1) 4 1) 0 3 k39518 k40114 (by decide +kernel)
theorem k40116 : Valid (split (root ![1,4,2,3,0] 0) 5 1) := glue (split (root ![1,4,2,3,0] 0) 5 1) 1 4 k39384 k40115 (by decide +kernel)
theorem k40117 : Valid (root ![1,4,2,3,0] 0) := glue (root ![1,4,2,3,0] 0) 1 5 k39382 k40116 (by decide +kernel)
theorem k40848 : Valid (split (split (split (split (split (split (root ![1,3,4,2,0] 0) 1 5) 2 5) 0 5) 3 5) 4 0) 5 1) := glue (split (split (split (split (split (split (root ![1,3,4,2,0] 0) 1 5) 2 5) 0 5) 3 5) 4 0) 5 1) 0 3 k40725 k40847 (by decide +kernel)
theorem k40849 : Valid (split (split (split (split (split (root ![1,3,4,2,0] 0) 1 5) 2 5) 0 5) 3 5) 4 0) := glue (split (split (split (split (split (root ![1,3,4,2,0] 0) 1 5) 2 5) 0 5) 3 5) 4 0) 1 5 k40600 k40848 (by decide +kernel)
theorem k40850 : Valid (split (split (split (split (root ![1,3,4,2,0] 0) 1 5) 2 5) 0 5) 3 5) := glue (split (split (split (split (root ![1,3,4,2,0] 0) 1 5) 2 5) 0 5) 3 5) 0 4 k40376 k40849 (by decide +kernel)
theorem k40874 : Valid (split (split (split (root ![1,3,4,2,0] 0) 1 5) 2 5) 0 5) := glue (split (split (split (root ![1,3,4,2,0] 0) 1 5) 2 5) 0 5) 3 5 k40850 k40873 (by decide +kernel)
theorem k40901 : Valid (split (split (root ![1,3,4,2,0] 0) 1 5) 2 5) := glue (split (split (root ![1,3,4,2,0] 0) 1 5) 2 5) 0 5 k40874 k40900 (by decide +kernel)
theorem k40904 : Valid (split (root ![1,3,4,2,0] 0) 1 5) := glue (split (root ![1,3,4,2,0] 0) 1 5) 2 5 k40901 k40903 (by decide +kernel)
theorem k41574 : Valid (split (split (split (split (split (root ![1,3,4,2,0] 0) 5 1) 4 1) 3 0) 2 0) 3 1) := glue (split (split (split (split (split (root ![1,3,4,2,0] 0) 5 1) 4 1) 3 0) 2 0) 3 1) 0 4 k41361 k41573 (by decide +kernel)
theorem k41575 : Valid (split (split (split (split (root ![1,3,4,2,0] 0) 5 1) 4 1) 3 0) 2 0) := glue (split (split (split (split (root ![1,3,4,2,0] 0) 5 1) 4 1) 3 0) 2 0) 1 3 k41284 k41574 (by decide +kernel)
theorem k41576 : Valid (split (split (split (root ![1,3,4,2,0] 0) 5 1) 4 1) 3 0) := glue (split (split (split (root ![1,3,4,2,0] 0) 5 1) 4 1) 3 0) 0 2 k41282 k41575 (by decide +kernel)
theorem k41577 : Valid (split (split (root ![1,3,4,2,0] 0) 5 1) 4 1) := glue (split (split (root ![1,3,4,2,0] 0) 5 1) 4 1) 0 3 k41097 k41576 (by decide +kernel)
theorem k41578 : Valid (split (root ![1,3,4,2,0] 0) 5 1) := glue (split (root ![1,3,4,2,0] 0) 5 1) 1 4 k40906 k41577 (by decide +kernel)
theorem k41579 : Valid (root ![1,3,4,2,0] 0) := glue (root ![1,3,4,2,0] 0) 1 5 k40904 k41578 (by decide +kernel)
theorem k41857 : Valid (split (split (split (root ![1,3,4,2,0] 1) 2 5) 0 5) 1 5) := glue (split (split (split (root ![1,3,4,2,0] 1) 2 5) 0 5) 1 5) 3 5 k41806 k41856 (by decide +kernel)
theorem k41872 : Valid (split (split (root ![1,3,4,2,0] 1) 2 5) 0 5) := glue (split (split (root ![1,3,4,2,0] 1) 2 5) 0 5) 1 5 k41857 k41871 (by decide +kernel)
theorem k41884 : Valid (split (root ![1,3,4,2,0] 1) 2 5) := glue (split (root ![1,3,4,2,0] 1) 2 5) 0 5 k41872 k41883 (by decide +kernel)
theorem k41893 : Valid (root ![1,3,4,2,0] 1) := glue (root ![1,3,4,2,0] 1) 2 5 k41884 k41892 (by decide +kernel)
theorem k42708 : Valid (split (split (split (split (split (split (root ![1,4,3,2,0] 0) 5 1) 4 1) 3 0) 2 0) 3 1) 4 0) := glue (split (split (split (split (split (split (root ![1,4,3,2,0] 0) 5 1) 4 1) 3 0) 2 0) 3 1) 4 0) 0 5 k42492 k42707 (by decide +kernel)
theorem k42709 : Valid (split (split (split (split (split (root ![1,4,3,2,0] 0) 5 1) 4 1) 3 0) 2 0) 3 1) := glue (split (split (split (split (split (root ![1,4,3,2,0] 0) 5 1) 4 1) 3 0) 2 0) 3 1) 0 4 k42412 k42708 (by decide +kernel)
theorem k42710 : Valid (split (split (split (split (root ![1,4,3,2,0] 0) 5 1) 4 1) 3 0) 2 0) := glue (split (split (split (split (root ![1,4,3,2,0] 0) 5 1) 4 1) 3 0) 2 0) 1 3 k42329 k42709 (by decide +kernel)
theorem k42711 : Valid (split (split (split (root ![1,4,3,2,0] 0) 5 1) 4 1) 3 0) := glue (split (split (split (root ![1,4,3,2,0] 0) 5 1) 4 1) 3 0) 0 2 k42327 k42710 (by decide +kernel)
theorem k42712 : Valid (split (split (root ![1,4,3,2,0] 0) 5 1) 4 1) := glue (split (split (root ![1,4,3,2,0] 0) 5 1) 4 1) 0 3 k42247 k42711 (by decide +kernel)
theorem k42713 : Valid (split (root ![1,4,3,2,0] 0) 5 1) := glue (split (root ![1,4,3,2,0] 0) 5 1) 1 4 k42179 k42712 (by decide +kernel)
theorem k42714 : Valid (root ![1,4,3,2,0] 0) := glue (root ![1,4,3,2,0] 0) 1 5 k42177 k42713 (by decide +kernel)
end Tetra.Far.Fast
namespace Tetra.Far
open Fast
set_option maxHeartbeats 10000000
set_option maxRecDepth 8192
theorem roots_valid : ∀ s ∈ roots, Valid s :=
  by
  have H0 := nilRoot
  have H1 := consRoot k42905 H0
  have H2 := consRoot k42894 H1
  have H3 := consRoot k42877 H2
  have H4 := consRoot k42776 H3
  have H5 := consRoot k42714 H4
  have H6 := consRoot k42052 H5
  have H7 := consRoot k42041 H6
  have H8 := consRoot k42024 H7
  have H9 := consRoot k41893 H8
  have H10 := consRoot k41579 H9
  have H11 := consRoot k40176 H10
  have H12 := consRoot k40165 H11
  have H13 := consRoot k40148 H12
  have H14 := consRoot k40134 H13
  have H15 := consRoot k40117 H14
  have H16 := consRoot k39332 H15
  have H17 := consRoot k39321 H16
  have H18 := consRoot k39304 H17
  have H19 := consRoot k39290 H18
  have H20 := consRoot k39264 H19
  have H21 := consRoot k37897 H20
  have H22 := consRoot k37886 H21
  have H23 := consRoot k37869 H22
  have H24 := consRoot k36046 H23
  have H25 := consRoot k35306 H24
  have H26 := consRoot k31539 H25
  have H27 := consRoot k31528 H26
  have H28 := consRoot k31511 H27
  have H29 := consRoot k30081 H28
  have H30 := consRoot k29848 H29
  have H31 := consRoot k25778 H30
  have H32 := consRoot k25767 H31
  have H33 := consRoot k25750 H32
  have H34 := consRoot k25661 H33
  have H35 := consRoot k25623 H34
  have H36 := consRoot k25519 H35
  have H37 := consRoot k25508 H36
  have H38 := consRoot k25491 H37
  have H39 := consRoot k25363 H38
  have H40 := consRoot k25073 H39
  have H41 := consRoot k24201 H40
  have H42 := consRoot k24190 H41
  have H43 := consRoot k24173 H42
  have H44 := consRoot k24159 H43
  have H45 := consRoot k24142 H44
  have H46 := consRoot k23951 H45
  have H47 := consRoot k23940 H46
  have H48 := consRoot k23923 H47
  have H49 := consRoot k23909 H48
  have H50 := consRoot k23883 H49
  have H51 := consRoot k23647 H50
  have H52 := consRoot k23636 H51
  have H53 := consRoot k23619 H52
  have H54 := consRoot k21679 H53
  have H55 := consRoot k20885 H54
  have H56 := consRoot k17853 H55
  have H57 := consRoot k17842 H56
  have H58 := consRoot k17825 H57
  have H59 := consRoot k16677 H58
  have H60 := consRoot k16483 H59
  have H61 := consRoot k16223 H60
  have H62 := consRoot k16212 H61
  have H63 := consRoot k16195 H62
  have H64 := consRoot k16091 H63
  have H65 := consRoot k15765 H64
  have H66 := consRoot k15532 H65
  have H67 := consRoot k15521 H66
  have H68 := consRoot k15504 H67
  have H69 := consRoot k15385 H68
  have H70 := consRoot k14984 H69
  have H71 := consRoot k13086 H70
  have H72 := consRoot k13075 H71
  have H73 := consRoot k13055 H72
  have H74 := consRoot k13035 H73
  have H75 := consRoot k12928 H74
  have H76 := consRoot k12836 H75
  have H77 := consRoot k12819 H76
  have H78 := consRoot k12370 H77
  have H79 := consRoot k12179 H78
  have H80 := consRoot k11949 H79
  have H81 := consRoot k11812 H80
  have H82 := consRoot k11801 H81
  have H83 := consRoot k11781 H82
  have H84 := consRoot k11755 H83
  have H85 := consRoot k11633 H84
  have H86 := consRoot k11226 H85
  have H87 := consRoot k11209 H86
  have H88 := consRoot k10754 H87
  have H89 := consRoot k10515 H88
  have H90 := consRoot k10282 H89
  have H91 := consRoot k10142 H90
  have H92 := consRoot k10131 H91
  have H93 := consRoot k10114 H92
  have H94 := consRoot k10100 H93
  have H95 := consRoot k10086 H94
  have H96 := consRoot k9904 H95
  have H97 := consRoot k9893 H96
  have H98 := consRoot k9876 H97
  have H99 := consRoot k9862 H98
  have H100 := consRoot k9851 H99
  have H101 := consRoot k9639 H100
  have H102 := consRoot k9628 H101
  have H103 := consRoot k9611 H102
  have H104 := consRoot k9597 H103
  have H105 := consRoot k9577 H104
  have H106 := consRoot k9509 H105
  have H107 := consRoot k9492 H106
  have H108 := consRoot k8878 H107
  have H109 := consRoot k8615 H108
  have H110 := consRoot k8493 H109
  have H111 := consRoot k8401 H110
  have H112 := consRoot k8390 H111
  have H113 := consRoot k8373 H112
  have H114 := consRoot k8359 H113
  have H115 := consRoot k8348 H114
  have H116 := consRoot k8196 H115
  have H117 := consRoot k8179 H116
  have H118 := consRoot k7553 H117
  have H119 := consRoot k7203 H118
  have H120 := consRoot k7048 H119
  have H121 := consRoot k6866 H120
  have H122 := consRoot k6855 H121
  have H123 := consRoot k6838 H122
  have H124 := consRoot k5381 H123
  have H125 := consRoot k5142 H124
  have H126 := consRoot k4519 H125
  have H127 := consRoot k4508 H126
  have H128 := consRoot k4491 H127
  have H129 := consRoot k3163 H128
  have H130 := consRoot k3005 H129
  have H131 := consRoot k2895 H130
  have H132 := consRoot k2884 H131
  have H133 := consRoot k2867 H132
  have H134 := consRoot k2841 H133
  have H135 := consRoot k2809 H134
  have H136 := consRoot k2666 H135
  have H137 := consRoot k2649 H136
  have H138 := consRoot k2059 H137
  have H139 := consRoot k1709 H138
  have H140 := consRoot k1551 H139
  have H141 := consRoot k1480 H140
  have H142 := consRoot k1469 H141
  have H143 := consRoot k1452 H142
  have H144 := consRoot k1426 H143
  have H145 := consRoot k1388 H144
  have H146 := consRoot k1335 H145
  have H147 := consRoot k1318 H146
  have H148 := consRoot k704 H147
  have H149 := consRoot k360 H148
  have H150 := consRoot k178 H149
  exact H150
#print axioms roots_valid
end Tetra.Far
