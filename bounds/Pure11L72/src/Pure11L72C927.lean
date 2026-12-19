import CertHelpers
import Pure11L72C0
import Pure11L72C1
import Pure11L72C13
import Pure11L72C14
import Pure11L72C47
import Pure11L72C64
import Pure11L72C65
import Pure11L72C74
import Pure11L72C75
import Pure11L72C76
import Pure11L72C77
import Pure11L72C78
import Pure11L72C79
import Pure11L72C80
import Pure11L72C83
import Pure11L72C92
import Pure11L72C93
import Pure11L72C94
import Pure11L72C95
import Pure11L72C96
import Pure11L72C97
import Pure11L72C98
import Pure11L72C99
import Pure11L72C105
import Pure11L72C106
import Pure11L72C107
import Pure11L72C110
import Pure11L72C111
import Pure11L72C112
import Pure11L72C113
import Pure11L72C114
import Pure11L72C115
import Pure11L72C116
import Pure11L72C117
import Pure11L72C126
import Pure11L72C127
import Pure11L72C128
import Pure11L72C129
import Pure11L72C130
import Pure11L72C131
import Pure11L72C132
import Pure11L72C133
import Pure11L72C151
import Pure11L72C152
import Pure11L72C153
import Pure11L72C157
import Pure11L72C158
import Pure11L72C159
import Pure11L72C160
import Pure11L72C161
import Pure11L72C162
import Pure11L72C163
import Pure11L72C164
import Pure11L72C165
import Pure11L72C166
import Pure11L72C167
import Pure11L72C168
import Pure11L72C169
import Pure11L72C170
import Pure11L72C171
import Pure11L72C176
import Pure11L72C177
import Pure11L72C178
import Pure11L72C179
import Pure11L72C183
import Pure11L72C184
import Pure11L72C185
import Pure11L72C186
import Pure11L72C187
import Pure11L72C189
import Pure11L72C190
import Pure11L72C191
import Pure11L72C192
import Pure11L72C195
import Pure11L72C196
import Pure11L72C197
import Pure11L72C198
import Pure11L72C200
import Pure11L72C201
import Pure11L72C202
import Pure11L72C203
import Pure11L72C204
import Pure11L72C205
import Pure11L72C213
import Pure11L72C214
import Pure11L72C215
import Pure11L72C216
import Pure11L72C217
import Pure11L72C218
import Pure11L72C219
import Pure11L72C220
import Pure11L72C221
import Pure11L72C222
import Pure11L72C223
import Pure11L72C224
import Pure11L72C225
import Pure11L72C226
import Pure11L72C227
import Pure11L72C228
import Pure11L72C229
import Pure11L72C230
import Pure11L72C231
import Pure11L72C232
import Pure11L72C233
import Pure11L72C261
import Pure11L72C262
import Pure11L72C263
import Pure11L72C264
import Pure11L72C275
import Pure11L72C276
import Pure11L72C277
import Pure11L72C278
import Pure11L72C279
import Pure11L72C280
import Pure11L72C290
import Pure11L72C291
import Pure11L72C292
import Pure11L72C293
import Pure11L72C294
import Pure11L72C295
import Pure11L72C305
import Pure11L72C306
import Pure11L72C307
import Pure11L72C308
import Pure11L72C309
import Pure11L72C319
import Pure11L72C320
import Pure11L72C321
import Pure11L72C322
import Pure11L72C323
import Pure11L72C337
import Pure11L72C338
import Pure11L72C339
import Pure11L72C355
import Pure11L72C356
import Pure11L72C357
import Pure11L72C373
import Pure11L72C374
import Pure11L72C375
import Pure11L72C774
import Pure11L72C775
import Pure11L72C776
import Pure11L72C777
import Pure11L72C925
import Pure11L72C926

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000

namespace Pure11L72
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge
open LeapsInBounds.Golomb
def t3797 : CertTree := (.branch false t12053 [(1,t12054),(2,t12055),(4,t12056),(5,t12057),(6,t12058),(7,t12059)])
theorem t3797_ok : checkTreeNode 11 72 6 [1,0,0,4,0,0,0,0,3,2] [] [] t3797 = true :=
  CertHelpers.branch_ok (by decide +kernel) t12053_ok
    (CertHelpers.gc_cons (by decide +kernel) t12054_ok (CertHelpers.gc_cons (by decide +kernel) t12055_ok (CertHelpers.gc_cons (by decide +kernel) t12056_ok (CertHelpers.gc_cons (by decide +kernel) t12057_ok (CertHelpers.gc_cons (by decide +kernel) t12058_ok (CertHelpers.gc_cons (by decide +kernel) t12059_ok CertHelpers.gc_nil))))))
def t789 : CertTree := (.advance 8 10 t3529)
theorem t789_ok : checkTreeNode 11 72 5 [1,0,0,0,0,0,0,4,2,3] [] [] t789 = true :=
  CertHelpers.adv_ok (by decide +kernel) t3529_ok
def t382 : CertTree := (.branch false t1967 [(0,t1968),(1,t1969),(2,t1970),(3,t1971),(5,t1972),(6,t1973),(7,t1974)])
theorem t382_ok : checkTreeNode 11 72 4 [0,0,0,0,1,0,0,0,3,2] [] [] t382 = true :=
  CertHelpers.branch_ok (by decide +kernel) t1967_ok
    (CertHelpers.gc_cons (by decide +kernel) t1968_ok (CertHelpers.gc_cons (by decide +kernel) t1969_ok (CertHelpers.gc_cons (by decide +kernel) t1970_ok (CertHelpers.gc_cons (by decide +kernel) t1971_ok (CertHelpers.gc_cons (by decide +kernel) t1972_ok (CertHelpers.gc_cons (by decide +kernel) t1973_ok (CertHelpers.gc_cons (by decide +kernel) t1974_ok CertHelpers.gc_nil)))))))
def t373 : CertTree := (.branch false t1917 [(0,t1918),(1,t1919),(2,t1920),(3,t1921),(5,t1922),(6,t1923),(7,t1924)])
theorem t373_ok : checkTreeNode 11 72 4 [0,0,0,0,1,0,0,0,2,3] [] [] t373 = true :=
  CertHelpers.branch_ok (by decide +kernel) t1917_ok
    (CertHelpers.gc_cons (by decide +kernel) t1918_ok (CertHelpers.gc_cons (by decide +kernel) t1919_ok (CertHelpers.gc_cons (by decide +kernel) t1920_ok (CertHelpers.gc_cons (by decide +kernel) t1921_ok (CertHelpers.gc_cons (by decide +kernel) t1922_ok (CertHelpers.gc_cons (by decide +kernel) t1923_ok (CertHelpers.gc_cons (by decide +kernel) t1924_ok CertHelpers.gc_nil)))))))
def t330 : CertTree := (.branch false t1733 [(2,t1734),(3,t1735),(5,t1736),(6,t1737),(7,t1738),(8,t1739),(9,t1740)])
theorem t330_ok : checkTreeNode 11 72 4 [3,2,0,0,1,0,0,0,0,0] [] [] t330 = true :=
  CertHelpers.branch_ok (by decide +kernel) t1733_ok
    (CertHelpers.gc_cons (by decide +kernel) t1734_ok (CertHelpers.gc_cons (by decide +kernel) t1735_ok (CertHelpers.gc_cons (by decide +kernel) t1736_ok (CertHelpers.gc_cons (by decide +kernel) t1737_ok (CertHelpers.gc_cons (by decide +kernel) t1738_ok (CertHelpers.gc_cons (by decide +kernel) t1739_ok (CertHelpers.gc_cons (by decide +kernel) t1740_ok CertHelpers.gc_nil)))))))
def t321 : CertTree := (.branch false t1683 [(2,t1684),(3,t1685),(5,t1686),(6,t1687),(7,t1688),(8,t1689),(9,t1690)])
theorem t321_ok : checkTreeNode 11 72 4 [2,3,0,0,1,0,0,0,0,0] [] [] t321 = true :=
  CertHelpers.branch_ok (by decide +kernel) t1683_ok
    (CertHelpers.gc_cons (by decide +kernel) t1684_ok (CertHelpers.gc_cons (by decide +kernel) t1685_ok (CertHelpers.gc_cons (by decide +kernel) t1686_ok (CertHelpers.gc_cons (by decide +kernel) t1687_ok (CertHelpers.gc_cons (by decide +kernel) t1688_ok (CertHelpers.gc_cons (by decide +kernel) t1689_ok (CertHelpers.gc_cons (by decide +kernel) t1690_ok CertHelpers.gc_nil)))))))
def t319 : CertTree := (.branch false t1675 [(0,t1676),(1,t1677),(2,t1678),(4,t1679),(5,t1680),(6,t1681),(7,t1682)])
theorem t319_ok : checkTreeNode 11 72 4 [0,0,0,1,0,0,0,0,3,2] [] [] t319 = true :=
  CertHelpers.branch_ok (by decide +kernel) t1675_ok
    (CertHelpers.gc_cons (by decide +kernel) t1676_ok (CertHelpers.gc_cons (by decide +kernel) t1677_ok (CertHelpers.gc_cons (by decide +kernel) t1678_ok (CertHelpers.gc_cons (by decide +kernel) t1679_ok (CertHelpers.gc_cons (by decide +kernel) t1680_ok (CertHelpers.gc_cons (by decide +kernel) t1681_ok (CertHelpers.gc_cons (by decide +kernel) t1682_ok CertHelpers.gc_nil)))))))
def t312 : CertTree := (.branch false t1634 [(1,t1635),(2,t1636),(4,t1637),(5,t1638),(6,t1639),(7,t1640),(8,t1641)])
theorem t312_ok : checkTreeNode 11 72 4 [3,0,0,1,0,0,0,0,0,2] [] [] t312 = true :=
  CertHelpers.branch_ok (by decide +kernel) t1634_ok
    (CertHelpers.gc_cons (by decide +kernel) t1635_ok (CertHelpers.gc_cons (by decide +kernel) t1636_ok (CertHelpers.gc_cons (by decide +kernel) t1637_ok (CertHelpers.gc_cons (by decide +kernel) t1638_ok (CertHelpers.gc_cons (by decide +kernel) t1639_ok (CertHelpers.gc_cons (by decide +kernel) t1640_ok (CertHelpers.gc_cons (by decide +kernel) t1641_ok CertHelpers.gc_nil)))))))
def t310 : CertTree := (.branch false t1626 [(0,t1627),(1,t1628),(2,t1629),(4,t1630),(5,t1631),(6,t1632),(7,t1633)])
theorem t310_ok : checkTreeNode 11 72 4 [0,0,0,1,0,0,0,0,2,3] [] [] t310 = true :=
  CertHelpers.branch_ok (by decide +kernel) t1626_ok
    (CertHelpers.gc_cons (by decide +kernel) t1627_ok (CertHelpers.gc_cons (by decide +kernel) t1628_ok (CertHelpers.gc_cons (by decide +kernel) t1629_ok (CertHelpers.gc_cons (by decide +kernel) t1630_ok (CertHelpers.gc_cons (by decide +kernel) t1631_ok (CertHelpers.gc_cons (by decide +kernel) t1632_ok (CertHelpers.gc_cons (by decide +kernel) t1633_ok CertHelpers.gc_nil)))))))
def t267 : CertTree := (.branch false t1458 [(2,t1459),(4,t1460),(5,t1461),(6,t1462),(7,t1463),(8,t1464),(9,t1465)])
theorem t267_ok : checkTreeNode 11 72 4 [3,2,0,1,0,0,0,0,0,0] [] [] t267 = true :=
  CertHelpers.branch_ok (by decide +kernel) t1458_ok
    (CertHelpers.gc_cons (by decide +kernel) t1459_ok (CertHelpers.gc_cons (by decide +kernel) t1460_ok (CertHelpers.gc_cons (by decide +kernel) t1461_ok (CertHelpers.gc_cons (by decide +kernel) t1462_ok (CertHelpers.gc_cons (by decide +kernel) t1463_ok (CertHelpers.gc_cons (by decide +kernel) t1464_ok (CertHelpers.gc_cons (by decide +kernel) t1465_ok CertHelpers.gc_nil)))))))
def t265 : CertTree := (.branch false t1450 [(1,t1451),(2,t1452),(4,t1453),(5,t1454),(6,t1455),(7,t1456),(8,t1457)])
theorem t265_ok : checkTreeNode 11 72 4 [2,0,0,1,0,0,0,0,0,3] [] [] t265 = true :=
  CertHelpers.branch_ok (by decide +kernel) t1450_ok
    (CertHelpers.gc_cons (by decide +kernel) t1451_ok (CertHelpers.gc_cons (by decide +kernel) t1452_ok (CertHelpers.gc_cons (by decide +kernel) t1453_ok (CertHelpers.gc_cons (by decide +kernel) t1454_ok (CertHelpers.gc_cons (by decide +kernel) t1455_ok (CertHelpers.gc_cons (by decide +kernel) t1456_ok (CertHelpers.gc_cons (by decide +kernel) t1457_ok CertHelpers.gc_nil)))))))
def t258 : CertTree := (.branch false t1409 [(2,t1410),(4,t1411),(5,t1412),(6,t1413),(7,t1414),(8,t1415),(9,t1416)])
theorem t258_ok : checkTreeNode 11 72 4 [2,3,0,1,0,0,0,0,0,0] [] [] t258 = true :=
  CertHelpers.branch_ok (by decide +kernel) t1409_ok
    (CertHelpers.gc_cons (by decide +kernel) t1410_ok (CertHelpers.gc_cons (by decide +kernel) t1411_ok (CertHelpers.gc_cons (by decide +kernel) t1412_ok (CertHelpers.gc_cons (by decide +kernel) t1413_ok (CertHelpers.gc_cons (by decide +kernel) t1414_ok (CertHelpers.gc_cons (by decide +kernel) t1415_ok (CertHelpers.gc_cons (by decide +kernel) t1416_ok CertHelpers.gc_nil)))))))
def t256 : CertTree := (.branch false t1401 [(0,t1402),(1,t1403),(3,t1404),(4,t1405),(5,t1406),(6,t1407),(7,t1408)])
theorem t256_ok : checkTreeNode 11 72 4 [0,0,1,0,0,0,0,0,3,2] [] [] t256 = true :=
  CertHelpers.branch_ok (by decide +kernel) t1401_ok
    (CertHelpers.gc_cons (by decide +kernel) t1402_ok (CertHelpers.gc_cons (by decide +kernel) t1403_ok (CertHelpers.gc_cons (by decide +kernel) t1404_ok (CertHelpers.gc_cons (by decide +kernel) t1405_ok (CertHelpers.gc_cons (by decide +kernel) t1406_ok (CertHelpers.gc_cons (by decide +kernel) t1407_ok (CertHelpers.gc_cons (by decide +kernel) t1408_ok CertHelpers.gc_nil)))))))
def t247 : CertTree := (.branch false t1352 [(0,t1353),(1,t1354),(3,t1355),(4,t1356),(5,t1357),(6,t1358),(7,t1359)])
theorem t247_ok : checkTreeNode 11 72 4 [0,0,1,0,0,0,0,0,2,3] [] [] t247 = true :=
  CertHelpers.branch_ok (by decide +kernel) t1352_ok
    (CertHelpers.gc_cons (by decide +kernel) t1353_ok (CertHelpers.gc_cons (by decide +kernel) t1354_ok (CertHelpers.gc_cons (by decide +kernel) t1355_ok (CertHelpers.gc_cons (by decide +kernel) t1356_ok (CertHelpers.gc_cons (by decide +kernel) t1357_ok (CertHelpers.gc_cons (by decide +kernel) t1358_ok (CertHelpers.gc_cons (by decide +kernel) t1359_ok CertHelpers.gc_nil)))))))
def t193 : CertTree := (.branch false t1128 [(0,t1129),(2,t1130),(3,t1131),(4,t1132),(5,t1133),(6,t1134),(7,t1135)])
theorem t193_ok : checkTreeNode 11 72 4 [0,1,0,0,0,0,0,0,3,2] [] [] t193 = true :=
  CertHelpers.branch_ok (by decide +kernel) t1128_ok
    (CertHelpers.gc_cons (by decide +kernel) t1129_ok (CertHelpers.gc_cons (by decide +kernel) t1130_ok (CertHelpers.gc_cons (by decide +kernel) t1131_ok (CertHelpers.gc_cons (by decide +kernel) t1132_ok (CertHelpers.gc_cons (by decide +kernel) t1133_ok (CertHelpers.gc_cons (by decide +kernel) t1134_ok (CertHelpers.gc_cons (by decide +kernel) t1135_ok CertHelpers.gc_nil)))))))
def t192 : CertTree := (.branch false t1120 [(0,t1121),(2,t1122),(3,t1123),(4,t1124),(5,t1125),(6,t1126),(8,t1127)])
theorem t192_ok : checkTreeNode 11 72 4 [0,1,0,0,0,0,0,3,0,2] [] [] t192 = true :=
  CertHelpers.branch_ok (by decide +kernel) t1120_ok
    (CertHelpers.gc_cons (by decide +kernel) t1121_ok (CertHelpers.gc_cons (by decide +kernel) t1122_ok (CertHelpers.gc_cons (by decide +kernel) t1123_ok (CertHelpers.gc_cons (by decide +kernel) t1124_ok (CertHelpers.gc_cons (by decide +kernel) t1125_ok (CertHelpers.gc_cons (by decide +kernel) t1126_ok (CertHelpers.gc_cons (by decide +kernel) t1127_ok CertHelpers.gc_nil)))))))
def t191 : CertTree := (.branch false t1112 [(0,t1113),(2,t1114),(3,t1115),(4,t1116),(5,t1117),(7,t1118),(8,t1119)])
theorem t191_ok : checkTreeNode 11 72 4 [0,1,0,0,0,0,3,0,0,2] [] [] t191 = true :=
  CertHelpers.branch_ok (by decide +kernel) t1112_ok
    (CertHelpers.gc_cons (by decide +kernel) t1113_ok (CertHelpers.gc_cons (by decide +kernel) t1114_ok (CertHelpers.gc_cons (by decide +kernel) t1115_ok (CertHelpers.gc_cons (by decide +kernel) t1116_ok (CertHelpers.gc_cons (by decide +kernel) t1117_ok (CertHelpers.gc_cons (by decide +kernel) t1118_ok (CertHelpers.gc_cons (by decide +kernel) t1119_ok CertHelpers.gc_nil)))))))
def t190 : CertTree := (.branch false t1104 [(0,t1105),(2,t1106),(3,t1107),(4,t1108),(6,t1109),(7,t1110),(8,t1111)])
theorem t190_ok : checkTreeNode 11 72 4 [0,1,0,0,0,3,0,0,0,2] [] [] t190 = true :=
  CertHelpers.branch_ok (by decide +kernel) t1104_ok
    (CertHelpers.gc_cons (by decide +kernel) t1105_ok (CertHelpers.gc_cons (by decide +kernel) t1106_ok (CertHelpers.gc_cons (by decide +kernel) t1107_ok (CertHelpers.gc_cons (by decide +kernel) t1108_ok (CertHelpers.gc_cons (by decide +kernel) t1109_ok (CertHelpers.gc_cons (by decide +kernel) t1110_ok (CertHelpers.gc_cons (by decide +kernel) t1111_ok CertHelpers.gc_nil)))))))
def t189 : CertTree := (.branch false t1096 [(0,t1097),(2,t1098),(3,t1099),(5,t1100),(6,t1101),(7,t1102),(8,t1103)])
theorem t189_ok : checkTreeNode 11 72 4 [0,1,0,0,3,0,0,0,0,2] [] [] t189 = true :=
  CertHelpers.branch_ok (by decide +kernel) t1096_ok
    (CertHelpers.gc_cons (by decide +kernel) t1097_ok (CertHelpers.gc_cons (by decide +kernel) t1098_ok (CertHelpers.gc_cons (by decide +kernel) t1099_ok (CertHelpers.gc_cons (by decide +kernel) t1100_ok (CertHelpers.gc_cons (by decide +kernel) t1101_ok (CertHelpers.gc_cons (by decide +kernel) t1102_ok (CertHelpers.gc_cons (by decide +kernel) t1103_ok CertHelpers.gc_nil)))))))
def t188 : CertTree := (.branch false t1088 [(0,t1089),(2,t1090),(4,t1091),(5,t1092),(6,t1093),(7,t1094),(8,t1095)])
theorem t188_ok : checkTreeNode 11 72 4 [0,1,0,3,0,0,0,0,0,2] [] [] t188 = true :=
  CertHelpers.branch_ok (by decide +kernel) t1088_ok
    (CertHelpers.gc_cons (by decide +kernel) t1089_ok (CertHelpers.gc_cons (by decide +kernel) t1090_ok (CertHelpers.gc_cons (by decide +kernel) t1091_ok (CertHelpers.gc_cons (by decide +kernel) t1092_ok (CertHelpers.gc_cons (by decide +kernel) t1093_ok (CertHelpers.gc_cons (by decide +kernel) t1094_ok (CertHelpers.gc_cons (by decide +kernel) t1095_ok CertHelpers.gc_nil)))))))
def t186 : CertTree := (.advance 0 2 t1086)
theorem t186_ok : checkTreeNode 11 72 4 [3,1,0,0,0,0,0,0,0,2] [] [] t186 = true :=
  CertHelpers.adv_ok (by decide +kernel) t1086_ok
def t184 : CertTree := (.branch false t1078 [(0,t1079),(2,t1080),(3,t1081),(4,t1082),(5,t1083),(6,t1084),(7,t1085)])
theorem t184_ok : checkTreeNode 11 72 4 [0,1,0,0,0,0,0,0,2,3] [] [] t184 = true :=
  CertHelpers.branch_ok (by decide +kernel) t1078_ok
    (CertHelpers.gc_cons (by decide +kernel) t1079_ok (CertHelpers.gc_cons (by decide +kernel) t1080_ok (CertHelpers.gc_cons (by decide +kernel) t1081_ok (CertHelpers.gc_cons (by decide +kernel) t1082_ok (CertHelpers.gc_cons (by decide +kernel) t1083_ok (CertHelpers.gc_cons (by decide +kernel) t1084_ok (CertHelpers.gc_cons (by decide +kernel) t1085_ok CertHelpers.gc_nil)))))))
def t177 : CertTree := (.advance 0 2 t1045)
theorem t177_ok : checkTreeNode 11 72 4 [3,1,0,0,0,0,0,0,2,0] [] [] t177 = true :=
  CertHelpers.adv_ok (by decide +kernel) t1045_ok
def t175 : CertTree := (.branch false t1037 [(0,t1038),(2,t1039),(3,t1040),(4,t1041),(5,t1042),(6,t1043),(8,t1044)])
theorem t175_ok : checkTreeNode 11 72 4 [0,1,0,0,0,0,0,2,0,3] [] [] t175 = true :=
  CertHelpers.branch_ok (by decide +kernel) t1037_ok
    (CertHelpers.gc_cons (by decide +kernel) t1038_ok (CertHelpers.gc_cons (by decide +kernel) t1039_ok (CertHelpers.gc_cons (by decide +kernel) t1040_ok (CertHelpers.gc_cons (by decide +kernel) t1041_ok (CertHelpers.gc_cons (by decide +kernel) t1042_ok (CertHelpers.gc_cons (by decide +kernel) t1043_ok (CertHelpers.gc_cons (by decide +kernel) t1044_ok CertHelpers.gc_nil)))))))
def t168 : CertTree := (.advance 0 2 t1012)
theorem t168_ok : checkTreeNode 11 72 4 [3,1,0,0,0,0,0,2,0,0] [] [] t168 = true :=
  CertHelpers.adv_ok (by decide +kernel) t1012_ok
def t166 : CertTree := (.branch false t1004 [(0,t1005),(2,t1006),(3,t1007),(4,t1008),(5,t1009),(7,t1010),(8,t1011)])
theorem t166_ok : checkTreeNode 11 72 4 [0,1,0,0,0,0,2,0,0,3] [] [] t166 = true :=
  CertHelpers.branch_ok (by decide +kernel) t1004_ok
    (CertHelpers.gc_cons (by decide +kernel) t1005_ok (CertHelpers.gc_cons (by decide +kernel) t1006_ok (CertHelpers.gc_cons (by decide +kernel) t1007_ok (CertHelpers.gc_cons (by decide +kernel) t1008_ok (CertHelpers.gc_cons (by decide +kernel) t1009_ok (CertHelpers.gc_cons (by decide +kernel) t1010_ok (CertHelpers.gc_cons (by decide +kernel) t1011_ok CertHelpers.gc_nil)))))))
def t159 : CertTree := (.advance 0 2 t971)
theorem t159_ok : checkTreeNode 11 72 4 [3,1,0,0,0,0,2,0,0,0] [] [] t159 = true :=
  CertHelpers.adv_ok (by decide +kernel) t971_ok
def t157 : CertTree := (.branch false t963 [(0,t964),(2,t965),(3,t966),(4,t967),(6,t968),(7,t969),(8,t970)])
theorem t157_ok : checkTreeNode 11 72 4 [0,1,0,0,0,2,0,0,0,3] [] [] t157 = true :=
  CertHelpers.branch_ok (by decide +kernel) t963_ok
    (CertHelpers.gc_cons (by decide +kernel) t964_ok (CertHelpers.gc_cons (by decide +kernel) t965_ok (CertHelpers.gc_cons (by decide +kernel) t966_ok (CertHelpers.gc_cons (by decide +kernel) t967_ok (CertHelpers.gc_cons (by decide +kernel) t968_ok (CertHelpers.gc_cons (by decide +kernel) t969_ok (CertHelpers.gc_cons (by decide +kernel) t970_ok CertHelpers.gc_nil)))))))
def t150 : CertTree := (.advance 0 2 t930)
theorem t150_ok : checkTreeNode 11 72 4 [3,1,0,0,0,2,0,0,0,0] [] [] t150 = true :=
  CertHelpers.adv_ok (by decide +kernel) t930_ok
def t148 : CertTree := (.branch false t922 [(0,t923),(2,t924),(3,t925),(5,t926),(6,t927),(7,t928),(8,t929)])
theorem t148_ok : checkTreeNode 11 72 4 [0,1,0,0,2,0,0,0,0,3] [] [] t148 = true :=
  CertHelpers.branch_ok (by decide +kernel) t922_ok
    (CertHelpers.gc_cons (by decide +kernel) t923_ok (CertHelpers.gc_cons (by decide +kernel) t924_ok (CertHelpers.gc_cons (by decide +kernel) t925_ok (CertHelpers.gc_cons (by decide +kernel) t926_ok (CertHelpers.gc_cons (by decide +kernel) t927_ok (CertHelpers.gc_cons (by decide +kernel) t928_ok (CertHelpers.gc_cons (by decide +kernel) t929_ok CertHelpers.gc_nil)))))))
def t141 : CertTree := (.advance 0 2 t897)
theorem t141_ok : checkTreeNode 11 72 4 [3,1,0,0,2,0,0,0,0,0] [] [] t141 = true :=
  CertHelpers.adv_ok (by decide +kernel) t897_ok
def t139 : CertTree := (.branch false t889 [(0,t890),(2,t891),(4,t892),(5,t893),(6,t894),(7,t895),(8,t896)])
theorem t139_ok : checkTreeNode 11 72 4 [0,1,0,2,0,0,0,0,0,3] [] [] t139 = true :=
  CertHelpers.branch_ok (by decide +kernel) t889_ok
    (CertHelpers.gc_cons (by decide +kernel) t890_ok (CertHelpers.gc_cons (by decide +kernel) t891_ok (CertHelpers.gc_cons (by decide +kernel) t892_ok (CertHelpers.gc_cons (by decide +kernel) t893_ok (CertHelpers.gc_cons (by decide +kernel) t894_ok (CertHelpers.gc_cons (by decide +kernel) t895_ok (CertHelpers.gc_cons (by decide +kernel) t896_ok CertHelpers.gc_nil)))))))
def t132 : CertTree := (.advance 0 2 t856)
theorem t132_ok : checkTreeNode 11 72 4 [3,1,0,2,0,0,0,0,0,0] [] [] t132 = true :=
  CertHelpers.adv_ok (by decide +kernel) t856_ok
def t130 : CertTree := (.branch false t847 [(2,t848),(3,t849),(4,t850),(5,t851),(6,t852),(7,t853),(8,t854),(9,t855)])
theorem t130_ok : checkTreeNode 11 72 4 [2,1,0,0,0,0,0,0,0,0] [] [] t130 = true :=
  CertHelpers.branch_ok (by decide +kernel) t847_ok
    (CertHelpers.gc_cons (by decide +kernel) t848_ok (CertHelpers.gc_cons (by decide +kernel) t849_ok (CertHelpers.gc_cons (by decide +kernel) t850_ok (CertHelpers.gc_cons (by decide +kernel) t851_ok (CertHelpers.gc_cons (by decide +kernel) t852_ok (CertHelpers.gc_cons (by decide +kernel) t853_ok (CertHelpers.gc_cons (by decide +kernel) t854_ok (CertHelpers.gc_cons (by decide +kernel) t855_ok CertHelpers.gc_nil))))))))
def t128 : CertTree := (.branch false t831 [(1,t832),(2,t833),(3,t834),(4,t835),(5,t836),(6,t837),(8,t838)])
theorem t128_ok : checkTreeNode 11 72 4 [1,0,0,0,0,0,0,3,0,2] [] [] t128 = true :=
  CertHelpers.branch_ok (by decide +kernel) t831_ok
    (CertHelpers.gc_cons (by decide +kernel) t832_ok (CertHelpers.gc_cons (by decide +kernel) t833_ok (CertHelpers.gc_cons (by decide +kernel) t834_ok (CertHelpers.gc_cons (by decide +kernel) t835_ok (CertHelpers.gc_cons (by decide +kernel) t836_ok (CertHelpers.gc_cons (by decide +kernel) t837_ok (CertHelpers.gc_cons (by decide +kernel) t838_ok CertHelpers.gc_nil)))))))
def t127 : CertTree := (.branch false t823 [(1,t824),(2,t825),(3,t826),(4,t827),(5,t828),(7,t829),(8,t830)])
theorem t127_ok : checkTreeNode 11 72 4 [1,0,0,0,0,0,3,0,0,2] [] [] t127 = true :=
  CertHelpers.branch_ok (by decide +kernel) t823_ok
    (CertHelpers.gc_cons (by decide +kernel) t824_ok (CertHelpers.gc_cons (by decide +kernel) t825_ok (CertHelpers.gc_cons (by decide +kernel) t826_ok (CertHelpers.gc_cons (by decide +kernel) t827_ok (CertHelpers.gc_cons (by decide +kernel) t828_ok (CertHelpers.gc_cons (by decide +kernel) t829_ok (CertHelpers.gc_cons (by decide +kernel) t830_ok CertHelpers.gc_nil)))))))
def t126 : CertTree := (.branch false t815 [(1,t816),(2,t817),(3,t818),(4,t819),(6,t820),(7,t821),(8,t822)])
theorem t126_ok : checkTreeNode 11 72 4 [1,0,0,0,0,3,0,0,0,2] [] [] t126 = true :=
  CertHelpers.branch_ok (by decide +kernel) t815_ok
    (CertHelpers.gc_cons (by decide +kernel) t816_ok (CertHelpers.gc_cons (by decide +kernel) t817_ok (CertHelpers.gc_cons (by decide +kernel) t818_ok (CertHelpers.gc_cons (by decide +kernel) t819_ok (CertHelpers.gc_cons (by decide +kernel) t820_ok (CertHelpers.gc_cons (by decide +kernel) t821_ok (CertHelpers.gc_cons (by decide +kernel) t822_ok CertHelpers.gc_nil)))))))
def t125 : CertTree := (.branch false t807 [(1,t808),(2,t809),(3,t810),(5,t811),(6,t812),(7,t813),(8,t814)])
theorem t125_ok : checkTreeNode 11 72 4 [1,0,0,0,3,0,0,0,0,2] [] [] t125 = true :=
  CertHelpers.branch_ok (by decide +kernel) t807_ok
    (CertHelpers.gc_cons (by decide +kernel) t808_ok (CertHelpers.gc_cons (by decide +kernel) t809_ok (CertHelpers.gc_cons (by decide +kernel) t810_ok (CertHelpers.gc_cons (by decide +kernel) t811_ok (CertHelpers.gc_cons (by decide +kernel) t812_ok (CertHelpers.gc_cons (by decide +kernel) t813_ok (CertHelpers.gc_cons (by decide +kernel) t814_ok CertHelpers.gc_nil)))))))
def t124 : CertTree := (.branch false t799 [(1,t800),(2,t801),(4,t802),(5,t803),(6,t804),(7,t805),(8,t806)])
theorem t124_ok : checkTreeNode 11 72 4 [1,0,0,3,0,0,0,0,0,2] [] [] t124 = true :=
  CertHelpers.branch_ok (by decide +kernel) t799_ok
    (CertHelpers.gc_cons (by decide +kernel) t800_ok (CertHelpers.gc_cons (by decide +kernel) t801_ok (CertHelpers.gc_cons (by decide +kernel) t802_ok (CertHelpers.gc_cons (by decide +kernel) t803_ok (CertHelpers.gc_cons (by decide +kernel) t804_ok (CertHelpers.gc_cons (by decide +kernel) t805_ok (CertHelpers.gc_cons (by decide +kernel) t806_ok CertHelpers.gc_nil)))))))
def t123 : CertTree := (.branch false t791 [(1,t792),(3,t793),(4,t794),(5,t795),(6,t796),(7,t797),(8,t798)])
theorem t123_ok : checkTreeNode 11 72 4 [1,0,3,0,0,0,0,0,0,2] [] [] t123 = true :=
  CertHelpers.branch_ok (by decide +kernel) t791_ok
    (CertHelpers.gc_cons (by decide +kernel) t792_ok (CertHelpers.gc_cons (by decide +kernel) t793_ok (CertHelpers.gc_cons (by decide +kernel) t794_ok (CertHelpers.gc_cons (by decide +kernel) t795_ok (CertHelpers.gc_cons (by decide +kernel) t796_ok (CertHelpers.gc_cons (by decide +kernel) t797_ok (CertHelpers.gc_cons (by decide +kernel) t798_ok CertHelpers.gc_nil)))))))
def t122 : CertTree := (.advance 0 2 t790)
theorem t122_ok : checkTreeNode 11 72 4 [1,3,0,0,0,0,0,0,0,2] [] [] t122 = true :=
  CertHelpers.adv_ok (by decide +kernel) t790_ok
def t118 : CertTree := (.branch false t766 [(1,t767),(2,t768),(3,t769),(4,t770),(5,t771),(7,t772),(9,t773)])
theorem t118_ok : checkTreeNode 11 72 4 [1,0,0,0,0,0,3,0,2,0] [] [] t118 = true :=
  CertHelpers.branch_ok (by decide +kernel) t766_ok
    (CertHelpers.gc_cons (by decide +kernel) t767_ok (CertHelpers.gc_cons (by decide +kernel) t768_ok (CertHelpers.gc_cons (by decide +kernel) t769_ok (CertHelpers.gc_cons (by decide +kernel) t770_ok (CertHelpers.gc_cons (by decide +kernel) t771_ok (CertHelpers.gc_cons (by decide +kernel) t772_ok (CertHelpers.gc_cons (by decide +kernel) t773_ok CertHelpers.gc_nil)))))))
def t117 : CertTree := (.branch false t758 [(1,t759),(2,t760),(3,t761),(4,t762),(6,t763),(7,t764),(9,t765)])
theorem t117_ok : checkTreeNode 11 72 4 [1,0,0,0,0,3,0,0,2,0] [] [] t117 = true :=
  CertHelpers.branch_ok (by decide +kernel) t758_ok
    (CertHelpers.gc_cons (by decide +kernel) t759_ok (CertHelpers.gc_cons (by decide +kernel) t760_ok (CertHelpers.gc_cons (by decide +kernel) t761_ok (CertHelpers.gc_cons (by decide +kernel) t762_ok (CertHelpers.gc_cons (by decide +kernel) t763_ok (CertHelpers.gc_cons (by decide +kernel) t764_ok (CertHelpers.gc_cons (by decide +kernel) t765_ok CertHelpers.gc_nil)))))))
def t116 : CertTree := (.branch false t750 [(1,t751),(2,t752),(3,t753),(5,t754),(6,t755),(7,t756),(9,t757)])
theorem t116_ok : checkTreeNode 11 72 4 [1,0,0,0,3,0,0,0,2,0] [] [] t116 = true :=
  CertHelpers.branch_ok (by decide +kernel) t750_ok
    (CertHelpers.gc_cons (by decide +kernel) t751_ok (CertHelpers.gc_cons (by decide +kernel) t752_ok (CertHelpers.gc_cons (by decide +kernel) t753_ok (CertHelpers.gc_cons (by decide +kernel) t754_ok (CertHelpers.gc_cons (by decide +kernel) t755_ok (CertHelpers.gc_cons (by decide +kernel) t756_ok (CertHelpers.gc_cons (by decide +kernel) t757_ok CertHelpers.gc_nil)))))))
def t115 : CertTree := (.branch false t742 [(1,t743),(2,t744),(4,t745),(5,t746),(6,t747),(7,t748),(9,t749)])
theorem t115_ok : checkTreeNode 11 72 4 [1,0,0,3,0,0,0,0,2,0] [] [] t115 = true :=
  CertHelpers.branch_ok (by decide +kernel) t742_ok
    (CertHelpers.gc_cons (by decide +kernel) t743_ok (CertHelpers.gc_cons (by decide +kernel) t744_ok (CertHelpers.gc_cons (by decide +kernel) t745_ok (CertHelpers.gc_cons (by decide +kernel) t746_ok (CertHelpers.gc_cons (by decide +kernel) t747_ok (CertHelpers.gc_cons (by decide +kernel) t748_ok (CertHelpers.gc_cons (by decide +kernel) t749_ok CertHelpers.gc_nil)))))))
def t113 : CertTree := (.advance 0 2 t733)
theorem t113_ok : checkTreeNode 11 72 4 [1,3,0,0,0,0,0,0,2,0] [] [] t113 = true :=
  CertHelpers.adv_ok (by decide +kernel) t733_ok
def t111 : CertTree := (.branch false t725 [(1,t726),(2,t727),(3,t728),(4,t729),(5,t730),(6,t731),(8,t732)])
theorem t111_ok : checkTreeNode 11 72 4 [1,0,0,0,0,0,0,2,0,3] [] [] t111 = true :=
  CertHelpers.branch_ok (by decide +kernel) t725_ok
    (CertHelpers.gc_cons (by decide +kernel) t726_ok (CertHelpers.gc_cons (by decide +kernel) t727_ok (CertHelpers.gc_cons (by decide +kernel) t728_ok (CertHelpers.gc_cons (by decide +kernel) t729_ok (CertHelpers.gc_cons (by decide +kernel) t730_ok (CertHelpers.gc_cons (by decide +kernel) t731_ok (CertHelpers.gc_cons (by decide +kernel) t732_ok CertHelpers.gc_nil)))))))
def t104 : CertTree := (.advance 0 2 t676)
theorem t104_ok : checkTreeNode 11 72 4 [1,3,0,0,0,0,0,2,0,0] [] [] t104 = true :=
  CertHelpers.adv_ok (by decide +kernel) t676_ok
def t102 : CertTree := (.branch false t668 [(1,t669),(2,t670),(3,t671),(4,t672),(5,t673),(7,t674),(8,t675)])
theorem t102_ok : checkTreeNode 11 72 4 [1,0,0,0,0,0,2,0,0,3] [] [] t102 = true :=
  CertHelpers.branch_ok (by decide +kernel) t668_ok
    (CertHelpers.gc_cons (by decide +kernel) t669_ok (CertHelpers.gc_cons (by decide +kernel) t670_ok (CertHelpers.gc_cons (by decide +kernel) t671_ok (CertHelpers.gc_cons (by decide +kernel) t672_ok (CertHelpers.gc_cons (by decide +kernel) t673_ok (CertHelpers.gc_cons (by decide +kernel) t674_ok (CertHelpers.gc_cons (by decide +kernel) t675_ok CertHelpers.gc_nil)))))))
def t101 : CertTree := (.branch false t660 [(1,t661),(2,t662),(3,t663),(4,t664),(5,t665),(7,t666),(9,t667)])
theorem t101_ok : checkTreeNode 11 72 4 [1,0,0,0,0,0,2,0,3,0] [] [] t101 = true :=
  CertHelpers.branch_ok (by decide +kernel) t660_ok
    (CertHelpers.gc_cons (by decide +kernel) t661_ok (CertHelpers.gc_cons (by decide +kernel) t662_ok (CertHelpers.gc_cons (by decide +kernel) t663_ok (CertHelpers.gc_cons (by decide +kernel) t664_ok (CertHelpers.gc_cons (by decide +kernel) t665_ok (CertHelpers.gc_cons (by decide +kernel) t666_ok (CertHelpers.gc_cons (by decide +kernel) t667_ok CertHelpers.gc_nil)))))))
def t99 : CertTree := (.branch false t644 [(1,t645),(2,t646),(3,t647),(4,t648),(7,t649),(8,t650),(9,t651)])
theorem t99_ok : checkTreeNode 11 72 4 [1,0,0,0,0,3,2,0,0,0] [] [] t99 = true :=
  CertHelpers.branch_ok (by decide +kernel) t644_ok
    (CertHelpers.gc_cons (by decide +kernel) t645_ok (CertHelpers.gc_cons (by decide +kernel) t646_ok (CertHelpers.gc_cons (by decide +kernel) t647_ok (CertHelpers.gc_cons (by decide +kernel) t648_ok (CertHelpers.gc_cons (by decide +kernel) t649_ok (CertHelpers.gc_cons (by decide +kernel) t650_ok (CertHelpers.gc_cons (by decide +kernel) t651_ok CertHelpers.gc_nil)))))))
def t95 : CertTree := (.advance 0 2 t619)
theorem t95_ok : checkTreeNode 11 72 4 [1,3,0,0,0,0,2,0,0,0] [] [] t95 = true :=
  CertHelpers.adv_ok (by decide +kernel) t619_ok
def t93 : CertTree := (.branch false t611 [(1,t612),(2,t613),(3,t614),(4,t615),(6,t616),(7,t617),(8,t618)])
theorem t93_ok : checkTreeNode 11 72 4 [1,0,0,0,0,2,0,0,0,3] [] [] t93 = true :=
  CertHelpers.branch_ok (by decide +kernel) t611_ok
    (CertHelpers.gc_cons (by decide +kernel) t612_ok (CertHelpers.gc_cons (by decide +kernel) t613_ok (CertHelpers.gc_cons (by decide +kernel) t614_ok (CertHelpers.gc_cons (by decide +kernel) t615_ok (CertHelpers.gc_cons (by decide +kernel) t616_ok (CertHelpers.gc_cons (by decide +kernel) t617_ok (CertHelpers.gc_cons (by decide +kernel) t618_ok CertHelpers.gc_nil)))))))
def t92 : CertTree := (.branch false t603 [(1,t604),(2,t605),(3,t606),(4,t607),(6,t608),(7,t609),(9,t610)])
theorem t92_ok : checkTreeNode 11 72 4 [1,0,0,0,0,2,0,0,3,0] [] [] t92 = true :=
  CertHelpers.branch_ok (by decide +kernel) t603_ok
    (CertHelpers.gc_cons (by decide +kernel) t604_ok (CertHelpers.gc_cons (by decide +kernel) t605_ok (CertHelpers.gc_cons (by decide +kernel) t606_ok (CertHelpers.gc_cons (by decide +kernel) t607_ok (CertHelpers.gc_cons (by decide +kernel) t608_ok (CertHelpers.gc_cons (by decide +kernel) t609_ok (CertHelpers.gc_cons (by decide +kernel) t610_ok CertHelpers.gc_nil)))))))
def t90 : CertTree := (.branch false t587 [(1,t588),(2,t589),(3,t590),(4,t591),(7,t592),(8,t593),(9,t594)])
theorem t90_ok : checkTreeNode 11 72 4 [1,0,0,0,0,2,3,0,0,0] [] [] t90 = true :=
  CertHelpers.branch_ok (by decide +kernel) t587_ok
    (CertHelpers.gc_cons (by decide +kernel) t588_ok (CertHelpers.gc_cons (by decide +kernel) t589_ok (CertHelpers.gc_cons (by decide +kernel) t590_ok (CertHelpers.gc_cons (by decide +kernel) t591_ok (CertHelpers.gc_cons (by decide +kernel) t592_ok (CertHelpers.gc_cons (by decide +kernel) t593_ok (CertHelpers.gc_cons (by decide +kernel) t594_ok CertHelpers.gc_nil)))))))
def t89 : CertTree := (.branch false t579 [(1,t580),(2,t581),(3,t582),(6,t583),(7,t584),(8,t585),(9,t586)])
theorem t89_ok : checkTreeNode 11 72 4 [1,0,0,0,3,2,0,0,0,0] [] [] t89 = true :=
  CertHelpers.branch_ok (by decide +kernel) t579_ok
    (CertHelpers.gc_cons (by decide +kernel) t580_ok (CertHelpers.gc_cons (by decide +kernel) t581_ok (CertHelpers.gc_cons (by decide +kernel) t582_ok (CertHelpers.gc_cons (by decide +kernel) t583_ok (CertHelpers.gc_cons (by decide +kernel) t584_ok (CertHelpers.gc_cons (by decide +kernel) t585_ok (CertHelpers.gc_cons (by decide +kernel) t586_ok CertHelpers.gc_nil)))))))
def t86 : CertTree := (.advance 0 2 t562)
theorem t86_ok : checkTreeNode 11 72 4 [1,3,0,0,0,2,0,0,0,0] [] [] t86 = true :=
  CertHelpers.adv_ok (by decide +kernel) t562_ok
def t84 : CertTree := (.branch false t554 [(1,t555),(2,t556),(3,t557),(5,t558),(6,t559),(7,t560),(8,t561)])
theorem t84_ok : checkTreeNode 11 72 4 [1,0,0,0,2,0,0,0,0,3] [] [] t84 = true :=
  CertHelpers.branch_ok (by decide +kernel) t554_ok
    (CertHelpers.gc_cons (by decide +kernel) t555_ok (CertHelpers.gc_cons (by decide +kernel) t556_ok (CertHelpers.gc_cons (by decide +kernel) t557_ok (CertHelpers.gc_cons (by decide +kernel) t558_ok (CertHelpers.gc_cons (by decide +kernel) t559_ok (CertHelpers.gc_cons (by decide +kernel) t560_ok (CertHelpers.gc_cons (by decide +kernel) t561_ok CertHelpers.gc_nil)))))))
def t83 : CertTree := (.branch false t546 [(1,t547),(2,t548),(3,t549),(5,t550),(6,t551),(7,t552),(9,t553)])
theorem t83_ok : checkTreeNode 11 72 4 [1,0,0,0,2,0,0,0,3,0] [] [] t83 = true :=
  CertHelpers.branch_ok (by decide +kernel) t546_ok
    (CertHelpers.gc_cons (by decide +kernel) t547_ok (CertHelpers.gc_cons (by decide +kernel) t548_ok (CertHelpers.gc_cons (by decide +kernel) t549_ok (CertHelpers.gc_cons (by decide +kernel) t550_ok (CertHelpers.gc_cons (by decide +kernel) t551_ok (CertHelpers.gc_cons (by decide +kernel) t552_ok (CertHelpers.gc_cons (by decide +kernel) t553_ok CertHelpers.gc_nil)))))))
def t79 : CertTree := (.branch false t514 [(1,t515),(2,t516),(5,t517),(6,t518),(7,t519),(8,t520),(9,t521)])
theorem t79_ok : checkTreeNode 11 72 4 [1,0,0,3,2,0,0,0,0,0] [] [] t79 = true :=
  CertHelpers.branch_ok (by decide +kernel) t514_ok
    (CertHelpers.gc_cons (by decide +kernel) t515_ok (CertHelpers.gc_cons (by decide +kernel) t516_ok (CertHelpers.gc_cons (by decide +kernel) t517_ok (CertHelpers.gc_cons (by decide +kernel) t518_ok (CertHelpers.gc_cons (by decide +kernel) t519_ok (CertHelpers.gc_cons (by decide +kernel) t520_ok (CertHelpers.gc_cons (by decide +kernel) t521_ok CertHelpers.gc_nil)))))))
def t77 : CertTree := (.advance 0 2 t505)
theorem t77_ok : checkTreeNode 11 72 4 [1,3,0,0,2,0,0,0,0,0] [] [] t77 = true :=
  CertHelpers.adv_ok (by decide +kernel) t505_ok
def t75 : CertTree := (.branch false t497 [(1,t498),(2,t499),(4,t500),(5,t501),(6,t502),(7,t503),(8,t504)])
theorem t75_ok : checkTreeNode 11 72 4 [1,0,0,2,0,0,0,0,0,3] [] [] t75 = true :=
  CertHelpers.branch_ok (by decide +kernel) t497_ok
    (CertHelpers.gc_cons (by decide +kernel) t498_ok (CertHelpers.gc_cons (by decide +kernel) t499_ok (CertHelpers.gc_cons (by decide +kernel) t500_ok (CertHelpers.gc_cons (by decide +kernel) t501_ok (CertHelpers.gc_cons (by decide +kernel) t502_ok (CertHelpers.gc_cons (by decide +kernel) t503_ok (CertHelpers.gc_cons (by decide +kernel) t504_ok CertHelpers.gc_nil)))))))
def t74 : CertTree := (.branch false t489 [(1,t490),(2,t491),(4,t492),(5,t493),(6,t494),(7,t495),(9,t496)])
theorem t74_ok : checkTreeNode 11 72 4 [1,0,0,2,0,0,0,0,3,0] [] [] t74 = true :=
  CertHelpers.branch_ok (by decide +kernel) t489_ok
    (CertHelpers.gc_cons (by decide +kernel) t490_ok (CertHelpers.gc_cons (by decide +kernel) t491_ok (CertHelpers.gc_cons (by decide +kernel) t492_ok (CertHelpers.gc_cons (by decide +kernel) t493_ok (CertHelpers.gc_cons (by decide +kernel) t494_ok (CertHelpers.gc_cons (by decide +kernel) t495_ok (CertHelpers.gc_cons (by decide +kernel) t496_ok CertHelpers.gc_nil)))))))
def t70 : CertTree := (.branch false t457 [(1,t458),(2,t459),(5,t460),(6,t461),(7,t462),(8,t463),(9,t464)])
theorem t70_ok : checkTreeNode 11 72 4 [1,0,0,2,3,0,0,0,0,0] [] [] t70 = true :=
  CertHelpers.branch_ok (by decide +kernel) t457_ok
    (CertHelpers.gc_cons (by decide +kernel) t458_ok (CertHelpers.gc_cons (by decide +kernel) t459_ok (CertHelpers.gc_cons (by decide +kernel) t460_ok (CertHelpers.gc_cons (by decide +kernel) t461_ok (CertHelpers.gc_cons (by decide +kernel) t462_ok (CertHelpers.gc_cons (by decide +kernel) t463_ok (CertHelpers.gc_cons (by decide +kernel) t464_ok CertHelpers.gc_nil)))))))
def t68 : CertTree := (.advance 0 2 t448)
theorem t68_ok : checkTreeNode 11 72 4 [1,3,0,2,0,0,0,0,0,0] [] [] t68 = true :=
  CertHelpers.adv_ok (by decide +kernel) t448_ok
def t57 : CertTree := (.branch false t383 [(2,t384),(3,t385),(4,t386),(5,t387),(6,t388),(7,t389),(8,t390),(9,t391)])
theorem t57_ok : checkTreeNode 11 72 4 [1,2,0,0,0,0,0,0,0,0] [] [] t57 = true :=
  CertHelpers.branch_ok (by decide +kernel) t383_ok
    (CertHelpers.gc_cons (by decide +kernel) t384_ok (CertHelpers.gc_cons (by decide +kernel) t385_ok (CertHelpers.gc_cons (by decide +kernel) t386_ok (CertHelpers.gc_cons (by decide +kernel) t387_ok (CertHelpers.gc_cons (by decide +kernel) t388_ok (CertHelpers.gc_cons (by decide +kernel) t389_ok (CertHelpers.gc_cons (by decide +kernel) t390_ok (CertHelpers.gc_cons (by decide +kernel) t391_ok CertHelpers.gc_nil))))))))
def t28 : CertTree := (.branch false t194 [(1,t195),(3,t196),(4,t197),(5,t198),(6,t199),(7,t200),(8,t201),(9,t202)])
theorem t28_ok : checkTreeNode 11 72 3 [2,0,1,0,0,0,0,0,0,0] [] [] t28 = true :=
  CertHelpers.branch_ok (by decide +kernel) t194_ok
    (CertHelpers.gc_cons (by decide +kernel) t195_ok (CertHelpers.gc_cons (by decide +kernel) t196_ok (CertHelpers.gc_cons (by decide +kernel) t197_ok (CertHelpers.gc_cons (by decide +kernel) t198_ok (CertHelpers.gc_cons (by decide +kernel) t199_ok (CertHelpers.gc_cons (by decide +kernel) t200_ok (CertHelpers.gc_cons (by decide +kernel) t201_ok (CertHelpers.gc_cons (by decide +kernel) t202_ok CertHelpers.gc_nil))))))))
def t9 : CertTree := (.branch false t58 [(1,t59),(3,t60),(4,t61),(5,t62),(6,t63),(7,t64),(8,t65),(9,t66)])
theorem t9_ok : checkTreeNode 11 72 3 [1,0,2,0,0,0,0,0,0,0] [] [] t9 = true :=
  CertHelpers.branch_ok (by decide +kernel) t58_ok
    (CertHelpers.gc_cons (by decide +kernel) t59_ok (CertHelpers.gc_cons (by decide +kernel) t60_ok (CertHelpers.gc_cons (by decide +kernel) t61_ok (CertHelpers.gc_cons (by decide +kernel) t62_ok (CertHelpers.gc_cons (by decide +kernel) t63_ok (CertHelpers.gc_cons (by decide +kernel) t64_ok (CertHelpers.gc_cons (by decide +kernel) t65_ok (CertHelpers.gc_cons (by decide +kernel) t66_ok CertHelpers.gc_nil))))))))
end Pure11L72
