import CertHelpers
import Pure12L85C0
import Pure12L85C17
import Pure12L85C18
import Pure12L85C19
import Pure12L85C20
import Pure12L85C21
import Pure12L85C22
import Pure12L85C23
import Pure12L85C24
import Pure12L85C28
import Pure12L85C29
import Pure12L85C30
import Pure12L85C37
import Pure12L85C38
import Pure12L85C39
import Pure12L85C41
import Pure12L85C85
import Pure12L85C86
import Pure12L85C87
import Pure12L85C88
import Pure12L85C89
import Pure12L85C90
import Pure12L85C97
import Pure12L85C98
import Pure12L85C99
import Pure12L85C100
import Pure12L85C101
import Pure12L85C102
import Pure12L85C103
import Pure12L85C119
import Pure12L85C120
import Pure12L85C121
import Pure12L85C122
import Pure12L85C123
import Pure12L85C157
import Pure12L85C158
import Pure12L85C166
import Pure12L85C167
import Pure12L85C168
import Pure12L85C169
import Pure12L85C171
import Pure12L85C172
import Pure12L85C180
import Pure12L85C181
import Pure12L85C182
import Pure12L85C183
import Pure12L85C184
import Pure12L85C185
import Pure12L85C186
import Pure12L85C193
import Pure12L85C194
import Pure12L85C195
import Pure12L85C196
import Pure12L85C201
import Pure12L85C202
import Pure12L85C209
import Pure12L85C210
import Pure12L85C211
import Pure12L85C212
import Pure12L85C213
import Pure12L85C214
import Pure12L85C220
import Pure12L85C221
import Pure12L85C222
import Pure12L85C223
import Pure12L85C233
import Pure12L85C254
import Pure12L85C255
import Pure12L85C391
import Pure12L85C392
import Pure12L85C393
import Pure12L85C394
import Pure12L85C970
import Pure12L85C971
import Pure12L85C972

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000

namespace Pure12L85
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge
open LeapsInBounds.Golomb
def t1042 : CertTree := (.branch false t3418 [(2,t3419),(3,t3420),(4,t3421),(5,t3422),(6,t3423),(7,t3424),(8,t3425),(9,t3426)])
theorem t1042_ok : checkTreeNode 12 85 5 [3,1,0,0,0,0,0,0,0,0,2] [] [] t1042 = true :=
  CertHelpers.branch_ok (by decide +kernel) t3418_ok
    (CertHelpers.gc_cons (by decide +kernel) t3419_ok (CertHelpers.gc_cons (by decide +kernel) t3420_ok (CertHelpers.gc_cons (by decide +kernel) t3421_ok (CertHelpers.gc_cons (by decide +kernel) t3422_ok (CertHelpers.gc_cons (by decide +kernel) t3423_ok (CertHelpers.gc_cons (by decide +kernel) t3424_ok (CertHelpers.gc_cons (by decide +kernel) t3425_ok (CertHelpers.gc_cons (by decide +kernel) t3426_ok CertHelpers.gc_nil))))))))
def t1014 : CertTree := (.branch false t3390 [(2,t3391),(3,t3392),(4,t3393),(5,t3394),(6,t3395),(7,t3396),(8,t3397),(10,t3398)])
theorem t1014_ok : checkTreeNode 12 85 5 [3,1,0,0,0,0,0,0,0,2,0] [] [] t1014 = true :=
  CertHelpers.branch_ok (by decide +kernel) t3390_ok
    (CertHelpers.gc_cons (by decide +kernel) t3391_ok (CertHelpers.gc_cons (by decide +kernel) t3392_ok (CertHelpers.gc_cons (by decide +kernel) t3393_ok (CertHelpers.gc_cons (by decide +kernel) t3394_ok (CertHelpers.gc_cons (by decide +kernel) t3395_ok (CertHelpers.gc_cons (by decide +kernel) t3396_ok (CertHelpers.gc_cons (by decide +kernel) t3397_ok (CertHelpers.gc_cons (by decide +kernel) t3398_ok CertHelpers.gc_nil))))))))
def t927 : CertTree := (.advance 9 11 t3243)
theorem t927_ok : checkTreeNode 12 85 5 [1,0,0,0,0,0,0,4,0,3,2] [] [] t927 = true :=
  CertHelpers.adv_ok (by decide +kernel) t3243_ok
def t926 : CertTree := (.advance 9 11 t3242)
theorem t926_ok : checkTreeNode 12 85 5 [1,0,0,0,0,0,4,0,0,3,2] [] [] t926 = true :=
  CertHelpers.adv_ok (by decide +kernel) t3242_ok
def t925 : CertTree := (.advance 9 11 t3241)
theorem t925_ok : checkTreeNode 12 85 5 [1,0,0,0,0,4,0,0,0,3,2] [] [] t925 = true :=
  CertHelpers.adv_ok (by decide +kernel) t3241_ok
def t924 : CertTree := (.advance 9 11 t3240)
theorem t924_ok : checkTreeNode 12 85 5 [1,0,0,0,4,0,0,0,0,3,2] [] [] t924 = true :=
  CertHelpers.adv_ok (by decide +kernel) t3240_ok
def t923 : CertTree := (.advance 9 11 t3239)
theorem t923_ok : checkTreeNode 12 85 5 [1,0,0,4,0,0,0,0,0,3,2] [] [] t923 = true :=
  CertHelpers.adv_ok (by decide +kernel) t3239_ok
def t856 : CertTree := (.branch false t2831 [(2,t2832),(3,t2833),(4,t2834),(5,t2835),(6,t2836),(7,t2837),(8,t2838),(9,t2839)])
theorem t856_ok : checkTreeNode 12 85 5 [1,3,0,0,0,0,0,0,0,0,2] [] [] t856 = true :=
  CertHelpers.branch_ok (by decide +kernel) t2831_ok
    (CertHelpers.gc_cons (by decide +kernel) t2832_ok (CertHelpers.gc_cons (by decide +kernel) t2833_ok (CertHelpers.gc_cons (by decide +kernel) t2834_ok (CertHelpers.gc_cons (by decide +kernel) t2835_ok (CertHelpers.gc_cons (by decide +kernel) t2836_ok (CertHelpers.gc_cons (by decide +kernel) t2837_ok (CertHelpers.gc_cons (by decide +kernel) t2838_ok (CertHelpers.gc_cons (by decide +kernel) t2839_ok CertHelpers.gc_nil))))))))
def t854 : CertTree := (.advance 9 11 t2830)
theorem t854_ok : checkTreeNode 12 85 5 [1,0,0,0,0,0,0,4,0,2,3] [] [] t854 = true :=
  CertHelpers.adv_ok (by decide +kernel) t2830_ok
def t853 : CertTree := (.advance 9 11 t2829)
theorem t853_ok : checkTreeNode 12 85 5 [1,0,0,0,0,0,4,0,0,2,3] [] [] t853 = true :=
  CertHelpers.adv_ok (by decide +kernel) t2829_ok
def t852 : CertTree := (.advance 9 11 t2828)
theorem t852_ok : checkTreeNode 12 85 5 [1,0,0,0,0,4,0,0,0,2,3] [] [] t852 = true :=
  CertHelpers.adv_ok (by decide +kernel) t2828_ok
def t851 : CertTree := (.advance 9 11 t2827)
theorem t851_ok : checkTreeNode 12 85 5 [1,0,0,0,4,0,0,0,0,2,3] [] [] t851 = true :=
  CertHelpers.adv_ok (by decide +kernel) t2827_ok
def t850 : CertTree := (.advance 9 11 t2826)
theorem t850_ok : checkTreeNode 12 85 5 [1,0,0,4,0,0,0,0,0,2,3] [] [] t850 = true :=
  CertHelpers.adv_ok (by decide +kernel) t2826_ok
def t792 : CertTree := (.branch false t2571 [(2,t2572),(3,t2573),(4,t2574),(5,t2575),(6,t2576),(7,t2577),(8,t2578),(10,t2579)])
theorem t792_ok : checkTreeNode 12 85 5 [1,3,0,0,0,0,0,0,0,2,0] [] [] t792 = true :=
  CertHelpers.branch_ok (by decide +kernel) t2571_ok
    (CertHelpers.gc_cons (by decide +kernel) t2572_ok (CertHelpers.gc_cons (by decide +kernel) t2573_ok (CertHelpers.gc_cons (by decide +kernel) t2574_ok (CertHelpers.gc_cons (by decide +kernel) t2575_ok (CertHelpers.gc_cons (by decide +kernel) t2576_ok (CertHelpers.gc_cons (by decide +kernel) t2577_ok (CertHelpers.gc_cons (by decide +kernel) t2578_ok (CertHelpers.gc_cons (by decide +kernel) t2579_ok CertHelpers.gc_nil))))))))
def t736 : CertTree := (.branch false t2456 [(1,t2457),(2,t2458),(3,t2459),(4,t2460),(5,t2461),(6,t2462),(8,t2463)])
theorem t736_ok : checkTreeNode 12 85 5 [1,0,0,0,0,0,0,2,0,4,3] [] [] t736 = true :=
  CertHelpers.branch_ok (by decide +kernel) t2456_ok
    (CertHelpers.gc_cons (by decide +kernel) t2457_ok (CertHelpers.gc_cons (by decide +kernel) t2458_ok (CertHelpers.gc_cons (by decide +kernel) t2459_ok (CertHelpers.gc_cons (by decide +kernel) t2460_ok (CertHelpers.gc_cons (by decide +kernel) t2461_ok (CertHelpers.gc_cons (by decide +kernel) t2462_ok (CertHelpers.gc_cons (by decide +kernel) t2463_ok CertHelpers.gc_nil)))))))
def t727 : CertTree := (.branch false t2415 [(1,t2416),(2,t2417),(3,t2418),(4,t2419),(5,t2420),(6,t2421),(8,t2422)])
theorem t727_ok : checkTreeNode 12 85 5 [1,0,0,0,0,0,0,2,0,3,4] [] [] t727 = true :=
  CertHelpers.branch_ok (by decide +kernel) t2415_ok
    (CertHelpers.gc_cons (by decide +kernel) t2416_ok (CertHelpers.gc_cons (by decide +kernel) t2417_ok (CertHelpers.gc_cons (by decide +kernel) t2418_ok (CertHelpers.gc_cons (by decide +kernel) t2419_ok (CertHelpers.gc_cons (by decide +kernel) t2420_ok (CertHelpers.gc_cons (by decide +kernel) t2421_ok (CertHelpers.gc_cons (by decide +kernel) t2422_ok CertHelpers.gc_nil)))))))
def t681 : CertTree := (.branch false t2325 [(1,t2326),(2,t2327),(3,t2328),(4,t2329),(5,t2330),(7,t2331),(8,t2332)])
theorem t681_ok : checkTreeNode 12 85 5 [1,0,0,0,0,0,2,0,0,4,3] [] [] t681 = true :=
  CertHelpers.branch_ok (by decide +kernel) t2325_ok
    (CertHelpers.gc_cons (by decide +kernel) t2326_ok (CertHelpers.gc_cons (by decide +kernel) t2327_ok (CertHelpers.gc_cons (by decide +kernel) t2328_ok (CertHelpers.gc_cons (by decide +kernel) t2329_ok (CertHelpers.gc_cons (by decide +kernel) t2330_ok (CertHelpers.gc_cons (by decide +kernel) t2331_ok (CertHelpers.gc_cons (by decide +kernel) t2332_ok CertHelpers.gc_nil)))))))
def t672 : CertTree := (.branch false t2276 [(1,t2277),(2,t2278),(3,t2279),(4,t2280),(5,t2281),(7,t2282),(8,t2283)])
theorem t672_ok : checkTreeNode 12 85 5 [1,0,0,0,0,0,2,0,0,3,4] [] [] t672 = true :=
  CertHelpers.branch_ok (by decide +kernel) t2276_ok
    (CertHelpers.gc_cons (by decide +kernel) t2277_ok (CertHelpers.gc_cons (by decide +kernel) t2278_ok (CertHelpers.gc_cons (by decide +kernel) t2279_ok (CertHelpers.gc_cons (by decide +kernel) t2280_ok (CertHelpers.gc_cons (by decide +kernel) t2281_ok (CertHelpers.gc_cons (by decide +kernel) t2282_ok (CertHelpers.gc_cons (by decide +kernel) t2283_ok CertHelpers.gc_nil)))))))
def t617 : CertTree := (.branch false t2177 [(1,t2178),(2,t2179),(3,t2180),(4,t2181),(6,t2182),(7,t2183),(8,t2184)])
theorem t617_ok : checkTreeNode 12 85 5 [1,0,0,0,0,2,0,0,0,4,3] [] [] t617 = true :=
  CertHelpers.branch_ok (by decide +kernel) t2177_ok
    (CertHelpers.gc_cons (by decide +kernel) t2178_ok (CertHelpers.gc_cons (by decide +kernel) t2179_ok (CertHelpers.gc_cons (by decide +kernel) t2180_ok (CertHelpers.gc_cons (by decide +kernel) t2181_ok (CertHelpers.gc_cons (by decide +kernel) t2182_ok (CertHelpers.gc_cons (by decide +kernel) t2183_ok (CertHelpers.gc_cons (by decide +kernel) t2184_ok CertHelpers.gc_nil)))))))
def t608 : CertTree := (.branch false t2120 [(1,t2121),(2,t2122),(3,t2123),(4,t2124),(6,t2125),(7,t2126),(8,t2127)])
theorem t608_ok : checkTreeNode 12 85 5 [1,0,0,0,0,2,0,0,0,3,4] [] [] t608 = true :=
  CertHelpers.branch_ok (by decide +kernel) t2120_ok
    (CertHelpers.gc_cons (by decide +kernel) t2121_ok (CertHelpers.gc_cons (by decide +kernel) t2122_ok (CertHelpers.gc_cons (by decide +kernel) t2123_ok (CertHelpers.gc_cons (by decide +kernel) t2124_ok (CertHelpers.gc_cons (by decide +kernel) t2125_ok (CertHelpers.gc_cons (by decide +kernel) t2126_ok (CertHelpers.gc_cons (by decide +kernel) t2127_ok CertHelpers.gc_nil)))))))
def t553 : CertTree := (.branch false t2004 [(1,t2005),(2,t2006),(3,t2007),(5,t2008),(6,t2009),(7,t2010),(8,t2011)])
theorem t553_ok : checkTreeNode 12 85 5 [1,0,0,0,2,0,0,0,0,4,3] [] [] t553 = true :=
  CertHelpers.branch_ok (by decide +kernel) t2004_ok
    (CertHelpers.gc_cons (by decide +kernel) t2005_ok (CertHelpers.gc_cons (by decide +kernel) t2006_ok (CertHelpers.gc_cons (by decide +kernel) t2007_ok (CertHelpers.gc_cons (by decide +kernel) t2008_ok (CertHelpers.gc_cons (by decide +kernel) t2009_ok (CertHelpers.gc_cons (by decide +kernel) t2010_ok (CertHelpers.gc_cons (by decide +kernel) t2011_ok CertHelpers.gc_nil)))))))
def t544 : CertTree := (.branch false t1955 [(1,t1956),(2,t1957),(3,t1958),(5,t1959),(6,t1960),(7,t1961),(8,t1962)])
theorem t544_ok : checkTreeNode 12 85 5 [1,0,0,0,2,0,0,0,0,3,4] [] [] t544 = true :=
  CertHelpers.branch_ok (by decide +kernel) t1955_ok
    (CertHelpers.gc_cons (by decide +kernel) t1956_ok (CertHelpers.gc_cons (by decide +kernel) t1957_ok (CertHelpers.gc_cons (by decide +kernel) t1958_ok (CertHelpers.gc_cons (by decide +kernel) t1959_ok (CertHelpers.gc_cons (by decide +kernel) t1960_ok (CertHelpers.gc_cons (by decide +kernel) t1961_ok (CertHelpers.gc_cons (by decide +kernel) t1962_ok CertHelpers.gc_nil)))))))
def t498 : CertTree := (.branch false t1841 [(1,t1842),(2,t1843),(4,t1844),(5,t1845),(6,t1846),(7,t1847),(8,t1848)])
theorem t498_ok : checkTreeNode 12 85 5 [1,0,0,2,0,0,0,0,0,4,3] [] [] t498 = true :=
  CertHelpers.branch_ok (by decide +kernel) t1841_ok
    (CertHelpers.gc_cons (by decide +kernel) t1842_ok (CertHelpers.gc_cons (by decide +kernel) t1843_ok (CertHelpers.gc_cons (by decide +kernel) t1844_ok (CertHelpers.gc_cons (by decide +kernel) t1845_ok (CertHelpers.gc_cons (by decide +kernel) t1846_ok (CertHelpers.gc_cons (by decide +kernel) t1847_ok (CertHelpers.gc_cons (by decide +kernel) t1848_ok CertHelpers.gc_nil)))))))
def t489 : CertTree := (.branch false t1800 [(1,t1801),(2,t1802),(4,t1803),(5,t1804),(6,t1805),(7,t1806),(8,t1807)])
theorem t489_ok : checkTreeNode 12 85 5 [1,0,0,2,0,0,0,0,0,3,4] [] [] t489 = true :=
  CertHelpers.branch_ok (by decide +kernel) t1800_ok
    (CertHelpers.gc_cons (by decide +kernel) t1801_ok (CertHelpers.gc_cons (by decide +kernel) t1802_ok (CertHelpers.gc_cons (by decide +kernel) t1803_ok (CertHelpers.gc_cons (by decide +kernel) t1804_ok (CertHelpers.gc_cons (by decide +kernel) t1805_ok (CertHelpers.gc_cons (by decide +kernel) t1806_ok (CertHelpers.gc_cons (by decide +kernel) t1807_ok CertHelpers.gc_nil)))))))
def t320 : CertTree := (.branch false t1331 [(1,t1332),(2,t1333),(3,t1334),(5,t1335),(6,t1336),(7,t1337),(8,t1338),(9,t1339)])
theorem t320_ok : checkTreeNode 12 85 4 [2,0,0,0,1,0,0,0,0,0,3] [] [] t320 = true :=
  CertHelpers.branch_ok (by decide +kernel) t1331_ok
    (CertHelpers.gc_cons (by decide +kernel) t1332_ok (CertHelpers.gc_cons (by decide +kernel) t1333_ok (CertHelpers.gc_cons (by decide +kernel) t1334_ok (CertHelpers.gc_cons (by decide +kernel) t1335_ok (CertHelpers.gc_cons (by decide +kernel) t1336_ok (CertHelpers.gc_cons (by decide +kernel) t1337_ok (CertHelpers.gc_cons (by decide +kernel) t1338_ok (CertHelpers.gc_cons (by decide +kernel) t1339_ok CertHelpers.gc_nil))))))))
def t238 : CertTree := (.branch false t1079 [(0,t1080),(2,t1081),(3,t1082),(4,t1083),(5,t1084),(6,t1085),(8,t1086),(9,t1087)])
theorem t238_ok : checkTreeNode 12 85 4 [0,1,0,0,0,0,0,3,0,0,2] [] [] t238 = true :=
  CertHelpers.branch_ok (by decide +kernel) t1079_ok
    (CertHelpers.gc_cons (by decide +kernel) t1080_ok (CertHelpers.gc_cons (by decide +kernel) t1081_ok (CertHelpers.gc_cons (by decide +kernel) t1082_ok (CertHelpers.gc_cons (by decide +kernel) t1083_ok (CertHelpers.gc_cons (by decide +kernel) t1084_ok (CertHelpers.gc_cons (by decide +kernel) t1085_ok (CertHelpers.gc_cons (by decide +kernel) t1086_ok (CertHelpers.gc_cons (by decide +kernel) t1087_ok CertHelpers.gc_nil))))))))
def t237 : CertTree := (.branch false t1070 [(0,t1071),(2,t1072),(3,t1073),(4,t1074),(5,t1075),(7,t1076),(8,t1077),(9,t1078)])
theorem t237_ok : checkTreeNode 12 85 4 [0,1,0,0,0,0,3,0,0,0,2] [] [] t237 = true :=
  CertHelpers.branch_ok (by decide +kernel) t1070_ok
    (CertHelpers.gc_cons (by decide +kernel) t1071_ok (CertHelpers.gc_cons (by decide +kernel) t1072_ok (CertHelpers.gc_cons (by decide +kernel) t1073_ok (CertHelpers.gc_cons (by decide +kernel) t1074_ok (CertHelpers.gc_cons (by decide +kernel) t1075_ok (CertHelpers.gc_cons (by decide +kernel) t1076_ok (CertHelpers.gc_cons (by decide +kernel) t1077_ok (CertHelpers.gc_cons (by decide +kernel) t1078_ok CertHelpers.gc_nil))))))))
def t236 : CertTree := (.branch false t1061 [(0,t1062),(2,t1063),(3,t1064),(4,t1065),(6,t1066),(7,t1067),(8,t1068),(9,t1069)])
theorem t236_ok : checkTreeNode 12 85 4 [0,1,0,0,0,3,0,0,0,0,2] [] [] t236 = true :=
  CertHelpers.branch_ok (by decide +kernel) t1061_ok
    (CertHelpers.gc_cons (by decide +kernel) t1062_ok (CertHelpers.gc_cons (by decide +kernel) t1063_ok (CertHelpers.gc_cons (by decide +kernel) t1064_ok (CertHelpers.gc_cons (by decide +kernel) t1065_ok (CertHelpers.gc_cons (by decide +kernel) t1066_ok (CertHelpers.gc_cons (by decide +kernel) t1067_ok (CertHelpers.gc_cons (by decide +kernel) t1068_ok (CertHelpers.gc_cons (by decide +kernel) t1069_ok CertHelpers.gc_nil))))))))
def t235 : CertTree := (.branch false t1052 [(0,t1053),(2,t1054),(3,t1055),(5,t1056),(6,t1057),(7,t1058),(8,t1059),(9,t1060)])
theorem t235_ok : checkTreeNode 12 85 4 [0,1,0,0,3,0,0,0,0,0,2] [] [] t235 = true :=
  CertHelpers.branch_ok (by decide +kernel) t1052_ok
    (CertHelpers.gc_cons (by decide +kernel) t1053_ok (CertHelpers.gc_cons (by decide +kernel) t1054_ok (CertHelpers.gc_cons (by decide +kernel) t1055_ok (CertHelpers.gc_cons (by decide +kernel) t1056_ok (CertHelpers.gc_cons (by decide +kernel) t1057_ok (CertHelpers.gc_cons (by decide +kernel) t1058_ok (CertHelpers.gc_cons (by decide +kernel) t1059_ok (CertHelpers.gc_cons (by decide +kernel) t1060_ok CertHelpers.gc_nil))))))))
def t234 : CertTree := (.branch false t1043 [(0,t1044),(2,t1045),(4,t1046),(5,t1047),(6,t1048),(7,t1049),(8,t1050),(9,t1051)])
theorem t234_ok : checkTreeNode 12 85 4 [0,1,0,3,0,0,0,0,0,0,2] [] [] t234 = true :=
  CertHelpers.branch_ok (by decide +kernel) t1043_ok
    (CertHelpers.gc_cons (by decide +kernel) t1044_ok (CertHelpers.gc_cons (by decide +kernel) t1045_ok (CertHelpers.gc_cons (by decide +kernel) t1046_ok (CertHelpers.gc_cons (by decide +kernel) t1047_ok (CertHelpers.gc_cons (by decide +kernel) t1048_ok (CertHelpers.gc_cons (by decide +kernel) t1049_ok (CertHelpers.gc_cons (by decide +kernel) t1050_ok (CertHelpers.gc_cons (by decide +kernel) t1051_ok CertHelpers.gc_nil))))))))
def t160 : CertTree := (.branch false t929 [(2,t930),(3,t931),(4,t932),(5,t933),(6,t934),(7,t935),(8,t936),(9,t937),(10,t938)])
theorem t160_ok : checkTreeNode 12 85 4 [2,1,0,0,0,0,0,0,0,0,0] [] [] t160 = true :=
  CertHelpers.branch_ok (by decide +kernel) t929_ok
    (CertHelpers.gc_cons (by decide +kernel) t930_ok (CertHelpers.gc_cons (by decide +kernel) t931_ok (CertHelpers.gc_cons (by decide +kernel) t932_ok (CertHelpers.gc_cons (by decide +kernel) t933_ok (CertHelpers.gc_cons (by decide +kernel) t934_ok (CertHelpers.gc_cons (by decide +kernel) t935_ok (CertHelpers.gc_cons (by decide +kernel) t936_ok (CertHelpers.gc_cons (by decide +kernel) t937_ok (CertHelpers.gc_cons (by decide +kernel) t938_ok CertHelpers.gc_nil)))))))))
def t157 : CertTree := (.branch false t902 [(1,t903),(2,t904),(3,t905),(4,t906),(5,t907),(6,t908),(8,t909),(9,t910)])
theorem t157_ok : checkTreeNode 12 85 4 [1,0,0,0,0,0,0,3,0,0,2] [] [] t157 = true :=
  CertHelpers.branch_ok (by decide +kernel) t902_ok
    (CertHelpers.gc_cons (by decide +kernel) t903_ok (CertHelpers.gc_cons (by decide +kernel) t904_ok (CertHelpers.gc_cons (by decide +kernel) t905_ok (CertHelpers.gc_cons (by decide +kernel) t906_ok (CertHelpers.gc_cons (by decide +kernel) t907_ok (CertHelpers.gc_cons (by decide +kernel) t908_ok (CertHelpers.gc_cons (by decide +kernel) t909_ok (CertHelpers.gc_cons (by decide +kernel) t910_ok CertHelpers.gc_nil))))))))
def t156 : CertTree := (.branch false t893 [(1,t894),(2,t895),(3,t896),(4,t897),(5,t898),(7,t899),(8,t900),(9,t901)])
theorem t156_ok : checkTreeNode 12 85 4 [1,0,0,0,0,0,3,0,0,0,2] [] [] t156 = true :=
  CertHelpers.branch_ok (by decide +kernel) t893_ok
    (CertHelpers.gc_cons (by decide +kernel) t894_ok (CertHelpers.gc_cons (by decide +kernel) t895_ok (CertHelpers.gc_cons (by decide +kernel) t896_ok (CertHelpers.gc_cons (by decide +kernel) t897_ok (CertHelpers.gc_cons (by decide +kernel) t898_ok (CertHelpers.gc_cons (by decide +kernel) t899_ok (CertHelpers.gc_cons (by decide +kernel) t900_ok (CertHelpers.gc_cons (by decide +kernel) t901_ok CertHelpers.gc_nil))))))))
def t155 : CertTree := (.branch false t884 [(1,t885),(2,t886),(3,t887),(4,t888),(6,t889),(7,t890),(8,t891),(9,t892)])
theorem t155_ok : checkTreeNode 12 85 4 [1,0,0,0,0,3,0,0,0,0,2] [] [] t155 = true :=
  CertHelpers.branch_ok (by decide +kernel) t884_ok
    (CertHelpers.gc_cons (by decide +kernel) t885_ok (CertHelpers.gc_cons (by decide +kernel) t886_ok (CertHelpers.gc_cons (by decide +kernel) t887_ok (CertHelpers.gc_cons (by decide +kernel) t888_ok (CertHelpers.gc_cons (by decide +kernel) t889_ok (CertHelpers.gc_cons (by decide +kernel) t890_ok (CertHelpers.gc_cons (by decide +kernel) t891_ok (CertHelpers.gc_cons (by decide +kernel) t892_ok CertHelpers.gc_nil))))))))
def t154 : CertTree := (.branch false t875 [(1,t876),(2,t877),(3,t878),(5,t879),(6,t880),(7,t881),(8,t882),(9,t883)])
theorem t154_ok : checkTreeNode 12 85 4 [1,0,0,0,3,0,0,0,0,0,2] [] [] t154 = true :=
  CertHelpers.branch_ok (by decide +kernel) t875_ok
    (CertHelpers.gc_cons (by decide +kernel) t876_ok (CertHelpers.gc_cons (by decide +kernel) t877_ok (CertHelpers.gc_cons (by decide +kernel) t878_ok (CertHelpers.gc_cons (by decide +kernel) t879_ok (CertHelpers.gc_cons (by decide +kernel) t880_ok (CertHelpers.gc_cons (by decide +kernel) t881_ok (CertHelpers.gc_cons (by decide +kernel) t882_ok (CertHelpers.gc_cons (by decide +kernel) t883_ok CertHelpers.gc_nil))))))))
def t153 : CertTree := (.branch false t866 [(1,t867),(2,t868),(4,t869),(5,t870),(6,t871),(7,t872),(8,t873),(9,t874)])
theorem t153_ok : checkTreeNode 12 85 4 [1,0,0,3,0,0,0,0,0,0,2] [] [] t153 = true :=
  CertHelpers.branch_ok (by decide +kernel) t866_ok
    (CertHelpers.gc_cons (by decide +kernel) t867_ok (CertHelpers.gc_cons (by decide +kernel) t868_ok (CertHelpers.gc_cons (by decide +kernel) t869_ok (CertHelpers.gc_cons (by decide +kernel) t870_ok (CertHelpers.gc_cons (by decide +kernel) t871_ok (CertHelpers.gc_cons (by decide +kernel) t872_ok (CertHelpers.gc_cons (by decide +kernel) t873_ok (CertHelpers.gc_cons (by decide +kernel) t874_ok CertHelpers.gc_nil))))))))
def t147 : CertTree := (.branch false t838 [(1,t839),(2,t840),(3,t841),(4,t842),(5,t843),(6,t844),(8,t845),(10,t846)])
theorem t147_ok : checkTreeNode 12 85 4 [1,0,0,0,0,0,0,3,0,2,0] [] [] t147 = true :=
  CertHelpers.branch_ok (by decide +kernel) t838_ok
    (CertHelpers.gc_cons (by decide +kernel) t839_ok (CertHelpers.gc_cons (by decide +kernel) t840_ok (CertHelpers.gc_cons (by decide +kernel) t841_ok (CertHelpers.gc_cons (by decide +kernel) t842_ok (CertHelpers.gc_cons (by decide +kernel) t843_ok (CertHelpers.gc_cons (by decide +kernel) t844_ok (CertHelpers.gc_cons (by decide +kernel) t845_ok (CertHelpers.gc_cons (by decide +kernel) t846_ok CertHelpers.gc_nil))))))))
def t145 : CertTree := (.branch false t820 [(1,t821),(2,t822),(3,t823),(4,t824),(6,t825),(7,t826),(8,t827),(10,t828)])
theorem t145_ok : checkTreeNode 12 85 4 [1,0,0,0,0,3,0,0,0,2,0] [] [] t145 = true :=
  CertHelpers.branch_ok (by decide +kernel) t820_ok
    (CertHelpers.gc_cons (by decide +kernel) t821_ok (CertHelpers.gc_cons (by decide +kernel) t822_ok (CertHelpers.gc_cons (by decide +kernel) t823_ok (CertHelpers.gc_cons (by decide +kernel) t824_ok (CertHelpers.gc_cons (by decide +kernel) t825_ok (CertHelpers.gc_cons (by decide +kernel) t826_ok (CertHelpers.gc_cons (by decide +kernel) t827_ok (CertHelpers.gc_cons (by decide +kernel) t828_ok CertHelpers.gc_nil))))))))
def t69 : CertTree := (.branch false t371 [(2,t372),(3,t373),(4,t374),(5,t375),(6,t376),(7,t377),(8,t378),(9,t379),(10,t380)])
theorem t69_ok : checkTreeNode 12 85 4 [1,2,0,0,0,0,0,0,0,0,0] [] [] t69 = true :=
  CertHelpers.branch_ok (by decide +kernel) t371_ok
    (CertHelpers.gc_cons (by decide +kernel) t372_ok (CertHelpers.gc_cons (by decide +kernel) t373_ok (CertHelpers.gc_cons (by decide +kernel) t374_ok (CertHelpers.gc_cons (by decide +kernel) t375_ok (CertHelpers.gc_cons (by decide +kernel) t376_ok (CertHelpers.gc_cons (by decide +kernel) t377_ok (CertHelpers.gc_cons (by decide +kernel) t378_ok (CertHelpers.gc_cons (by decide +kernel) t379_ok (CertHelpers.gc_cons (by decide +kernel) t380_ok CertHelpers.gc_nil)))))))))
def t64 : CertTree := (.branch false t351 [(1,t352),(2,t353),(3,t354),(4,t355),(6,t356),(7,t357),(8,t358),(9,t359),(10,t360)])
theorem t64_ok : checkTreeNode 12 85 3 [2,0,0,0,0,1,0,0,0,0,0] [] [] t64 = true :=
  CertHelpers.branch_ok (by decide +kernel) t351_ok
    (CertHelpers.gc_cons (by decide +kernel) t352_ok (CertHelpers.gc_cons (by decide +kernel) t353_ok (CertHelpers.gc_cons (by decide +kernel) t354_ok (CertHelpers.gc_cons (by decide +kernel) t355_ok (CertHelpers.gc_cons (by decide +kernel) t356_ok (CertHelpers.gc_cons (by decide +kernel) t357_ok (CertHelpers.gc_cons (by decide +kernel) t358_ok (CertHelpers.gc_cons (by decide +kernel) t359_ok (CertHelpers.gc_cons (by decide +kernel) t360_ok CertHelpers.gc_nil)))))))))
def t62 : CertTree := (.branch false t341 [(0,t342),(1,t343),(2,t344),(3,t345),(5,t346),(6,t347),(7,t348),(8,t349),(9,t350)])
theorem t62_ok : checkTreeNode 12 85 3 [0,0,0,0,1,0,0,0,0,0,2] [] [] t62 = true :=
  CertHelpers.branch_ok (by decide +kernel) t341_ok
    (CertHelpers.gc_cons (by decide +kernel) t342_ok (CertHelpers.gc_cons (by decide +kernel) t343_ok (CertHelpers.gc_cons (by decide +kernel) t344_ok (CertHelpers.gc_cons (by decide +kernel) t345_ok (CertHelpers.gc_cons (by decide +kernel) t346_ok (CertHelpers.gc_cons (by decide +kernel) t347_ok (CertHelpers.gc_cons (by decide +kernel) t348_ok (CertHelpers.gc_cons (by decide +kernel) t349_ok (CertHelpers.gc_cons (by decide +kernel) t350_ok CertHelpers.gc_nil)))))))))
def t42 : CertTree := (.branch false t271 [(1,t272),(2,t273),(4,t274),(5,t275),(6,t276),(7,t277),(8,t278),(9,t279),(10,t280)])
theorem t42_ok : checkTreeNode 12 85 3 [2,0,0,1,0,0,0,0,0,0,0] [] [] t42 = true :=
  CertHelpers.branch_ok (by decide +kernel) t271_ok
    (CertHelpers.gc_cons (by decide +kernel) t272_ok (CertHelpers.gc_cons (by decide +kernel) t273_ok (CertHelpers.gc_cons (by decide +kernel) t274_ok (CertHelpers.gc_cons (by decide +kernel) t275_ok (CertHelpers.gc_cons (by decide +kernel) t276_ok (CertHelpers.gc_cons (by decide +kernel) t277_ok (CertHelpers.gc_cons (by decide +kernel) t278_ok (CertHelpers.gc_cons (by decide +kernel) t279_ok (CertHelpers.gc_cons (by decide +kernel) t280_ok CertHelpers.gc_nil)))))))))
def t40 : CertTree := (.branch false t261 [(0,t262),(1,t263),(3,t264),(4,t265),(5,t266),(6,t267),(7,t268),(8,t269),(9,t270)])
theorem t40_ok : checkTreeNode 12 85 3 [0,0,1,0,0,0,0,0,0,0,2] [] [] t40 = true :=
  CertHelpers.branch_ok (by decide +kernel) t261_ok
    (CertHelpers.gc_cons (by decide +kernel) t262_ok (CertHelpers.gc_cons (by decide +kernel) t263_ok (CertHelpers.gc_cons (by decide +kernel) t264_ok (CertHelpers.gc_cons (by decide +kernel) t265_ok (CertHelpers.gc_cons (by decide +kernel) t266_ok (CertHelpers.gc_cons (by decide +kernel) t267_ok (CertHelpers.gc_cons (by decide +kernel) t268_ok (CertHelpers.gc_cons (by decide +kernel) t269_ok (CertHelpers.gc_cons (by decide +kernel) t270_ok CertHelpers.gc_nil)))))))))
def t27 : CertTree := (.branch false t211 [(0,t212),(2,t213),(3,t214),(4,t215),(5,t216),(6,t217),(7,t218),(9,t219),(10,t220)])
theorem t27_ok : checkTreeNode 12 85 3 [0,1,0,0,0,0,0,0,2,0,0] [] [] t27 = true :=
  CertHelpers.branch_ok (by decide +kernel) t211_ok
    (CertHelpers.gc_cons (by decide +kernel) t212_ok (CertHelpers.gc_cons (by decide +kernel) t213_ok (CertHelpers.gc_cons (by decide +kernel) t214_ok (CertHelpers.gc_cons (by decide +kernel) t215_ok (CertHelpers.gc_cons (by decide +kernel) t216_ok (CertHelpers.gc_cons (by decide +kernel) t217_ok (CertHelpers.gc_cons (by decide +kernel) t218_ok (CertHelpers.gc_cons (by decide +kernel) t219_ok (CertHelpers.gc_cons (by decide +kernel) t220_ok CertHelpers.gc_nil)))))))))
def t25 : CertTree := (.branch false t191 [(0,t192),(2,t193),(3,t194),(4,t195),(5,t196),(7,t197),(8,t198),(9,t199),(10,t200)])
theorem t25_ok : checkTreeNode 12 85 3 [0,1,0,0,0,0,2,0,0,0,0] [] [] t25 = true :=
  CertHelpers.branch_ok (by decide +kernel) t191_ok
    (CertHelpers.gc_cons (by decide +kernel) t192_ok (CertHelpers.gc_cons (by decide +kernel) t193_ok (CertHelpers.gc_cons (by decide +kernel) t194_ok (CertHelpers.gc_cons (by decide +kernel) t195_ok (CertHelpers.gc_cons (by decide +kernel) t196_ok (CertHelpers.gc_cons (by decide +kernel) t197_ok (CertHelpers.gc_cons (by decide +kernel) t198_ok (CertHelpers.gc_cons (by decide +kernel) t199_ok (CertHelpers.gc_cons (by decide +kernel) t200_ok CertHelpers.gc_nil)))))))))
def t24 : CertTree := (.branch false t181 [(0,t182),(2,t183),(3,t184),(4,t185),(6,t186),(7,t187),(8,t188),(9,t189),(10,t190)])
theorem t24_ok : checkTreeNode 12 85 3 [0,1,0,0,0,2,0,0,0,0,0] [] [] t24 = true :=
  CertHelpers.branch_ok (by decide +kernel) t181_ok
    (CertHelpers.gc_cons (by decide +kernel) t182_ok (CertHelpers.gc_cons (by decide +kernel) t183_ok (CertHelpers.gc_cons (by decide +kernel) t184_ok (CertHelpers.gc_cons (by decide +kernel) t185_ok (CertHelpers.gc_cons (by decide +kernel) t186_ok (CertHelpers.gc_cons (by decide +kernel) t187_ok (CertHelpers.gc_cons (by decide +kernel) t188_ok (CertHelpers.gc_cons (by decide +kernel) t189_ok (CertHelpers.gc_cons (by decide +kernel) t190_ok CertHelpers.gc_nil)))))))))
def t23 : CertTree := (.branch false t171 [(0,t172),(2,t173),(3,t174),(5,t175),(6,t176),(7,t177),(8,t178),(9,t179),(10,t180)])
theorem t23_ok : checkTreeNode 12 85 3 [0,1,0,0,2,0,0,0,0,0,0] [] [] t23 = true :=
  CertHelpers.branch_ok (by decide +kernel) t171_ok
    (CertHelpers.gc_cons (by decide +kernel) t172_ok (CertHelpers.gc_cons (by decide +kernel) t173_ok (CertHelpers.gc_cons (by decide +kernel) t174_ok (CertHelpers.gc_cons (by decide +kernel) t175_ok (CertHelpers.gc_cons (by decide +kernel) t176_ok (CertHelpers.gc_cons (by decide +kernel) t177_ok (CertHelpers.gc_cons (by decide +kernel) t178_ok (CertHelpers.gc_cons (by decide +kernel) t179_ok (CertHelpers.gc_cons (by decide +kernel) t180_ok CertHelpers.gc_nil)))))))))
def t16 : CertTree := (.branch false t130 [(1,t131),(2,t132),(3,t133),(4,t134),(5,t135),(6,t136),(7,t137),(9,t138),(10,t139)])
theorem t16_ok : checkTreeNode 12 85 3 [1,0,0,0,0,0,0,0,2,0,0] [] [] t16 = true :=
  CertHelpers.branch_ok (by decide +kernel) t130_ok
    (CertHelpers.gc_cons (by decide +kernel) t131_ok (CertHelpers.gc_cons (by decide +kernel) t132_ok (CertHelpers.gc_cons (by decide +kernel) t133_ok (CertHelpers.gc_cons (by decide +kernel) t134_ok (CertHelpers.gc_cons (by decide +kernel) t135_ok (CertHelpers.gc_cons (by decide +kernel) t136_ok (CertHelpers.gc_cons (by decide +kernel) t137_ok (CertHelpers.gc_cons (by decide +kernel) t138_ok (CertHelpers.gc_cons (by decide +kernel) t139_ok CertHelpers.gc_nil)))))))))
end Pure12L85
