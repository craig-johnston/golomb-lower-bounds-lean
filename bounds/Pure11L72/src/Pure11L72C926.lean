import CertHelpers
import Pure11L72C0
import Pure11L72C14
import Pure11L72C15
import Pure11L72C16
import Pure11L72C17
import Pure11L72C18
import Pure11L72C23
import Pure11L72C24
import Pure11L72C25
import Pure11L72C27
import Pure11L72C28
import Pure11L72C29
import Pure11L72C37
import Pure11L72C38
import Pure11L72C39
import Pure11L72C40
import Pure11L72C41
import Pure11L72C42
import Pure11L72C58
import Pure11L72C59
import Pure11L72C60
import Pure11L72C61
import Pure11L72C62
import Pure11L72C63
import Pure11L72C64
import Pure11L72C65
import Pure11L72C66
import Pure11L72C67
import Pure11L72C68
import Pure11L72C69
import Pure11L72C70
import Pure11L72C80
import Pure11L72C81
import Pure11L72C82
import Pure11L72C99
import Pure11L72C100
import Pure11L72C101
import Pure11L72C102
import Pure11L72C103
import Pure11L72C104
import Pure11L72C105
import Pure11L72C107
import Pure11L72C108
import Pure11L72C109
import Pure11L72C110
import Pure11L72C120
import Pure11L72C121
import Pure11L72C122
import Pure11L72C123
import Pure11L72C153
import Pure11L72C154
import Pure11L72C155
import Pure11L72C156
import Pure11L72C157
import Pure11L72C243
import Pure11L72C244
import Pure11L72C245
import Pure11L72C246
import Pure11L72C247
import Pure11L72C248
import Pure11L72C260
import Pure11L72C261
import Pure11L72C264
import Pure11L72C265
import Pure11L72C287
import Pure11L72C288
import Pure11L72C289
import Pure11L72C290
import Pure11L72C297
import Pure11L72C298
import Pure11L72C299
import Pure11L72C303
import Pure11L72C304
import Pure11L72C305
import Pure11L72C309
import Pure11L72C310
import Pure11L72C311
import Pure11L72C312
import Pure11L72C330
import Pure11L72C331
import Pure11L72C332
import Pure11L72C333
import Pure11L72C334
import Pure11L72C335
import Pure11L72C336
import Pure11L72C337
import Pure11L72C339
import Pure11L72C340
import Pure11L72C341
import Pure11L72C357
import Pure11L72C358
import Pure11L72C359
import Pure11L72C360
import Pure11L72C361
import Pure11L72C362
import Pure11L72C363
import Pure11L72C364
import Pure11L72C365
import Pure11L72C375
import Pure11L72C376
import Pure11L72C377
import Pure11L72C378
import Pure11L72C379
import Pure11L72C380
import Pure11L72C381
import Pure11L72C382
import Pure11L72C383
import Pure11L72C384
import Pure11L72C385
import Pure11L72C386
import Pure11L72C387
import Pure11L72C388
import Pure11L72C389
import Pure11L72C390
import Pure11L72C391
import Pure11L72C392
import Pure11L72C393
import Pure11L72C394
import Pure11L72C395
import Pure11L72C396
import Pure11L72C397
import Pure11L72C403
import Pure11L72C404
import Pure11L72C405
import Pure11L72C406
import Pure11L72C417
import Pure11L72C418
import Pure11L72C419
import Pure11L72C428
import Pure11L72C429
import Pure11L72C430
import Pure11L72C431
import Pure11L72C432
import Pure11L72C443
import Pure11L72C444
import Pure11L72C445
import Pure11L72C446
import Pure11L72C447
import Pure11L72C456
import Pure11L72C457
import Pure11L72C458
import Pure11L72C459
import Pure11L72C465
import Pure11L72C466
import Pure11L72C476
import Pure11L72C530
import Pure11L72C531
import Pure11L72C532
import Pure11L72C533
import Pure11L72C534
import Pure11L72C535
import Pure11L72C536
import Pure11L72C537
import Pure11L72C538
import Pure11L72C539
import Pure11L72C540
import Pure11L72C541
import Pure11L72C542
import Pure11L72C543
import Pure11L72C544
import Pure11L72C545
import Pure11L72C546
import Pure11L72C547
import Pure11L72C548
import Pure11L72C549
import Pure11L72C550
import Pure11L72C551
import Pure11L72C552
import Pure11L72C553
import Pure11L72C554
import Pure11L72C555
import Pure11L72C556
import Pure11L72C557
import Pure11L72C558
import Pure11L72C559
import Pure11L72C560
import Pure11L72C561
import Pure11L72C562
import Pure11L72C563
import Pure11L72C564
import Pure11L72C565
import Pure11L72C566
import Pure11L72C567
import Pure11L72C568
import Pure11L72C925

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000

namespace Pure11L72
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge
open LeapsInBounds.Golomb
def t12054 : CertTree := (.advance 0 2 t28832)
theorem t12054_ok : checkTreeNode 11 72 7 [1,6,0,4,0,0,0,0,3,2] [] [] t12054 = true :=
  CertHelpers.adv_ok (by decide +kernel) t28832_ok
def t3529 : CertTree := (.advance 7 9 t11050)
theorem t3529_ok : checkTreeNode 11 72 6 [1,0,0,0,0,0,0,4,2,3] [] [] t3529 = true :=
  CertHelpers.adv_ok (by decide +kernel) t11050_ok
def t1969 : CertTree := (.advance 8 10 t6916)
theorem t1969_ok : checkTreeNode 11 72 5 [0,4,0,0,1,0,0,0,3,2] [] [] t1969 = true :=
  CertHelpers.adv_ok (by decide +kernel) t6916_ok
def t1968 : CertTree := (.advance 8 10 t6915)
theorem t1968_ok : checkTreeNode 11 72 5 [4,0,0,0,1,0,0,0,3,2] [] [] t1968 = true :=
  CertHelpers.adv_ok (by decide +kernel) t6915_ok
def t1918 : CertTree := (.advance 8 10 t6737)
theorem t1918_ok : checkTreeNode 11 72 5 [4,0,0,0,1,0,0,0,2,3] [] [] t1918 = true :=
  CertHelpers.adv_ok (by decide +kernel) t6737_ok
def t1740 : CertTree := (.advance 0 2 t6257)
theorem t1740_ok : checkTreeNode 11 72 5 [3,2,0,0,1,0,0,0,0,4] [] [] t1740 = true :=
  CertHelpers.adv_ok (by decide +kernel) t6257_ok
def t1690 : CertTree := (.advance 0 2 t6065)
theorem t1690_ok : checkTreeNode 11 72 5 [2,3,0,0,1,0,0,0,0,4] [] [] t1690 = true :=
  CertHelpers.adv_ok (by decide +kernel) t6065_ok
def t1689 : CertTree := (.advance 0 2 t6064)
theorem t1689_ok : checkTreeNode 11 72 5 [2,3,0,0,1,0,0,0,4,0] [] [] t1689 = true :=
  CertHelpers.adv_ok (by decide +kernel) t6064_ok
def t1676 : CertTree := (.advance 8 10 t6058)
theorem t1676_ok : checkTreeNode 11 72 5 [4,0,0,1,0,0,0,0,3,2] [] [] t1676 = true :=
  CertHelpers.adv_ok (by decide +kernel) t6058_ok
def t1637 : CertTree := (.advance 3 5 t5915)
theorem t1637_ok : checkTreeNode 11 72 5 [3,0,0,1,4,0,0,0,0,2] [] [] t1637 = true :=
  CertHelpers.adv_ok (by decide +kernel) t5915_ok
def t1627 : CertTree := (.advance 8 10 t5903)
theorem t1627_ok : checkTreeNode 11 72 5 [4,0,0,1,0,0,0,0,2,3] [] [] t1627 = true :=
  CertHelpers.adv_ok (by decide +kernel) t5903_ok
def t1465 : CertTree := (.advance 0 2 t5488)
theorem t1465_ok : checkTreeNode 11 72 5 [3,2,0,1,0,0,0,0,0,4] [] [] t1465 = true :=
  CertHelpers.adv_ok (by decide +kernel) t5488_ok
def t1453 : CertTree := (.advance 3 5 t5455)
theorem t1453_ok : checkTreeNode 11 72 5 [2,0,0,1,4,0,0,0,0,3] [] [] t1453 = true :=
  CertHelpers.adv_ok (by decide +kernel) t5455_ok
def t1416 : CertTree := (.advance 0 2 t5311)
theorem t1416_ok : checkTreeNode 11 72 5 [2,3,0,1,0,0,0,0,0,4] [] [] t1416 = true :=
  CertHelpers.adv_ok (by decide +kernel) t5311_ok
def t1415 : CertTree := (.advance 0 2 t5310)
theorem t1415_ok : checkTreeNode 11 72 5 [2,3,0,1,0,0,0,0,4,0] [] [] t1415 = true :=
  CertHelpers.adv_ok (by decide +kernel) t5310_ok
def t1402 : CertTree := (.advance 8 10 t5303)
theorem t1402_ok : checkTreeNode 11 72 5 [4,0,1,0,0,0,0,0,3,2] [] [] t1402 = true :=
  CertHelpers.adv_ok (by decide +kernel) t5303_ok
def t1353 : CertTree := (.advance 8 10 t5132)
theorem t1353_ok : checkTreeNode 11 72 5 [4,0,1,0,0,0,0,0,2,3] [] [] t1353 = true :=
  CertHelpers.adv_ok (by decide +kernel) t5132_ok
def t1134 : CertTree := (.advance 8 10 t4512)
theorem t1134_ok : checkTreeNode 11 72 5 [0,1,0,0,0,0,4,0,3,2] [] [] t1134 = true :=
  CertHelpers.adv_ok (by decide +kernel) t4512_ok
def t1133 : CertTree := (.advance 8 10 t4511)
theorem t1133_ok : checkTreeNode 11 72 5 [0,1,0,0,0,4,0,0,3,2] [] [] t1133 = true :=
  CertHelpers.adv_ok (by decide +kernel) t4511_ok
def t1132 : CertTree := (.advance 8 10 t4510)
theorem t1132_ok : checkTreeNode 11 72 5 [0,1,0,0,4,0,0,0,3,2] [] [] t1132 = true :=
  CertHelpers.adv_ok (by decide +kernel) t4510_ok
def t1131 : CertTree := (.advance 8 10 t4509)
theorem t1131_ok : checkTreeNode 11 72 5 [0,1,0,4,0,0,0,0,3,2] [] [] t1131 = true :=
  CertHelpers.adv_ok (by decide +kernel) t4509_ok
def t1121 : CertTree := (.advance 0 2 t4479)
theorem t1121_ok : checkTreeNode 11 72 5 [4,1,0,0,0,0,0,3,0,2] [] [] t1121 = true :=
  CertHelpers.adv_ok (by decide +kernel) t4479_ok
def t1113 : CertTree := (.advance 0 2 t4442)
theorem t1113_ok : checkTreeNode 11 72 5 [4,1,0,0,0,0,3,0,0,2] [] [] t1113 = true :=
  CertHelpers.adv_ok (by decide +kernel) t4442_ok
def t1105 : CertTree := (.advance 0 2 t4405)
theorem t1105_ok : checkTreeNode 11 72 5 [4,1,0,0,0,3,0,0,0,2] [] [] t1105 = true :=
  CertHelpers.adv_ok (by decide +kernel) t4405_ok
def t1097 : CertTree := (.advance 0 2 t4368)
theorem t1097_ok : checkTreeNode 11 72 5 [4,1,0,0,3,0,0,0,0,2] [] [] t1097 = true :=
  CertHelpers.adv_ok (by decide +kernel) t4368_ok
def t1089 : CertTree := (.advance 0 2 t4332)
theorem t1089_ok : checkTreeNode 11 72 5 [4,1,0,3,0,0,0,0,0,2] [] [] t1089 = true :=
  CertHelpers.adv_ok (by decide +kernel) t4332_ok
def t1086 : CertTree := (.branch false t4316 [(2,t4317),(3,t4318),(4,t4319),(5,t4320),(6,t4321),(7,t4322),(8,t4323)])
theorem t1086_ok : checkTreeNode 11 72 5 [3,1,0,0,0,0,0,0,0,2] [] [] t1086 = true :=
  CertHelpers.branch_ok (by decide +kernel) t4316_ok
    (CertHelpers.gc_cons (by decide +kernel) t4317_ok (CertHelpers.gc_cons (by decide +kernel) t4318_ok (CertHelpers.gc_cons (by decide +kernel) t4319_ok (CertHelpers.gc_cons (by decide +kernel) t4320_ok (CertHelpers.gc_cons (by decide +kernel) t4321_ok (CertHelpers.gc_cons (by decide +kernel) t4322_ok (CertHelpers.gc_cons (by decide +kernel) t4323_ok CertHelpers.gc_nil)))))))
def t1084 : CertTree := (.advance 8 10 t4315)
theorem t1084_ok : checkTreeNode 11 72 5 [0,1,0,0,0,0,4,0,2,3] [] [] t1084 = true :=
  CertHelpers.adv_ok (by decide +kernel) t4315_ok
def t1083 : CertTree := (.advance 8 10 t4314)
theorem t1083_ok : checkTreeNode 11 72 5 [0,1,0,0,0,4,0,0,2,3] [] [] t1083 = true :=
  CertHelpers.adv_ok (by decide +kernel) t4314_ok
def t1082 : CertTree := (.advance 8 10 t4313)
theorem t1082_ok : checkTreeNode 11 72 5 [0,1,0,0,4,0,0,0,2,3] [] [] t1082 = true :=
  CertHelpers.adv_ok (by decide +kernel) t4313_ok
def t1081 : CertTree := (.advance 8 10 t4312)
theorem t1081_ok : checkTreeNode 11 72 5 [0,1,0,4,0,0,0,0,2,3] [] [] t1081 = true :=
  CertHelpers.adv_ok (by decide +kernel) t4312_ok
def t1045 : CertTree := (.branch false t4244 [(2,t4245),(3,t4246),(4,t4247),(5,t4248),(6,t4249),(7,t4250),(9,t4251)])
theorem t1045_ok : checkTreeNode 11 72 5 [3,1,0,0,0,0,0,0,2,0] [] [] t1045 = true :=
  CertHelpers.branch_ok (by decide +kernel) t4244_ok
    (CertHelpers.gc_cons (by decide +kernel) t4245_ok (CertHelpers.gc_cons (by decide +kernel) t4246_ok (CertHelpers.gc_cons (by decide +kernel) t4247_ok (CertHelpers.gc_cons (by decide +kernel) t4248_ok (CertHelpers.gc_cons (by decide +kernel) t4249_ok (CertHelpers.gc_cons (by decide +kernel) t4250_ok (CertHelpers.gc_cons (by decide +kernel) t4251_ok CertHelpers.gc_nil)))))))
def t1038 : CertTree := (.advance 0 2 t4222)
theorem t1038_ok : checkTreeNode 11 72 5 [4,1,0,0,0,0,0,2,0,3] [] [] t1038 = true :=
  CertHelpers.adv_ok (by decide +kernel) t4222_ok
def t1012 : CertTree := (.branch false t4190 [(2,t4191),(3,t4192),(4,t4193),(5,t4194),(6,t4195),(8,t4196),(9,t4197)])
theorem t1012_ok : checkTreeNode 11 72 5 [3,1,0,0,0,0,0,2,0,0] [] [] t1012 = true :=
  CertHelpers.branch_ok (by decide +kernel) t4190_ok
    (CertHelpers.gc_cons (by decide +kernel) t4191_ok (CertHelpers.gc_cons (by decide +kernel) t4192_ok (CertHelpers.gc_cons (by decide +kernel) t4193_ok (CertHelpers.gc_cons (by decide +kernel) t4194_ok (CertHelpers.gc_cons (by decide +kernel) t4195_ok (CertHelpers.gc_cons (by decide +kernel) t4196_ok (CertHelpers.gc_cons (by decide +kernel) t4197_ok CertHelpers.gc_nil)))))))
def t1005 : CertTree := (.advance 0 2 t4160)
theorem t1005_ok : checkTreeNode 11 72 5 [4,1,0,0,0,0,2,0,0,3] [] [] t1005 = true :=
  CertHelpers.adv_ok (by decide +kernel) t4160_ok
def t971 : CertTree := (.branch false t4114 [(2,t4115),(3,t4116),(4,t4117),(5,t4118),(7,t4119),(8,t4120),(9,t4121)])
theorem t971_ok : checkTreeNode 11 72 5 [3,1,0,0,0,0,2,0,0,0] [] [] t971 = true :=
  CertHelpers.branch_ok (by decide +kernel) t4114_ok
    (CertHelpers.gc_cons (by decide +kernel) t4115_ok (CertHelpers.gc_cons (by decide +kernel) t4116_ok (CertHelpers.gc_cons (by decide +kernel) t4117_ok (CertHelpers.gc_cons (by decide +kernel) t4118_ok (CertHelpers.gc_cons (by decide +kernel) t4119_ok (CertHelpers.gc_cons (by decide +kernel) t4120_ok (CertHelpers.gc_cons (by decide +kernel) t4121_ok CertHelpers.gc_nil)))))))
def t964 : CertTree := (.advance 0 2 t4077)
theorem t964_ok : checkTreeNode 11 72 5 [4,1,0,0,0,2,0,0,0,3] [] [] t964 = true :=
  CertHelpers.adv_ok (by decide +kernel) t4077_ok
def t930 : CertTree := (.branch false t4030 [(2,t4031),(3,t4032),(4,t4033),(6,t4034),(7,t4035),(8,t4036),(9,t4037)])
theorem t930_ok : checkTreeNode 11 72 5 [3,1,0,0,0,2,0,0,0,0] [] [] t930 = true :=
  CertHelpers.branch_ok (by decide +kernel) t4030_ok
    (CertHelpers.gc_cons (by decide +kernel) t4031_ok (CertHelpers.gc_cons (by decide +kernel) t4032_ok (CertHelpers.gc_cons (by decide +kernel) t4033_ok (CertHelpers.gc_cons (by decide +kernel) t4034_ok (CertHelpers.gc_cons (by decide +kernel) t4035_ok (CertHelpers.gc_cons (by decide +kernel) t4036_ok (CertHelpers.gc_cons (by decide +kernel) t4037_ok CertHelpers.gc_nil)))))))
def t923 : CertTree := (.advance 0 2 t3993)
theorem t923_ok : checkTreeNode 11 72 5 [4,1,0,0,2,0,0,0,0,3] [] [] t923 = true :=
  CertHelpers.adv_ok (by decide +kernel) t3993_ok
def t897 : CertTree := (.branch false t3947 [(2,t3948),(3,t3949),(5,t3950),(6,t3951),(7,t3952),(8,t3953),(9,t3954)])
theorem t897_ok : checkTreeNode 11 72 5 [3,1,0,0,2,0,0,0,0,0] [] [] t897 = true :=
  CertHelpers.branch_ok (by decide +kernel) t3947_ok
    (CertHelpers.gc_cons (by decide +kernel) t3948_ok (CertHelpers.gc_cons (by decide +kernel) t3949_ok (CertHelpers.gc_cons (by decide +kernel) t3950_ok (CertHelpers.gc_cons (by decide +kernel) t3951_ok (CertHelpers.gc_cons (by decide +kernel) t3952_ok (CertHelpers.gc_cons (by decide +kernel) t3953_ok (CertHelpers.gc_cons (by decide +kernel) t3954_ok CertHelpers.gc_nil)))))))
def t890 : CertTree := (.advance 0 2 t3911)
theorem t890_ok : checkTreeNode 11 72 5 [4,1,0,2,0,0,0,0,0,3] [] [] t890 = true :=
  CertHelpers.adv_ok (by decide +kernel) t3911_ok
def t856 : CertTree := (.branch false t3858 [(2,t3859),(4,t3860),(5,t3861),(6,t3862),(7,t3863),(8,t3864),(9,t3865)])
theorem t856_ok : checkTreeNode 11 72 5 [3,1,0,2,0,0,0,0,0,0] [] [] t856 = true :=
  CertHelpers.branch_ok (by decide +kernel) t3858_ok
    (CertHelpers.gc_cons (by decide +kernel) t3859_ok (CertHelpers.gc_cons (by decide +kernel) t3860_ok (CertHelpers.gc_cons (by decide +kernel) t3861_ok (CertHelpers.gc_cons (by decide +kernel) t3862_ok (CertHelpers.gc_cons (by decide +kernel) t3863_ok (CertHelpers.gc_cons (by decide +kernel) t3864_ok (CertHelpers.gc_cons (by decide +kernel) t3865_ok CertHelpers.gc_nil)))))))
def t855 : CertTree := (.branch false t3850 [(2,t3851),(3,t3852),(4,t3853),(5,t3854),(6,t3855),(7,t3856),(8,t3857)])
theorem t855_ok : checkTreeNode 11 72 5 [2,1,0,0,0,0,0,0,0,4] [] [] t855 = true :=
  CertHelpers.branch_ok (by decide +kernel) t3850_ok
    (CertHelpers.gc_cons (by decide +kernel) t3851_ok (CertHelpers.gc_cons (by decide +kernel) t3852_ok (CertHelpers.gc_cons (by decide +kernel) t3853_ok (CertHelpers.gc_cons (by decide +kernel) t3854_ok (CertHelpers.gc_cons (by decide +kernel) t3855_ok (CertHelpers.gc_cons (by decide +kernel) t3856_ok (CertHelpers.gc_cons (by decide +kernel) t3857_ok CertHelpers.gc_nil)))))))
def t854 : CertTree := (.branch false t3842 [(2,t3843),(3,t3844),(4,t3845),(5,t3846),(6,t3847),(7,t3848),(9,t3849)])
theorem t854_ok : checkTreeNode 11 72 5 [2,1,0,0,0,0,0,0,4,0] [] [] t854 = true :=
  CertHelpers.branch_ok (by decide +kernel) t3842_ok
    (CertHelpers.gc_cons (by decide +kernel) t3843_ok (CertHelpers.gc_cons (by decide +kernel) t3844_ok (CertHelpers.gc_cons (by decide +kernel) t3845_ok (CertHelpers.gc_cons (by decide +kernel) t3846_ok (CertHelpers.gc_cons (by decide +kernel) t3847_ok (CertHelpers.gc_cons (by decide +kernel) t3848_ok (CertHelpers.gc_cons (by decide +kernel) t3849_ok CertHelpers.gc_nil)))))))
def t853 : CertTree := (.branch false t3834 [(2,t3835),(3,t3836),(4,t3837),(5,t3838),(6,t3839),(8,t3840),(9,t3841)])
theorem t853_ok : checkTreeNode 11 72 5 [2,1,0,0,0,0,0,4,0,0] [] [] t853 = true :=
  CertHelpers.branch_ok (by decide +kernel) t3834_ok
    (CertHelpers.gc_cons (by decide +kernel) t3835_ok (CertHelpers.gc_cons (by decide +kernel) t3836_ok (CertHelpers.gc_cons (by decide +kernel) t3837_ok (CertHelpers.gc_cons (by decide +kernel) t3838_ok (CertHelpers.gc_cons (by decide +kernel) t3839_ok (CertHelpers.gc_cons (by decide +kernel) t3840_ok (CertHelpers.gc_cons (by decide +kernel) t3841_ok CertHelpers.gc_nil)))))))
def t852 : CertTree := (.branch false t3826 [(2,t3827),(3,t3828),(4,t3829),(5,t3830),(7,t3831),(8,t3832),(9,t3833)])
theorem t852_ok : checkTreeNode 11 72 5 [2,1,0,0,0,0,4,0,0,0] [] [] t852 = true :=
  CertHelpers.branch_ok (by decide +kernel) t3826_ok
    (CertHelpers.gc_cons (by decide +kernel) t3827_ok (CertHelpers.gc_cons (by decide +kernel) t3828_ok (CertHelpers.gc_cons (by decide +kernel) t3829_ok (CertHelpers.gc_cons (by decide +kernel) t3830_ok (CertHelpers.gc_cons (by decide +kernel) t3831_ok (CertHelpers.gc_cons (by decide +kernel) t3832_ok (CertHelpers.gc_cons (by decide +kernel) t3833_ok CertHelpers.gc_nil)))))))
def t851 : CertTree := (.branch false t3818 [(2,t3819),(3,t3820),(4,t3821),(6,t3822),(7,t3823),(8,t3824),(9,t3825)])
theorem t851_ok : checkTreeNode 11 72 5 [2,1,0,0,0,4,0,0,0,0] [] [] t851 = true :=
  CertHelpers.branch_ok (by decide +kernel) t3818_ok
    (CertHelpers.gc_cons (by decide +kernel) t3819_ok (CertHelpers.gc_cons (by decide +kernel) t3820_ok (CertHelpers.gc_cons (by decide +kernel) t3821_ok (CertHelpers.gc_cons (by decide +kernel) t3822_ok (CertHelpers.gc_cons (by decide +kernel) t3823_ok (CertHelpers.gc_cons (by decide +kernel) t3824_ok (CertHelpers.gc_cons (by decide +kernel) t3825_ok CertHelpers.gc_nil)))))))
def t850 : CertTree := (.branch false t3810 [(2,t3811),(3,t3812),(5,t3813),(6,t3814),(7,t3815),(8,t3816),(9,t3817)])
theorem t850_ok : checkTreeNode 11 72 5 [2,1,0,0,4,0,0,0,0,0] [] [] t850 = true :=
  CertHelpers.branch_ok (by decide +kernel) t3810_ok
    (CertHelpers.gc_cons (by decide +kernel) t3811_ok (CertHelpers.gc_cons (by decide +kernel) t3812_ok (CertHelpers.gc_cons (by decide +kernel) t3813_ok (CertHelpers.gc_cons (by decide +kernel) t3814_ok (CertHelpers.gc_cons (by decide +kernel) t3815_ok (CertHelpers.gc_cons (by decide +kernel) t3816_ok (CertHelpers.gc_cons (by decide +kernel) t3817_ok CertHelpers.gc_nil)))))))
def t849 : CertTree := (.branch false t3802 [(2,t3803),(4,t3804),(5,t3805),(6,t3806),(7,t3807),(8,t3808),(9,t3809)])
theorem t849_ok : checkTreeNode 11 72 5 [2,1,0,4,0,0,0,0,0,0] [] [] t849 = true :=
  CertHelpers.branch_ok (by decide +kernel) t3802_ok
    (CertHelpers.gc_cons (by decide +kernel) t3803_ok (CertHelpers.gc_cons (by decide +kernel) t3804_ok (CertHelpers.gc_cons (by decide +kernel) t3805_ok (CertHelpers.gc_cons (by decide +kernel) t3806_ok (CertHelpers.gc_cons (by decide +kernel) t3807_ok (CertHelpers.gc_cons (by decide +kernel) t3808_ok (CertHelpers.gc_cons (by decide +kernel) t3809_ok CertHelpers.gc_nil)))))))
def t846 : CertTree := (.advance 8 10 t3801)
theorem t846_ok : checkTreeNode 11 72 5 [1,0,0,0,0,0,0,4,3,2] [] [] t846 = true :=
  CertHelpers.adv_ok (by decide +kernel) t3801_ok
def t845 : CertTree := (.advance 8 10 t3800)
theorem t845_ok : checkTreeNode 11 72 5 [1,0,0,0,0,0,4,0,3,2] [] [] t845 = true :=
  CertHelpers.adv_ok (by decide +kernel) t3800_ok
def t844 : CertTree := (.advance 8 10 t3799)
theorem t844_ok : checkTreeNode 11 72 5 [1,0,0,0,0,4,0,0,3,2] [] [] t844 = true :=
  CertHelpers.adv_ok (by decide +kernel) t3799_ok
def t843 : CertTree := (.advance 8 10 t3798)
theorem t843_ok : checkTreeNode 11 72 5 [1,0,0,0,4,0,0,0,3,2] [] [] t843 = true :=
  CertHelpers.adv_ok (by decide +kernel) t3798_ok
def t841 : CertTree := (.advance 8 10 t3796)
theorem t841_ok : checkTreeNode 11 72 5 [1,0,4,0,0,0,0,0,3,2] [] [] t841 = true :=
  CertHelpers.adv_ok (by decide +kernel) t3796_ok
def t832 : CertTree := (.advance 0 2 t3753)
theorem t832_ok : checkTreeNode 11 72 5 [1,4,0,0,0,0,0,3,0,2] [] [] t832 = true :=
  CertHelpers.adv_ok (by decide +kernel) t3753_ok
def t824 : CertTree := (.advance 0 2 t3710)
theorem t824_ok : checkTreeNode 11 72 5 [1,4,0,0,0,0,3,0,0,2] [] [] t824 = true :=
  CertHelpers.adv_ok (by decide +kernel) t3710_ok
def t816 : CertTree := (.advance 0 2 t3667)
theorem t816_ok : checkTreeNode 11 72 5 [1,4,0,0,0,3,0,0,0,2] [] [] t816 = true :=
  CertHelpers.adv_ok (by decide +kernel) t3667_ok
def t808 : CertTree := (.advance 0 2 t3624)
theorem t808_ok : checkTreeNode 11 72 5 [1,4,0,0,3,0,0,0,0,2] [] [] t808 = true :=
  CertHelpers.adv_ok (by decide +kernel) t3624_ok
def t800 : CertTree := (.advance 0 2 t3581)
theorem t800_ok : checkTreeNode 11 72 5 [1,4,0,3,0,0,0,0,0,2] [] [] t800 = true :=
  CertHelpers.adv_ok (by decide +kernel) t3581_ok
def t792 : CertTree := (.advance 0 2 t3538)
theorem t792_ok : checkTreeNode 11 72 5 [1,4,3,0,0,0,0,0,0,2] [] [] t792 = true :=
  CertHelpers.adv_ok (by decide +kernel) t3538_ok
def t790 : CertTree := (.branch false t3530 [(2,t3531),(3,t3532),(4,t3533),(5,t3534),(6,t3535),(7,t3536),(8,t3537)])
theorem t790_ok : checkTreeNode 11 72 5 [1,3,0,0,0,0,0,0,0,2] [] [] t790 = true :=
  CertHelpers.branch_ok (by decide +kernel) t3530_ok
    (CertHelpers.gc_cons (by decide +kernel) t3531_ok (CertHelpers.gc_cons (by decide +kernel) t3532_ok (CertHelpers.gc_cons (by decide +kernel) t3533_ok (CertHelpers.gc_cons (by decide +kernel) t3534_ok (CertHelpers.gc_cons (by decide +kernel) t3535_ok (CertHelpers.gc_cons (by decide +kernel) t3536_ok (CertHelpers.gc_cons (by decide +kernel) t3537_ok CertHelpers.gc_nil)))))))
def t788 : CertTree := (.advance 8 10 t3528)
theorem t788_ok : checkTreeNode 11 72 5 [1,0,0,0,0,0,4,0,2,3] [] [] t788 = true :=
  CertHelpers.adv_ok (by decide +kernel) t3528_ok
def t787 : CertTree := (.advance 8 10 t3527)
theorem t787_ok : checkTreeNode 11 72 5 [1,0,0,0,0,4,0,0,2,3] [] [] t787 = true :=
  CertHelpers.adv_ok (by decide +kernel) t3527_ok
def t786 : CertTree := (.advance 8 10 t3526)
theorem t786_ok : checkTreeNode 11 72 5 [1,0,0,0,4,0,0,0,2,3] [] [] t786 = true :=
  CertHelpers.adv_ok (by decide +kernel) t3526_ok
def t785 : CertTree := (.advance 8 10 t3525)
theorem t785_ok : checkTreeNode 11 72 5 [1,0,0,4,0,0,0,0,2,3] [] [] t785 = true :=
  CertHelpers.adv_ok (by decide +kernel) t3525_ok
def t784 : CertTree := (.advance 8 10 t3524)
theorem t784_ok : checkTreeNode 11 72 5 [1,0,4,0,0,0,0,0,2,3] [] [] t784 = true :=
  CertHelpers.adv_ok (by decide +kernel) t3524_ok
def t767 : CertTree := (.advance 0 2 t3483)
theorem t767_ok : checkTreeNode 11 72 5 [1,4,0,0,0,0,3,0,2,0] [] [] t767 = true :=
  CertHelpers.adv_ok (by decide +kernel) t3483_ok
def t759 : CertTree := (.advance 0 2 t3440)
theorem t759_ok : checkTreeNode 11 72 5 [1,4,0,0,0,3,0,0,2,0] [] [] t759 = true :=
  CertHelpers.adv_ok (by decide +kernel) t3440_ok
def t751 : CertTree := (.advance 0 2 t3397)
theorem t751_ok : checkTreeNode 11 72 5 [1,4,0,0,3,0,0,0,2,0] [] [] t751 = true :=
  CertHelpers.adv_ok (by decide +kernel) t3397_ok
def t743 : CertTree := (.advance 0 2 t3354)
theorem t743_ok : checkTreeNode 11 72 5 [1,4,0,3,0,0,0,0,2,0] [] [] t743 = true :=
  CertHelpers.adv_ok (by decide +kernel) t3354_ok
def t733 : CertTree := (.branch false t3304 [(2,t3305),(3,t3306),(4,t3307),(5,t3308),(6,t3309),(7,t3310),(9,t3311)])
theorem t733_ok : checkTreeNode 11 72 5 [1,3,0,0,0,0,0,0,2,0] [] [] t733 = true :=
  CertHelpers.branch_ok (by decide +kernel) t3304_ok
    (CertHelpers.gc_cons (by decide +kernel) t3305_ok (CertHelpers.gc_cons (by decide +kernel) t3306_ok (CertHelpers.gc_cons (by decide +kernel) t3307_ok (CertHelpers.gc_cons (by decide +kernel) t3308_ok (CertHelpers.gc_cons (by decide +kernel) t3309_ok (CertHelpers.gc_cons (by decide +kernel) t3310_ok (CertHelpers.gc_cons (by decide +kernel) t3311_ok CertHelpers.gc_nil)))))))
def t726 : CertTree := (.advance 0 2 t3261)
theorem t726_ok : checkTreeNode 11 72 5 [1,4,0,0,0,0,0,2,0,3] [] [] t726 = true :=
  CertHelpers.adv_ok (by decide +kernel) t3261_ok
def t676 : CertTree := (.branch false t3104 [(2,t3105),(3,t3106),(4,t3107),(5,t3108),(6,t3109),(8,t3110),(9,t3111)])
theorem t676_ok : checkTreeNode 11 72 5 [1,3,0,0,0,0,0,2,0,0] [] [] t676 = true :=
  CertHelpers.branch_ok (by decide +kernel) t3104_ok
    (CertHelpers.gc_cons (by decide +kernel) t3105_ok (CertHelpers.gc_cons (by decide +kernel) t3106_ok (CertHelpers.gc_cons (by decide +kernel) t3107_ok (CertHelpers.gc_cons (by decide +kernel) t3108_ok (CertHelpers.gc_cons (by decide +kernel) t3109_ok (CertHelpers.gc_cons (by decide +kernel) t3110_ok (CertHelpers.gc_cons (by decide +kernel) t3111_ok CertHelpers.gc_nil)))))))
def t669 : CertTree := (.advance 0 2 t3061)
theorem t669_ok : checkTreeNode 11 72 5 [1,4,0,0,0,0,2,0,0,3] [] [] t669 = true :=
  CertHelpers.adv_ok (by decide +kernel) t3061_ok
def t661 : CertTree := (.advance 0 2 t3025)
theorem t661_ok : checkTreeNode 11 72 5 [1,4,0,0,0,0,2,0,3,0] [] [] t661 = true :=
  CertHelpers.adv_ok (by decide +kernel) t3025_ok
def t651 : CertTree := (.advance 5 7 t3023)
theorem t651_ok : checkTreeNode 11 72 5 [1,0,0,0,0,3,2,0,0,4] [] [] t651 = true :=
  CertHelpers.adv_ok (by decide +kernel) t3023_ok
def t619 : CertTree := (.branch false t2899 [(2,t2900),(3,t2901),(4,t2902),(5,t2903),(7,t2904),(8,t2905),(9,t2906)])
theorem t619_ok : checkTreeNode 11 72 5 [1,3,0,0,0,0,2,0,0,0] [] [] t619 = true :=
  CertHelpers.branch_ok (by decide +kernel) t2899_ok
    (CertHelpers.gc_cons (by decide +kernel) t2900_ok (CertHelpers.gc_cons (by decide +kernel) t2901_ok (CertHelpers.gc_cons (by decide +kernel) t2902_ok (CertHelpers.gc_cons (by decide +kernel) t2903_ok (CertHelpers.gc_cons (by decide +kernel) t2904_ok (CertHelpers.gc_cons (by decide +kernel) t2905_ok (CertHelpers.gc_cons (by decide +kernel) t2906_ok CertHelpers.gc_nil)))))))
def t612 : CertTree := (.advance 0 2 t2856)
theorem t612_ok : checkTreeNode 11 72 5 [1,4,0,0,0,2,0,0,0,3] [] [] t612 = true :=
  CertHelpers.adv_ok (by decide +kernel) t2856_ok
def t604 : CertTree := (.advance 0 2 t2813)
theorem t604_ok : checkTreeNode 11 72 5 [1,4,0,0,0,2,0,0,3,0] [] [] t604 = true :=
  CertHelpers.adv_ok (by decide +kernel) t2813_ok
def t594 : CertTree := (.advance 5 7 t2776)
theorem t594_ok : checkTreeNode 11 72 5 [1,0,0,0,0,2,3,0,0,4] [] [] t594 = true :=
  CertHelpers.adv_ok (by decide +kernel) t2776_ok
def t586 : CertTree := (.advance 4 6 t2773)
theorem t586_ok : checkTreeNode 11 72 5 [1,0,0,0,3,2,0,0,0,4] [] [] t586 = true :=
  CertHelpers.adv_ok (by decide +kernel) t2773_ok
def t562 : CertTree := (.branch false t2684 [(2,t2685),(3,t2686),(4,t2687),(6,t2688),(7,t2689),(8,t2690),(9,t2691)])
theorem t562_ok : checkTreeNode 11 72 5 [1,3,0,0,0,2,0,0,0,0] [] [] t562 = true :=
  CertHelpers.branch_ok (by decide +kernel) t2684_ok
    (CertHelpers.gc_cons (by decide +kernel) t2685_ok (CertHelpers.gc_cons (by decide +kernel) t2686_ok (CertHelpers.gc_cons (by decide +kernel) t2687_ok (CertHelpers.gc_cons (by decide +kernel) t2688_ok (CertHelpers.gc_cons (by decide +kernel) t2689_ok (CertHelpers.gc_cons (by decide +kernel) t2690_ok (CertHelpers.gc_cons (by decide +kernel) t2691_ok CertHelpers.gc_nil)))))))
def t555 : CertTree := (.advance 0 2 t2641)
theorem t555_ok : checkTreeNode 11 72 5 [1,4,0,0,2,0,0,0,0,3] [] [] t555 = true :=
  CertHelpers.adv_ok (by decide +kernel) t2641_ok
def t547 : CertTree := (.advance 0 2 t2598)
theorem t547_ok : checkTreeNode 11 72 5 [1,4,0,0,2,0,0,0,3,0] [] [] t547 = true :=
  CertHelpers.adv_ok (by decide +kernel) t2598_ok
def t521 : CertTree := (.advance 3 5 t2514)
theorem t521_ok : checkTreeNode 11 72 5 [1,0,0,3,2,0,0,0,0,4] [] [] t521 = true :=
  CertHelpers.adv_ok (by decide +kernel) t2514_ok
def t505 : CertTree := (.branch false t2469 [(2,t2470),(3,t2471),(5,t2472),(6,t2473),(7,t2474),(8,t2475),(9,t2476)])
theorem t505_ok : checkTreeNode 11 72 5 [1,3,0,0,2,0,0,0,0,0] [] [] t505 = true :=
  CertHelpers.branch_ok (by decide +kernel) t2469_ok
    (CertHelpers.gc_cons (by decide +kernel) t2470_ok (CertHelpers.gc_cons (by decide +kernel) t2471_ok (CertHelpers.gc_cons (by decide +kernel) t2472_ok (CertHelpers.gc_cons (by decide +kernel) t2473_ok (CertHelpers.gc_cons (by decide +kernel) t2474_ok (CertHelpers.gc_cons (by decide +kernel) t2475_ok (CertHelpers.gc_cons (by decide +kernel) t2476_ok CertHelpers.gc_nil)))))))
def t498 : CertTree := (.advance 0 2 t2426)
theorem t498_ok : checkTreeNode 11 72 5 [1,4,0,2,0,0,0,0,0,3] [] [] t498 = true :=
  CertHelpers.adv_ok (by decide +kernel) t2426_ok
def t490 : CertTree := (.advance 0 2 t2383)
theorem t490_ok : checkTreeNode 11 72 5 [1,4,0,2,0,0,0,0,3,0] [] [] t490 = true :=
  CertHelpers.adv_ok (by decide +kernel) t2383_ok
def t464 : CertTree := (.advance 3 5 t2267)
theorem t464_ok : checkTreeNode 11 72 5 [1,0,0,2,3,0,0,0,0,4] [] [] t464 = true :=
  CertHelpers.adv_ok (by decide +kernel) t2267_ok
def t448 : CertTree := (.branch false t2256 [(2,t2257),(4,t2258),(5,t2259),(6,t2260),(7,t2261),(8,t2262),(9,t2263)])
theorem t448_ok : checkTreeNode 11 72 5 [1,3,0,2,0,0,0,0,0,0] [] [] t448 = true :=
  CertHelpers.branch_ok (by decide +kernel) t2256_ok
    (CertHelpers.gc_cons (by decide +kernel) t2257_ok (CertHelpers.gc_cons (by decide +kernel) t2258_ok (CertHelpers.gc_cons (by decide +kernel) t2259_ok (CertHelpers.gc_cons (by decide +kernel) t2260_ok (CertHelpers.gc_cons (by decide +kernel) t2261_ok (CertHelpers.gc_cons (by decide +kernel) t2262_ok (CertHelpers.gc_cons (by decide +kernel) t2263_ok CertHelpers.gc_nil)))))))
def t391 : CertTree := (.branch false t2023 [(2,t2024),(3,t2025),(4,t2026),(5,t2027),(6,t2028),(7,t2029),(8,t2030)])
theorem t391_ok : checkTreeNode 11 72 5 [1,2,0,0,0,0,0,0,0,4] [] [] t391 = true :=
  CertHelpers.branch_ok (by decide +kernel) t2023_ok
    (CertHelpers.gc_cons (by decide +kernel) t2024_ok (CertHelpers.gc_cons (by decide +kernel) t2025_ok (CertHelpers.gc_cons (by decide +kernel) t2026_ok (CertHelpers.gc_cons (by decide +kernel) t2027_ok (CertHelpers.gc_cons (by decide +kernel) t2028_ok (CertHelpers.gc_cons (by decide +kernel) t2029_ok (CertHelpers.gc_cons (by decide +kernel) t2030_ok CertHelpers.gc_nil)))))))
def t390 : CertTree := (.branch false t2015 [(2,t2016),(3,t2017),(4,t2018),(5,t2019),(6,t2020),(7,t2021),(9,t2022)])
theorem t390_ok : checkTreeNode 11 72 5 [1,2,0,0,0,0,0,0,4,0] [] [] t390 = true :=
  CertHelpers.branch_ok (by decide +kernel) t2015_ok
    (CertHelpers.gc_cons (by decide +kernel) t2016_ok (CertHelpers.gc_cons (by decide +kernel) t2017_ok (CertHelpers.gc_cons (by decide +kernel) t2018_ok (CertHelpers.gc_cons (by decide +kernel) t2019_ok (CertHelpers.gc_cons (by decide +kernel) t2020_ok (CertHelpers.gc_cons (by decide +kernel) t2021_ok (CertHelpers.gc_cons (by decide +kernel) t2022_ok CertHelpers.gc_nil)))))))
def t389 : CertTree := (.branch false t2007 [(2,t2008),(3,t2009),(4,t2010),(5,t2011),(6,t2012),(8,t2013),(9,t2014)])
theorem t389_ok : checkTreeNode 11 72 5 [1,2,0,0,0,0,0,4,0,0] [] [] t389 = true :=
  CertHelpers.branch_ok (by decide +kernel) t2007_ok
    (CertHelpers.gc_cons (by decide +kernel) t2008_ok (CertHelpers.gc_cons (by decide +kernel) t2009_ok (CertHelpers.gc_cons (by decide +kernel) t2010_ok (CertHelpers.gc_cons (by decide +kernel) t2011_ok (CertHelpers.gc_cons (by decide +kernel) t2012_ok (CertHelpers.gc_cons (by decide +kernel) t2013_ok (CertHelpers.gc_cons (by decide +kernel) t2014_ok CertHelpers.gc_nil)))))))
def t388 : CertTree := (.branch false t1999 [(2,t2000),(3,t2001),(4,t2002),(5,t2003),(7,t2004),(8,t2005),(9,t2006)])
theorem t388_ok : checkTreeNode 11 72 5 [1,2,0,0,0,0,4,0,0,0] [] [] t388 = true :=
  CertHelpers.branch_ok (by decide +kernel) t1999_ok
    (CertHelpers.gc_cons (by decide +kernel) t2000_ok (CertHelpers.gc_cons (by decide +kernel) t2001_ok (CertHelpers.gc_cons (by decide +kernel) t2002_ok (CertHelpers.gc_cons (by decide +kernel) t2003_ok (CertHelpers.gc_cons (by decide +kernel) t2004_ok (CertHelpers.gc_cons (by decide +kernel) t2005_ok (CertHelpers.gc_cons (by decide +kernel) t2006_ok CertHelpers.gc_nil)))))))
def t387 : CertTree := (.branch false t1991 [(2,t1992),(3,t1993),(4,t1994),(6,t1995),(7,t1996),(8,t1997),(9,t1998)])
theorem t387_ok : checkTreeNode 11 72 5 [1,2,0,0,0,4,0,0,0,0] [] [] t387 = true :=
  CertHelpers.branch_ok (by decide +kernel) t1991_ok
    (CertHelpers.gc_cons (by decide +kernel) t1992_ok (CertHelpers.gc_cons (by decide +kernel) t1993_ok (CertHelpers.gc_cons (by decide +kernel) t1994_ok (CertHelpers.gc_cons (by decide +kernel) t1995_ok (CertHelpers.gc_cons (by decide +kernel) t1996_ok (CertHelpers.gc_cons (by decide +kernel) t1997_ok (CertHelpers.gc_cons (by decide +kernel) t1998_ok CertHelpers.gc_nil)))))))
def t386 : CertTree := (.branch false t1983 [(2,t1984),(3,t1985),(5,t1986),(6,t1987),(7,t1988),(8,t1989),(9,t1990)])
theorem t386_ok : checkTreeNode 11 72 5 [1,2,0,0,4,0,0,0,0,0] [] [] t386 = true :=
  CertHelpers.branch_ok (by decide +kernel) t1983_ok
    (CertHelpers.gc_cons (by decide +kernel) t1984_ok (CertHelpers.gc_cons (by decide +kernel) t1985_ok (CertHelpers.gc_cons (by decide +kernel) t1986_ok (CertHelpers.gc_cons (by decide +kernel) t1987_ok (CertHelpers.gc_cons (by decide +kernel) t1988_ok (CertHelpers.gc_cons (by decide +kernel) t1989_ok (CertHelpers.gc_cons (by decide +kernel) t1990_ok CertHelpers.gc_nil)))))))
def t385 : CertTree := (.branch false t1975 [(2,t1976),(4,t1977),(5,t1978),(6,t1979),(7,t1980),(8,t1981),(9,t1982)])
theorem t385_ok : checkTreeNode 11 72 5 [1,2,0,4,0,0,0,0,0,0] [] [] t385 = true :=
  CertHelpers.branch_ok (by decide +kernel) t1975_ok
    (CertHelpers.gc_cons (by decide +kernel) t1976_ok (CertHelpers.gc_cons (by decide +kernel) t1977_ok (CertHelpers.gc_cons (by decide +kernel) t1978_ok (CertHelpers.gc_cons (by decide +kernel) t1979_ok (CertHelpers.gc_cons (by decide +kernel) t1980_ok (CertHelpers.gc_cons (by decide +kernel) t1981_ok (CertHelpers.gc_cons (by decide +kernel) t1982_ok CertHelpers.gc_nil)))))))
def t376 : CertTree := (.branch false t1933 [(0,t1934),(2,t1935),(3,t1936),(5,t1937),(6,t1938),(7,t1939),(8,t1940)])
theorem t376_ok : checkTreeNode 11 72 4 [0,3,0,0,1,0,0,0,0,2] [] [] t376 = true :=
  CertHelpers.branch_ok (by decide +kernel) t1933_ok
    (CertHelpers.gc_cons (by decide +kernel) t1934_ok (CertHelpers.gc_cons (by decide +kernel) t1935_ok (CertHelpers.gc_cons (by decide +kernel) t1936_ok (CertHelpers.gc_cons (by decide +kernel) t1937_ok (CertHelpers.gc_cons (by decide +kernel) t1938_ok (CertHelpers.gc_cons (by decide +kernel) t1939_ok (CertHelpers.gc_cons (by decide +kernel) t1940_ok CertHelpers.gc_nil)))))))
def t375 : CertTree := (.branch false t1925 [(1,t1926),(2,t1927),(3,t1928),(5,t1929),(6,t1930),(7,t1931),(8,t1932)])
theorem t375_ok : checkTreeNode 11 72 4 [3,0,0,0,1,0,0,0,0,2] [] [] t375 = true :=
  CertHelpers.branch_ok (by decide +kernel) t1925_ok
    (CertHelpers.gc_cons (by decide +kernel) t1926_ok (CertHelpers.gc_cons (by decide +kernel) t1927_ok (CertHelpers.gc_cons (by decide +kernel) t1928_ok (CertHelpers.gc_cons (by decide +kernel) t1929_ok (CertHelpers.gc_cons (by decide +kernel) t1930_ok (CertHelpers.gc_cons (by decide +kernel) t1931_ok (CertHelpers.gc_cons (by decide +kernel) t1932_ok CertHelpers.gc_nil)))))))
def t337 : CertTree := (.branch false t1765 [(0,t1766),(2,t1767),(3,t1768),(5,t1769),(6,t1770),(7,t1771),(8,t1772)])
theorem t337_ok : checkTreeNode 11 72 4 [0,2,0,0,1,0,0,0,0,3] [] [] t337 = true :=
  CertHelpers.branch_ok (by decide +kernel) t1765_ok
    (CertHelpers.gc_cons (by decide +kernel) t1766_ok (CertHelpers.gc_cons (by decide +kernel) t1767_ok (CertHelpers.gc_cons (by decide +kernel) t1768_ok (CertHelpers.gc_cons (by decide +kernel) t1769_ok (CertHelpers.gc_cons (by decide +kernel) t1770_ok (CertHelpers.gc_cons (by decide +kernel) t1771_ok (CertHelpers.gc_cons (by decide +kernel) t1772_ok CertHelpers.gc_nil)))))))
def t328 : CertTree := (.branch false t1725 [(1,t1726),(2,t1727),(3,t1728),(5,t1729),(6,t1730),(7,t1731),(8,t1732)])
theorem t328_ok : checkTreeNode 11 72 4 [2,0,0,0,1,0,0,0,0,3] [] [] t328 = true :=
  CertHelpers.branch_ok (by decide +kernel) t1725_ok
    (CertHelpers.gc_cons (by decide +kernel) t1726_ok (CertHelpers.gc_cons (by decide +kernel) t1727_ok (CertHelpers.gc_cons (by decide +kernel) t1728_ok (CertHelpers.gc_cons (by decide +kernel) t1729_ok (CertHelpers.gc_cons (by decide +kernel) t1730_ok (CertHelpers.gc_cons (by decide +kernel) t1731_ok (CertHelpers.gc_cons (by decide +kernel) t1732_ok CertHelpers.gc_nil)))))))
def t327 : CertTree := (.branch false t1717 [(1,t1718),(2,t1719),(3,t1720),(5,t1721),(6,t1722),(7,t1723),(9,t1724)])
theorem t327_ok : checkTreeNode 11 72 4 [2,0,0,0,1,0,0,0,3,0] [] [] t327 = true :=
  CertHelpers.branch_ok (by decide +kernel) t1717_ok
    (CertHelpers.gc_cons (by decide +kernel) t1718_ok (CertHelpers.gc_cons (by decide +kernel) t1719_ok (CertHelpers.gc_cons (by decide +kernel) t1720_ok (CertHelpers.gc_cons (by decide +kernel) t1721_ok (CertHelpers.gc_cons (by decide +kernel) t1722_ok (CertHelpers.gc_cons (by decide +kernel) t1723_ok (CertHelpers.gc_cons (by decide +kernel) t1724_ok CertHelpers.gc_nil)))))))
def t313 : CertTree := (.branch false t1642 [(0,t1643),(2,t1644),(4,t1645),(5,t1646),(6,t1647),(7,t1648),(8,t1649)])
theorem t313_ok : checkTreeNode 11 72 4 [0,3,0,1,0,0,0,0,0,2] [] [] t313 = true :=
  CertHelpers.branch_ok (by decide +kernel) t1642_ok
    (CertHelpers.gc_cons (by decide +kernel) t1643_ok (CertHelpers.gc_cons (by decide +kernel) t1644_ok (CertHelpers.gc_cons (by decide +kernel) t1645_ok (CertHelpers.gc_cons (by decide +kernel) t1646_ok (CertHelpers.gc_cons (by decide +kernel) t1647_ok (CertHelpers.gc_cons (by decide +kernel) t1648_ok (CertHelpers.gc_cons (by decide +kernel) t1649_ok CertHelpers.gc_nil)))))))
def t303 : CertTree := (.branch false t1594 [(1,t1595),(2,t1596),(4,t1597),(5,t1598),(6,t1599),(7,t1600),(9,t1601)])
theorem t303_ok : checkTreeNode 11 72 4 [3,0,0,1,0,0,0,0,2,0] [] [] t303 = true :=
  CertHelpers.branch_ok (by decide +kernel) t1594_ok
    (CertHelpers.gc_cons (by decide +kernel) t1595_ok (CertHelpers.gc_cons (by decide +kernel) t1596_ok (CertHelpers.gc_cons (by decide +kernel) t1597_ok (CertHelpers.gc_cons (by decide +kernel) t1598_ok (CertHelpers.gc_cons (by decide +kernel) t1599_ok (CertHelpers.gc_cons (by decide +kernel) t1600_ok (CertHelpers.gc_cons (by decide +kernel) t1601_ok CertHelpers.gc_nil)))))))
def t274 : CertTree := (.branch false t1498 [(0,t1499),(2,t1500),(4,t1501),(5,t1502),(6,t1503),(7,t1504),(8,t1505)])
theorem t274_ok : checkTreeNode 11 72 4 [0,2,0,1,0,0,0,0,0,3] [] [] t274 = true :=
  CertHelpers.branch_ok (by decide +kernel) t1498_ok
    (CertHelpers.gc_cons (by decide +kernel) t1499_ok (CertHelpers.gc_cons (by decide +kernel) t1500_ok (CertHelpers.gc_cons (by decide +kernel) t1501_ok (CertHelpers.gc_cons (by decide +kernel) t1502_ok (CertHelpers.gc_cons (by decide +kernel) t1503_ok (CertHelpers.gc_cons (by decide +kernel) t1504_ok (CertHelpers.gc_cons (by decide +kernel) t1505_ok CertHelpers.gc_nil)))))))
def t264 : CertTree := (.branch false t1442 [(1,t1443),(2,t1444),(4,t1445),(5,t1446),(6,t1447),(7,t1448),(9,t1449)])
theorem t264_ok : checkTreeNode 11 72 4 [2,0,0,1,0,0,0,0,3,0] [] [] t264 = true :=
  CertHelpers.branch_ok (by decide +kernel) t1442_ok
    (CertHelpers.gc_cons (by decide +kernel) t1443_ok (CertHelpers.gc_cons (by decide +kernel) t1444_ok (CertHelpers.gc_cons (by decide +kernel) t1445_ok (CertHelpers.gc_cons (by decide +kernel) t1446_ok (CertHelpers.gc_cons (by decide +kernel) t1447_ok (CertHelpers.gc_cons (by decide +kernel) t1448_ok (CertHelpers.gc_cons (by decide +kernel) t1449_ok CertHelpers.gc_nil)))))))
def t250 : CertTree := (.advance 1 3 t1368)
theorem t250_ok : checkTreeNode 11 72 4 [0,3,1,0,0,0,0,0,0,2] [] [] t250 = true :=
  CertHelpers.adv_ok (by decide +kernel) t1368_ok
def t249 : CertTree := (.branch false t1360 [(1,t1361),(3,t1362),(4,t1363),(5,t1364),(6,t1365),(7,t1366),(8,t1367)])
theorem t249_ok : checkTreeNode 11 72 4 [3,0,1,0,0,0,0,0,0,2] [] [] t249 = true :=
  CertHelpers.branch_ok (by decide +kernel) t1360_ok
    (CertHelpers.gc_cons (by decide +kernel) t1361_ok (CertHelpers.gc_cons (by decide +kernel) t1362_ok (CertHelpers.gc_cons (by decide +kernel) t1363_ok (CertHelpers.gc_cons (by decide +kernel) t1364_ok (CertHelpers.gc_cons (by decide +kernel) t1365_ok (CertHelpers.gc_cons (by decide +kernel) t1366_ok (CertHelpers.gc_cons (by decide +kernel) t1367_ok CertHelpers.gc_nil)))))))
def t240 : CertTree := (.branch false t1320 [(1,t1321),(3,t1322),(4,t1323),(5,t1324),(6,t1325),(7,t1326),(9,t1327)])
theorem t240_ok : checkTreeNode 11 72 4 [3,0,1,0,0,0,0,0,2,0] [] [] t240 = true :=
  CertHelpers.branch_ok (by decide +kernel) t1320_ok
    (CertHelpers.gc_cons (by decide +kernel) t1321_ok (CertHelpers.gc_cons (by decide +kernel) t1322_ok (CertHelpers.gc_cons (by decide +kernel) t1323_ok (CertHelpers.gc_cons (by decide +kernel) t1324_ok (CertHelpers.gc_cons (by decide +kernel) t1325_ok (CertHelpers.gc_cons (by decide +kernel) t1326_ok (CertHelpers.gc_cons (by decide +kernel) t1327_ok CertHelpers.gc_nil)))))))
def t202 : CertTree := (.branch false t1176 [(1,t1177),(3,t1178),(4,t1179),(5,t1180),(6,t1181),(7,t1182),(8,t1183)])
theorem t202_ok : checkTreeNode 11 72 4 [2,0,1,0,0,0,0,0,0,3] [] [] t202 = true :=
  CertHelpers.branch_ok (by decide +kernel) t1176_ok
    (CertHelpers.gc_cons (by decide +kernel) t1177_ok (CertHelpers.gc_cons (by decide +kernel) t1178_ok (CertHelpers.gc_cons (by decide +kernel) t1179_ok (CertHelpers.gc_cons (by decide +kernel) t1180_ok (CertHelpers.gc_cons (by decide +kernel) t1181_ok (CertHelpers.gc_cons (by decide +kernel) t1182_ok (CertHelpers.gc_cons (by decide +kernel) t1183_ok CertHelpers.gc_nil)))))))
def t187 : CertTree := (.advance 1 3 t1087)
theorem t187_ok : checkTreeNode 11 72 4 [0,1,3,0,0,0,0,0,0,2] [] [] t187 = true :=
  CertHelpers.adv_ok (by decide +kernel) t1087_ok
def t114 : CertTree := (.branch false t734 [(1,t735),(3,t736),(4,t737),(5,t738),(6,t739),(7,t740),(9,t741)])
theorem t114_ok : checkTreeNode 11 72 4 [1,0,3,0,0,0,0,0,2,0] [] [] t114 = true :=
  CertHelpers.branch_ok (by decide +kernel) t734_ok
    (CertHelpers.gc_cons (by decide +kernel) t735_ok (CertHelpers.gc_cons (by decide +kernel) t736_ok (CertHelpers.gc_cons (by decide +kernel) t737_ok (CertHelpers.gc_cons (by decide +kernel) t738_ok (CertHelpers.gc_cons (by decide +kernel) t739_ok (CertHelpers.gc_cons (by decide +kernel) t740_ok (CertHelpers.gc_cons (by decide +kernel) t741_ok CertHelpers.gc_nil)))))))
def t97 : CertTree := (.branch false t628 [(1,t629),(2,t630),(4,t631),(5,t632),(7,t633),(8,t634),(9,t635)])
theorem t97_ok : checkTreeNode 11 72 4 [1,0,0,3,0,0,2,0,0,0] [] [] t97 = true :=
  CertHelpers.branch_ok (by decide +kernel) t628_ok
    (CertHelpers.gc_cons (by decide +kernel) t629_ok (CertHelpers.gc_cons (by decide +kernel) t630_ok (CertHelpers.gc_cons (by decide +kernel) t631_ok (CertHelpers.gc_cons (by decide +kernel) t632_ok (CertHelpers.gc_cons (by decide +kernel) t633_ok (CertHelpers.gc_cons (by decide +kernel) t634_ok (CertHelpers.gc_cons (by decide +kernel) t635_ok CertHelpers.gc_nil)))))))
def t91 : CertTree := (.branch false t595 [(1,t596),(2,t597),(3,t598),(4,t599),(6,t600),(8,t601),(9,t602)])
theorem t91_ok : checkTreeNode 11 72 4 [1,0,0,0,0,2,0,3,0,0] [] [] t91 = true :=
  CertHelpers.branch_ok (by decide +kernel) t595_ok
    (CertHelpers.gc_cons (by decide +kernel) t596_ok (CertHelpers.gc_cons (by decide +kernel) t597_ok (CertHelpers.gc_cons (by decide +kernel) t598_ok (CertHelpers.gc_cons (by decide +kernel) t599_ok (CertHelpers.gc_cons (by decide +kernel) t600_ok (CertHelpers.gc_cons (by decide +kernel) t601_ok (CertHelpers.gc_cons (by decide +kernel) t602_ok CertHelpers.gc_nil)))))))
def t88 : CertTree := (.branch false t571 [(1,t572),(2,t573),(4,t574),(6,t575),(7,t576),(8,t577),(9,t578)])
theorem t88_ok : checkTreeNode 11 72 4 [1,0,0,3,0,2,0,0,0,0] [] [] t88 = true :=
  CertHelpers.branch_ok (by decide +kernel) t571_ok
    (CertHelpers.gc_cons (by decide +kernel) t572_ok (CertHelpers.gc_cons (by decide +kernel) t573_ok (CertHelpers.gc_cons (by decide +kernel) t574_ok (CertHelpers.gc_cons (by decide +kernel) t575_ok (CertHelpers.gc_cons (by decide +kernel) t576_ok (CertHelpers.gc_cons (by decide +kernel) t577_ok (CertHelpers.gc_cons (by decide +kernel) t578_ok CertHelpers.gc_nil)))))))
def t87 : CertTree := (.branch false t563 [(1,t564),(3,t565),(4,t566),(6,t567),(7,t568),(8,t569),(9,t570)])
theorem t87_ok : checkTreeNode 11 72 4 [1,0,3,0,0,2,0,0,0,0] [] [] t87 = true :=
  CertHelpers.branch_ok (by decide +kernel) t563_ok
    (CertHelpers.gc_cons (by decide +kernel) t564_ok (CertHelpers.gc_cons (by decide +kernel) t565_ok (CertHelpers.gc_cons (by decide +kernel) t566_ok (CertHelpers.gc_cons (by decide +kernel) t567_ok (CertHelpers.gc_cons (by decide +kernel) t568_ok (CertHelpers.gc_cons (by decide +kernel) t569_ok (CertHelpers.gc_cons (by decide +kernel) t570_ok CertHelpers.gc_nil)))))))
def t78 : CertTree := (.branch false t506 [(1,t507),(3,t508),(5,t509),(6,t510),(7,t511),(8,t512),(9,t513)])
theorem t78_ok : checkTreeNode 11 72 4 [1,0,3,0,2,0,0,0,0,0] [] [] t78 = true :=
  CertHelpers.branch_ok (by decide +kernel) t506_ok
    (CertHelpers.gc_cons (by decide +kernel) t507_ok (CertHelpers.gc_cons (by decide +kernel) t508_ok (CertHelpers.gc_cons (by decide +kernel) t509_ok (CertHelpers.gc_cons (by decide +kernel) t510_ok (CertHelpers.gc_cons (by decide +kernel) t511_ok (CertHelpers.gc_cons (by decide +kernel) t512_ok (CertHelpers.gc_cons (by decide +kernel) t513_ok CertHelpers.gc_nil)))))))
def t72 : CertTree := (.branch false t473 [(1,t474),(2,t475),(4,t476),(5,t477),(7,t478),(8,t479),(9,t480)])
theorem t72_ok : checkTreeNode 11 72 4 [1,0,0,2,0,0,3,0,0,0] [] [] t72 = true :=
  CertHelpers.branch_ok (by decide +kernel) t473_ok
    (CertHelpers.gc_cons (by decide +kernel) t474_ok (CertHelpers.gc_cons (by decide +kernel) t475_ok (CertHelpers.gc_cons (by decide +kernel) t476_ok (CertHelpers.gc_cons (by decide +kernel) t477_ok (CertHelpers.gc_cons (by decide +kernel) t478_ok (CertHelpers.gc_cons (by decide +kernel) t479_ok (CertHelpers.gc_cons (by decide +kernel) t480_ok CertHelpers.gc_nil)))))))
def t71 : CertTree := (.branch false t465 [(1,t466),(2,t467),(4,t468),(6,t469),(7,t470),(8,t471),(9,t472)])
theorem t71_ok : checkTreeNode 11 72 4 [1,0,0,2,0,3,0,0,0,0] [] [] t71 = true :=
  CertHelpers.branch_ok (by decide +kernel) t465_ok
    (CertHelpers.gc_cons (by decide +kernel) t466_ok (CertHelpers.gc_cons (by decide +kernel) t467_ok (CertHelpers.gc_cons (by decide +kernel) t468_ok (CertHelpers.gc_cons (by decide +kernel) t469_ok (CertHelpers.gc_cons (by decide +kernel) t470_ok (CertHelpers.gc_cons (by decide +kernel) t471_ok (CertHelpers.gc_cons (by decide +kernel) t472_ok CertHelpers.gc_nil)))))))
def t66 : CertTree := (.branch false t440 [(1,t441),(3,t442),(4,t443),(5,t444),(6,t445),(7,t446),(8,t447)])
theorem t66_ok : checkTreeNode 11 72 4 [1,0,2,0,0,0,0,0,0,3] [] [] t66 = true :=
  CertHelpers.branch_ok (by decide +kernel) t440_ok
    (CertHelpers.gc_cons (by decide +kernel) t441_ok (CertHelpers.gc_cons (by decide +kernel) t442_ok (CertHelpers.gc_cons (by decide +kernel) t443_ok (CertHelpers.gc_cons (by decide +kernel) t444_ok (CertHelpers.gc_cons (by decide +kernel) t445_ok (CertHelpers.gc_cons (by decide +kernel) t446_ok (CertHelpers.gc_cons (by decide +kernel) t447_ok CertHelpers.gc_nil)))))))
def t65 : CertTree := (.branch false t432 [(1,t433),(3,t434),(4,t435),(5,t436),(6,t437),(7,t438),(9,t439)])
theorem t65_ok : checkTreeNode 11 72 4 [1,0,2,0,0,0,0,0,3,0] [] [] t65 = true :=
  CertHelpers.branch_ok (by decide +kernel) t432_ok
    (CertHelpers.gc_cons (by decide +kernel) t433_ok (CertHelpers.gc_cons (by decide +kernel) t434_ok (CertHelpers.gc_cons (by decide +kernel) t435_ok (CertHelpers.gc_cons (by decide +kernel) t436_ok (CertHelpers.gc_cons (by decide +kernel) t437_ok (CertHelpers.gc_cons (by decide +kernel) t438_ok (CertHelpers.gc_cons (by decide +kernel) t439_ok CertHelpers.gc_nil)))))))
def t54 : CertTree := (.branch false t356 [(0,t357),(1,t358),(2,t359),(3,t360),(5,t361),(6,t362),(8,t363),(9,t364)])
theorem t54_ok : checkTreeNode 11 72 3 [0,0,0,0,1,0,0,2,0,0] [] [] t54 = true :=
  CertHelpers.branch_ok (by decide +kernel) t356_ok
    (CertHelpers.gc_cons (by decide +kernel) t357_ok (CertHelpers.gc_cons (by decide +kernel) t358_ok (CertHelpers.gc_cons (by decide +kernel) t359_ok (CertHelpers.gc_cons (by decide +kernel) t360_ok (CertHelpers.gc_cons (by decide +kernel) t361_ok (CertHelpers.gc_cons (by decide +kernel) t362_ok (CertHelpers.gc_cons (by decide +kernel) t363_ok (CertHelpers.gc_cons (by decide +kernel) t364_ok CertHelpers.gc_nil))))))))
def t53 : CertTree := (.branch false t347 [(0,t348),(1,t349),(2,t350),(3,t351),(5,t352),(7,t353),(8,t354),(9,t355)])
theorem t53_ok : checkTreeNode 11 72 3 [0,0,0,0,1,0,2,0,0,0] [] [] t53 = true :=
  CertHelpers.branch_ok (by decide +kernel) t347_ok
    (CertHelpers.gc_cons (by decide +kernel) t348_ok (CertHelpers.gc_cons (by decide +kernel) t349_ok (CertHelpers.gc_cons (by decide +kernel) t350_ok (CertHelpers.gc_cons (by decide +kernel) t351_ok (CertHelpers.gc_cons (by decide +kernel) t352_ok (CertHelpers.gc_cons (by decide +kernel) t353_ok (CertHelpers.gc_cons (by decide +kernel) t354_ok (CertHelpers.gc_cons (by decide +kernel) t355_ok CertHelpers.gc_nil))))))))
def t50 : CertTree := (.branch false t338 [(0,t339),(1,t340),(3,t341),(5,t342),(6,t343),(7,t344),(8,t345),(9,t346)])
theorem t50_ok : checkTreeNode 11 72 3 [0,0,2,0,1,0,0,0,0,0] [] [] t50 = true :=
  CertHelpers.branch_ok (by decide +kernel) t338_ok
    (CertHelpers.gc_cons (by decide +kernel) t339_ok (CertHelpers.gc_cons (by decide +kernel) t340_ok (CertHelpers.gc_cons (by decide +kernel) t341_ok (CertHelpers.gc_cons (by decide +kernel) t342_ok (CertHelpers.gc_cons (by decide +kernel) t343_ok (CertHelpers.gc_cons (by decide +kernel) t344_ok (CertHelpers.gc_cons (by decide +kernel) t345_ok (CertHelpers.gc_cons (by decide +kernel) t346_ok CertHelpers.gc_nil))))))))
def t44 : CertTree := (.branch false t293 [(0,t294),(1,t295),(2,t296),(4,t297),(5,t298),(6,t299),(8,t300),(9,t301)])
theorem t44_ok : checkTreeNode 11 72 3 [0,0,0,1,0,0,0,2,0,0] [] [] t44 = true :=
  CertHelpers.branch_ok (by decide +kernel) t293_ok
    (CertHelpers.gc_cons (by decide +kernel) t294_ok (CertHelpers.gc_cons (by decide +kernel) t295_ok (CertHelpers.gc_cons (by decide +kernel) t296_ok (CertHelpers.gc_cons (by decide +kernel) t297_ok (CertHelpers.gc_cons (by decide +kernel) t298_ok (CertHelpers.gc_cons (by decide +kernel) t299_ok (CertHelpers.gc_cons (by decide +kernel) t300_ok (CertHelpers.gc_cons (by decide +kernel) t301_ok CertHelpers.gc_nil))))))))
def t42 : CertTree := (.branch false t275 [(0,t276),(1,t277),(2,t278),(4,t279),(6,t280),(7,t281),(8,t282),(9,t283)])
theorem t42_ok : checkTreeNode 11 72 3 [0,0,0,1,0,2,0,0,0,0] [] [] t42 = true :=
  CertHelpers.branch_ok (by decide +kernel) t275_ok
    (CertHelpers.gc_cons (by decide +kernel) t276_ok (CertHelpers.gc_cons (by decide +kernel) t277_ok (CertHelpers.gc_cons (by decide +kernel) t278_ok (CertHelpers.gc_cons (by decide +kernel) t279_ok (CertHelpers.gc_cons (by decide +kernel) t280_ok (CertHelpers.gc_cons (by decide +kernel) t281_ok (CertHelpers.gc_cons (by decide +kernel) t282_ok (CertHelpers.gc_cons (by decide +kernel) t283_ok CertHelpers.gc_nil))))))))
def t34 : CertTree := (.branch false t230 [(0,t231),(1,t232),(3,t233),(4,t234),(5,t235),(6,t236),(8,t237),(9,t238)])
theorem t34_ok : checkTreeNode 11 72 3 [0,0,1,0,0,0,0,2,0,0] [] [] t34 = true :=
  CertHelpers.branch_ok (by decide +kernel) t230_ok
    (CertHelpers.gc_cons (by decide +kernel) t231_ok (CertHelpers.gc_cons (by decide +kernel) t232_ok (CertHelpers.gc_cons (by decide +kernel) t233_ok (CertHelpers.gc_cons (by decide +kernel) t234_ok (CertHelpers.gc_cons (by decide +kernel) t235_ok (CertHelpers.gc_cons (by decide +kernel) t236_ok (CertHelpers.gc_cons (by decide +kernel) t237_ok (CertHelpers.gc_cons (by decide +kernel) t238_ok CertHelpers.gc_nil))))))))
def t33 : CertTree := (.branch false t221 [(0,t222),(1,t223),(3,t224),(4,t225),(5,t226),(7,t227),(8,t228),(9,t229)])
theorem t33_ok : checkTreeNode 11 72 3 [0,0,1,0,0,0,2,0,0,0] [] [] t33 = true :=
  CertHelpers.branch_ok (by decide +kernel) t221_ok
    (CertHelpers.gc_cons (by decide +kernel) t222_ok (CertHelpers.gc_cons (by decide +kernel) t223_ok (CertHelpers.gc_cons (by decide +kernel) t224_ok (CertHelpers.gc_cons (by decide +kernel) t225_ok (CertHelpers.gc_cons (by decide +kernel) t226_ok (CertHelpers.gc_cons (by decide +kernel) t227_ok (CertHelpers.gc_cons (by decide +kernel) t228_ok (CertHelpers.gc_cons (by decide +kernel) t229_ok CertHelpers.gc_nil))))))))
def t32 : CertTree := (.branch false t212 [(0,t213),(1,t214),(3,t215),(4,t216),(6,t217),(7,t218),(8,t219),(9,t220)])
theorem t32_ok : checkTreeNode 11 72 3 [0,0,1,0,0,2,0,0,0,0] [] [] t32 = true :=
  CertHelpers.branch_ok (by decide +kernel) t212_ok
    (CertHelpers.gc_cons (by decide +kernel) t213_ok (CertHelpers.gc_cons (by decide +kernel) t214_ok (CertHelpers.gc_cons (by decide +kernel) t215_ok (CertHelpers.gc_cons (by decide +kernel) t216_ok (CertHelpers.gc_cons (by decide +kernel) t217_ok (CertHelpers.gc_cons (by decide +kernel) t218_ok (CertHelpers.gc_cons (by decide +kernel) t219_ok (CertHelpers.gc_cons (by decide +kernel) t220_ok CertHelpers.gc_nil))))))))
def t31 : CertTree := (.branch false t203 [(0,t204),(1,t205),(3,t206),(5,t207),(6,t208),(7,t209),(8,t210),(9,t211)])
theorem t31_ok : checkTreeNode 11 72 3 [0,0,1,0,2,0,0,0,0,0] [] [] t31 = true :=
  CertHelpers.branch_ok (by decide +kernel) t203_ok
    (CertHelpers.gc_cons (by decide +kernel) t204_ok (CertHelpers.gc_cons (by decide +kernel) t205_ok (CertHelpers.gc_cons (by decide +kernel) t206_ok (CertHelpers.gc_cons (by decide +kernel) t207_ok (CertHelpers.gc_cons (by decide +kernel) t208_ok (CertHelpers.gc_cons (by decide +kernel) t209_ok (CertHelpers.gc_cons (by decide +kernel) t210_ok (CertHelpers.gc_cons (by decide +kernel) t211_ok CertHelpers.gc_nil))))))))
end Pure11L72
