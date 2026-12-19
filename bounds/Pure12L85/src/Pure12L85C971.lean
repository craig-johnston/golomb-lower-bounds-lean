import CertHelpers
import Pure12L85C0
import Pure12L85C20
import Pure12L85C39
import Pure12L85C40
import Pure12L85C41
import Pure12L85C42
import Pure12L85C43
import Pure12L85C44
import Pure12L85C45
import Pure12L85C46
import Pure12L85C47
import Pure12L85C51
import Pure12L85C65
import Pure12L85C66
import Pure12L85C77
import Pure12L85C78
import Pure12L85C79
import Pure12L85C80
import Pure12L85C81
import Pure12L85C82
import Pure12L85C83
import Pure12L85C89
import Pure12L85C105
import Pure12L85C106
import Pure12L85C107
import Pure12L85C108
import Pure12L85C109
import Pure12L85C110
import Pure12L85C111
import Pure12L85C112
import Pure12L85C113
import Pure12L85C114
import Pure12L85C115
import Pure12L85C116
import Pure12L85C117
import Pure12L85C123
import Pure12L85C124
import Pure12L85C125
import Pure12L85C126
import Pure12L85C130
import Pure12L85C131
import Pure12L85C132
import Pure12L85C133
import Pure12L85C134
import Pure12L85C136
import Pure12L85C137
import Pure12L85C138
import Pure12L85C139
import Pure12L85C140
import Pure12L85C141
import Pure12L85C142
import Pure12L85C143
import Pure12L85C144
import Pure12L85C145
import Pure12L85C146
import Pure12L85C147
import Pure12L85C148
import Pure12L85C149
import Pure12L85C156
import Pure12L85C157
import Pure12L85C169
import Pure12L85C182
import Pure12L85C183
import Pure12L85C196
import Pure12L85C197
import Pure12L85C198
import Pure12L85C211
import Pure12L85C212
import Pure12L85C223
import Pure12L85C224
import Pure12L85C383
import Pure12L85C384
import Pure12L85C385
import Pure12L85C386
import Pure12L85C387
import Pure12L85C453
import Pure12L85C454
import Pure12L85C455
import Pure12L85C456
import Pure12L85C457
import Pure12L85C458
import Pure12L85C459
import Pure12L85C460
import Pure12L85C461
import Pure12L85C462
import Pure12L85C463
import Pure12L85C464
import Pure12L85C465
import Pure12L85C466
import Pure12L85C467
import Pure12L85C468
import Pure12L85C469
import Pure12L85C470
import Pure12L85C471
import Pure12L85C472
import Pure12L85C473
import Pure12L85C474
import Pure12L85C475
import Pure12L85C476
import Pure12L85C477
import Pure12L85C482
import Pure12L85C483
import Pure12L85C492
import Pure12L85C493
import Pure12L85C494
import Pure12L85C495
import Pure12L85C496
import Pure12L85C497
import Pure12L85C510
import Pure12L85C511
import Pure12L85C512
import Pure12L85C513
import Pure12L85C514
import Pure12L85C515
import Pure12L85C532
import Pure12L85C533
import Pure12L85C534
import Pure12L85C535
import Pure12L85C536
import Pure12L85C537
import Pure12L85C538
import Pure12L85C563
import Pure12L85C564
import Pure12L85C565
import Pure12L85C566
import Pure12L85C567
import Pure12L85C568
import Pure12L85C569
import Pure12L85C570
import Pure12L85C571
import Pure12L85C572
import Pure12L85C573
import Pure12L85C574
import Pure12L85C575
import Pure12L85C582
import Pure12L85C583
import Pure12L85C584
import Pure12L85C585
import Pure12L85C586
import Pure12L85C587
import Pure12L85C588
import Pure12L85C589
import Pure12L85C590
import Pure12L85C591
import Pure12L85C592
import Pure12L85C593
import Pure12L85C594
import Pure12L85C595
import Pure12L85C596
import Pure12L85C597
import Pure12L85C598
import Pure12L85C638
import Pure12L85C639
import Pure12L85C640
import Pure12L85C641
import Pure12L85C642
import Pure12L85C643
import Pure12L85C644
import Pure12L85C645
import Pure12L85C646
import Pure12L85C647
import Pure12L85C648
import Pure12L85C649
import Pure12L85C650
import Pure12L85C651
import Pure12L85C652
import Pure12L85C653
import Pure12L85C654
import Pure12L85C655
import Pure12L85C656
import Pure12L85C666
import Pure12L85C667
import Pure12L85C668
import Pure12L85C678
import Pure12L85C679
import Pure12L85C680
import Pure12L85C681
import Pure12L85C682
import Pure12L85C683
import Pure12L85C684
import Pure12L85C685
import Pure12L85C686
import Pure12L85C687
import Pure12L85C688
import Pure12L85C689
import Pure12L85C690
import Pure12L85C691
import Pure12L85C692
import Pure12L85C693
import Pure12L85C694
import Pure12L85C695
import Pure12L85C696
import Pure12L85C697
import Pure12L85C702
import Pure12L85C703
import Pure12L85C704
import Pure12L85C705
import Pure12L85C706
import Pure12L85C707
import Pure12L85C708
import Pure12L85C709
import Pure12L85C710
import Pure12L85C711
import Pure12L85C712
import Pure12L85C713
import Pure12L85C714
import Pure12L85C715
import Pure12L85C716
import Pure12L85C717
import Pure12L85C718
import Pure12L85C970

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000

namespace Pure12L85
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge
open LeapsInBounds.Golomb
def t9103 : CertTree := (.advance 9 11 t19865)
theorem t9103_ok : checkTreeNode 12 85 7 [3,1,0,0,0,0,0,6,0,5,2] [] [] t9103 = true :=
  CertHelpers.adv_ok (by decide +kernel) t19865_ok
def t9102 : CertTree := (.advance 9 11 t19864)
theorem t9102_ok : checkTreeNode 12 85 7 [3,1,0,0,0,0,6,0,0,5,2] [] [] t9102 = true :=
  CertHelpers.adv_ok (by decide +kernel) t19864_ok
def t9101 : CertTree := (.advance 9 11 t19863)
theorem t9101_ok : checkTreeNode 12 85 7 [3,1,0,0,0,6,0,0,0,5,2] [] [] t9101 = true :=
  CertHelpers.adv_ok (by decide +kernel) t19863_ok
def t9100 : CertTree := (.advance 9 11 t19862)
theorem t9100_ok : checkTreeNode 12 85 7 [3,1,0,0,6,0,0,0,0,5,2] [] [] t9100 = true :=
  CertHelpers.adv_ok (by decide +kernel) t19862_ok
def t9099 : CertTree := (.advance 9 11 t19861)
theorem t9099_ok : checkTreeNode 12 85 7 [3,1,0,6,0,0,0,0,0,5,2] [] [] t9099 = true :=
  CertHelpers.adv_ok (by decide +kernel) t19861_ok
def t9022 : CertTree := (.advance 9 11 t19604)
theorem t9022_ok : checkTreeNode 12 85 7 [3,1,0,0,0,0,6,0,0,2,5] [] [] t9022 = true :=
  CertHelpers.adv_ok (by decide +kernel) t19604_ok
def t9020 : CertTree := (.advance 9 11 t19602)
theorem t9020_ok : checkTreeNode 12 85 7 [3,1,0,0,6,0,0,0,0,2,5] [] [] t9020 = true :=
  CertHelpers.adv_ok (by decide +kernel) t19602_ok
def t8645 : CertTree := (.advance 0 2 t18580)
theorem t8645_ok : checkTreeNode 12 85 7 [1,6,0,0,0,0,0,4,0,3,2] [] [] t8645 = true :=
  CertHelpers.adv_ok (by decide +kernel) t18580_ok
def t8637 : CertTree := (.advance 0 2 t18537)
theorem t8637_ok : checkTreeNode 12 85 7 [1,6,0,0,0,0,4,0,0,3,2] [] [] t8637 = true :=
  CertHelpers.adv_ok (by decide +kernel) t18537_ok
def t8629 : CertTree := (.advance 0 2 t18494)
theorem t8629_ok : checkTreeNode 12 85 7 [1,6,0,0,0,4,0,0,0,3,2] [] [] t8629 = true :=
  CertHelpers.adv_ok (by decide +kernel) t18494_ok
def t8621 : CertTree := (.advance 0 2 t18451)
theorem t8621_ok : checkTreeNode 12 85 7 [1,6,0,0,4,0,0,0,0,3,2] [] [] t8621 = true :=
  CertHelpers.adv_ok (by decide +kernel) t18451_ok
def t8613 : CertTree := (.advance 0 2 t18408)
theorem t8613_ok : checkTreeNode 12 85 7 [1,6,0,4,0,0,0,0,0,3,2] [] [] t8613 = true :=
  CertHelpers.adv_ok (by decide +kernel) t18408_ok
def t7255 : CertTree := (.advance 9 11 t15726)
theorem t7255_ok : checkTreeNode 12 85 7 [1,3,0,0,0,0,0,6,0,5,2] [] [] t7255 = true :=
  CertHelpers.adv_ok (by decide +kernel) t15726_ok
def t7254 : CertTree := (.advance 9 11 t15725)
theorem t7254_ok : checkTreeNode 12 85 7 [1,3,0,0,0,0,6,0,0,5,2] [] [] t7254 = true :=
  CertHelpers.adv_ok (by decide +kernel) t15725_ok
def t7253 : CertTree := (.advance 9 11 t15724)
theorem t7253_ok : checkTreeNode 12 85 7 [1,3,0,0,0,6,0,0,0,5,2] [] [] t7253 = true :=
  CertHelpers.adv_ok (by decide +kernel) t15724_ok
def t7252 : CertTree := (.advance 9 11 t15723)
theorem t7252_ok : checkTreeNode 12 85 7 [1,3,0,0,6,0,0,0,0,5,2] [] [] t7252 = true :=
  CertHelpers.adv_ok (by decide +kernel) t15723_ok
def t7251 : CertTree := (.advance 9 11 t15722)
theorem t7251_ok : checkTreeNode 12 85 7 [1,3,0,6,0,0,0,0,0,5,2] [] [] t7251 = true :=
  CertHelpers.adv_ok (by decide +kernel) t15722_ok
def t7186 : CertTree := (.advance 0 2 t15378)
theorem t7186_ok : checkTreeNode 12 85 7 [1,6,0,0,0,0,0,4,0,2,3] [] [] t7186 = true :=
  CertHelpers.adv_ok (by decide +kernel) t15378_ok
def t7178 : CertTree := (.advance 0 2 t15335)
theorem t7178_ok : checkTreeNode 12 85 7 [1,6,0,0,0,0,4,0,0,2,3] [] [] t7178 = true :=
  CertHelpers.adv_ok (by decide +kernel) t15335_ok
def t7170 : CertTree := (.advance 0 2 t15292)
theorem t7170_ok : checkTreeNode 12 85 7 [1,6,0,0,0,4,0,0,0,2,3] [] [] t7170 = true :=
  CertHelpers.adv_ok (by decide +kernel) t15292_ok
def t7162 : CertTree := (.advance 0 2 t15249)
theorem t7162_ok : checkTreeNode 12 85 7 [1,6,0,0,4,0,0,0,0,2,3] [] [] t7162 = true :=
  CertHelpers.adv_ok (by decide +kernel) t15249_ok
def t7154 : CertTree := (.advance 0 2 t15206)
theorem t7154_ok : checkTreeNode 12 85 7 [1,6,0,4,0,0,0,0,0,2,3] [] [] t7154 = true :=
  CertHelpers.adv_ok (by decide +kernel) t15206_ok
def t6883 : CertTree := (.advance 9 11 t14798)
theorem t6883_ok : checkTreeNode 12 85 7 [1,3,0,0,0,0,0,6,0,2,5] [] [] t6883 = true :=
  CertHelpers.adv_ok (by decide +kernel) t14798_ok
def t6882 : CertTree := (.advance 9 11 t14797)
theorem t6882_ok : checkTreeNode 12 85 7 [1,3,0,0,0,0,6,0,0,2,5] [] [] t6882 = true :=
  CertHelpers.adv_ok (by decide +kernel) t14797_ok
def t6881 : CertTree := (.advance 9 11 t14796)
theorem t6881_ok : checkTreeNode 12 85 7 [1,3,0,0,0,6,0,0,0,2,5] [] [] t6881 = true :=
  CertHelpers.adv_ok (by decide +kernel) t14796_ok
def t6880 : CertTree := (.advance 9 11 t14795)
theorem t6880_ok : checkTreeNode 12 85 7 [1,3,0,0,6,0,0,0,0,2,5] [] [] t6880 = true :=
  CertHelpers.adv_ok (by decide +kernel) t14795_ok
def t6879 : CertTree := (.advance 9 11 t14794)
theorem t6879_ok : checkTreeNode 12 85 7 [1,3,0,6,0,0,0,0,0,2,5] [] [] t6879 = true :=
  CertHelpers.adv_ok (by decide +kernel) t14794_ok
def t6534 : CertTree := (.advance 9 11 t14248)
theorem t6534_ok : checkTreeNode 12 85 7 [1,5,0,0,0,0,0,2,0,4,3] [] [] t6534 = true :=
  CertHelpers.adv_ok (by decide +kernel) t14248_ok
def t6410 : CertTree := (.advance 9 11 t14026)
theorem t6410_ok : checkTreeNode 12 85 7 [1,5,0,0,0,0,0,2,0,3,4] [] [] t6410 = true :=
  CertHelpers.adv_ok (by decide +kernel) t14026_ok
def t6271 : CertTree := (.advance 9 11 t13882)
theorem t6271_ok : checkTreeNode 12 85 7 [1,5,0,0,0,0,2,0,0,4,3] [] [] t6271 = true :=
  CertHelpers.adv_ok (by decide +kernel) t13882_ok
def t6123 : CertTree := (.advance 9 11 t13610)
theorem t6123_ok : checkTreeNode 12 85 7 [1,5,0,0,0,0,2,0,0,3,4] [] [] t6123 = true :=
  CertHelpers.adv_ok (by decide +kernel) t13610_ok
def t5918 : CertTree := (.advance 9 11 t13356)
theorem t5918_ok : checkTreeNode 12 85 7 [1,5,0,0,0,2,0,0,0,4,3] [] [] t5918 = true :=
  CertHelpers.adv_ok (by decide +kernel) t13356_ok
def t5746 : CertTree := (.advance 9 11 t13073)
theorem t5746_ok : checkTreeNode 12 85 7 [1,5,0,0,0,2,0,0,0,3,4] [] [] t5746 = true :=
  CertHelpers.adv_ok (by decide +kernel) t13073_ok
def t5544 : CertTree := (.advance 9 11 t12813)
theorem t5544_ok : checkTreeNode 12 85 7 [1,5,0,0,2,0,0,0,0,4,3] [] [] t5544 = true :=
  CertHelpers.adv_ok (by decide +kernel) t12813_ok
def t5395 : CertTree := (.advance 9 11 t12570)
theorem t5395_ok : checkTreeNode 12 85 7 [1,5,0,0,2,0,0,0,0,3,4] [] [] t5395 = true :=
  CertHelpers.adv_ok (by decide +kernel) t12570_ok
def t5197 : CertTree := (.advance 9 11 t12332)
theorem t5197_ok : checkTreeNode 12 85 7 [1,5,0,2,0,0,0,0,0,4,3] [] [] t5197 = true :=
  CertHelpers.adv_ok (by decide +kernel) t12332_ok
def t5072 : CertTree := (.advance 9 11 t12117)
theorem t5072_ok : checkTreeNode 12 85 7 [1,5,0,2,0,0,0,0,0,3,4] [] [] t5072 = true :=
  CertHelpers.adv_ok (by decide +kernel) t12117_ok
def t3979 : CertTree := (.advance 0 2 t9884)
theorem t3979_ok : checkTreeNode 12 85 6 [2,4,0,0,1,0,0,0,0,5,3] [] [] t3979 = true :=
  CertHelpers.adv_ok (by decide +kernel) t9884_ok
def t3559 : CertTree := (.branch false t9149 [(2,t9150),(3,t9151),(4,t9152),(5,t9153),(6,t9154),(8,t9155),(9,t9156)])
theorem t3559_ok : checkTreeNode 12 85 6 [4,1,0,0,0,0,0,3,0,0,2] [] [] t3559 = true :=
  CertHelpers.branch_ok (by decide +kernel) t9149_ok
    (CertHelpers.gc_cons (by decide +kernel) t9150_ok (CertHelpers.gc_cons (by decide +kernel) t9151_ok (CertHelpers.gc_cons (by decide +kernel) t9152_ok (CertHelpers.gc_cons (by decide +kernel) t9153_ok (CertHelpers.gc_cons (by decide +kernel) t9154_ok (CertHelpers.gc_cons (by decide +kernel) t9155_ok (CertHelpers.gc_cons (by decide +kernel) t9156_ok CertHelpers.gc_nil)))))))
def t3526 : CertTree := (.branch false t9138 [(2,t9139),(3,t9140),(4,t9141),(5,t9142),(7,t9143),(8,t9144),(9,t9145)])
theorem t3526_ok : checkTreeNode 12 85 6 [4,1,0,0,0,0,3,0,0,0,2] [] [] t3526 = true :=
  CertHelpers.branch_ok (by decide +kernel) t9138_ok
    (CertHelpers.gc_cons (by decide +kernel) t9139_ok (CertHelpers.gc_cons (by decide +kernel) t9140_ok (CertHelpers.gc_cons (by decide +kernel) t9141_ok (CertHelpers.gc_cons (by decide +kernel) t9142_ok (CertHelpers.gc_cons (by decide +kernel) t9143_ok (CertHelpers.gc_cons (by decide +kernel) t9144_ok (CertHelpers.gc_cons (by decide +kernel) t9145_ok CertHelpers.gc_nil)))))))
def t3493 : CertTree := (.branch false t9127 [(2,t9128),(3,t9129),(4,t9130),(6,t9131),(7,t9132),(8,t9133),(9,t9134)])
theorem t3493_ok : checkTreeNode 12 85 6 [4,1,0,0,0,3,0,0,0,0,2] [] [] t3493 = true :=
  CertHelpers.branch_ok (by decide +kernel) t9127_ok
    (CertHelpers.gc_cons (by decide +kernel) t9128_ok (CertHelpers.gc_cons (by decide +kernel) t9129_ok (CertHelpers.gc_cons (by decide +kernel) t9130_ok (CertHelpers.gc_cons (by decide +kernel) t9131_ok (CertHelpers.gc_cons (by decide +kernel) t9132_ok (CertHelpers.gc_cons (by decide +kernel) t9133_ok (CertHelpers.gc_cons (by decide +kernel) t9134_ok CertHelpers.gc_nil)))))))
def t3460 : CertTree := (.branch false t9116 [(2,t9117),(3,t9118),(5,t9119),(6,t9120),(7,t9121),(8,t9122),(9,t9123)])
theorem t3460_ok : checkTreeNode 12 85 6 [4,1,0,0,3,0,0,0,0,0,2] [] [] t3460 = true :=
  CertHelpers.branch_ok (by decide +kernel) t9116_ok
    (CertHelpers.gc_cons (by decide +kernel) t9117_ok (CertHelpers.gc_cons (by decide +kernel) t9118_ok (CertHelpers.gc_cons (by decide +kernel) t9119_ok (CertHelpers.gc_cons (by decide +kernel) t9120_ok (CertHelpers.gc_cons (by decide +kernel) t9121_ok (CertHelpers.gc_cons (by decide +kernel) t9122_ok (CertHelpers.gc_cons (by decide +kernel) t9123_ok CertHelpers.gc_nil)))))))
def t3427 : CertTree := (.branch false t9105 [(2,t9106),(4,t9107),(5,t9108),(6,t9109),(7,t9110),(8,t9111),(9,t9112)])
theorem t3427_ok : checkTreeNode 12 85 6 [4,1,0,3,0,0,0,0,0,0,2] [] [] t3427 = true :=
  CertHelpers.branch_ok (by decide +kernel) t9105_ok
    (CertHelpers.gc_cons (by decide +kernel) t9106_ok (CertHelpers.gc_cons (by decide +kernel) t9107_ok (CertHelpers.gc_cons (by decide +kernel) t9108_ok (CertHelpers.gc_cons (by decide +kernel) t9109_ok (CertHelpers.gc_cons (by decide +kernel) t9110_ok (CertHelpers.gc_cons (by decide +kernel) t9111_ok (CertHelpers.gc_cons (by decide +kernel) t9112_ok CertHelpers.gc_nil)))))))
def t3424 : CertTree := (.branch false t9081 [(2,t9082),(3,t9083),(4,t9084),(5,t9085),(6,t9086),(8,t9087),(9,t9088)])
theorem t3424_ok : checkTreeNode 12 85 6 [3,1,0,0,0,0,0,5,0,0,2] [] [] t3424 = true :=
  CertHelpers.branch_ok (by decide +kernel) t9081_ok
    (CertHelpers.gc_cons (by decide +kernel) t9082_ok (CertHelpers.gc_cons (by decide +kernel) t9083_ok (CertHelpers.gc_cons (by decide +kernel) t9084_ok (CertHelpers.gc_cons (by decide +kernel) t9085_ok (CertHelpers.gc_cons (by decide +kernel) t9086_ok (CertHelpers.gc_cons (by decide +kernel) t9087_ok (CertHelpers.gc_cons (by decide +kernel) t9088_ok CertHelpers.gc_nil)))))))
def t3423 : CertTree := (.branch false t9073 [(2,t9074),(3,t9075),(4,t9076),(5,t9077),(7,t9078),(8,t9079),(9,t9080)])
theorem t3423_ok : checkTreeNode 12 85 6 [3,1,0,0,0,0,5,0,0,0,2] [] [] t3423 = true :=
  CertHelpers.branch_ok (by decide +kernel) t9073_ok
    (CertHelpers.gc_cons (by decide +kernel) t9074_ok (CertHelpers.gc_cons (by decide +kernel) t9075_ok (CertHelpers.gc_cons (by decide +kernel) t9076_ok (CertHelpers.gc_cons (by decide +kernel) t9077_ok (CertHelpers.gc_cons (by decide +kernel) t9078_ok (CertHelpers.gc_cons (by decide +kernel) t9079_ok (CertHelpers.gc_cons (by decide +kernel) t9080_ok CertHelpers.gc_nil)))))))
def t3422 : CertTree := (.branch false t9065 [(2,t9066),(3,t9067),(4,t9068),(6,t9069),(7,t9070),(8,t9071),(9,t9072)])
theorem t3422_ok : checkTreeNode 12 85 6 [3,1,0,0,0,5,0,0,0,0,2] [] [] t3422 = true :=
  CertHelpers.branch_ok (by decide +kernel) t9065_ok
    (CertHelpers.gc_cons (by decide +kernel) t9066_ok (CertHelpers.gc_cons (by decide +kernel) t9067_ok (CertHelpers.gc_cons (by decide +kernel) t9068_ok (CertHelpers.gc_cons (by decide +kernel) t9069_ok (CertHelpers.gc_cons (by decide +kernel) t9070_ok (CertHelpers.gc_cons (by decide +kernel) t9071_ok (CertHelpers.gc_cons (by decide +kernel) t9072_ok CertHelpers.gc_nil)))))))
def t3421 : CertTree := (.branch false t9057 [(2,t9058),(3,t9059),(5,t9060),(6,t9061),(7,t9062),(8,t9063),(9,t9064)])
theorem t3421_ok : checkTreeNode 12 85 6 [3,1,0,0,5,0,0,0,0,0,2] [] [] t3421 = true :=
  CertHelpers.branch_ok (by decide +kernel) t9057_ok
    (CertHelpers.gc_cons (by decide +kernel) t9058_ok (CertHelpers.gc_cons (by decide +kernel) t9059_ok (CertHelpers.gc_cons (by decide +kernel) t9060_ok (CertHelpers.gc_cons (by decide +kernel) t9061_ok (CertHelpers.gc_cons (by decide +kernel) t9062_ok (CertHelpers.gc_cons (by decide +kernel) t9063_ok (CertHelpers.gc_cons (by decide +kernel) t9064_ok CertHelpers.gc_nil)))))))
def t3420 : CertTree := (.branch false t9049 [(2,t9050),(4,t9051),(5,t9052),(6,t9053),(7,t9054),(8,t9055),(9,t9056)])
theorem t3420_ok : checkTreeNode 12 85 6 [3,1,0,5,0,0,0,0,0,0,2] [] [] t3420 = true :=
  CertHelpers.branch_ok (by decide +kernel) t9049_ok
    (CertHelpers.gc_cons (by decide +kernel) t9050_ok (CertHelpers.gc_cons (by decide +kernel) t9051_ok (CertHelpers.gc_cons (by decide +kernel) t9052_ok (CertHelpers.gc_cons (by decide +kernel) t9053_ok (CertHelpers.gc_cons (by decide +kernel) t9054_ok (CertHelpers.gc_cons (by decide +kernel) t9055_ok (CertHelpers.gc_cons (by decide +kernel) t9056_ok CertHelpers.gc_nil)))))))
def t3316 : CertTree := (.branch false t8892 [(2,t8893),(3,t8894),(4,t8895),(5,t8896),(6,t8897),(7,t8898),(8,t8899)])
theorem t3316_ok : checkTreeNode 12 85 6 [2,1,0,0,0,0,0,0,0,5,4] [] [] t3316 = true :=
  CertHelpers.branch_ok (by decide +kernel) t8892_ok
    (CertHelpers.gc_cons (by decide +kernel) t8893_ok (CertHelpers.gc_cons (by decide +kernel) t8894_ok (CertHelpers.gc_cons (by decide +kernel) t8895_ok (CertHelpers.gc_cons (by decide +kernel) t8896_ok (CertHelpers.gc_cons (by decide +kernel) t8897_ok (CertHelpers.gc_cons (by decide +kernel) t8898_ok (CertHelpers.gc_cons (by decide +kernel) t8899_ok CertHelpers.gc_nil)))))))
def t3313 : CertTree := (.branch false t8868 [(2,t8869),(3,t8870),(4,t8871),(5,t8872),(7,t8873),(8,t8874),(9,t8875)])
theorem t3313_ok : checkTreeNode 12 85 6 [2,1,0,0,0,0,5,0,0,0,4] [] [] t3313 = true :=
  CertHelpers.branch_ok (by decide +kernel) t8868_ok
    (CertHelpers.gc_cons (by decide +kernel) t8869_ok (CertHelpers.gc_cons (by decide +kernel) t8870_ok (CertHelpers.gc_cons (by decide +kernel) t8871_ok (CertHelpers.gc_cons (by decide +kernel) t8872_ok (CertHelpers.gc_cons (by decide +kernel) t8873_ok (CertHelpers.gc_cons (by decide +kernel) t8874_ok (CertHelpers.gc_cons (by decide +kernel) t8875_ok CertHelpers.gc_nil)))))))
def t3312 : CertTree := (.branch false t8860 [(2,t8861),(3,t8862),(4,t8863),(6,t8864),(7,t8865),(8,t8866),(9,t8867)])
theorem t3312_ok : checkTreeNode 12 85 6 [2,1,0,0,0,5,0,0,0,0,4] [] [] t3312 = true :=
  CertHelpers.branch_ok (by decide +kernel) t8860_ok
    (CertHelpers.gc_cons (by decide +kernel) t8861_ok (CertHelpers.gc_cons (by decide +kernel) t8862_ok (CertHelpers.gc_cons (by decide +kernel) t8863_ok (CertHelpers.gc_cons (by decide +kernel) t8864_ok (CertHelpers.gc_cons (by decide +kernel) t8865_ok (CertHelpers.gc_cons (by decide +kernel) t8866_ok (CertHelpers.gc_cons (by decide +kernel) t8867_ok CertHelpers.gc_nil)))))))
def t3311 : CertTree := (.branch false t8852 [(2,t8853),(3,t8854),(5,t8855),(6,t8856),(7,t8857),(8,t8858),(9,t8859)])
theorem t3311_ok : checkTreeNode 12 85 6 [2,1,0,0,5,0,0,0,0,0,4] [] [] t3311 = true :=
  CertHelpers.branch_ok (by decide +kernel) t8852_ok
    (CertHelpers.gc_cons (by decide +kernel) t8853_ok (CertHelpers.gc_cons (by decide +kernel) t8854_ok (CertHelpers.gc_cons (by decide +kernel) t8855_ok (CertHelpers.gc_cons (by decide +kernel) t8856_ok (CertHelpers.gc_cons (by decide +kernel) t8857_ok (CertHelpers.gc_cons (by decide +kernel) t8858_ok (CertHelpers.gc_cons (by decide +kernel) t8859_ok CertHelpers.gc_nil)))))))
def t3310 : CertTree := (.branch false t8844 [(2,t8845),(4,t8846),(5,t8847),(6,t8848),(7,t8849),(8,t8850),(9,t8851)])
theorem t3310_ok : checkTreeNode 12 85 6 [2,1,0,5,0,0,0,0,0,0,4] [] [] t3310 = true :=
  CertHelpers.branch_ok (by decide +kernel) t8844_ok
    (CertHelpers.gc_cons (by decide +kernel) t8845_ok (CertHelpers.gc_cons (by decide +kernel) t8846_ok (CertHelpers.gc_cons (by decide +kernel) t8847_ok (CertHelpers.gc_cons (by decide +kernel) t8848_ok (CertHelpers.gc_cons (by decide +kernel) t8849_ok (CertHelpers.gc_cons (by decide +kernel) t8850_ok (CertHelpers.gc_cons (by decide +kernel) t8851_ok CertHelpers.gc_nil)))))))
def t3307 : CertTree := (.branch false t8836 [(2,t8837),(3,t8838),(4,t8839),(5,t8840),(6,t8841),(7,t8842),(8,t8843)])
theorem t3307_ok : checkTreeNode 12 85 6 [2,1,0,0,0,0,0,0,0,4,5] [] [] t3307 = true :=
  CertHelpers.branch_ok (by decide +kernel) t8836_ok
    (CertHelpers.gc_cons (by decide +kernel) t8837_ok (CertHelpers.gc_cons (by decide +kernel) t8838_ok (CertHelpers.gc_cons (by decide +kernel) t8839_ok (CertHelpers.gc_cons (by decide +kernel) t8840_ok (CertHelpers.gc_cons (by decide +kernel) t8841_ok (CertHelpers.gc_cons (by decide +kernel) t8842_ok (CertHelpers.gc_cons (by decide +kernel) t8843_ok CertHelpers.gc_nil)))))))
def t3177 : CertTree := (.advance 9 11 t8413)
theorem t3177_ok : checkTreeNode 12 85 6 [1,0,0,0,5,0,0,3,0,4,2] [] [] t3177 = true :=
  CertHelpers.adv_ok (by decide +kernel) t8413_ok
def t3176 : CertTree := (.advance 9 11 t8412)
theorem t3176_ok : checkTreeNode 12 85 6 [1,0,0,5,0,0,0,3,0,4,2] [] [] t3176 = true :=
  CertHelpers.adv_ok (by decide +kernel) t8412_ok
def t3150 : CertTree := (.advance 0 2 t8360)
theorem t3150_ok : checkTreeNode 12 85 6 [1,5,0,0,0,4,0,3,0,0,2] [] [] t3150 = true :=
  CertHelpers.adv_ok (by decide +kernel) t8360_ok
def t3124 : CertTree := (.branch false t8237 [(2,t8238),(3,t8239),(4,t8240),(5,t8241),(6,t8242),(8,t8243),(9,t8244)])
theorem t3124_ok : checkTreeNode 12 85 6 [1,4,0,0,0,0,0,3,0,0,2] [] [] t3124 = true :=
  CertHelpers.branch_ok (by decide +kernel) t8237_ok
    (CertHelpers.gc_cons (by decide +kernel) t8238_ok (CertHelpers.gc_cons (by decide +kernel) t8239_ok (CertHelpers.gc_cons (by decide +kernel) t8240_ok (CertHelpers.gc_cons (by decide +kernel) t8241_ok (CertHelpers.gc_cons (by decide +kernel) t8242_ok (CertHelpers.gc_cons (by decide +kernel) t8243_ok (CertHelpers.gc_cons (by decide +kernel) t8244_ok CertHelpers.gc_nil)))))))
def t3120 : CertTree := (.advance 9 11 t8233)
theorem t3120_ok : checkTreeNode 12 85 6 [1,0,0,0,5,0,3,0,0,4,2] [] [] t3120 = true :=
  CertHelpers.adv_ok (by decide +kernel) t8233_ok
def t3119 : CertTree := (.advance 9 11 t8232)
theorem t3119_ok : checkTreeNode 12 85 6 [1,0,0,5,0,0,3,0,0,4,2] [] [] t3119 = true :=
  CertHelpers.adv_ok (by decide +kernel) t8232_ok
def t3067 : CertTree := (.branch false t8035 [(2,t8036),(3,t8037),(4,t8038),(5,t8039),(7,t8040),(8,t8041),(9,t8042)])
theorem t3067_ok : checkTreeNode 12 85 6 [1,4,0,0,0,0,3,0,0,0,2] [] [] t3067 = true :=
  CertHelpers.branch_ok (by decide +kernel) t8035_ok
    (CertHelpers.gc_cons (by decide +kernel) t8036_ok (CertHelpers.gc_cons (by decide +kernel) t8037_ok (CertHelpers.gc_cons (by decide +kernel) t8038_ok (CertHelpers.gc_cons (by decide +kernel) t8039_ok (CertHelpers.gc_cons (by decide +kernel) t8040_ok (CertHelpers.gc_cons (by decide +kernel) t8041_ok (CertHelpers.gc_cons (by decide +kernel) t8042_ok CertHelpers.gc_nil)))))))
def t3065 : CertTree := (.advance 9 11 t8033)
theorem t3065_ok : checkTreeNode 12 85 6 [1,0,0,0,0,3,0,5,0,4,2] [] [] t3065 = true :=
  CertHelpers.adv_ok (by decide +kernel) t8033_ok
def t3062 : CertTree := (.advance 9 11 t8030)
theorem t3062_ok : checkTreeNode 12 85 6 [1,0,0,5,0,3,0,0,0,4,2] [] [] t3062 = true :=
  CertHelpers.adv_ok (by decide +kernel) t8030_ok
def t3010 : CertTree := (.branch false t7819 [(2,t7820),(3,t7821),(4,t7822),(6,t7823),(7,t7824),(8,t7825),(9,t7826)])
theorem t3010_ok : checkTreeNode 12 85 6 [1,4,0,0,0,3,0,0,0,0,2] [] [] t3010 = true :=
  CertHelpers.branch_ok (by decide +kernel) t7819_ok
    (CertHelpers.gc_cons (by decide +kernel) t7820_ok (CertHelpers.gc_cons (by decide +kernel) t7821_ok (CertHelpers.gc_cons (by decide +kernel) t7822_ok (CertHelpers.gc_cons (by decide +kernel) t7823_ok (CertHelpers.gc_cons (by decide +kernel) t7824_ok (CertHelpers.gc_cons (by decide +kernel) t7825_ok (CertHelpers.gc_cons (by decide +kernel) t7826_ok CertHelpers.gc_nil)))))))
def t3008 : CertTree := (.advance 9 11 t7817)
theorem t3008_ok : checkTreeNode 12 85 6 [1,0,0,0,3,0,0,5,0,4,2] [] [] t3008 = true :=
  CertHelpers.adv_ok (by decide +kernel) t7817_ok
def t3007 : CertTree := (.advance 9 11 t7816)
theorem t3007_ok : checkTreeNode 12 85 6 [1,0,0,0,3,0,5,0,0,4,2] [] [] t3007 = true :=
  CertHelpers.adv_ok (by decide +kernel) t7816_ok
def t2953 : CertTree := (.branch false t7618 [(2,t7619),(3,t7620),(5,t7621),(6,t7622),(7,t7623),(8,t7624),(9,t7625)])
theorem t2953_ok : checkTreeNode 12 85 6 [1,4,0,0,3,0,0,0,0,0,2] [] [] t2953 = true :=
  CertHelpers.branch_ok (by decide +kernel) t7618_ok
    (CertHelpers.gc_cons (by decide +kernel) t7619_ok (CertHelpers.gc_cons (by decide +kernel) t7620_ok (CertHelpers.gc_cons (by decide +kernel) t7621_ok (CertHelpers.gc_cons (by decide +kernel) t7622_ok (CertHelpers.gc_cons (by decide +kernel) t7623_ok (CertHelpers.gc_cons (by decide +kernel) t7624_ok (CertHelpers.gc_cons (by decide +kernel) t7625_ok CertHelpers.gc_nil)))))))
def t2951 : CertTree := (.advance 9 11 t7616)
theorem t2951_ok : checkTreeNode 12 85 6 [1,0,0,3,0,0,0,5,0,4,2] [] [] t2951 = true :=
  CertHelpers.adv_ok (by decide +kernel) t7616_ok
def t2950 : CertTree := (.advance 9 11 t7615)
theorem t2950_ok : checkTreeNode 12 85 6 [1,0,0,3,0,0,5,0,0,4,2] [] [] t2950 = true :=
  CertHelpers.adv_ok (by decide +kernel) t7615_ok
def t2896 : CertTree := (.branch false t7439 [(2,t7440),(4,t7441),(5,t7442),(6,t7443),(7,t7444),(8,t7445),(9,t7446)])
theorem t2896_ok : checkTreeNode 12 85 6 [1,4,0,3,0,0,0,0,0,0,2] [] [] t2896 = true :=
  CertHelpers.branch_ok (by decide +kernel) t7439_ok
    (CertHelpers.gc_cons (by decide +kernel) t7440_ok (CertHelpers.gc_cons (by decide +kernel) t7441_ok (CertHelpers.gc_cons (by decide +kernel) t7442_ok (CertHelpers.gc_cons (by decide +kernel) t7443_ok (CertHelpers.gc_cons (by decide +kernel) t7444_ok (CertHelpers.gc_cons (by decide +kernel) t7445_ok (CertHelpers.gc_cons (by decide +kernel) t7446_ok CertHelpers.gc_nil)))))))
def t2837 : CertTree := (.branch false t7233 [(2,t7234),(3,t7235),(4,t7236),(5,t7237),(6,t7238),(8,t7239),(9,t7240)])
theorem t2837_ok : checkTreeNode 12 85 6 [1,3,0,0,0,0,0,5,0,0,2] [] [] t2837 = true :=
  CertHelpers.branch_ok (by decide +kernel) t7233_ok
    (CertHelpers.gc_cons (by decide +kernel) t7234_ok (CertHelpers.gc_cons (by decide +kernel) t7235_ok (CertHelpers.gc_cons (by decide +kernel) t7236_ok (CertHelpers.gc_cons (by decide +kernel) t7237_ok (CertHelpers.gc_cons (by decide +kernel) t7238_ok (CertHelpers.gc_cons (by decide +kernel) t7239_ok (CertHelpers.gc_cons (by decide +kernel) t7240_ok CertHelpers.gc_nil)))))))
def t2836 : CertTree := (.branch false t7225 [(2,t7226),(3,t7227),(4,t7228),(5,t7229),(7,t7230),(8,t7231),(9,t7232)])
theorem t2836_ok : checkTreeNode 12 85 6 [1,3,0,0,0,0,5,0,0,0,2] [] [] t2836 = true :=
  CertHelpers.branch_ok (by decide +kernel) t7225_ok
    (CertHelpers.gc_cons (by decide +kernel) t7226_ok (CertHelpers.gc_cons (by decide +kernel) t7227_ok (CertHelpers.gc_cons (by decide +kernel) t7228_ok (CertHelpers.gc_cons (by decide +kernel) t7229_ok (CertHelpers.gc_cons (by decide +kernel) t7230_ok (CertHelpers.gc_cons (by decide +kernel) t7231_ok (CertHelpers.gc_cons (by decide +kernel) t7232_ok CertHelpers.gc_nil)))))))
def t2835 : CertTree := (.branch false t7217 [(2,t7218),(3,t7219),(4,t7220),(6,t7221),(7,t7222),(8,t7223),(9,t7224)])
theorem t2835_ok : checkTreeNode 12 85 6 [1,3,0,0,0,5,0,0,0,0,2] [] [] t2835 = true :=
  CertHelpers.branch_ok (by decide +kernel) t7217_ok
    (CertHelpers.gc_cons (by decide +kernel) t7218_ok (CertHelpers.gc_cons (by decide +kernel) t7219_ok (CertHelpers.gc_cons (by decide +kernel) t7220_ok (CertHelpers.gc_cons (by decide +kernel) t7221_ok (CertHelpers.gc_cons (by decide +kernel) t7222_ok (CertHelpers.gc_cons (by decide +kernel) t7223_ok (CertHelpers.gc_cons (by decide +kernel) t7224_ok CertHelpers.gc_nil)))))))
def t2834 : CertTree := (.branch false t7209 [(2,t7210),(3,t7211),(5,t7212),(6,t7213),(7,t7214),(8,t7215),(9,t7216)])
theorem t2834_ok : checkTreeNode 12 85 6 [1,3,0,0,5,0,0,0,0,0,2] [] [] t2834 = true :=
  CertHelpers.branch_ok (by decide +kernel) t7209_ok
    (CertHelpers.gc_cons (by decide +kernel) t7210_ok (CertHelpers.gc_cons (by decide +kernel) t7211_ok (CertHelpers.gc_cons (by decide +kernel) t7212_ok (CertHelpers.gc_cons (by decide +kernel) t7213_ok (CertHelpers.gc_cons (by decide +kernel) t7214_ok (CertHelpers.gc_cons (by decide +kernel) t7215_ok (CertHelpers.gc_cons (by decide +kernel) t7216_ok CertHelpers.gc_nil)))))))
def t2833 : CertTree := (.branch false t7201 [(2,t7202),(4,t7203),(5,t7204),(6,t7205),(7,t7206),(8,t7207),(9,t7208)])
theorem t2833_ok : checkTreeNode 12 85 6 [1,3,0,5,0,0,0,0,0,0,2] [] [] t2833 = true :=
  CertHelpers.branch_ok (by decide +kernel) t7201_ok
    (CertHelpers.gc_cons (by decide +kernel) t7202_ok (CertHelpers.gc_cons (by decide +kernel) t7203_ok (CertHelpers.gc_cons (by decide +kernel) t7204_ok (CertHelpers.gc_cons (by decide +kernel) t7205_ok (CertHelpers.gc_cons (by decide +kernel) t7206_ok (CertHelpers.gc_cons (by decide +kernel) t7207_ok (CertHelpers.gc_cons (by decide +kernel) t7208_ok CertHelpers.gc_nil)))))))
def t2821 : CertTree := (.advance 9 11 t7143)
theorem t2821_ok : checkTreeNode 12 85 6 [1,0,0,0,5,0,0,3,0,2,4] [] [] t2821 = true :=
  CertHelpers.adv_ok (by decide +kernel) t7143_ok
def t2694 : CertTree := (.branch false t7017 [(2,t7018),(3,t7019),(4,t7020),(6,t7021),(7,t7022),(8,t7023),(10,t7024)])
theorem t2694_ok : checkTreeNode 12 85 6 [1,4,0,0,0,3,0,0,0,2,0] [] [] t2694 = true :=
  CertHelpers.branch_ok (by decide +kernel) t7017_ok
    (CertHelpers.gc_cons (by decide +kernel) t7018_ok (CertHelpers.gc_cons (by decide +kernel) t7019_ok (CertHelpers.gc_cons (by decide +kernel) t7020_ok (CertHelpers.gc_cons (by decide +kernel) t7021_ok (CertHelpers.gc_cons (by decide +kernel) t7022_ok (CertHelpers.gc_cons (by decide +kernel) t7023_ok (CertHelpers.gc_cons (by decide +kernel) t7024_ok CertHelpers.gc_nil)))))))
def t2577 : CertTree := (.branch false t6869 [(2,t6870),(3,t6871),(4,t6872),(5,t6873),(6,t6874),(8,t6875),(10,t6876)])
theorem t2577_ok : checkTreeNode 12 85 6 [1,3,0,0,0,0,0,5,0,2,0] [] [] t2577 = true :=
  CertHelpers.branch_ok (by decide +kernel) t6869_ok
    (CertHelpers.gc_cons (by decide +kernel) t6870_ok (CertHelpers.gc_cons (by decide +kernel) t6871_ok (CertHelpers.gc_cons (by decide +kernel) t6872_ok (CertHelpers.gc_cons (by decide +kernel) t6873_ok (CertHelpers.gc_cons (by decide +kernel) t6874_ok (CertHelpers.gc_cons (by decide +kernel) t6875_ok (CertHelpers.gc_cons (by decide +kernel) t6876_ok CertHelpers.gc_nil)))))))
def t2576 : CertTree := (.branch false t6861 [(2,t6862),(3,t6863),(4,t6864),(5,t6865),(7,t6866),(8,t6867),(10,t6868)])
theorem t2576_ok : checkTreeNode 12 85 6 [1,3,0,0,0,0,5,0,0,2,0] [] [] t2576 = true :=
  CertHelpers.branch_ok (by decide +kernel) t6861_ok
    (CertHelpers.gc_cons (by decide +kernel) t6862_ok (CertHelpers.gc_cons (by decide +kernel) t6863_ok (CertHelpers.gc_cons (by decide +kernel) t6864_ok (CertHelpers.gc_cons (by decide +kernel) t6865_ok (CertHelpers.gc_cons (by decide +kernel) t6866_ok (CertHelpers.gc_cons (by decide +kernel) t6867_ok (CertHelpers.gc_cons (by decide +kernel) t6868_ok CertHelpers.gc_nil)))))))
def t2575 : CertTree := (.branch false t6853 [(2,t6854),(3,t6855),(4,t6856),(6,t6857),(7,t6858),(8,t6859),(10,t6860)])
theorem t2575_ok : checkTreeNode 12 85 6 [1,3,0,0,0,5,0,0,0,2,0] [] [] t2575 = true :=
  CertHelpers.branch_ok (by decide +kernel) t6853_ok
    (CertHelpers.gc_cons (by decide +kernel) t6854_ok (CertHelpers.gc_cons (by decide +kernel) t6855_ok (CertHelpers.gc_cons (by decide +kernel) t6856_ok (CertHelpers.gc_cons (by decide +kernel) t6857_ok (CertHelpers.gc_cons (by decide +kernel) t6858_ok (CertHelpers.gc_cons (by decide +kernel) t6859_ok (CertHelpers.gc_cons (by decide +kernel) t6860_ok CertHelpers.gc_nil)))))))
def t2574 : CertTree := (.branch false t6845 [(2,t6846),(3,t6847),(5,t6848),(6,t6849),(7,t6850),(8,t6851),(10,t6852)])
theorem t2574_ok : checkTreeNode 12 85 6 [1,3,0,0,5,0,0,0,0,2,0] [] [] t2574 = true :=
  CertHelpers.branch_ok (by decide +kernel) t6845_ok
    (CertHelpers.gc_cons (by decide +kernel) t6846_ok (CertHelpers.gc_cons (by decide +kernel) t6847_ok (CertHelpers.gc_cons (by decide +kernel) t6848_ok (CertHelpers.gc_cons (by decide +kernel) t6849_ok (CertHelpers.gc_cons (by decide +kernel) t6850_ok (CertHelpers.gc_cons (by decide +kernel) t6851_ok (CertHelpers.gc_cons (by decide +kernel) t6852_ok CertHelpers.gc_nil)))))))
def t2284 : CertTree := (.branch false t6152 [(2,t6153),(3,t6154),(4,t6155),(5,t6156),(7,t6157),(8,t6158),(9,t6159)])
theorem t2284_ok : checkTreeNode 12 85 6 [1,4,0,0,0,0,2,0,0,0,3] [] [] t2284 = true :=
  CertHelpers.branch_ok (by decide +kernel) t6152_ok
    (CertHelpers.gc_cons (by decide +kernel) t6153_ok (CertHelpers.gc_cons (by decide +kernel) t6154_ok (CertHelpers.gc_cons (by decide +kernel) t6155_ok (CertHelpers.gc_cons (by decide +kernel) t6156_ok (CertHelpers.gc_cons (by decide +kernel) t6157_ok (CertHelpers.gc_cons (by decide +kernel) t6158_ok (CertHelpers.gc_cons (by decide +kernel) t6159_ok CertHelpers.gc_nil)))))))
def t1963 : CertTree := (.branch false t5424 [(2,t5425),(3,t5426),(5,t5427),(6,t5428),(7,t5429),(8,t5430),(9,t5431)])
theorem t1963_ok : checkTreeNode 12 85 6 [1,4,0,0,2,0,0,0,0,0,3] [] [] t1963 = true :=
  CertHelpers.branch_ok (by decide +kernel) t5424_ok
    (CertHelpers.gc_cons (by decide +kernel) t5425_ok (CertHelpers.gc_cons (by decide +kernel) t5426_ok (CertHelpers.gc_cons (by decide +kernel) t5427_ok (CertHelpers.gc_cons (by decide +kernel) t5428_ok (CertHelpers.gc_cons (by decide +kernel) t5429_ok (CertHelpers.gc_cons (by decide +kernel) t5430_ok (CertHelpers.gc_cons (by decide +kernel) t5431_ok CertHelpers.gc_nil)))))))
def t1573 : CertTree := (.branch false t4596 [(2,t4597),(3,t4598),(4,t4599),(5,t4600),(6,t4601),(7,t4602),(8,t4603)])
theorem t1573_ok : checkTreeNode 12 85 6 [1,2,0,0,0,0,0,0,0,5,4] [] [] t1573 = true :=
  CertHelpers.branch_ok (by decide +kernel) t4596_ok
    (CertHelpers.gc_cons (by decide +kernel) t4597_ok (CertHelpers.gc_cons (by decide +kernel) t4598_ok (CertHelpers.gc_cons (by decide +kernel) t4599_ok (CertHelpers.gc_cons (by decide +kernel) t4600_ok (CertHelpers.gc_cons (by decide +kernel) t4601_ok (CertHelpers.gc_cons (by decide +kernel) t4602_ok (CertHelpers.gc_cons (by decide +kernel) t4603_ok CertHelpers.gc_nil)))))))
def t1571 : CertTree := (.branch false t4580 [(2,t4581),(3,t4582),(4,t4583),(5,t4584),(6,t4585),(8,t4586),(9,t4587)])
theorem t1571_ok : checkTreeNode 12 85 6 [1,2,0,0,0,0,0,5,0,0,4] [] [] t1571 = true :=
  CertHelpers.branch_ok (by decide +kernel) t4580_ok
    (CertHelpers.gc_cons (by decide +kernel) t4581_ok (CertHelpers.gc_cons (by decide +kernel) t4582_ok (CertHelpers.gc_cons (by decide +kernel) t4583_ok (CertHelpers.gc_cons (by decide +kernel) t4584_ok (CertHelpers.gc_cons (by decide +kernel) t4585_ok (CertHelpers.gc_cons (by decide +kernel) t4586_ok (CertHelpers.gc_cons (by decide +kernel) t4587_ok CertHelpers.gc_nil)))))))
def t1570 : CertTree := (.branch false t4572 [(2,t4573),(3,t4574),(4,t4575),(5,t4576),(7,t4577),(8,t4578),(9,t4579)])
theorem t1570_ok : checkTreeNode 12 85 6 [1,2,0,0,0,0,5,0,0,0,4] [] [] t1570 = true :=
  CertHelpers.branch_ok (by decide +kernel) t4572_ok
    (CertHelpers.gc_cons (by decide +kernel) t4573_ok (CertHelpers.gc_cons (by decide +kernel) t4574_ok (CertHelpers.gc_cons (by decide +kernel) t4575_ok (CertHelpers.gc_cons (by decide +kernel) t4576_ok (CertHelpers.gc_cons (by decide +kernel) t4577_ok (CertHelpers.gc_cons (by decide +kernel) t4578_ok (CertHelpers.gc_cons (by decide +kernel) t4579_ok CertHelpers.gc_nil)))))))
def t1569 : CertTree := (.branch false t4564 [(2,t4565),(3,t4566),(4,t4567),(6,t4568),(7,t4569),(8,t4570),(9,t4571)])
theorem t1569_ok : checkTreeNode 12 85 6 [1,2,0,0,0,5,0,0,0,0,4] [] [] t1569 = true :=
  CertHelpers.branch_ok (by decide +kernel) t4564_ok
    (CertHelpers.gc_cons (by decide +kernel) t4565_ok (CertHelpers.gc_cons (by decide +kernel) t4566_ok (CertHelpers.gc_cons (by decide +kernel) t4567_ok (CertHelpers.gc_cons (by decide +kernel) t4568_ok (CertHelpers.gc_cons (by decide +kernel) t4569_ok (CertHelpers.gc_cons (by decide +kernel) t4570_ok (CertHelpers.gc_cons (by decide +kernel) t4571_ok CertHelpers.gc_nil)))))))
def t1568 : CertTree := (.branch false t4556 [(2,t4557),(3,t4558),(5,t4559),(6,t4560),(7,t4561),(8,t4562),(9,t4563)])
theorem t1568_ok : checkTreeNode 12 85 6 [1,2,0,0,5,0,0,0,0,0,4] [] [] t1568 = true :=
  CertHelpers.branch_ok (by decide +kernel) t4556_ok
    (CertHelpers.gc_cons (by decide +kernel) t4557_ok (CertHelpers.gc_cons (by decide +kernel) t4558_ok (CertHelpers.gc_cons (by decide +kernel) t4559_ok (CertHelpers.gc_cons (by decide +kernel) t4560_ok (CertHelpers.gc_cons (by decide +kernel) t4561_ok (CertHelpers.gc_cons (by decide +kernel) t4562_ok (CertHelpers.gc_cons (by decide +kernel) t4563_ok CertHelpers.gc_nil)))))))
def t1567 : CertTree := (.branch false t4548 [(2,t4549),(4,t4550),(5,t4551),(6,t4552),(7,t4553),(8,t4554),(9,t4555)])
theorem t1567_ok : checkTreeNode 12 85 6 [1,2,0,5,0,0,0,0,0,0,4] [] [] t1567 = true :=
  CertHelpers.branch_ok (by decide +kernel) t4548_ok
    (CertHelpers.gc_cons (by decide +kernel) t4549_ok (CertHelpers.gc_cons (by decide +kernel) t4550_ok (CertHelpers.gc_cons (by decide +kernel) t4551_ok (CertHelpers.gc_cons (by decide +kernel) t4552_ok (CertHelpers.gc_cons (by decide +kernel) t4553_ok (CertHelpers.gc_cons (by decide +kernel) t4554_ok (CertHelpers.gc_cons (by decide +kernel) t4555_ok CertHelpers.gc_nil)))))))
def t1564 : CertTree := (.branch false t4540 [(2,t4541),(3,t4542),(4,t4543),(5,t4544),(6,t4545),(7,t4546),(8,t4547)])
theorem t1564_ok : checkTreeNode 12 85 6 [1,2,0,0,0,0,0,0,0,4,5] [] [] t1564 = true :=
  CertHelpers.branch_ok (by decide +kernel) t4540_ok
    (CertHelpers.gc_cons (by decide +kernel) t4541_ok (CertHelpers.gc_cons (by decide +kernel) t4542_ok (CertHelpers.gc_cons (by decide +kernel) t4543_ok (CertHelpers.gc_cons (by decide +kernel) t4544_ok (CertHelpers.gc_cons (by decide +kernel) t4545_ok (CertHelpers.gc_cons (by decide +kernel) t4546_ok (CertHelpers.gc_cons (by decide +kernel) t4547_ok CertHelpers.gc_nil)))))))
def t1429 : CertTree := (.advance 0 2 t4137)
theorem t1429_ok : checkTreeNode 12 85 5 [2,3,0,0,0,1,0,0,0,0,4] [] [] t1429 = true :=
  CertHelpers.adv_ok (by decide +kernel) t4137_ok
def t1413 : CertTree := (.advance 9 11 t4135)
theorem t1413_ok : checkTreeNode 12 85 5 [4,0,0,0,1,0,0,0,0,3,2] [] [] t1413 = true :=
  CertHelpers.adv_ok (by decide +kernel) t4135_ok
def t1294 : CertTree := (.advance 0 2 t3931)
theorem t1294_ok : checkTreeNode 12 85 5 [2,3,0,0,1,0,0,0,0,0,4] [] [] t1294 = true :=
  CertHelpers.adv_ok (by decide +kernel) t3931_ok
def t1222 : CertTree := (.advance 0 2 t3784)
theorem t1222_ok : checkTreeNode 12 85 5 [2,3,0,1,0,0,0,0,0,0,4] [] [] t1222 = true :=
  CertHelpers.adv_ok (by decide +kernel) t3784_ok
def t1206 : CertTree := (.advance 9 11 t3783)
theorem t1206_ok : checkTreeNode 12 85 5 [4,0,1,0,0,0,0,0,0,3,2] [] [] t1206 = true :=
  CertHelpers.adv_ok (by decide +kernel) t3783_ok
def t1103 : CertTree := (.advance 9 11 t3620)
theorem t1103_ok : checkTreeNode 12 85 5 [0,1,0,0,0,0,4,0,0,3,2] [] [] t1103 = true :=
  CertHelpers.adv_ok (by decide +kernel) t3620_ok
def t1102 : CertTree := (.advance 9 11 t3619)
theorem t1102_ok : checkTreeNode 12 85 5 [0,1,0,0,0,4,0,0,0,3,2] [] [] t1102 = true :=
  CertHelpers.adv_ok (by decide +kernel) t3619_ok
def t1101 : CertTree := (.advance 9 11 t3618)
theorem t1101_ok : checkTreeNode 12 85 5 [0,1,0,0,4,0,0,0,0,3,2] [] [] t1101 = true :=
  CertHelpers.adv_ok (by decide +kernel) t3618_ok
def t1100 : CertTree := (.advance 9 11 t3617)
theorem t1100_ok : checkTreeNode 12 85 5 [0,1,0,4,0,0,0,0,0,3,2] [] [] t1100 = true :=
  CertHelpers.adv_ok (by decide +kernel) t3617_ok
def t1089 : CertTree := (.advance 0 2 t3584)
theorem t1089_ok : checkTreeNode 12 85 5 [4,1,0,0,0,0,0,0,3,0,2] [] [] t1089 = true :=
  CertHelpers.adv_ok (by decide +kernel) t3584_ok
def t1006 : CertTree := (.advance 0 2 t3389)
theorem t1006_ok : checkTreeNode 12 85 5 [4,1,0,0,0,0,0,0,2,0,3] [] [] t1006 = true :=
  CertHelpers.adv_ok (by decide +kernel) t3389_ok
def t988 : CertTree := (.advance 0 2 t3379)
theorem t988_ok : checkTreeNode 12 85 5 [4,1,0,0,0,0,2,0,0,0,3] [] [] t988 = true :=
  CertHelpers.adv_ok (by decide +kernel) t3379_ok
def t969 : CertTree := (.advance 0 2 t3353)
theorem t969_ok : checkTreeNode 12 85 5 [4,1,0,0,0,2,0,0,0,0,3] [] [] t969 = true :=
  CertHelpers.adv_ok (by decide +kernel) t3353_ok
def t959 : CertTree := (.advance 0 2 t3335)
theorem t959_ok : checkTreeNode 12 85 5 [4,1,0,0,2,0,0,0,0,0,3] [] [] t959 = true :=
  CertHelpers.adv_ok (by decide +kernel) t3335_ok
def t936 : CertTree := (.branch false t3290 [(2,t3291),(3,t3292),(4,t3293),(5,t3294),(6,t3295),(7,t3296),(9,t3297),(10,t3298)])
theorem t936_ok : checkTreeNode 12 85 5 [2,1,0,0,0,0,0,0,4,0,0] [] [] t936 = true :=
  CertHelpers.branch_ok (by decide +kernel) t3290_ok
    (CertHelpers.gc_cons (by decide +kernel) t3291_ok (CertHelpers.gc_cons (by decide +kernel) t3292_ok (CertHelpers.gc_cons (by decide +kernel) t3293_ok (CertHelpers.gc_cons (by decide +kernel) t3294_ok (CertHelpers.gc_cons (by decide +kernel) t3295_ok (CertHelpers.gc_cons (by decide +kernel) t3296_ok (CertHelpers.gc_cons (by decide +kernel) t3297_ok (CertHelpers.gc_cons (by decide +kernel) t3298_ok CertHelpers.gc_nil))))))))
def t935 : CertTree := (.branch false t3281 [(2,t3282),(3,t3283),(4,t3284),(5,t3285),(6,t3286),(8,t3287),(9,t3288),(10,t3289)])
theorem t935_ok : checkTreeNode 12 85 5 [2,1,0,0,0,0,0,4,0,0,0] [] [] t935 = true :=
  CertHelpers.branch_ok (by decide +kernel) t3281_ok
    (CertHelpers.gc_cons (by decide +kernel) t3282_ok (CertHelpers.gc_cons (by decide +kernel) t3283_ok (CertHelpers.gc_cons (by decide +kernel) t3284_ok (CertHelpers.gc_cons (by decide +kernel) t3285_ok (CertHelpers.gc_cons (by decide +kernel) t3286_ok (CertHelpers.gc_cons (by decide +kernel) t3287_ok (CertHelpers.gc_cons (by decide +kernel) t3288_ok (CertHelpers.gc_cons (by decide +kernel) t3289_ok CertHelpers.gc_nil))))))))
def t934 : CertTree := (.branch false t3272 [(2,t3273),(3,t3274),(4,t3275),(5,t3276),(7,t3277),(8,t3278),(9,t3279),(10,t3280)])
theorem t934_ok : checkTreeNode 12 85 5 [2,1,0,0,0,0,4,0,0,0,0] [] [] t934 = true :=
  CertHelpers.branch_ok (by decide +kernel) t3272_ok
    (CertHelpers.gc_cons (by decide +kernel) t3273_ok (CertHelpers.gc_cons (by decide +kernel) t3274_ok (CertHelpers.gc_cons (by decide +kernel) t3275_ok (CertHelpers.gc_cons (by decide +kernel) t3276_ok (CertHelpers.gc_cons (by decide +kernel) t3277_ok (CertHelpers.gc_cons (by decide +kernel) t3278_ok (CertHelpers.gc_cons (by decide +kernel) t3279_ok (CertHelpers.gc_cons (by decide +kernel) t3280_ok CertHelpers.gc_nil))))))))
def t933 : CertTree := (.branch false t3263 [(2,t3264),(3,t3265),(4,t3266),(6,t3267),(7,t3268),(8,t3269),(9,t3270),(10,t3271)])
theorem t933_ok : checkTreeNode 12 85 5 [2,1,0,0,0,4,0,0,0,0,0] [] [] t933 = true :=
  CertHelpers.branch_ok (by decide +kernel) t3263_ok
    (CertHelpers.gc_cons (by decide +kernel) t3264_ok (CertHelpers.gc_cons (by decide +kernel) t3265_ok (CertHelpers.gc_cons (by decide +kernel) t3266_ok (CertHelpers.gc_cons (by decide +kernel) t3267_ok (CertHelpers.gc_cons (by decide +kernel) t3268_ok (CertHelpers.gc_cons (by decide +kernel) t3269_ok (CertHelpers.gc_cons (by decide +kernel) t3270_ok (CertHelpers.gc_cons (by decide +kernel) t3271_ok CertHelpers.gc_nil))))))))
def t932 : CertTree := (.branch false t3254 [(2,t3255),(3,t3256),(5,t3257),(6,t3258),(7,t3259),(8,t3260),(9,t3261),(10,t3262)])
theorem t932_ok : checkTreeNode 12 85 5 [2,1,0,0,4,0,0,0,0,0,0] [] [] t932 = true :=
  CertHelpers.branch_ok (by decide +kernel) t3254_ok
    (CertHelpers.gc_cons (by decide +kernel) t3255_ok (CertHelpers.gc_cons (by decide +kernel) t3256_ok (CertHelpers.gc_cons (by decide +kernel) t3257_ok (CertHelpers.gc_cons (by decide +kernel) t3258_ok (CertHelpers.gc_cons (by decide +kernel) t3259_ok (CertHelpers.gc_cons (by decide +kernel) t3260_ok (CertHelpers.gc_cons (by decide +kernel) t3261_ok (CertHelpers.gc_cons (by decide +kernel) t3262_ok CertHelpers.gc_nil))))))))
def t931 : CertTree := (.branch false t3245 [(2,t3246),(4,t3247),(5,t3248),(6,t3249),(7,t3250),(8,t3251),(9,t3252),(10,t3253)])
theorem t931_ok : checkTreeNode 12 85 5 [2,1,0,4,0,0,0,0,0,0,0] [] [] t931 = true :=
  CertHelpers.branch_ok (by decide +kernel) t3245_ok
    (CertHelpers.gc_cons (by decide +kernel) t3246_ok (CertHelpers.gc_cons (by decide +kernel) t3247_ok (CertHelpers.gc_cons (by decide +kernel) t3248_ok (CertHelpers.gc_cons (by decide +kernel) t3249_ok (CertHelpers.gc_cons (by decide +kernel) t3250_ok (CertHelpers.gc_cons (by decide +kernel) t3251_ok (CertHelpers.gc_cons (by decide +kernel) t3252_ok (CertHelpers.gc_cons (by decide +kernel) t3253_ok CertHelpers.gc_nil))))))))
def t922 : CertTree := (.advance 9 11 t3238)
theorem t922_ok : checkTreeNode 12 85 5 [1,0,4,0,0,0,0,0,0,3,2] [] [] t922 = true :=
  CertHelpers.adv_ok (by decide +kernel) t3238_ok
def t912 : CertTree := (.advance 0 2 t3181)
theorem t912_ok : checkTreeNode 12 85 5 [1,4,0,0,0,0,0,0,3,0,2] [] [] t912 = true :=
  CertHelpers.adv_ok (by decide +kernel) t3181_ok
def t849 : CertTree := (.advance 9 11 t2825)
theorem t849_ok : checkTreeNode 12 85 5 [1,0,4,0,0,0,0,0,0,2,3] [] [] t849 = true :=
  CertHelpers.adv_ok (by decide +kernel) t2825_ok
def t839 : CertTree := (.advance 0 2 t2784)
theorem t839_ok : checkTreeNode 12 85 5 [1,4,0,0,0,0,0,3,0,2,0] [] [] t839 = true :=
  CertHelpers.adv_ok (by decide +kernel) t2784_ok
def t830 : CertTree := (.advance 0 2 t2743)
theorem t830_ok : checkTreeNode 12 85 5 [1,4,0,0,0,0,3,0,0,2,0] [] [] t830 = true :=
  CertHelpers.adv_ok (by decide +kernel) t2743_ok
def t812 : CertTree := (.advance 0 2 t2653)
theorem t812_ok : checkTreeNode 12 85 5 [1,4,0,0,3,0,0,0,0,2,0] [] [] t812 = true :=
  CertHelpers.adv_ok (by decide +kernel) t2653_ok
def t784 : CertTree := (.advance 0 2 t2522)
theorem t784_ok : checkTreeNode 12 85 5 [1,4,0,0,0,0,0,0,2,0,3] [] [] t784 = true :=
  CertHelpers.adv_ok (by decide +kernel) t2522_ok
def t737 : CertTree := (.branch false t2464 [(2,t2465),(3,t2466),(4,t2467),(5,t2468),(6,t2469),(7,t2470),(9,t2471),(10,t2472)])
theorem t737_ok : checkTreeNode 12 85 5 [1,3,0,0,0,0,0,0,2,0,0] [] [] t737 = true :=
  CertHelpers.branch_ok (by decide +kernel) t2464_ok
    (CertHelpers.gc_cons (by decide +kernel) t2465_ok (CertHelpers.gc_cons (by decide +kernel) t2466_ok (CertHelpers.gc_cons (by decide +kernel) t2467_ok (CertHelpers.gc_cons (by decide +kernel) t2468_ok (CertHelpers.gc_cons (by decide +kernel) t2469_ok (CertHelpers.gc_cons (by decide +kernel) t2470_ok (CertHelpers.gc_cons (by decide +kernel) t2471_ok (CertHelpers.gc_cons (by decide +kernel) t2472_ok CertHelpers.gc_nil))))))))
def t729 : CertTree := (.advance 0 2 t2423)
theorem t729_ok : checkTreeNode 12 85 5 [1,4,0,0,0,0,0,2,0,0,3] [] [] t729 = true :=
  CertHelpers.adv_ok (by decide +kernel) t2423_ok
def t682 : CertTree := (.branch false t2333 [(2,t2334),(3,t2335),(4,t2336),(5,t2337),(6,t2338),(8,t2339),(9,t2340),(10,t2341)])
theorem t682_ok : checkTreeNode 12 85 5 [1,3,0,0,0,0,0,2,0,0,0] [] [] t682 = true :=
  CertHelpers.branch_ok (by decide +kernel) t2333_ok
    (CertHelpers.gc_cons (by decide +kernel) t2334_ok (CertHelpers.gc_cons (by decide +kernel) t2335_ok (CertHelpers.gc_cons (by decide +kernel) t2336_ok (CertHelpers.gc_cons (by decide +kernel) t2337_ok (CertHelpers.gc_cons (by decide +kernel) t2338_ok (CertHelpers.gc_cons (by decide +kernel) t2339_ok (CertHelpers.gc_cons (by decide +kernel) t2340_ok (CertHelpers.gc_cons (by decide +kernel) t2341_ok CertHelpers.gc_nil))))))))
def t618 : CertTree := (.branch false t2185 [(2,t2186),(3,t2187),(4,t2188),(5,t2189),(7,t2190),(8,t2191),(9,t2192),(10,t2193)])
theorem t618_ok : checkTreeNode 12 85 5 [1,3,0,0,0,0,2,0,0,0,0] [] [] t618 = true :=
  CertHelpers.branch_ok (by decide +kernel) t2185_ok
    (CertHelpers.gc_cons (by decide +kernel) t2186_ok (CertHelpers.gc_cons (by decide +kernel) t2187_ok (CertHelpers.gc_cons (by decide +kernel) t2188_ok (CertHelpers.gc_cons (by decide +kernel) t2189_ok (CertHelpers.gc_cons (by decide +kernel) t2190_ok (CertHelpers.gc_cons (by decide +kernel) t2191_ok (CertHelpers.gc_cons (by decide +kernel) t2192_ok (CertHelpers.gc_cons (by decide +kernel) t2193_ok CertHelpers.gc_nil))))))))
def t610 : CertTree := (.advance 0 2 t2128)
theorem t610_ok : checkTreeNode 12 85 5 [1,4,0,0,0,2,0,0,0,0,3] [] [] t610 = true :=
  CertHelpers.adv_ok (by decide +kernel) t2128_ok
def t554 : CertTree := (.branch false t2012 [(2,t2013),(3,t2014),(4,t2015),(6,t2016),(7,t2017),(8,t2018),(9,t2019),(10,t2020)])
theorem t554_ok : checkTreeNode 12 85 5 [1,3,0,0,0,2,0,0,0,0,0] [] [] t554 = true :=
  CertHelpers.branch_ok (by decide +kernel) t2012_ok
    (CertHelpers.gc_cons (by decide +kernel) t2013_ok (CertHelpers.gc_cons (by decide +kernel) t2014_ok (CertHelpers.gc_cons (by decide +kernel) t2015_ok (CertHelpers.gc_cons (by decide +kernel) t2016_ok (CertHelpers.gc_cons (by decide +kernel) t2017_ok (CertHelpers.gc_cons (by decide +kernel) t2018_ok (CertHelpers.gc_cons (by decide +kernel) t2019_ok (CertHelpers.gc_cons (by decide +kernel) t2020_ok CertHelpers.gc_nil))))))))
def t499 : CertTree := (.branch false t1849 [(2,t1850),(3,t1851),(5,t1852),(6,t1853),(7,t1854),(8,t1855),(9,t1856),(10,t1857)])
theorem t499_ok : checkTreeNode 12 85 5 [1,3,0,0,2,0,0,0,0,0,0] [] [] t499 = true :=
  CertHelpers.branch_ok (by decide +kernel) t1849_ok
    (CertHelpers.gc_cons (by decide +kernel) t1850_ok (CertHelpers.gc_cons (by decide +kernel) t1851_ok (CertHelpers.gc_cons (by decide +kernel) t1852_ok (CertHelpers.gc_cons (by decide +kernel) t1853_ok (CertHelpers.gc_cons (by decide +kernel) t1854_ok (CertHelpers.gc_cons (by decide +kernel) t1855_ok (CertHelpers.gc_cons (by decide +kernel) t1856_ok (CertHelpers.gc_cons (by decide +kernel) t1857_ok CertHelpers.gc_nil))))))))
def t491 : CertTree := (.advance 0 2 t1808)
theorem t491_ok : checkTreeNode 12 85 5 [1,4,0,2,0,0,0,0,0,0,3] [] [] t491 = true :=
  CertHelpers.adv_ok (by decide +kernel) t1808_ok
def t444 : CertTree := (.branch false t1734 [(2,t1735),(4,t1736),(5,t1737),(6,t1738),(7,t1739),(8,t1740),(9,t1741),(10,t1742)])
theorem t444_ok : checkTreeNode 12 85 5 [1,3,0,2,0,0,0,0,0,0,0] [] [] t444 = true :=
  CertHelpers.branch_ok (by decide +kernel) t1734_ok
    (CertHelpers.gc_cons (by decide +kernel) t1735_ok (CertHelpers.gc_cons (by decide +kernel) t1736_ok (CertHelpers.gc_cons (by decide +kernel) t1737_ok (CertHelpers.gc_cons (by decide +kernel) t1738_ok (CertHelpers.gc_cons (by decide +kernel) t1739_ok (CertHelpers.gc_cons (by decide +kernel) t1740_ok (CertHelpers.gc_cons (by decide +kernel) t1741_ok (CertHelpers.gc_cons (by decide +kernel) t1742_ok CertHelpers.gc_nil))))))))
def t378 : CertTree := (.branch false t1547 [(2,t1548),(3,t1549),(4,t1550),(5,t1551),(6,t1552),(7,t1553),(9,t1554),(10,t1555)])
theorem t378_ok : checkTreeNode 12 85 5 [1,2,0,0,0,0,0,0,4,0,0] [] [] t378 = true :=
  CertHelpers.branch_ok (by decide +kernel) t1547_ok
    (CertHelpers.gc_cons (by decide +kernel) t1548_ok (CertHelpers.gc_cons (by decide +kernel) t1549_ok (CertHelpers.gc_cons (by decide +kernel) t1550_ok (CertHelpers.gc_cons (by decide +kernel) t1551_ok (CertHelpers.gc_cons (by decide +kernel) t1552_ok (CertHelpers.gc_cons (by decide +kernel) t1553_ok (CertHelpers.gc_cons (by decide +kernel) t1554_ok (CertHelpers.gc_cons (by decide +kernel) t1555_ok CertHelpers.gc_nil))))))))
def t377 : CertTree := (.branch false t1538 [(2,t1539),(3,t1540),(4,t1541),(5,t1542),(6,t1543),(8,t1544),(9,t1545),(10,t1546)])
theorem t377_ok : checkTreeNode 12 85 5 [1,2,0,0,0,0,0,4,0,0,0] [] [] t377 = true :=
  CertHelpers.branch_ok (by decide +kernel) t1538_ok
    (CertHelpers.gc_cons (by decide +kernel) t1539_ok (CertHelpers.gc_cons (by decide +kernel) t1540_ok (CertHelpers.gc_cons (by decide +kernel) t1541_ok (CertHelpers.gc_cons (by decide +kernel) t1542_ok (CertHelpers.gc_cons (by decide +kernel) t1543_ok (CertHelpers.gc_cons (by decide +kernel) t1544_ok (CertHelpers.gc_cons (by decide +kernel) t1545_ok (CertHelpers.gc_cons (by decide +kernel) t1546_ok CertHelpers.gc_nil))))))))
def t376 : CertTree := (.branch false t1529 [(2,t1530),(3,t1531),(4,t1532),(5,t1533),(7,t1534),(8,t1535),(9,t1536),(10,t1537)])
theorem t376_ok : checkTreeNode 12 85 5 [1,2,0,0,0,0,4,0,0,0,0] [] [] t376 = true :=
  CertHelpers.branch_ok (by decide +kernel) t1529_ok
    (CertHelpers.gc_cons (by decide +kernel) t1530_ok (CertHelpers.gc_cons (by decide +kernel) t1531_ok (CertHelpers.gc_cons (by decide +kernel) t1532_ok (CertHelpers.gc_cons (by decide +kernel) t1533_ok (CertHelpers.gc_cons (by decide +kernel) t1534_ok (CertHelpers.gc_cons (by decide +kernel) t1535_ok (CertHelpers.gc_cons (by decide +kernel) t1536_ok (CertHelpers.gc_cons (by decide +kernel) t1537_ok CertHelpers.gc_nil))))))))
def t375 : CertTree := (.branch false t1520 [(2,t1521),(3,t1522),(4,t1523),(6,t1524),(7,t1525),(8,t1526),(9,t1527),(10,t1528)])
theorem t375_ok : checkTreeNode 12 85 5 [1,2,0,0,0,4,0,0,0,0,0] [] [] t375 = true :=
  CertHelpers.branch_ok (by decide +kernel) t1520_ok
    (CertHelpers.gc_cons (by decide +kernel) t1521_ok (CertHelpers.gc_cons (by decide +kernel) t1522_ok (CertHelpers.gc_cons (by decide +kernel) t1523_ok (CertHelpers.gc_cons (by decide +kernel) t1524_ok (CertHelpers.gc_cons (by decide +kernel) t1525_ok (CertHelpers.gc_cons (by decide +kernel) t1526_ok (CertHelpers.gc_cons (by decide +kernel) t1527_ok (CertHelpers.gc_cons (by decide +kernel) t1528_ok CertHelpers.gc_nil))))))))
def t374 : CertTree := (.branch false t1511 [(2,t1512),(3,t1513),(5,t1514),(6,t1515),(7,t1516),(8,t1517),(9,t1518),(10,t1519)])
theorem t374_ok : checkTreeNode 12 85 5 [1,2,0,0,4,0,0,0,0,0,0] [] [] t374 = true :=
  CertHelpers.branch_ok (by decide +kernel) t1511_ok
    (CertHelpers.gc_cons (by decide +kernel) t1512_ok (CertHelpers.gc_cons (by decide +kernel) t1513_ok (CertHelpers.gc_cons (by decide +kernel) t1514_ok (CertHelpers.gc_cons (by decide +kernel) t1515_ok (CertHelpers.gc_cons (by decide +kernel) t1516_ok (CertHelpers.gc_cons (by decide +kernel) t1517_ok (CertHelpers.gc_cons (by decide +kernel) t1518_ok (CertHelpers.gc_cons (by decide +kernel) t1519_ok CertHelpers.gc_nil))))))))
def t373 : CertTree := (.branch false t1502 [(2,t1503),(4,t1504),(5,t1505),(6,t1506),(7,t1507),(8,t1508),(9,t1509),(10,t1510)])
theorem t373_ok : checkTreeNode 12 85 5 [1,2,0,4,0,0,0,0,0,0,0] [] [] t373 = true :=
  CertHelpers.branch_ok (by decide +kernel) t1502_ok
    (CertHelpers.gc_cons (by decide +kernel) t1503_ok (CertHelpers.gc_cons (by decide +kernel) t1504_ok (CertHelpers.gc_cons (by decide +kernel) t1505_ok (CertHelpers.gc_cons (by decide +kernel) t1506_ok (CertHelpers.gc_cons (by decide +kernel) t1507_ok (CertHelpers.gc_cons (by decide +kernel) t1508_ok (CertHelpers.gc_cons (by decide +kernel) t1509_ok (CertHelpers.gc_cons (by decide +kernel) t1510_ok CertHelpers.gc_nil))))))))
def t360 : CertTree := (.branch false t1475 [(1,t1476),(2,t1477),(3,t1478),(4,t1479),(6,t1480),(7,t1481),(8,t1482),(9,t1483)])
theorem t360_ok : checkTreeNode 12 85 4 [2,0,0,0,0,1,0,0,0,0,3] [] [] t360 = true :=
  CertHelpers.branch_ok (by decide +kernel) t1475_ok
    (CertHelpers.gc_cons (by decide +kernel) t1476_ok (CertHelpers.gc_cons (by decide +kernel) t1477_ok (CertHelpers.gc_cons (by decide +kernel) t1478_ok (CertHelpers.gc_cons (by decide +kernel) t1479_ok (CertHelpers.gc_cons (by decide +kernel) t1480_ok (CertHelpers.gc_cons (by decide +kernel) t1481_ok (CertHelpers.gc_cons (by decide +kernel) t1482_ok (CertHelpers.gc_cons (by decide +kernel) t1483_ok CertHelpers.gc_nil))))))))
def t342 : CertTree := (.branch false t1376 [(1,t1377),(2,t1378),(3,t1379),(5,t1380),(6,t1381),(7,t1382),(8,t1383),(9,t1384)])
theorem t342_ok : checkTreeNode 12 85 4 [3,0,0,0,1,0,0,0,0,0,2] [] [] t342 = true :=
  CertHelpers.branch_ok (by decide +kernel) t1376_ok
    (CertHelpers.gc_cons (by decide +kernel) t1377_ok (CertHelpers.gc_cons (by decide +kernel) t1378_ok (CertHelpers.gc_cons (by decide +kernel) t1379_ok (CertHelpers.gc_cons (by decide +kernel) t1380_ok (CertHelpers.gc_cons (by decide +kernel) t1381_ok (CertHelpers.gc_cons (by decide +kernel) t1382_ok (CertHelpers.gc_cons (by decide +kernel) t1383_ok (CertHelpers.gc_cons (by decide +kernel) t1384_ok CertHelpers.gc_nil))))))))
def t302 : CertTree := (.branch false t1259 [(1,t1260),(2,t1261),(4,t1262),(5,t1263),(6,t1264),(7,t1265),(8,t1266),(9,t1267)])
theorem t302_ok : checkTreeNode 12 85 4 [3,0,0,1,0,0,0,0,0,0,2] [] [] t302 = true :=
  CertHelpers.branch_ok (by decide +kernel) t1259_ok
    (CertHelpers.gc_cons (by decide +kernel) t1260_ok (CertHelpers.gc_cons (by decide +kernel) t1261_ok (CertHelpers.gc_cons (by decide +kernel) t1262_ok (CertHelpers.gc_cons (by decide +kernel) t1263_ok (CertHelpers.gc_cons (by decide +kernel) t1264_ok (CertHelpers.gc_cons (by decide +kernel) t1265_ok (CertHelpers.gc_cons (by decide +kernel) t1266_ok (CertHelpers.gc_cons (by decide +kernel) t1267_ok CertHelpers.gc_nil))))))))
def t280 : CertTree := (.branch false t1232 [(1,t1233),(2,t1234),(4,t1235),(5,t1236),(6,t1237),(7,t1238),(8,t1239),(9,t1240)])
theorem t280_ok : checkTreeNode 12 85 4 [2,0,0,1,0,0,0,0,0,0,3] [] [] t280 = true :=
  CertHelpers.branch_ok (by decide +kernel) t1232_ok
    (CertHelpers.gc_cons (by decide +kernel) t1233_ok (CertHelpers.gc_cons (by decide +kernel) t1234_ok (CertHelpers.gc_cons (by decide +kernel) t1235_ok (CertHelpers.gc_cons (by decide +kernel) t1236_ok (CertHelpers.gc_cons (by decide +kernel) t1237_ok (CertHelpers.gc_cons (by decide +kernel) t1238_ok (CertHelpers.gc_cons (by decide +kernel) t1239_ok (CertHelpers.gc_cons (by decide +kernel) t1240_ok CertHelpers.gc_nil))))))))
def t262 : CertTree := (.branch false t1169 [(1,t1170),(3,t1171),(4,t1172),(5,t1173),(6,t1174),(7,t1175),(8,t1176),(9,t1177)])
theorem t262_ok : checkTreeNode 12 85 4 [3,0,1,0,0,0,0,0,0,0,2] [] [] t262 = true :=
  CertHelpers.branch_ok (by decide +kernel) t1169_ok
    (CertHelpers.gc_cons (by decide +kernel) t1170_ok (CertHelpers.gc_cons (by decide +kernel) t1171_ok (CertHelpers.gc_cons (by decide +kernel) t1172_ok (CertHelpers.gc_cons (by decide +kernel) t1173_ok (CertHelpers.gc_cons (by decide +kernel) t1174_ok (CertHelpers.gc_cons (by decide +kernel) t1175_ok (CertHelpers.gc_cons (by decide +kernel) t1176_ok (CertHelpers.gc_cons (by decide +kernel) t1177_ok CertHelpers.gc_nil))))))))
def t250 : CertTree := (.branch false t1142 [(1,t1143),(3,t1144),(4,t1145),(5,t1146),(6,t1147),(7,t1148),(8,t1149),(9,t1150)])
theorem t250_ok : checkTreeNode 12 85 4 [2,0,1,0,0,0,0,0,0,0,3] [] [] t250 = true :=
  CertHelpers.branch_ok (by decide +kernel) t1142_ok
    (CertHelpers.gc_cons (by decide +kernel) t1143_ok (CertHelpers.gc_cons (by decide +kernel) t1144_ok (CertHelpers.gc_cons (by decide +kernel) t1145_ok (CertHelpers.gc_cons (by decide +kernel) t1146_ok (CertHelpers.gc_cons (by decide +kernel) t1147_ok (CertHelpers.gc_cons (by decide +kernel) t1148_ok (CertHelpers.gc_cons (by decide +kernel) t1149_ok (CertHelpers.gc_cons (by decide +kernel) t1150_ok CertHelpers.gc_nil))))))))
def t152 : CertTree := (.branch false t857 [(1,t858),(3,t859),(4,t860),(5,t861),(6,t862),(7,t863),(8,t864),(9,t865)])
theorem t152_ok : checkTreeNode 12 85 4 [1,0,3,0,0,0,0,0,0,0,2] [] [] t152 = true :=
  CertHelpers.branch_ok (by decide +kernel) t857_ok
    (CertHelpers.gc_cons (by decide +kernel) t858_ok (CertHelpers.gc_cons (by decide +kernel) t859_ok (CertHelpers.gc_cons (by decide +kernel) t860_ok (CertHelpers.gc_cons (by decide +kernel) t861_ok (CertHelpers.gc_cons (by decide +kernel) t862_ok (CertHelpers.gc_cons (by decide +kernel) t863_ok (CertHelpers.gc_cons (by decide +kernel) t864_ok (CertHelpers.gc_cons (by decide +kernel) t865_ok CertHelpers.gc_nil))))))))
def t143 : CertTree := (.branch false t802 [(1,t803),(2,t804),(4,t805),(5,t806),(6,t807),(7,t808),(8,t809),(10,t810)])
theorem t143_ok : checkTreeNode 12 85 4 [1,0,0,3,0,0,0,0,0,2,0] [] [] t143 = true :=
  CertHelpers.branch_ok (by decide +kernel) t802_ok
    (CertHelpers.gc_cons (by decide +kernel) t803_ok (CertHelpers.gc_cons (by decide +kernel) t804_ok (CertHelpers.gc_cons (by decide +kernel) t805_ok (CertHelpers.gc_cons (by decide +kernel) t806_ok (CertHelpers.gc_cons (by decide +kernel) t807_ok (CertHelpers.gc_cons (by decide +kernel) t808_ok (CertHelpers.gc_cons (by decide +kernel) t809_ok (CertHelpers.gc_cons (by decide +kernel) t810_ok CertHelpers.gc_nil))))))))
def t142 : CertTree := (.branch false t793 [(1,t794),(3,t795),(4,t796),(5,t797),(6,t798),(7,t799),(8,t800),(10,t801)])
theorem t142_ok : checkTreeNode 12 85 4 [1,0,3,0,0,0,0,0,0,2,0] [] [] t142 = true :=
  CertHelpers.branch_ok (by decide +kernel) t793_ok
    (CertHelpers.gc_cons (by decide +kernel) t794_ok (CertHelpers.gc_cons (by decide +kernel) t795_ok (CertHelpers.gc_cons (by decide +kernel) t796_ok (CertHelpers.gc_cons (by decide +kernel) t797_ok (CertHelpers.gc_cons (by decide +kernel) t798_ok (CertHelpers.gc_cons (by decide +kernel) t799_ok (CertHelpers.gc_cons (by decide +kernel) t800_ok (CertHelpers.gc_cons (by decide +kernel) t801_ok CertHelpers.gc_nil))))))))
def t136 : CertTree := (.branch false t774 [(1,t775),(2,t776),(3,t777),(4,t778),(5,t779),(7,t780),(9,t781),(10,t782)])
theorem t136_ok : checkTreeNode 12 85 4 [1,0,0,0,0,0,3,0,2,0,0] [] [] t136 = true :=
  CertHelpers.branch_ok (by decide +kernel) t774_ok
    (CertHelpers.gc_cons (by decide +kernel) t775_ok (CertHelpers.gc_cons (by decide +kernel) t776_ok (CertHelpers.gc_cons (by decide +kernel) t777_ok (CertHelpers.gc_cons (by decide +kernel) t778_ok (CertHelpers.gc_cons (by decide +kernel) t779_ok (CertHelpers.gc_cons (by decide +kernel) t780_ok (CertHelpers.gc_cons (by decide +kernel) t781_ok (CertHelpers.gc_cons (by decide +kernel) t782_ok CertHelpers.gc_nil))))))))
def t117 : CertTree := (.branch false t655 [(1,t656),(2,t657),(3,t658),(4,t659),(5,t660),(7,t661),(9,t662),(10,t663)])
theorem t117_ok : checkTreeNode 12 85 4 [1,0,0,0,0,0,2,0,3,0,0] [] [] t117 = true :=
  CertHelpers.branch_ok (by decide +kernel) t655_ok
    (CertHelpers.gc_cons (by decide +kernel) t656_ok (CertHelpers.gc_cons (by decide +kernel) t657_ok (CertHelpers.gc_cons (by decide +kernel) t658_ok (CertHelpers.gc_cons (by decide +kernel) t659_ok (CertHelpers.gc_cons (by decide +kernel) t660_ok (CertHelpers.gc_cons (by decide +kernel) t661_ok (CertHelpers.gc_cons (by decide +kernel) t662_ok (CertHelpers.gc_cons (by decide +kernel) t663_ok CertHelpers.gc_nil))))))))
def t114 : CertTree := (.branch false t637 [(1,t638),(2,t639),(3,t640),(5,t641),(7,t642),(8,t643),(9,t644),(10,t645)])
theorem t114_ok : checkTreeNode 12 85 4 [1,0,0,0,3,0,2,0,0,0,0] [] [] t114 = true :=
  CertHelpers.branch_ok (by decide +kernel) t637_ok
    (CertHelpers.gc_cons (by decide +kernel) t638_ok (CertHelpers.gc_cons (by decide +kernel) t639_ok (CertHelpers.gc_cons (by decide +kernel) t640_ok (CertHelpers.gc_cons (by decide +kernel) t641_ok (CertHelpers.gc_cons (by decide +kernel) t642_ok (CertHelpers.gc_cons (by decide +kernel) t643_ok (CertHelpers.gc_cons (by decide +kernel) t644_ok (CertHelpers.gc_cons (by decide +kernel) t645_ok CertHelpers.gc_nil))))))))
def t95 : CertTree := (.branch false t509 [(1,t510),(2,t511),(3,t512),(5,t513),(7,t514),(8,t515),(9,t516),(10,t517)])
theorem t95_ok : checkTreeNode 12 85 4 [1,0,0,0,2,0,3,0,0,0,0] [] [] t95 = true :=
  CertHelpers.branch_ok (by decide +kernel) t509_ok
    (CertHelpers.gc_cons (by decide +kernel) t510_ok (CertHelpers.gc_cons (by decide +kernel) t511_ok (CertHelpers.gc_cons (by decide +kernel) t512_ok (CertHelpers.gc_cons (by decide +kernel) t513_ok (CertHelpers.gc_cons (by decide +kernel) t514_ok (CertHelpers.gc_cons (by decide +kernel) t515_ok (CertHelpers.gc_cons (by decide +kernel) t516_ok (CertHelpers.gc_cons (by decide +kernel) t517_ok CertHelpers.gc_nil))))))))
def t79 : CertTree := (.branch false t435 [(1,t436),(3,t437),(4,t438),(5,t439),(6,t440),(7,t441),(8,t442),(9,t443)])
theorem t79_ok : checkTreeNode 12 85 4 [1,0,2,0,0,0,0,0,0,0,3] [] [] t79 = true :=
  CertHelpers.branch_ok (by decide +kernel) t435_ok
    (CertHelpers.gc_cons (by decide +kernel) t436_ok (CertHelpers.gc_cons (by decide +kernel) t437_ok (CertHelpers.gc_cons (by decide +kernel) t438_ok (CertHelpers.gc_cons (by decide +kernel) t439_ok (CertHelpers.gc_cons (by decide +kernel) t440_ok (CertHelpers.gc_cons (by decide +kernel) t441_ok (CertHelpers.gc_cons (by decide +kernel) t442_ok (CertHelpers.gc_cons (by decide +kernel) t443_ok CertHelpers.gc_nil))))))))
def t78 : CertTree := (.branch false t426 [(1,t427),(3,t428),(4,t429),(5,t430),(6,t431),(7,t432),(8,t433),(10,t434)])
theorem t78_ok : checkTreeNode 12 85 4 [1,0,2,0,0,0,0,0,0,3,0] [] [] t78 = true :=
  CertHelpers.branch_ok (by decide +kernel) t426_ok
    (CertHelpers.gc_cons (by decide +kernel) t427_ok (CertHelpers.gc_cons (by decide +kernel) t428_ok (CertHelpers.gc_cons (by decide +kernel) t429_ok (CertHelpers.gc_cons (by decide +kernel) t430_ok (CertHelpers.gc_cons (by decide +kernel) t431_ok (CertHelpers.gc_cons (by decide +kernel) t432_ok (CertHelpers.gc_cons (by decide +kernel) t433_ok (CertHelpers.gc_cons (by decide +kernel) t434_ok CertHelpers.gc_nil))))))))
def t65 : CertTree := (.branch false t361 [(0,t362),(2,t363),(3,t364),(4,t365),(6,t366),(7,t367),(8,t368),(9,t369),(10,t370)])
theorem t65_ok : checkTreeNode 12 85 3 [0,2,0,0,0,1,0,0,0,0,0] [] [] t65 = true :=
  CertHelpers.branch_ok (by decide +kernel) t361_ok
    (CertHelpers.gc_cons (by decide +kernel) t362_ok (CertHelpers.gc_cons (by decide +kernel) t363_ok (CertHelpers.gc_cons (by decide +kernel) t364_ok (CertHelpers.gc_cons (by decide +kernel) t365_ok (CertHelpers.gc_cons (by decide +kernel) t366_ok (CertHelpers.gc_cons (by decide +kernel) t367_ok (CertHelpers.gc_cons (by decide +kernel) t368_ok (CertHelpers.gc_cons (by decide +kernel) t369_ok (CertHelpers.gc_cons (by decide +kernel) t370_ok CertHelpers.gc_nil)))))))))
def t22 : CertTree := (.branch false t161 [(0,t162),(2,t163),(4,t164),(5,t165),(6,t166),(7,t167),(8,t168),(9,t169),(10,t170)])
theorem t22_ok : checkTreeNode 12 85 3 [0,1,0,2,0,0,0,0,0,0,0] [] [] t22 = true :=
  CertHelpers.branch_ok (by decide +kernel) t161_ok
    (CertHelpers.gc_cons (by decide +kernel) t162_ok (CertHelpers.gc_cons (by decide +kernel) t163_ok (CertHelpers.gc_cons (by decide +kernel) t164_ok (CertHelpers.gc_cons (by decide +kernel) t165_ok (CertHelpers.gc_cons (by decide +kernel) t166_ok (CertHelpers.gc_cons (by decide +kernel) t167_ok (CertHelpers.gc_cons (by decide +kernel) t168_ok (CertHelpers.gc_cons (by decide +kernel) t169_ok (CertHelpers.gc_cons (by decide +kernel) t170_ok CertHelpers.gc_nil)))))))))
end Pure12L85
