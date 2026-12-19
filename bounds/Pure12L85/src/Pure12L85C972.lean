import CertHelpers
import Pure12L85C0
import Pure12L85C3
import Pure12L85C4
import Pure12L85C5
import Pure12L85C6
import Pure12L85C24
import Pure12L85C25
import Pure12L85C26
import Pure12L85C30
import Pure12L85C31
import Pure12L85C32
import Pure12L85C77
import Pure12L85C78
import Pure12L85C83
import Pure12L85C84
import Pure12L85C85
import Pure12L85C87
import Pure12L85C88
import Pure12L85C90
import Pure12L85C92
import Pure12L85C93
import Pure12L85C94
import Pure12L85C103
import Pure12L85C104
import Pure12L85C105
import Pure12L85C111
import Pure12L85C117
import Pure12L85C128
import Pure12L85C149
import Pure12L85C150
import Pure12L85C251
import Pure12L85C252
import Pure12L85C253
import Pure12L85C254
import Pure12L85C288
import Pure12L85C289
import Pure12L85C290
import Pure12L85C291
import Pure12L85C307
import Pure12L85C308
import Pure12L85C309
import Pure12L85C310
import Pure12L85C328
import Pure12L85C329
import Pure12L85C330
import Pure12L85C331
import Pure12L85C349
import Pure12L85C350
import Pure12L85C351
import Pure12L85C352
import Pure12L85C361
import Pure12L85C362
import Pure12L85C363
import Pure12L85C365
import Pure12L85C366
import Pure12L85C367
import Pure12L85C368
import Pure12L85C387
import Pure12L85C388
import Pure12L85C389
import Pure12L85C390
import Pure12L85C391
import Pure12L85C408
import Pure12L85C409
import Pure12L85C410
import Pure12L85C536
import Pure12L85C547
import Pure12L85C548
import Pure12L85C549
import Pure12L85C550
import Pure12L85C551
import Pure12L85C552
import Pure12L85C553
import Pure12L85C554
import Pure12L85C555
import Pure12L85C556
import Pure12L85C557
import Pure12L85C558
import Pure12L85C559
import Pure12L85C560
import Pure12L85C561
import Pure12L85C562
import Pure12L85C563
import Pure12L85C582
import Pure12L85C609
import Pure12L85C610
import Pure12L85C611
import Pure12L85C612
import Pure12L85C613
import Pure12L85C614
import Pure12L85C615
import Pure12L85C616
import Pure12L85C617
import Pure12L85C618
import Pure12L85C619
import Pure12L85C620
import Pure12L85C621
import Pure12L85C675
import Pure12L85C676
import Pure12L85C677
import Pure12L85C678
import Pure12L85C702
import Pure12L85C970
import Pure12L85C971

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000

namespace Pure12L85
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge
open LeapsInBounds.Golomb
def t3426 : CertTree := (.branch false t9097 [(2,t9098),(3,t9099),(4,t9100),(5,t9101),(6,t9102),(7,t9103),(8,t9104)])
theorem t3426_ok : checkTreeNode 12 85 6 [3,1,0,0,0,0,0,0,0,5,2] [] [] t3426 = true :=
  CertHelpers.branch_ok (by decide +kernel) t9097_ok
    (CertHelpers.gc_cons (by decide +kernel) t9098_ok (CertHelpers.gc_cons (by decide +kernel) t9099_ok (CertHelpers.gc_cons (by decide +kernel) t9100_ok (CertHelpers.gc_cons (by decide +kernel) t9101_ok (CertHelpers.gc_cons (by decide +kernel) t9102_ok (CertHelpers.gc_cons (by decide +kernel) t9103_ok (CertHelpers.gc_cons (by decide +kernel) t9104_ok CertHelpers.gc_nil)))))))
def t3398 : CertTree := (.branch false t9017 [(2,t9018),(3,t9019),(4,t9020),(5,t9021),(6,t9022),(7,t9023),(8,t9024)])
theorem t3398_ok : checkTreeNode 12 85 6 [3,1,0,0,0,0,0,0,0,2,5] [] [] t3398 = true :=
  CertHelpers.branch_ok (by decide +kernel) t9017_ok
    (CertHelpers.gc_cons (by decide +kernel) t9018_ok (CertHelpers.gc_cons (by decide +kernel) t9019_ok (CertHelpers.gc_cons (by decide +kernel) t9020_ok (CertHelpers.gc_cons (by decide +kernel) t9021_ok (CertHelpers.gc_cons (by decide +kernel) t9022_ok (CertHelpers.gc_cons (by decide +kernel) t9023_ok (CertHelpers.gc_cons (by decide +kernel) t9024_ok CertHelpers.gc_nil)))))))
def t3243 : CertTree := (.branch false t8644 [(1,t8645),(2,t8646),(3,t8647),(4,t8648),(5,t8649),(6,t8650),(8,t8651)])
theorem t3243_ok : checkTreeNode 12 85 6 [1,0,0,0,0,0,0,4,0,3,2] [] [] t3243 = true :=
  CertHelpers.branch_ok (by decide +kernel) t8644_ok
    (CertHelpers.gc_cons (by decide +kernel) t8645_ok (CertHelpers.gc_cons (by decide +kernel) t8646_ok (CertHelpers.gc_cons (by decide +kernel) t8647_ok (CertHelpers.gc_cons (by decide +kernel) t8648_ok (CertHelpers.gc_cons (by decide +kernel) t8649_ok (CertHelpers.gc_cons (by decide +kernel) t8650_ok (CertHelpers.gc_cons (by decide +kernel) t8651_ok CertHelpers.gc_nil)))))))
def t3242 : CertTree := (.branch false t8636 [(1,t8637),(2,t8638),(3,t8639),(4,t8640),(5,t8641),(7,t8642),(8,t8643)])
theorem t3242_ok : checkTreeNode 12 85 6 [1,0,0,0,0,0,4,0,0,3,2] [] [] t3242 = true :=
  CertHelpers.branch_ok (by decide +kernel) t8636_ok
    (CertHelpers.gc_cons (by decide +kernel) t8637_ok (CertHelpers.gc_cons (by decide +kernel) t8638_ok (CertHelpers.gc_cons (by decide +kernel) t8639_ok (CertHelpers.gc_cons (by decide +kernel) t8640_ok (CertHelpers.gc_cons (by decide +kernel) t8641_ok (CertHelpers.gc_cons (by decide +kernel) t8642_ok (CertHelpers.gc_cons (by decide +kernel) t8643_ok CertHelpers.gc_nil)))))))
def t3241 : CertTree := (.branch false t8628 [(1,t8629),(2,t8630),(3,t8631),(4,t8632),(6,t8633),(7,t8634),(8,t8635)])
theorem t3241_ok : checkTreeNode 12 85 6 [1,0,0,0,0,4,0,0,0,3,2] [] [] t3241 = true :=
  CertHelpers.branch_ok (by decide +kernel) t8628_ok
    (CertHelpers.gc_cons (by decide +kernel) t8629_ok (CertHelpers.gc_cons (by decide +kernel) t8630_ok (CertHelpers.gc_cons (by decide +kernel) t8631_ok (CertHelpers.gc_cons (by decide +kernel) t8632_ok (CertHelpers.gc_cons (by decide +kernel) t8633_ok (CertHelpers.gc_cons (by decide +kernel) t8634_ok (CertHelpers.gc_cons (by decide +kernel) t8635_ok CertHelpers.gc_nil)))))))
def t3240 : CertTree := (.branch false t8620 [(1,t8621),(2,t8622),(3,t8623),(5,t8624),(6,t8625),(7,t8626),(8,t8627)])
theorem t3240_ok : checkTreeNode 12 85 6 [1,0,0,0,4,0,0,0,0,3,2] [] [] t3240 = true :=
  CertHelpers.branch_ok (by decide +kernel) t8620_ok
    (CertHelpers.gc_cons (by decide +kernel) t8621_ok (CertHelpers.gc_cons (by decide +kernel) t8622_ok (CertHelpers.gc_cons (by decide +kernel) t8623_ok (CertHelpers.gc_cons (by decide +kernel) t8624_ok (CertHelpers.gc_cons (by decide +kernel) t8625_ok (CertHelpers.gc_cons (by decide +kernel) t8626_ok (CertHelpers.gc_cons (by decide +kernel) t8627_ok CertHelpers.gc_nil)))))))
def t3239 : CertTree := (.branch false t8612 [(1,t8613),(2,t8614),(4,t8615),(5,t8616),(6,t8617),(7,t8618),(8,t8619)])
theorem t3239_ok : checkTreeNode 12 85 6 [1,0,0,4,0,0,0,0,0,3,2] [] [] t3239 = true :=
  CertHelpers.branch_ok (by decide +kernel) t8612_ok
    (CertHelpers.gc_cons (by decide +kernel) t8613_ok (CertHelpers.gc_cons (by decide +kernel) t8614_ok (CertHelpers.gc_cons (by decide +kernel) t8615_ok (CertHelpers.gc_cons (by decide +kernel) t8616_ok (CertHelpers.gc_cons (by decide +kernel) t8617_ok (CertHelpers.gc_cons (by decide +kernel) t8618_ok (CertHelpers.gc_cons (by decide +kernel) t8619_ok CertHelpers.gc_nil)))))))
def t2839 : CertTree := (.branch false t7249 [(2,t7250),(3,t7251),(4,t7252),(5,t7253),(6,t7254),(7,t7255),(8,t7256)])
theorem t2839_ok : checkTreeNode 12 85 6 [1,3,0,0,0,0,0,0,0,5,2] [] [] t2839 = true :=
  CertHelpers.branch_ok (by decide +kernel) t7249_ok
    (CertHelpers.gc_cons (by decide +kernel) t7250_ok (CertHelpers.gc_cons (by decide +kernel) t7251_ok (CertHelpers.gc_cons (by decide +kernel) t7252_ok (CertHelpers.gc_cons (by decide +kernel) t7253_ok (CertHelpers.gc_cons (by decide +kernel) t7254_ok (CertHelpers.gc_cons (by decide +kernel) t7255_ok (CertHelpers.gc_cons (by decide +kernel) t7256_ok CertHelpers.gc_nil)))))))
def t2830 : CertTree := (.branch false t7185 [(1,t7186),(2,t7187),(3,t7188),(4,t7189),(5,t7190),(6,t7191),(8,t7192)])
theorem t2830_ok : checkTreeNode 12 85 6 [1,0,0,0,0,0,0,4,0,2,3] [] [] t2830 = true :=
  CertHelpers.branch_ok (by decide +kernel) t7185_ok
    (CertHelpers.gc_cons (by decide +kernel) t7186_ok (CertHelpers.gc_cons (by decide +kernel) t7187_ok (CertHelpers.gc_cons (by decide +kernel) t7188_ok (CertHelpers.gc_cons (by decide +kernel) t7189_ok (CertHelpers.gc_cons (by decide +kernel) t7190_ok (CertHelpers.gc_cons (by decide +kernel) t7191_ok (CertHelpers.gc_cons (by decide +kernel) t7192_ok CertHelpers.gc_nil)))))))
def t2829 : CertTree := (.branch false t7177 [(1,t7178),(2,t7179),(3,t7180),(4,t7181),(5,t7182),(7,t7183),(8,t7184)])
theorem t2829_ok : checkTreeNode 12 85 6 [1,0,0,0,0,0,4,0,0,2,3] [] [] t2829 = true :=
  CertHelpers.branch_ok (by decide +kernel) t7177_ok
    (CertHelpers.gc_cons (by decide +kernel) t7178_ok (CertHelpers.gc_cons (by decide +kernel) t7179_ok (CertHelpers.gc_cons (by decide +kernel) t7180_ok (CertHelpers.gc_cons (by decide +kernel) t7181_ok (CertHelpers.gc_cons (by decide +kernel) t7182_ok (CertHelpers.gc_cons (by decide +kernel) t7183_ok (CertHelpers.gc_cons (by decide +kernel) t7184_ok CertHelpers.gc_nil)))))))
def t2828 : CertTree := (.branch false t7169 [(1,t7170),(2,t7171),(3,t7172),(4,t7173),(6,t7174),(7,t7175),(8,t7176)])
theorem t2828_ok : checkTreeNode 12 85 6 [1,0,0,0,0,4,0,0,0,2,3] [] [] t2828 = true :=
  CertHelpers.branch_ok (by decide +kernel) t7169_ok
    (CertHelpers.gc_cons (by decide +kernel) t7170_ok (CertHelpers.gc_cons (by decide +kernel) t7171_ok (CertHelpers.gc_cons (by decide +kernel) t7172_ok (CertHelpers.gc_cons (by decide +kernel) t7173_ok (CertHelpers.gc_cons (by decide +kernel) t7174_ok (CertHelpers.gc_cons (by decide +kernel) t7175_ok (CertHelpers.gc_cons (by decide +kernel) t7176_ok CertHelpers.gc_nil)))))))
def t2827 : CertTree := (.branch false t7161 [(1,t7162),(2,t7163),(3,t7164),(5,t7165),(6,t7166),(7,t7167),(8,t7168)])
theorem t2827_ok : checkTreeNode 12 85 6 [1,0,0,0,4,0,0,0,0,2,3] [] [] t2827 = true :=
  CertHelpers.branch_ok (by decide +kernel) t7161_ok
    (CertHelpers.gc_cons (by decide +kernel) t7162_ok (CertHelpers.gc_cons (by decide +kernel) t7163_ok (CertHelpers.gc_cons (by decide +kernel) t7164_ok (CertHelpers.gc_cons (by decide +kernel) t7165_ok (CertHelpers.gc_cons (by decide +kernel) t7166_ok (CertHelpers.gc_cons (by decide +kernel) t7167_ok (CertHelpers.gc_cons (by decide +kernel) t7168_ok CertHelpers.gc_nil)))))))
def t2826 : CertTree := (.branch false t7153 [(1,t7154),(2,t7155),(4,t7156),(5,t7157),(6,t7158),(7,t7159),(8,t7160)])
theorem t2826_ok : checkTreeNode 12 85 6 [1,0,0,4,0,0,0,0,0,2,3] [] [] t2826 = true :=
  CertHelpers.branch_ok (by decide +kernel) t7153_ok
    (CertHelpers.gc_cons (by decide +kernel) t7154_ok (CertHelpers.gc_cons (by decide +kernel) t7155_ok (CertHelpers.gc_cons (by decide +kernel) t7156_ok (CertHelpers.gc_cons (by decide +kernel) t7157_ok (CertHelpers.gc_cons (by decide +kernel) t7158_ok (CertHelpers.gc_cons (by decide +kernel) t7159_ok (CertHelpers.gc_cons (by decide +kernel) t7160_ok CertHelpers.gc_nil)))))))
def t2579 : CertTree := (.branch false t6877 [(2,t6878),(3,t6879),(4,t6880),(5,t6881),(6,t6882),(7,t6883),(8,t6884)])
theorem t2579_ok : checkTreeNode 12 85 6 [1,3,0,0,0,0,0,0,0,2,5] [] [] t2579 = true :=
  CertHelpers.branch_ok (by decide +kernel) t6877_ok
    (CertHelpers.gc_cons (by decide +kernel) t6878_ok (CertHelpers.gc_cons (by decide +kernel) t6879_ok (CertHelpers.gc_cons (by decide +kernel) t6880_ok (CertHelpers.gc_cons (by decide +kernel) t6881_ok (CertHelpers.gc_cons (by decide +kernel) t6882_ok (CertHelpers.gc_cons (by decide +kernel) t6883_ok (CertHelpers.gc_cons (by decide +kernel) t6884_ok CertHelpers.gc_nil)))))))
def t2457 : CertTree := (.advance 0 2 t6534)
theorem t2457_ok : checkTreeNode 12 85 6 [1,5,0,0,0,0,0,2,0,4,3] [] [] t2457 = true :=
  CertHelpers.adv_ok (by decide +kernel) t6534_ok
def t2416 : CertTree := (.advance 0 2 t6410)
theorem t2416_ok : checkTreeNode 12 85 6 [1,5,0,0,0,0,0,2,0,3,4] [] [] t2416 = true :=
  CertHelpers.adv_ok (by decide +kernel) t6410_ok
def t2326 : CertTree := (.advance 0 2 t6271)
theorem t2326_ok : checkTreeNode 12 85 6 [1,5,0,0,0,0,2,0,0,4,3] [] [] t2326 = true :=
  CertHelpers.adv_ok (by decide +kernel) t6271_ok
def t2277 : CertTree := (.advance 0 2 t6123)
theorem t2277_ok : checkTreeNode 12 85 6 [1,5,0,0,0,0,2,0,0,3,4] [] [] t2277 = true :=
  CertHelpers.adv_ok (by decide +kernel) t6123_ok
def t2178 : CertTree := (.advance 0 2 t5918)
theorem t2178_ok : checkTreeNode 12 85 6 [1,5,0,0,0,2,0,0,0,4,3] [] [] t2178 = true :=
  CertHelpers.adv_ok (by decide +kernel) t5918_ok
def t2121 : CertTree := (.advance 0 2 t5746)
theorem t2121_ok : checkTreeNode 12 85 6 [1,5,0,0,0,2,0,0,0,3,4] [] [] t2121 = true :=
  CertHelpers.adv_ok (by decide +kernel) t5746_ok
def t2005 : CertTree := (.advance 0 2 t5544)
theorem t2005_ok : checkTreeNode 12 85 6 [1,5,0,0,2,0,0,0,0,4,3] [] [] t2005 = true :=
  CertHelpers.adv_ok (by decide +kernel) t5544_ok
def t1956 : CertTree := (.advance 0 2 t5395)
theorem t1956_ok : checkTreeNode 12 85 6 [1,5,0,0,2,0,0,0,0,3,4] [] [] t1956 = true :=
  CertHelpers.adv_ok (by decide +kernel) t5395_ok
def t1842 : CertTree := (.advance 0 2 t5197)
theorem t1842_ok : checkTreeNode 12 85 6 [1,5,0,2,0,0,0,0,0,4,3] [] [] t1842 = true :=
  CertHelpers.adv_ok (by decide +kernel) t5197_ok
def t1801 : CertTree := (.advance 0 2 t5072)
theorem t1801_ok : checkTreeNode 12 85 6 [1,5,0,2,0,0,0,0,0,3,4] [] [] t1801 = true :=
  CertHelpers.adv_ok (by decide +kernel) t5072_ok
def t1332 : CertTree := (.branch false t3972 [(2,t3973),(3,t3974),(5,t3975),(6,t3976),(7,t3977),(8,t3978),(9,t3979)])
theorem t1332_ok : checkTreeNode 12 85 5 [2,4,0,0,1,0,0,0,0,0,3] [] [] t1332 = true :=
  CertHelpers.branch_ok (by decide +kernel) t3972_ok
    (CertHelpers.gc_cons (by decide +kernel) t3973_ok (CertHelpers.gc_cons (by decide +kernel) t3974_ok (CertHelpers.gc_cons (by decide +kernel) t3975_ok (CertHelpers.gc_cons (by decide +kernel) t3976_ok (CertHelpers.gc_cons (by decide +kernel) t3977_ok (CertHelpers.gc_cons (by decide +kernel) t3978_ok (CertHelpers.gc_cons (by decide +kernel) t3979_ok CertHelpers.gc_nil)))))))
def t1080 : CertTree := (.advance 0 2 t3559)
theorem t1080_ok : checkTreeNode 12 85 5 [4,1,0,0,0,0,0,3,0,0,2] [] [] t1080 = true :=
  CertHelpers.adv_ok (by decide +kernel) t3559_ok
def t1071 : CertTree := (.advance 0 2 t3526)
theorem t1071_ok : checkTreeNode 12 85 5 [4,1,0,0,0,0,3,0,0,0,2] [] [] t1071 = true :=
  CertHelpers.adv_ok (by decide +kernel) t3526_ok
def t1062 : CertTree := (.advance 0 2 t3493)
theorem t1062_ok : checkTreeNode 12 85 5 [4,1,0,0,0,3,0,0,0,0,2] [] [] t1062 = true :=
  CertHelpers.adv_ok (by decide +kernel) t3493_ok
def t1053 : CertTree := (.advance 0 2 t3460)
theorem t1053_ok : checkTreeNode 12 85 5 [4,1,0,0,3,0,0,0,0,0,2] [] [] t1053 = true :=
  CertHelpers.adv_ok (by decide +kernel) t3460_ok
def t1044 : CertTree := (.advance 0 2 t3427)
theorem t1044_ok : checkTreeNode 12 85 5 [4,1,0,3,0,0,0,0,0,0,2] [] [] t1044 = true :=
  CertHelpers.adv_ok (by decide +kernel) t3427_ok
def t938 : CertTree := (.branch false t3308 [(2,t3309),(3,t3310),(4,t3311),(5,t3312),(6,t3313),(7,t3314),(8,t3315),(9,t3316)])
theorem t938_ok : checkTreeNode 12 85 5 [2,1,0,0,0,0,0,0,0,0,4] [] [] t938 = true :=
  CertHelpers.branch_ok (by decide +kernel) t3308_ok
    (CertHelpers.gc_cons (by decide +kernel) t3309_ok (CertHelpers.gc_cons (by decide +kernel) t3310_ok (CertHelpers.gc_cons (by decide +kernel) t3311_ok (CertHelpers.gc_cons (by decide +kernel) t3312_ok (CertHelpers.gc_cons (by decide +kernel) t3313_ok (CertHelpers.gc_cons (by decide +kernel) t3314_ok (CertHelpers.gc_cons (by decide +kernel) t3315_ok (CertHelpers.gc_cons (by decide +kernel) t3316_ok CertHelpers.gc_nil))))))))
def t937 : CertTree := (.branch false t3299 [(2,t3300),(3,t3301),(4,t3302),(5,t3303),(6,t3304),(7,t3305),(8,t3306),(10,t3307)])
theorem t937_ok : checkTreeNode 12 85 5 [2,1,0,0,0,0,0,0,0,4,0] [] [] t937 = true :=
  CertHelpers.branch_ok (by decide +kernel) t3299_ok
    (CertHelpers.gc_cons (by decide +kernel) t3300_ok (CertHelpers.gc_cons (by decide +kernel) t3301_ok (CertHelpers.gc_cons (by decide +kernel) t3302_ok (CertHelpers.gc_cons (by decide +kernel) t3303_ok (CertHelpers.gc_cons (by decide +kernel) t3304_ok (CertHelpers.gc_cons (by decide +kernel) t3305_ok (CertHelpers.gc_cons (by decide +kernel) t3306_ok (CertHelpers.gc_cons (by decide +kernel) t3307_ok CertHelpers.gc_nil))))))))
def t910 : CertTree := (.branch false t3173 [(1,t3174),(2,t3175),(3,t3176),(4,t3177),(5,t3178),(6,t3179),(8,t3180)])
theorem t910_ok : checkTreeNode 12 85 5 [1,0,0,0,0,0,0,3,0,4,2] [] [] t910 = true :=
  CertHelpers.branch_ok (by decide +kernel) t3173_ok
    (CertHelpers.gc_cons (by decide +kernel) t3174_ok (CertHelpers.gc_cons (by decide +kernel) t3175_ok (CertHelpers.gc_cons (by decide +kernel) t3176_ok (CertHelpers.gc_cons (by decide +kernel) t3177_ok (CertHelpers.gc_cons (by decide +kernel) t3178_ok (CertHelpers.gc_cons (by decide +kernel) t3179_ok (CertHelpers.gc_cons (by decide +kernel) t3180_ok CertHelpers.gc_nil)))))))
def t907 : CertTree := (.branch false t3149 [(1,t3150),(2,t3151),(3,t3152),(4,t3153),(6,t3154),(8,t3155),(9,t3156)])
theorem t907_ok : checkTreeNode 12 85 5 [1,0,0,0,0,4,0,3,0,0,2] [] [] t907 = true :=
  CertHelpers.branch_ok (by decide +kernel) t3149_ok
    (CertHelpers.gc_cons (by decide +kernel) t3150_ok (CertHelpers.gc_cons (by decide +kernel) t3151_ok (CertHelpers.gc_cons (by decide +kernel) t3152_ok (CertHelpers.gc_cons (by decide +kernel) t3153_ok (CertHelpers.gc_cons (by decide +kernel) t3154_ok (CertHelpers.gc_cons (by decide +kernel) t3155_ok (CertHelpers.gc_cons (by decide +kernel) t3156_ok CertHelpers.gc_nil)))))))
def t903 : CertTree := (.advance 0 2 t3124)
theorem t903_ok : checkTreeNode 12 85 5 [1,4,0,0,0,0,0,3,0,0,2] [] [] t903 = true :=
  CertHelpers.adv_ok (by decide +kernel) t3124_ok
def t901 : CertTree := (.branch false t3116 [(1,t3117),(2,t3118),(3,t3119),(4,t3120),(5,t3121),(7,t3122),(8,t3123)])
theorem t901_ok : checkTreeNode 12 85 5 [1,0,0,0,0,0,3,0,0,4,2] [] [] t901 = true :=
  CertHelpers.branch_ok (by decide +kernel) t3116_ok
    (CertHelpers.gc_cons (by decide +kernel) t3117_ok (CertHelpers.gc_cons (by decide +kernel) t3118_ok (CertHelpers.gc_cons (by decide +kernel) t3119_ok (CertHelpers.gc_cons (by decide +kernel) t3120_ok (CertHelpers.gc_cons (by decide +kernel) t3121_ok (CertHelpers.gc_cons (by decide +kernel) t3122_ok (CertHelpers.gc_cons (by decide +kernel) t3123_ok CertHelpers.gc_nil)))))))
def t894 : CertTree := (.advance 0 2 t3067)
theorem t894_ok : checkTreeNode 12 85 5 [1,4,0,0,0,0,3,0,0,0,2] [] [] t894 = true :=
  CertHelpers.adv_ok (by decide +kernel) t3067_ok
def t892 : CertTree := (.branch false t3059 [(1,t3060),(2,t3061),(3,t3062),(4,t3063),(6,t3064),(7,t3065),(8,t3066)])
theorem t892_ok : checkTreeNode 12 85 5 [1,0,0,0,0,3,0,0,0,4,2] [] [] t892 = true :=
  CertHelpers.branch_ok (by decide +kernel) t3059_ok
    (CertHelpers.gc_cons (by decide +kernel) t3060_ok (CertHelpers.gc_cons (by decide +kernel) t3061_ok (CertHelpers.gc_cons (by decide +kernel) t3062_ok (CertHelpers.gc_cons (by decide +kernel) t3063_ok (CertHelpers.gc_cons (by decide +kernel) t3064_ok (CertHelpers.gc_cons (by decide +kernel) t3065_ok (CertHelpers.gc_cons (by decide +kernel) t3066_ok CertHelpers.gc_nil)))))))
def t885 : CertTree := (.advance 0 2 t3010)
theorem t885_ok : checkTreeNode 12 85 5 [1,4,0,0,0,3,0,0,0,0,2] [] [] t885 = true :=
  CertHelpers.adv_ok (by decide +kernel) t3010_ok
def t883 : CertTree := (.branch false t3002 [(1,t3003),(2,t3004),(3,t3005),(5,t3006),(6,t3007),(7,t3008),(8,t3009)])
theorem t883_ok : checkTreeNode 12 85 5 [1,0,0,0,3,0,0,0,0,4,2] [] [] t883 = true :=
  CertHelpers.branch_ok (by decide +kernel) t3002_ok
    (CertHelpers.gc_cons (by decide +kernel) t3003_ok (CertHelpers.gc_cons (by decide +kernel) t3004_ok (CertHelpers.gc_cons (by decide +kernel) t3005_ok (CertHelpers.gc_cons (by decide +kernel) t3006_ok (CertHelpers.gc_cons (by decide +kernel) t3007_ok (CertHelpers.gc_cons (by decide +kernel) t3008_ok (CertHelpers.gc_cons (by decide +kernel) t3009_ok CertHelpers.gc_nil)))))))
def t876 : CertTree := (.advance 0 2 t2953)
theorem t876_ok : checkTreeNode 12 85 5 [1,4,0,0,3,0,0,0,0,0,2] [] [] t876 = true :=
  CertHelpers.adv_ok (by decide +kernel) t2953_ok
def t874 : CertTree := (.branch false t2945 [(1,t2946),(2,t2947),(4,t2948),(5,t2949),(6,t2950),(7,t2951),(8,t2952)])
theorem t874_ok : checkTreeNode 12 85 5 [1,0,0,3,0,0,0,0,0,4,2] [] [] t874 = true :=
  CertHelpers.branch_ok (by decide +kernel) t2945_ok
    (CertHelpers.gc_cons (by decide +kernel) t2946_ok (CertHelpers.gc_cons (by decide +kernel) t2947_ok (CertHelpers.gc_cons (by decide +kernel) t2948_ok (CertHelpers.gc_cons (by decide +kernel) t2949_ok (CertHelpers.gc_cons (by decide +kernel) t2950_ok (CertHelpers.gc_cons (by decide +kernel) t2951_ok (CertHelpers.gc_cons (by decide +kernel) t2952_ok CertHelpers.gc_nil)))))))
def t867 : CertTree := (.advance 0 2 t2896)
theorem t867_ok : checkTreeNode 12 85 5 [1,4,0,3,0,0,0,0,0,0,2] [] [] t867 = true :=
  CertHelpers.adv_ok (by decide +kernel) t2896_ok
def t846 : CertTree := (.branch false t2817 [(1,t2818),(2,t2819),(3,t2820),(4,t2821),(5,t2822),(6,t2823),(8,t2824)])
theorem t846_ok : checkTreeNode 12 85 5 [1,0,0,0,0,0,0,3,0,2,4] [] [] t846 = true :=
  CertHelpers.branch_ok (by decide +kernel) t2817_ok
    (CertHelpers.gc_cons (by decide +kernel) t2818_ok (CertHelpers.gc_cons (by decide +kernel) t2819_ok (CertHelpers.gc_cons (by decide +kernel) t2820_ok (CertHelpers.gc_cons (by decide +kernel) t2821_ok (CertHelpers.gc_cons (by decide +kernel) t2822_ok (CertHelpers.gc_cons (by decide +kernel) t2823_ok (CertHelpers.gc_cons (by decide +kernel) t2824_ok CertHelpers.gc_nil)))))))
def t821 : CertTree := (.advance 0 2 t2694)
theorem t821_ok : checkTreeNode 12 85 5 [1,4,0,0,0,3,0,0,0,2,0] [] [] t821 = true :=
  CertHelpers.adv_ok (by decide +kernel) t2694_ok
def t674 : CertTree := (.advance 0 2 t2284)
theorem t674_ok : checkTreeNode 12 85 5 [1,4,0,0,0,0,2,0,0,0,3] [] [] t674 = true :=
  CertHelpers.adv_ok (by decide +kernel) t2284_ok
def t546 : CertTree := (.advance 0 2 t1963)
theorem t546_ok : checkTreeNode 12 85 5 [1,4,0,0,2,0,0,0,0,0,3] [] [] t546 = true :=
  CertHelpers.adv_ok (by decide +kernel) t1963_ok
def t380 : CertTree := (.branch false t1565 [(2,t1566),(3,t1567),(4,t1568),(5,t1569),(6,t1570),(7,t1571),(8,t1572),(9,t1573)])
theorem t380_ok : checkTreeNode 12 85 5 [1,2,0,0,0,0,0,0,0,0,4] [] [] t380 = true :=
  CertHelpers.branch_ok (by decide +kernel) t1565_ok
    (CertHelpers.gc_cons (by decide +kernel) t1566_ok (CertHelpers.gc_cons (by decide +kernel) t1567_ok (CertHelpers.gc_cons (by decide +kernel) t1568_ok (CertHelpers.gc_cons (by decide +kernel) t1569_ok (CertHelpers.gc_cons (by decide +kernel) t1570_ok (CertHelpers.gc_cons (by decide +kernel) t1571_ok (CertHelpers.gc_cons (by decide +kernel) t1572_ok (CertHelpers.gc_cons (by decide +kernel) t1573_ok CertHelpers.gc_nil))))))))
def t379 : CertTree := (.branch false t1556 [(2,t1557),(3,t1558),(4,t1559),(5,t1560),(6,t1561),(7,t1562),(8,t1563),(10,t1564)])
theorem t379_ok : checkTreeNode 12 85 5 [1,2,0,0,0,0,0,0,0,4,0] [] [] t379 = true :=
  CertHelpers.branch_ok (by decide +kernel) t1556_ok
    (CertHelpers.gc_cons (by decide +kernel) t1557_ok (CertHelpers.gc_cons (by decide +kernel) t1558_ok (CertHelpers.gc_cons (by decide +kernel) t1559_ok (CertHelpers.gc_cons (by decide +kernel) t1560_ok (CertHelpers.gc_cons (by decide +kernel) t1561_ok (CertHelpers.gc_cons (by decide +kernel) t1562_ok (CertHelpers.gc_cons (by decide +kernel) t1563_ok (CertHelpers.gc_cons (by decide +kernel) t1564_ok CertHelpers.gc_nil))))))))
def t352 : CertTree := (.branch false t1421 [(2,t1422),(3,t1423),(4,t1424),(6,t1425),(7,t1426),(8,t1427),(9,t1428),(10,t1429)])
theorem t352_ok : checkTreeNode 12 85 4 [2,3,0,0,0,1,0,0,0,0,0] [] [] t352 = true :=
  CertHelpers.branch_ok (by decide +kernel) t1421_ok
    (CertHelpers.gc_cons (by decide +kernel) t1422_ok (CertHelpers.gc_cons (by decide +kernel) t1423_ok (CertHelpers.gc_cons (by decide +kernel) t1424_ok (CertHelpers.gc_cons (by decide +kernel) t1425_ok (CertHelpers.gc_cons (by decide +kernel) t1426_ok (CertHelpers.gc_cons (by decide +kernel) t1427_ok (CertHelpers.gc_cons (by decide +kernel) t1428_ok (CertHelpers.gc_cons (by decide +kernel) t1429_ok CertHelpers.gc_nil))))))))
def t350 : CertTree := (.branch false t1412 [(0,t1413),(1,t1414),(2,t1415),(3,t1416),(5,t1417),(6,t1418),(7,t1419),(8,t1420)])
theorem t350_ok : checkTreeNode 12 85 4 [0,0,0,0,1,0,0,0,0,3,2] [] [] t350 = true :=
  CertHelpers.branch_ok (by decide +kernel) t1412_ok
    (CertHelpers.gc_cons (by decide +kernel) t1413_ok (CertHelpers.gc_cons (by decide +kernel) t1414_ok (CertHelpers.gc_cons (by decide +kernel) t1415_ok (CertHelpers.gc_cons (by decide +kernel) t1416_ok (CertHelpers.gc_cons (by decide +kernel) t1417_ok (CertHelpers.gc_cons (by decide +kernel) t1418_ok (CertHelpers.gc_cons (by decide +kernel) t1419_ok (CertHelpers.gc_cons (by decide +kernel) t1420_ok CertHelpers.gc_nil))))))))
def t312 : CertTree := (.branch false t1286 [(2,t1287),(3,t1288),(5,t1289),(6,t1290),(7,t1291),(8,t1292),(9,t1293),(10,t1294)])
theorem t312_ok : checkTreeNode 12 85 4 [2,3,0,0,1,0,0,0,0,0,0] [] [] t312 = true :=
  CertHelpers.branch_ok (by decide +kernel) t1286_ok
    (CertHelpers.gc_cons (by decide +kernel) t1287_ok (CertHelpers.gc_cons (by decide +kernel) t1288_ok (CertHelpers.gc_cons (by decide +kernel) t1289_ok (CertHelpers.gc_cons (by decide +kernel) t1290_ok (CertHelpers.gc_cons (by decide +kernel) t1291_ok (CertHelpers.gc_cons (by decide +kernel) t1292_ok (CertHelpers.gc_cons (by decide +kernel) t1293_ok (CertHelpers.gc_cons (by decide +kernel) t1294_ok CertHelpers.gc_nil))))))))
def t272 : CertTree := (.branch false t1214 [(2,t1215),(4,t1216),(5,t1217),(6,t1218),(7,t1219),(8,t1220),(9,t1221),(10,t1222)])
theorem t272_ok : checkTreeNode 12 85 4 [2,3,0,1,0,0,0,0,0,0,0] [] [] t272 = true :=
  CertHelpers.branch_ok (by decide +kernel) t1214_ok
    (CertHelpers.gc_cons (by decide +kernel) t1215_ok (CertHelpers.gc_cons (by decide +kernel) t1216_ok (CertHelpers.gc_cons (by decide +kernel) t1217_ok (CertHelpers.gc_cons (by decide +kernel) t1218_ok (CertHelpers.gc_cons (by decide +kernel) t1219_ok (CertHelpers.gc_cons (by decide +kernel) t1220_ok (CertHelpers.gc_cons (by decide +kernel) t1221_ok (CertHelpers.gc_cons (by decide +kernel) t1222_ok CertHelpers.gc_nil))))))))
def t270 : CertTree := (.branch false t1205 [(0,t1206),(1,t1207),(3,t1208),(4,t1209),(5,t1210),(6,t1211),(7,t1212),(8,t1213)])
theorem t270_ok : checkTreeNode 12 85 4 [0,0,1,0,0,0,0,0,0,3,2] [] [] t270 = true :=
  CertHelpers.branch_ok (by decide +kernel) t1205_ok
    (CertHelpers.gc_cons (by decide +kernel) t1206_ok (CertHelpers.gc_cons (by decide +kernel) t1207_ok (CertHelpers.gc_cons (by decide +kernel) t1208_ok (CertHelpers.gc_cons (by decide +kernel) t1209_ok (CertHelpers.gc_cons (by decide +kernel) t1210_ok (CertHelpers.gc_cons (by decide +kernel) t1211_ok (CertHelpers.gc_cons (by decide +kernel) t1212_ok (CertHelpers.gc_cons (by decide +kernel) t1213_ok CertHelpers.gc_nil))))))))
def t240 : CertTree := (.branch false t1097 [(0,t1098),(2,t1099),(3,t1100),(4,t1101),(5,t1102),(6,t1103),(7,t1104),(8,t1105)])
theorem t240_ok : checkTreeNode 12 85 4 [0,1,0,0,0,0,0,0,0,3,2] [] [] t240 = true :=
  CertHelpers.branch_ok (by decide +kernel) t1097_ok
    (CertHelpers.gc_cons (by decide +kernel) t1098_ok (CertHelpers.gc_cons (by decide +kernel) t1099_ok (CertHelpers.gc_cons (by decide +kernel) t1100_ok (CertHelpers.gc_cons (by decide +kernel) t1101_ok (CertHelpers.gc_cons (by decide +kernel) t1102_ok (CertHelpers.gc_cons (by decide +kernel) t1103_ok (CertHelpers.gc_cons (by decide +kernel) t1104_ok (CertHelpers.gc_cons (by decide +kernel) t1105_ok CertHelpers.gc_nil))))))))
def t239 : CertTree := (.branch false t1088 [(0,t1089),(2,t1090),(3,t1091),(4,t1092),(5,t1093),(6,t1094),(7,t1095),(9,t1096)])
theorem t239_ok : checkTreeNode 12 85 4 [0,1,0,0,0,0,0,0,3,0,2] [] [] t239 = true :=
  CertHelpers.branch_ok (by decide +kernel) t1088_ok
    (CertHelpers.gc_cons (by decide +kernel) t1089_ok (CertHelpers.gc_cons (by decide +kernel) t1090_ok (CertHelpers.gc_cons (by decide +kernel) t1091_ok (CertHelpers.gc_cons (by decide +kernel) t1092_ok (CertHelpers.gc_cons (by decide +kernel) t1093_ok (CertHelpers.gc_cons (by decide +kernel) t1094_ok (CertHelpers.gc_cons (by decide +kernel) t1095_ok (CertHelpers.gc_cons (by decide +kernel) t1096_ok CertHelpers.gc_nil))))))))
def t220 : CertTree := (.branch false t1005 [(0,t1006),(2,t1007),(3,t1008),(4,t1009),(5,t1010),(6,t1011),(7,t1012),(9,t1013)])
theorem t220_ok : checkTreeNode 12 85 4 [0,1,0,0,0,0,0,0,2,0,3] [] [] t220 = true :=
  CertHelpers.branch_ok (by decide +kernel) t1005_ok
    (CertHelpers.gc_cons (by decide +kernel) t1006_ok (CertHelpers.gc_cons (by decide +kernel) t1007_ok (CertHelpers.gc_cons (by decide +kernel) t1008_ok (CertHelpers.gc_cons (by decide +kernel) t1009_ok (CertHelpers.gc_cons (by decide +kernel) t1010_ok (CertHelpers.gc_cons (by decide +kernel) t1011_ok (CertHelpers.gc_cons (by decide +kernel) t1012_ok (CertHelpers.gc_cons (by decide +kernel) t1013_ok CertHelpers.gc_nil))))))))
def t200 : CertTree := (.branch false t987 [(0,t988),(2,t989),(3,t990),(4,t991),(5,t992),(7,t993),(8,t994),(9,t995)])
theorem t200_ok : checkTreeNode 12 85 4 [0,1,0,0,0,0,2,0,0,0,3] [] [] t200 = true :=
  CertHelpers.branch_ok (by decide +kernel) t987_ok
    (CertHelpers.gc_cons (by decide +kernel) t988_ok (CertHelpers.gc_cons (by decide +kernel) t989_ok (CertHelpers.gc_cons (by decide +kernel) t990_ok (CertHelpers.gc_cons (by decide +kernel) t991_ok (CertHelpers.gc_cons (by decide +kernel) t992_ok (CertHelpers.gc_cons (by decide +kernel) t993_ok (CertHelpers.gc_cons (by decide +kernel) t994_ok (CertHelpers.gc_cons (by decide +kernel) t995_ok CertHelpers.gc_nil))))))))
def t190 : CertTree := (.branch false t968 [(0,t969),(2,t970),(3,t971),(4,t972),(6,t973),(7,t974),(8,t975),(9,t976)])
theorem t190_ok : checkTreeNode 12 85 4 [0,1,0,0,0,2,0,0,0,0,3] [] [] t190 = true :=
  CertHelpers.branch_ok (by decide +kernel) t968_ok
    (CertHelpers.gc_cons (by decide +kernel) t969_ok (CertHelpers.gc_cons (by decide +kernel) t970_ok (CertHelpers.gc_cons (by decide +kernel) t971_ok (CertHelpers.gc_cons (by decide +kernel) t972_ok (CertHelpers.gc_cons (by decide +kernel) t973_ok (CertHelpers.gc_cons (by decide +kernel) t974_ok (CertHelpers.gc_cons (by decide +kernel) t975_ok (CertHelpers.gc_cons (by decide +kernel) t976_ok CertHelpers.gc_nil))))))))
def t180 : CertTree := (.branch false t958 [(0,t959),(2,t960),(3,t961),(5,t962),(6,t963),(7,t964),(8,t965),(9,t966)])
theorem t180_ok : checkTreeNode 12 85 4 [0,1,0,0,2,0,0,0,0,0,3] [] [] t180 = true :=
  CertHelpers.branch_ok (by decide +kernel) t958_ok
    (CertHelpers.gc_cons (by decide +kernel) t959_ok (CertHelpers.gc_cons (by decide +kernel) t960_ok (CertHelpers.gc_cons (by decide +kernel) t961_ok (CertHelpers.gc_cons (by decide +kernel) t962_ok (CertHelpers.gc_cons (by decide +kernel) t963_ok (CertHelpers.gc_cons (by decide +kernel) t964_ok (CertHelpers.gc_cons (by decide +kernel) t965_ok (CertHelpers.gc_cons (by decide +kernel) t966_ok CertHelpers.gc_nil))))))))
def t158 : CertTree := (.branch false t911 [(1,t912),(2,t913),(3,t914),(4,t915),(5,t916),(6,t917),(7,t918),(9,t919)])
theorem t158_ok : checkTreeNode 12 85 4 [1,0,0,0,0,0,0,0,3,0,2] [] [] t158 = true :=
  CertHelpers.branch_ok (by decide +kernel) t911_ok
    (CertHelpers.gc_cons (by decide +kernel) t912_ok (CertHelpers.gc_cons (by decide +kernel) t913_ok (CertHelpers.gc_cons (by decide +kernel) t914_ok (CertHelpers.gc_cons (by decide +kernel) t915_ok (CertHelpers.gc_cons (by decide +kernel) t916_ok (CertHelpers.gc_cons (by decide +kernel) t917_ok (CertHelpers.gc_cons (by decide +kernel) t918_ok (CertHelpers.gc_cons (by decide +kernel) t919_ok CertHelpers.gc_nil))))))))
def t146 : CertTree := (.branch false t829 [(1,t830),(2,t831),(3,t832),(4,t833),(5,t834),(7,t835),(8,t836),(10,t837)])
theorem t146_ok : checkTreeNode 12 85 4 [1,0,0,0,0,0,3,0,0,2,0] [] [] t146 = true :=
  CertHelpers.branch_ok (by decide +kernel) t829_ok
    (CertHelpers.gc_cons (by decide +kernel) t830_ok (CertHelpers.gc_cons (by decide +kernel) t831_ok (CertHelpers.gc_cons (by decide +kernel) t832_ok (CertHelpers.gc_cons (by decide +kernel) t833_ok (CertHelpers.gc_cons (by decide +kernel) t834_ok (CertHelpers.gc_cons (by decide +kernel) t835_ok (CertHelpers.gc_cons (by decide +kernel) t836_ok (CertHelpers.gc_cons (by decide +kernel) t837_ok CertHelpers.gc_nil))))))))
def t144 : CertTree := (.branch false t811 [(1,t812),(2,t813),(3,t814),(5,t815),(6,t816),(7,t817),(8,t818),(10,t819)])
theorem t144_ok : checkTreeNode 12 85 4 [1,0,0,0,3,0,0,0,0,2,0] [] [] t144 = true :=
  CertHelpers.branch_ok (by decide +kernel) t811_ok
    (CertHelpers.gc_cons (by decide +kernel) t812_ok (CertHelpers.gc_cons (by decide +kernel) t813_ok (CertHelpers.gc_cons (by decide +kernel) t814_ok (CertHelpers.gc_cons (by decide +kernel) t815_ok (CertHelpers.gc_cons (by decide +kernel) t816_ok (CertHelpers.gc_cons (by decide +kernel) t817_ok (CertHelpers.gc_cons (by decide +kernel) t818_ok (CertHelpers.gc_cons (by decide +kernel) t819_ok CertHelpers.gc_nil))))))))
def t139 : CertTree := (.branch false t783 [(1,t784),(2,t785),(3,t786),(4,t787),(5,t788),(6,t789),(7,t790),(9,t791)])
theorem t139_ok : checkTreeNode 12 85 4 [1,0,0,0,0,0,0,0,2,0,3] [] [] t139 = true :=
  CertHelpers.branch_ok (by decide +kernel) t783_ok
    (CertHelpers.gc_cons (by decide +kernel) t784_ok (CertHelpers.gc_cons (by decide +kernel) t785_ok (CertHelpers.gc_cons (by decide +kernel) t786_ok (CertHelpers.gc_cons (by decide +kernel) t787_ok (CertHelpers.gc_cons (by decide +kernel) t788_ok (CertHelpers.gc_cons (by decide +kernel) t789_ok (CertHelpers.gc_cons (by decide +kernel) t790_ok (CertHelpers.gc_cons (by decide +kernel) t791_ok CertHelpers.gc_nil))))))))
def t131 : CertTree := (.advance 0 2 t737)
theorem t131_ok : checkTreeNode 12 85 4 [1,3,0,0,0,0,0,0,2,0,0] [] [] t131 = true :=
  CertHelpers.adv_ok (by decide +kernel) t737_ok
def t121 : CertTree := (.advance 0 2 t682)
theorem t121_ok : checkTreeNode 12 85 4 [1,3,0,0,0,0,0,2,0,0,0] [] [] t121 = true :=
  CertHelpers.adv_ok (by decide +kernel) t682_ok
def t111 : CertTree := (.advance 0 2 t618)
theorem t111_ok : checkTreeNode 12 85 4 [1,3,0,0,0,0,2,0,0,0,0] [] [] t111 = true :=
  CertHelpers.adv_ok (by decide +kernel) t618_ok
def t101 : CertTree := (.advance 0 2 t554)
theorem t101_ok : checkTreeNode 12 85 4 [1,3,0,0,0,2,0,0,0,0,0] [] [] t101 = true :=
  CertHelpers.adv_ok (by decide +kernel) t554_ok
def t91 : CertTree := (.advance 0 2 t499)
theorem t91_ok : checkTreeNode 12 85 4 [1,3,0,0,2,0,0,0,0,0,0] [] [] t91 = true :=
  CertHelpers.adv_ok (by decide +kernel) t499_ok
def t81 : CertTree := (.advance 0 2 t444)
theorem t81_ok : checkTreeNode 12 85 4 [1,3,0,2,0,0,0,0,0,0,0] [] [] t81 = true :=
  CertHelpers.adv_ok (by decide +kernel) t444_ok
def t51 : CertTree := (.branch false t301 [(0,t302),(1,t303),(2,t304),(4,t305),(5,t306),(6,t307),(7,t308),(8,t309),(9,t310)])
theorem t51_ok : checkTreeNode 12 85 3 [0,0,0,1,0,0,0,0,0,0,2] [] [] t51 = true :=
  CertHelpers.branch_ok (by decide +kernel) t301_ok
    (CertHelpers.gc_cons (by decide +kernel) t302_ok (CertHelpers.gc_cons (by decide +kernel) t303_ok (CertHelpers.gc_cons (by decide +kernel) t304_ok (CertHelpers.gc_cons (by decide +kernel) t305_ok (CertHelpers.gc_cons (by decide +kernel) t306_ok (CertHelpers.gc_cons (by decide +kernel) t307_ok (CertHelpers.gc_cons (by decide +kernel) t308_ok (CertHelpers.gc_cons (by decide +kernel) t309_ok (CertHelpers.gc_cons (by decide +kernel) t310_ok CertHelpers.gc_nil)))))))))
def t31 : CertTree := (.branch false t241 [(1,t242),(3,t243),(4,t244),(5,t245),(6,t246),(7,t247),(8,t248),(9,t249),(10,t250)])
theorem t31_ok : checkTreeNode 12 85 3 [2,0,1,0,0,0,0,0,0,0,0] [] [] t31 = true :=
  CertHelpers.branch_ok (by decide +kernel) t241_ok
    (CertHelpers.gc_cons (by decide +kernel) t242_ok (CertHelpers.gc_cons (by decide +kernel) t243_ok (CertHelpers.gc_cons (by decide +kernel) t244_ok (CertHelpers.gc_cons (by decide +kernel) t245_ok (CertHelpers.gc_cons (by decide +kernel) t246_ok (CertHelpers.gc_cons (by decide +kernel) t247_ok (CertHelpers.gc_cons (by decide +kernel) t248_ok (CertHelpers.gc_cons (by decide +kernel) t249_ok (CertHelpers.gc_cons (by decide +kernel) t250_ok CertHelpers.gc_nil)))))))))
def t10 : CertTree := (.branch false t70 [(1,t71),(3,t72),(4,t73),(5,t74),(6,t75),(7,t76),(8,t77),(9,t78),(10,t79)])
theorem t10_ok : checkTreeNode 12 85 3 [1,0,2,0,0,0,0,0,0,0,0] [] [] t10 = true :=
  CertHelpers.branch_ok (by decide +kernel) t70_ok
    (CertHelpers.gc_cons (by decide +kernel) t71_ok (CertHelpers.gc_cons (by decide +kernel) t72_ok (CertHelpers.gc_cons (by decide +kernel) t73_ok (CertHelpers.gc_cons (by decide +kernel) t74_ok (CertHelpers.gc_cons (by decide +kernel) t75_ok (CertHelpers.gc_cons (by decide +kernel) t76_ok (CertHelpers.gc_cons (by decide +kernel) t77_ok (CertHelpers.gc_cons (by decide +kernel) t78_ok (CertHelpers.gc_cons (by decide +kernel) t79_ok CertHelpers.gc_nil)))))))))
end Pure12L85
