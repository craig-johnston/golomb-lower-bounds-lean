import CertHelpers
import Pure11L72C0
import Pure11L72C1
import Pure11L72C4
import Pure11L72C179
import Pure11L72C925
import Pure11L72C926
import Pure11L72C927
import Pure11L72C928

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000

namespace Pure11L72
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge
open LeapsInBounds.Golomb
def t129 : CertTree := (.branch false t839 [(1,t840),(2,t841),(3,t842),(4,t843),(5,t844),(6,t845),(7,t846)])
theorem t129_ok : checkTreeNode 11 72 4 [1,0,0,0,0,0,0,0,3,2] [] [] t129 = true :=
  CertHelpers.branch_ok (by decide +kernel) t839_ok
    (CertHelpers.gc_cons (by decide +kernel) t840_ok (CertHelpers.gc_cons (by decide +kernel) t841_ok (CertHelpers.gc_cons (by decide +kernel) t842_ok (CertHelpers.gc_cons (by decide +kernel) t843_ok (CertHelpers.gc_cons (by decide +kernel) t844_ok (CertHelpers.gc_cons (by decide +kernel) t845_ok (CertHelpers.gc_cons (by decide +kernel) t846_ok CertHelpers.gc_nil)))))))
def t15 : CertTree := (.branch false t112 [(1,t113),(2,t114),(3,t115),(4,t116),(5,t117),(6,t118),(7,t119),(9,t120)])
theorem t15_ok : checkTreeNode 11 72 3 [1,0,0,0,0,0,0,0,2,0] [] [] t15 = true :=
  CertHelpers.branch_ok (by decide +kernel) t112_ok
    (CertHelpers.gc_cons (by decide +kernel) t113_ok (CertHelpers.gc_cons (by decide +kernel) t114_ok (CertHelpers.gc_cons (by decide +kernel) t115_ok (CertHelpers.gc_cons (by decide +kernel) t116_ok (CertHelpers.gc_cons (by decide +kernel) t117_ok (CertHelpers.gc_cons (by decide +kernel) t118_ok (CertHelpers.gc_cons (by decide +kernel) t119_ok (CertHelpers.gc_cons (by decide +kernel) t120_ok CertHelpers.gc_nil))))))))
def t6 : CertTree := (.branch false t47 [(0,t48),(1,t49),(2,t50),(3,t51),(5,t52),(6,t53),(7,t54),(8,t55),(9,t56)])
theorem t6_ok : checkTreeNode 11 72 2 [0,0,0,0,1,0,0,0,0,0] [] [] t6 = true :=
  CertHelpers.branch_ok (by decide +kernel) t47_ok
    (CertHelpers.gc_cons (by decide +kernel) t48_ok (CertHelpers.gc_cons (by decide +kernel) t49_ok (CertHelpers.gc_cons (by decide +kernel) t50_ok (CertHelpers.gc_cons (by decide +kernel) t51_ok (CertHelpers.gc_cons (by decide +kernel) t52_ok (CertHelpers.gc_cons (by decide +kernel) t53_ok (CertHelpers.gc_cons (by decide +kernel) t54_ok (CertHelpers.gc_cons (by decide +kernel) t55_ok (CertHelpers.gc_cons (by decide +kernel) t56_ok CertHelpers.gc_nil)))))))))
def t5 : CertTree := (.branch false t37 [(0,t38),(1,t39),(2,t40),(4,t41),(5,t42),(6,t43),(7,t44),(8,t45),(9,t46)])
theorem t5_ok : checkTreeNode 11 72 2 [0,0,0,1,0,0,0,0,0,0] [] [] t5 = true :=
  CertHelpers.branch_ok (by decide +kernel) t37_ok
    (CertHelpers.gc_cons (by decide +kernel) t38_ok (CertHelpers.gc_cons (by decide +kernel) t39_ok (CertHelpers.gc_cons (by decide +kernel) t40_ok (CertHelpers.gc_cons (by decide +kernel) t41_ok (CertHelpers.gc_cons (by decide +kernel) t42_ok (CertHelpers.gc_cons (by decide +kernel) t43_ok (CertHelpers.gc_cons (by decide +kernel) t44_ok (CertHelpers.gc_cons (by decide +kernel) t45_ok (CertHelpers.gc_cons (by decide +kernel) t46_ok CertHelpers.gc_nil)))))))))
def t4 : CertTree := (.branch false t27 [(0,t28),(1,t29),(3,t30),(4,t31),(5,t32),(6,t33),(7,t34),(8,t35),(9,t36)])
theorem t4_ok : checkTreeNode 11 72 2 [0,0,1,0,0,0,0,0,0,0] [] [] t4 = true :=
  CertHelpers.branch_ok (by decide +kernel) t27_ok
    (CertHelpers.gc_cons (by decide +kernel) t28_ok (CertHelpers.gc_cons (by decide +kernel) t29_ok (CertHelpers.gc_cons (by decide +kernel) t30_ok (CertHelpers.gc_cons (by decide +kernel) t31_ok (CertHelpers.gc_cons (by decide +kernel) t32_ok (CertHelpers.gc_cons (by decide +kernel) t33_ok (CertHelpers.gc_cons (by decide +kernel) t34_ok (CertHelpers.gc_cons (by decide +kernel) t35_ok (CertHelpers.gc_cons (by decide +kernel) t36_ok CertHelpers.gc_nil)))))))))
def t3 : CertTree := (.branch false t17 [(0,t18),(2,t19),(3,t20),(4,t21),(5,t22),(6,t23),(7,t24),(8,t25),(9,t26)])
theorem t3_ok : checkTreeNode 11 72 2 [0,1,0,0,0,0,0,0,0,0] [] [] t3 = true :=
  CertHelpers.branch_ok (by decide +kernel) t17_ok
    (CertHelpers.gc_cons (by decide +kernel) t18_ok (CertHelpers.gc_cons (by decide +kernel) t19_ok (CertHelpers.gc_cons (by decide +kernel) t20_ok (CertHelpers.gc_cons (by decide +kernel) t21_ok (CertHelpers.gc_cons (by decide +kernel) t22_ok (CertHelpers.gc_cons (by decide +kernel) t23_ok (CertHelpers.gc_cons (by decide +kernel) t24_ok (CertHelpers.gc_cons (by decide +kernel) t25_ok (CertHelpers.gc_cons (by decide +kernel) t26_ok CertHelpers.gc_nil)))))))))
end Pure11L72
