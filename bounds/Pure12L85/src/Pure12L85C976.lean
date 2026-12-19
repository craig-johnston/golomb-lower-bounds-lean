import CertHelpers
import Pure12L85C0
import Pure12L85C1
import Pure12L85C971
import Pure12L85C972
import Pure12L85C973
import Pure12L85C974
import Pure12L85C975

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000

namespace Pure12L85
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge
open LeapsInBounds.Golomb
def t3 : CertTree := (.branch false t19 [(0,t20),(2,t21),(3,t22),(4,t23),(5,t24),(6,t25),(7,t26),(8,t27),(9,t28),(10,t29)])
theorem t3_ok : checkTreeNode 12 85 2 [0,1,0,0,0,0,0,0,0,0,0] [] [] t3 = true :=
  CertHelpers.branch_ok (by decide +kernel) t19_ok
    (CertHelpers.gc_cons (by decide +kernel) t20_ok (CertHelpers.gc_cons (by decide +kernel) t21_ok (CertHelpers.gc_cons (by decide +kernel) t22_ok (CertHelpers.gc_cons (by decide +kernel) t23_ok (CertHelpers.gc_cons (by decide +kernel) t24_ok (CertHelpers.gc_cons (by decide +kernel) t25_ok (CertHelpers.gc_cons (by decide +kernel) t26_ok (CertHelpers.gc_cons (by decide +kernel) t27_ok (CertHelpers.gc_cons (by decide +kernel) t28_ok (CertHelpers.gc_cons (by decide +kernel) t29_ok CertHelpers.gc_nil))))))))))
def t2 : CertTree := (.branch false t8 [(1,t9),(2,t10),(3,t11),(4,t12),(5,t13),(6,t14),(7,t15),(8,t16),(9,t17),(10,t18)])
theorem t2_ok : checkTreeNode 12 85 2 [1,0,0,0,0,0,0,0,0,0,0] [] [] t2 = true :=
  CertHelpers.branch_ok (by decide +kernel) t8_ok
    (CertHelpers.gc_cons (by decide +kernel) t9_ok (CertHelpers.gc_cons (by decide +kernel) t10_ok (CertHelpers.gc_cons (by decide +kernel) t11_ok (CertHelpers.gc_cons (by decide +kernel) t12_ok (CertHelpers.gc_cons (by decide +kernel) t13_ok (CertHelpers.gc_cons (by decide +kernel) t14_ok (CertHelpers.gc_cons (by decide +kernel) t15_ok (CertHelpers.gc_cons (by decide +kernel) t16_ok (CertHelpers.gc_cons (by decide +kernel) t17_ok (CertHelpers.gc_cons (by decide +kernel) t18_ok CertHelpers.gc_nil))))))))))
end Pure12L85
