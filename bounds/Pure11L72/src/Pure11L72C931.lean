import CertHelpers
import Pure11L72C0
import Pure11L72C1
import Pure11L72C927
import Pure11L72C928
import Pure11L72C929
import Pure11L72C930

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000

namespace Pure11L72
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge
open LeapsInBounds.Golomb
def t2 : CertTree := (.branch false t7 [(1,t8),(2,t9),(3,t10),(4,t11),(5,t12),(6,t13),(7,t14),(8,t15),(9,t16)])
theorem t2_ok : checkTreeNode 11 72 2 [1,0,0,0,0,0,0,0,0,0] [] [] t2 = true :=
  CertHelpers.branch_ok (by decide +kernel) t7_ok
    (CertHelpers.gc_cons (by decide +kernel) t8_ok (CertHelpers.gc_cons (by decide +kernel) t9_ok (CertHelpers.gc_cons (by decide +kernel) t10_ok (CertHelpers.gc_cons (by decide +kernel) t11_ok (CertHelpers.gc_cons (by decide +kernel) t12_ok (CertHelpers.gc_cons (by decide +kernel) t13_ok (CertHelpers.gc_cons (by decide +kernel) t14_ok (CertHelpers.gc_cons (by decide +kernel) t15_ok (CertHelpers.gc_cons (by decide +kernel) t16_ok CertHelpers.gc_nil)))))))))
end Pure11L72
