import CertHelpers
import Pure12L85C0
import Pure12L85C1
import Pure12L85C974
import Pure12L85C975
import Pure12L85C976

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000

namespace Pure12L85
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge
open LeapsInBounds.Golomb
def t0 : CertTree := (.branch true t1 [(0,t2),(1,t3),(2,t4),(3,t5),(4,t6),(5,t7)])
theorem t0_ok : checkTreeNode 12 85 1 [0,0,0,0,0,0,0,0,0,0,0] [] [] t0 = true :=
  CertHelpers.branch_ok (by decide +kernel) t1_ok
    (CertHelpers.gc_cons (by decide +kernel) t2_ok (CertHelpers.gc_cons (by decide +kernel) t3_ok (CertHelpers.gc_cons (by decide +kernel) t4_ok (CertHelpers.gc_cons (by decide +kernel) t5_ok (CertHelpers.gc_cons (by decide +kernel) t6_ok (CertHelpers.gc_cons (by decide +kernel) t7_ok CertHelpers.gc_nil))))))
end Pure12L85
