import CertHelpers
import Pure11L72C0
import Pure11L72C1
import Pure11L72C929
import Pure11L72C931

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000

namespace Pure11L72
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge
open LeapsInBounds.Golomb
def t0 : CertTree := (.branch true t1 [(0,t2),(1,t3),(2,t4),(3,t5),(4,t6)])
theorem t0_ok : checkTreeNode 11 72 1 [0,0,0,0,0,0,0,0,0,0] [] [] t0 = true :=
  CertHelpers.branch_ok (by decide +kernel) t1_ok
    (CertHelpers.gc_cons (by decide +kernel) t2_ok (CertHelpers.gc_cons (by decide +kernel) t3_ok (CertHelpers.gc_cons (by decide +kernel) t4_ok (CertHelpers.gc_cons (by decide +kernel) t5_ok (CertHelpers.gc_cons (by decide +kernel) t6_ok CertHelpers.gc_nil)))))
end Pure11L72
