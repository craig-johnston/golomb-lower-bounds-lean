import CertHelpers
import Pure11L72C0
import Pure11L72C4
import Pure11L72C927
import Pure11L72C929

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000

namespace Pure11L72
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge
open LeapsInBounds.Golomb
def t16 : CertTree := (.branch false t121 [(1,t122),(2,t123),(3,t124),(4,t125),(5,t126),(6,t127),(7,t128),(8,t129)])
theorem t16_ok : checkTreeNode 11 72 3 [1,0,0,0,0,0,0,0,0,2] [] [] t16 = true :=
  CertHelpers.branch_ok (by decide +kernel) t121_ok
    (CertHelpers.gc_cons (by decide +kernel) t122_ok (CertHelpers.gc_cons (by decide +kernel) t123_ok (CertHelpers.gc_cons (by decide +kernel) t124_ok (CertHelpers.gc_cons (by decide +kernel) t125_ok (CertHelpers.gc_cons (by decide +kernel) t126_ok (CertHelpers.gc_cons (by decide +kernel) t127_ok (CertHelpers.gc_cons (by decide +kernel) t128_ok (CertHelpers.gc_cons (by decide +kernel) t129_ok CertHelpers.gc_nil))))))))
end Pure11L72
