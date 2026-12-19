import CertHelpers
import Pure12L85C0
import Pure12L85C2
import Pure12L85C3
import Pure12L85C6
import Pure12L85C7
import Pure12L85C8
import Pure12L85C9
import Pure12L85C10
import Pure12L85C11
import Pure12L85C12
import Pure12L85C13
import Pure12L85C14
import Pure12L85C15
import Pure12L85C16
import Pure12L85C17
import Pure12L85C20
import Pure12L85C24
import Pure12L85C970
import Pure12L85C971
import Pure12L85C972
import Pure12L85C973
import Pure12L85C974

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000

namespace Pure12L85
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge
open LeapsInBounds.Golomb
def t29 : CertTree := (.branch false t231 [(0,t232),(2,t233),(3,t234),(4,t235),(5,t236),(6,t237),(7,t238),(8,t239),(9,t240)])
theorem t29_ok : checkTreeNode 12 85 3 [0,1,0,0,0,0,0,0,0,0,2] [] [] t29 = true :=
  CertHelpers.branch_ok (by decide +kernel) t231_ok
    (CertHelpers.gc_cons (by decide +kernel) t232_ok (CertHelpers.gc_cons (by decide +kernel) t233_ok (CertHelpers.gc_cons (by decide +kernel) t234_ok (CertHelpers.gc_cons (by decide +kernel) t235_ok (CertHelpers.gc_cons (by decide +kernel) t236_ok (CertHelpers.gc_cons (by decide +kernel) t237_ok (CertHelpers.gc_cons (by decide +kernel) t238_ok (CertHelpers.gc_cons (by decide +kernel) t239_ok (CertHelpers.gc_cons (by decide +kernel) t240_ok CertHelpers.gc_nil)))))))))
def t28 : CertTree := (.branch false t221 [(0,t222),(2,t223),(3,t224),(4,t225),(5,t226),(6,t227),(7,t228),(8,t229),(10,t230)])
theorem t28_ok : checkTreeNode 12 85 3 [0,1,0,0,0,0,0,0,0,2,0] [] [] t28 = true :=
  CertHelpers.branch_ok (by decide +kernel) t221_ok
    (CertHelpers.gc_cons (by decide +kernel) t222_ok (CertHelpers.gc_cons (by decide +kernel) t223_ok (CertHelpers.gc_cons (by decide +kernel) t224_ok (CertHelpers.gc_cons (by decide +kernel) t225_ok (CertHelpers.gc_cons (by decide +kernel) t226_ok (CertHelpers.gc_cons (by decide +kernel) t227_ok (CertHelpers.gc_cons (by decide +kernel) t228_ok (CertHelpers.gc_cons (by decide +kernel) t229_ok (CertHelpers.gc_cons (by decide +kernel) t230_ok CertHelpers.gc_nil)))))))))
def t18 : CertTree := (.branch false t150 [(1,t151),(2,t152),(3,t153),(4,t154),(5,t155),(6,t156),(7,t157),(8,t158),(9,t159)])
theorem t18_ok : checkTreeNode 12 85 3 [1,0,0,0,0,0,0,0,0,0,2] [] [] t18 = true :=
  CertHelpers.branch_ok (by decide +kernel) t150_ok
    (CertHelpers.gc_cons (by decide +kernel) t151_ok (CertHelpers.gc_cons (by decide +kernel) t152_ok (CertHelpers.gc_cons (by decide +kernel) t153_ok (CertHelpers.gc_cons (by decide +kernel) t154_ok (CertHelpers.gc_cons (by decide +kernel) t155_ok (CertHelpers.gc_cons (by decide +kernel) t156_ok (CertHelpers.gc_cons (by decide +kernel) t157_ok (CertHelpers.gc_cons (by decide +kernel) t158_ok (CertHelpers.gc_cons (by decide +kernel) t159_ok CertHelpers.gc_nil)))))))))
def t17 : CertTree := (.branch false t140 [(1,t141),(2,t142),(3,t143),(4,t144),(5,t145),(6,t146),(7,t147),(8,t148),(10,t149)])
theorem t17_ok : checkTreeNode 12 85 3 [1,0,0,0,0,0,0,0,0,2,0] [] [] t17 = true :=
  CertHelpers.branch_ok (by decide +kernel) t140_ok
    (CertHelpers.gc_cons (by decide +kernel) t141_ok (CertHelpers.gc_cons (by decide +kernel) t142_ok (CertHelpers.gc_cons (by decide +kernel) t143_ok (CertHelpers.gc_cons (by decide +kernel) t144_ok (CertHelpers.gc_cons (by decide +kernel) t145_ok (CertHelpers.gc_cons (by decide +kernel) t146_ok (CertHelpers.gc_cons (by decide +kernel) t147_ok (CertHelpers.gc_cons (by decide +kernel) t148_ok (CertHelpers.gc_cons (by decide +kernel) t149_ok CertHelpers.gc_nil)))))))))
def t15 : CertTree := (.branch false t120 [(1,t121),(2,t122),(3,t123),(4,t124),(5,t125),(6,t126),(8,t127),(9,t128),(10,t129)])
theorem t15_ok : checkTreeNode 12 85 3 [1,0,0,0,0,0,0,2,0,0,0] [] [] t15 = true :=
  CertHelpers.branch_ok (by decide +kernel) t120_ok
    (CertHelpers.gc_cons (by decide +kernel) t121_ok (CertHelpers.gc_cons (by decide +kernel) t122_ok (CertHelpers.gc_cons (by decide +kernel) t123_ok (CertHelpers.gc_cons (by decide +kernel) t124_ok (CertHelpers.gc_cons (by decide +kernel) t125_ok (CertHelpers.gc_cons (by decide +kernel) t126_ok (CertHelpers.gc_cons (by decide +kernel) t127_ok (CertHelpers.gc_cons (by decide +kernel) t128_ok (CertHelpers.gc_cons (by decide +kernel) t129_ok CertHelpers.gc_nil)))))))))
def t14 : CertTree := (.branch false t110 [(1,t111),(2,t112),(3,t113),(4,t114),(5,t115),(7,t116),(8,t117),(9,t118),(10,t119)])
theorem t14_ok : checkTreeNode 12 85 3 [1,0,0,0,0,0,2,0,0,0,0] [] [] t14 = true :=
  CertHelpers.branch_ok (by decide +kernel) t110_ok
    (CertHelpers.gc_cons (by decide +kernel) t111_ok (CertHelpers.gc_cons (by decide +kernel) t112_ok (CertHelpers.gc_cons (by decide +kernel) t113_ok (CertHelpers.gc_cons (by decide +kernel) t114_ok (CertHelpers.gc_cons (by decide +kernel) t115_ok (CertHelpers.gc_cons (by decide +kernel) t116_ok (CertHelpers.gc_cons (by decide +kernel) t117_ok (CertHelpers.gc_cons (by decide +kernel) t118_ok (CertHelpers.gc_cons (by decide +kernel) t119_ok CertHelpers.gc_nil)))))))))
def t13 : CertTree := (.branch false t100 [(1,t101),(2,t102),(3,t103),(4,t104),(6,t105),(7,t106),(8,t107),(9,t108),(10,t109)])
theorem t13_ok : checkTreeNode 12 85 3 [1,0,0,0,0,2,0,0,0,0,0] [] [] t13 = true :=
  CertHelpers.branch_ok (by decide +kernel) t100_ok
    (CertHelpers.gc_cons (by decide +kernel) t101_ok (CertHelpers.gc_cons (by decide +kernel) t102_ok (CertHelpers.gc_cons (by decide +kernel) t103_ok (CertHelpers.gc_cons (by decide +kernel) t104_ok (CertHelpers.gc_cons (by decide +kernel) t105_ok (CertHelpers.gc_cons (by decide +kernel) t106_ok (CertHelpers.gc_cons (by decide +kernel) t107_ok (CertHelpers.gc_cons (by decide +kernel) t108_ok (CertHelpers.gc_cons (by decide +kernel) t109_ok CertHelpers.gc_nil)))))))))
def t12 : CertTree := (.branch false t90 [(1,t91),(2,t92),(3,t93),(5,t94),(6,t95),(7,t96),(8,t97),(9,t98),(10,t99)])
theorem t12_ok : checkTreeNode 12 85 3 [1,0,0,0,2,0,0,0,0,0,0] [] [] t12 = true :=
  CertHelpers.branch_ok (by decide +kernel) t90_ok
    (CertHelpers.gc_cons (by decide +kernel) t91_ok (CertHelpers.gc_cons (by decide +kernel) t92_ok (CertHelpers.gc_cons (by decide +kernel) t93_ok (CertHelpers.gc_cons (by decide +kernel) t94_ok (CertHelpers.gc_cons (by decide +kernel) t95_ok (CertHelpers.gc_cons (by decide +kernel) t96_ok (CertHelpers.gc_cons (by decide +kernel) t97_ok (CertHelpers.gc_cons (by decide +kernel) t98_ok (CertHelpers.gc_cons (by decide +kernel) t99_ok CertHelpers.gc_nil)))))))))
def t11 : CertTree := (.branch false t80 [(1,t81),(2,t82),(4,t83),(5,t84),(6,t85),(7,t86),(8,t87),(9,t88),(10,t89)])
theorem t11_ok : checkTreeNode 12 85 3 [1,0,0,2,0,0,0,0,0,0,0] [] [] t11 = true :=
  CertHelpers.branch_ok (by decide +kernel) t80_ok
    (CertHelpers.gc_cons (by decide +kernel) t81_ok (CertHelpers.gc_cons (by decide +kernel) t82_ok (CertHelpers.gc_cons (by decide +kernel) t83_ok (CertHelpers.gc_cons (by decide +kernel) t84_ok (CertHelpers.gc_cons (by decide +kernel) t85_ok (CertHelpers.gc_cons (by decide +kernel) t86_ok (CertHelpers.gc_cons (by decide +kernel) t87_ok (CertHelpers.gc_cons (by decide +kernel) t88_ok (CertHelpers.gc_cons (by decide +kernel) t89_ok CertHelpers.gc_nil)))))))))
def t6 : CertTree := (.branch false t52 [(0,t53),(1,t54),(2,t55),(3,t56),(5,t57),(6,t58),(7,t59),(8,t60),(9,t61),(10,t62)])
theorem t6_ok : checkTreeNode 12 85 2 [0,0,0,0,1,0,0,0,0,0,0] [] [] t6 = true :=
  CertHelpers.branch_ok (by decide +kernel) t52_ok
    (CertHelpers.gc_cons (by decide +kernel) t53_ok (CertHelpers.gc_cons (by decide +kernel) t54_ok (CertHelpers.gc_cons (by decide +kernel) t55_ok (CertHelpers.gc_cons (by decide +kernel) t56_ok (CertHelpers.gc_cons (by decide +kernel) t57_ok (CertHelpers.gc_cons (by decide +kernel) t58_ok (CertHelpers.gc_cons (by decide +kernel) t59_ok (CertHelpers.gc_cons (by decide +kernel) t60_ok (CertHelpers.gc_cons (by decide +kernel) t61_ok (CertHelpers.gc_cons (by decide +kernel) t62_ok CertHelpers.gc_nil))))))))))
end Pure12L85
