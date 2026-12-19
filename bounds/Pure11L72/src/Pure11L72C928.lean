import CertHelpers
import Pure11L72C0
import Pure11L72C1
import Pure11L72C2
import Pure11L72C3
import Pure11L72C4
import Pure11L72C5
import Pure11L72C6
import Pure11L72C7
import Pure11L72C8
import Pure11L72C9
import Pure11L72C10
import Pure11L72C11
import Pure11L72C12
import Pure11L72C13
import Pure11L72C18
import Pure11L72C19
import Pure11L72C20
import Pure11L72C21
import Pure11L72C22
import Pure11L72C23
import Pure11L72C29
import Pure11L72C30
import Pure11L72C31
import Pure11L72C32
import Pure11L72C33
import Pure11L72C34
import Pure11L72C35
import Pure11L72C36
import Pure11L72C37
import Pure11L72C42
import Pure11L72C43
import Pure11L72C44
import Pure11L72C45
import Pure11L72C46
import Pure11L72C47
import Pure11L72C176
import Pure11L72C925
import Pure11L72C926
import Pure11L72C927

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000

namespace Pure11L72
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge
open LeapsInBounds.Golomb
def t842 : CertTree := (.advance 8 10 t3797)
theorem t842_ok : checkTreeNode 11 72 5 [1,0,0,4,0,0,0,0,3,2] [] [] t842 = true :=
  CertHelpers.adv_ok (by decide +kernel) t3797_ok
def t120 : CertTree := (.branch false t782 [(1,t783),(2,t784),(3,t785),(4,t786),(5,t787),(6,t788),(7,t789)])
theorem t120_ok : checkTreeNode 11 72 4 [1,0,0,0,0,0,0,0,2,3] [] [] t120 = true :=
  CertHelpers.branch_ok (by decide +kernel) t782_ok
    (CertHelpers.gc_cons (by decide +kernel) t783_ok (CertHelpers.gc_cons (by decide +kernel) t784_ok (CertHelpers.gc_cons (by decide +kernel) t785_ok (CertHelpers.gc_cons (by decide +kernel) t786_ok (CertHelpers.gc_cons (by decide +kernel) t787_ok (CertHelpers.gc_cons (by decide +kernel) t788_ok (CertHelpers.gc_cons (by decide +kernel) t789_ok CertHelpers.gc_nil)))))))
def t56 : CertTree := (.branch false t374 [(0,t375),(1,t376),(2,t377),(3,t378),(5,t379),(6,t380),(7,t381),(8,t382)])
theorem t56_ok : checkTreeNode 11 72 3 [0,0,0,0,1,0,0,0,0,2] [] [] t56 = true :=
  CertHelpers.branch_ok (by decide +kernel) t374_ok
    (CertHelpers.gc_cons (by decide +kernel) t375_ok (CertHelpers.gc_cons (by decide +kernel) t376_ok (CertHelpers.gc_cons (by decide +kernel) t377_ok (CertHelpers.gc_cons (by decide +kernel) t378_ok (CertHelpers.gc_cons (by decide +kernel) t379_ok (CertHelpers.gc_cons (by decide +kernel) t380_ok (CertHelpers.gc_cons (by decide +kernel) t381_ok (CertHelpers.gc_cons (by decide +kernel) t382_ok CertHelpers.gc_nil))))))))
def t55 : CertTree := (.branch false t365 [(0,t366),(1,t367),(2,t368),(3,t369),(5,t370),(6,t371),(7,t372),(9,t373)])
theorem t55_ok : checkTreeNode 11 72 3 [0,0,0,0,1,0,0,0,2,0] [] [] t55 = true :=
  CertHelpers.branch_ok (by decide +kernel) t365_ok
    (CertHelpers.gc_cons (by decide +kernel) t366_ok (CertHelpers.gc_cons (by decide +kernel) t367_ok (CertHelpers.gc_cons (by decide +kernel) t368_ok (CertHelpers.gc_cons (by decide +kernel) t369_ok (CertHelpers.gc_cons (by decide +kernel) t370_ok (CertHelpers.gc_cons (by decide +kernel) t371_ok (CertHelpers.gc_cons (by decide +kernel) t372_ok (CertHelpers.gc_cons (by decide +kernel) t373_ok CertHelpers.gc_nil))))))))
def t49 : CertTree := (.branch false t329 [(0,t330),(2,t331),(3,t332),(5,t333),(6,t334),(7,t335),(8,t336),(9,t337)])
theorem t49_ok : checkTreeNode 11 72 3 [0,2,0,0,1,0,0,0,0,0] [] [] t49 = true :=
  CertHelpers.branch_ok (by decide +kernel) t329_ok
    (CertHelpers.gc_cons (by decide +kernel) t330_ok (CertHelpers.gc_cons (by decide +kernel) t331_ok (CertHelpers.gc_cons (by decide +kernel) t332_ok (CertHelpers.gc_cons (by decide +kernel) t333_ok (CertHelpers.gc_cons (by decide +kernel) t334_ok (CertHelpers.gc_cons (by decide +kernel) t335_ok (CertHelpers.gc_cons (by decide +kernel) t336_ok (CertHelpers.gc_cons (by decide +kernel) t337_ok CertHelpers.gc_nil))))))))
def t48 : CertTree := (.branch false t320 [(1,t321),(2,t322),(3,t323),(5,t324),(6,t325),(7,t326),(8,t327),(9,t328)])
theorem t48_ok : checkTreeNode 11 72 3 [2,0,0,0,1,0,0,0,0,0] [] [] t48 = true :=
  CertHelpers.branch_ok (by decide +kernel) t320_ok
    (CertHelpers.gc_cons (by decide +kernel) t321_ok (CertHelpers.gc_cons (by decide +kernel) t322_ok (CertHelpers.gc_cons (by decide +kernel) t323_ok (CertHelpers.gc_cons (by decide +kernel) t324_ok (CertHelpers.gc_cons (by decide +kernel) t325_ok (CertHelpers.gc_cons (by decide +kernel) t326_ok (CertHelpers.gc_cons (by decide +kernel) t327_ok (CertHelpers.gc_cons (by decide +kernel) t328_ok CertHelpers.gc_nil))))))))
def t46 : CertTree := (.branch false t311 [(0,t312),(1,t313),(2,t314),(4,t315),(5,t316),(6,t317),(7,t318),(8,t319)])
theorem t46_ok : checkTreeNode 11 72 3 [0,0,0,1,0,0,0,0,0,2] [] [] t46 = true :=
  CertHelpers.branch_ok (by decide +kernel) t311_ok
    (CertHelpers.gc_cons (by decide +kernel) t312_ok (CertHelpers.gc_cons (by decide +kernel) t313_ok (CertHelpers.gc_cons (by decide +kernel) t314_ok (CertHelpers.gc_cons (by decide +kernel) t315_ok (CertHelpers.gc_cons (by decide +kernel) t316_ok (CertHelpers.gc_cons (by decide +kernel) t317_ok (CertHelpers.gc_cons (by decide +kernel) t318_ok (CertHelpers.gc_cons (by decide +kernel) t319_ok CertHelpers.gc_nil))))))))
def t45 : CertTree := (.branch false t302 [(0,t303),(1,t304),(2,t305),(4,t306),(5,t307),(6,t308),(7,t309),(9,t310)])
theorem t45_ok : checkTreeNode 11 72 3 [0,0,0,1,0,0,0,0,2,0] [] [] t45 = true :=
  CertHelpers.branch_ok (by decide +kernel) t302_ok
    (CertHelpers.gc_cons (by decide +kernel) t303_ok (CertHelpers.gc_cons (by decide +kernel) t304_ok (CertHelpers.gc_cons (by decide +kernel) t305_ok (CertHelpers.gc_cons (by decide +kernel) t306_ok (CertHelpers.gc_cons (by decide +kernel) t307_ok (CertHelpers.gc_cons (by decide +kernel) t308_ok (CertHelpers.gc_cons (by decide +kernel) t309_ok (CertHelpers.gc_cons (by decide +kernel) t310_ok CertHelpers.gc_nil))))))))
def t39 : CertTree := (.branch false t266 [(0,t267),(2,t268),(4,t269),(5,t270),(6,t271),(7,t272),(8,t273),(9,t274)])
theorem t39_ok : checkTreeNode 11 72 3 [0,2,0,1,0,0,0,0,0,0] [] [] t39 = true :=
  CertHelpers.branch_ok (by decide +kernel) t266_ok
    (CertHelpers.gc_cons (by decide +kernel) t267_ok (CertHelpers.gc_cons (by decide +kernel) t268_ok (CertHelpers.gc_cons (by decide +kernel) t269_ok (CertHelpers.gc_cons (by decide +kernel) t270_ok (CertHelpers.gc_cons (by decide +kernel) t271_ok (CertHelpers.gc_cons (by decide +kernel) t272_ok (CertHelpers.gc_cons (by decide +kernel) t273_ok (CertHelpers.gc_cons (by decide +kernel) t274_ok CertHelpers.gc_nil))))))))
def t38 : CertTree := (.branch false t257 [(1,t258),(2,t259),(4,t260),(5,t261),(6,t262),(7,t263),(8,t264),(9,t265)])
theorem t38_ok : checkTreeNode 11 72 3 [2,0,0,1,0,0,0,0,0,0] [] [] t38 = true :=
  CertHelpers.branch_ok (by decide +kernel) t257_ok
    (CertHelpers.gc_cons (by decide +kernel) t258_ok (CertHelpers.gc_cons (by decide +kernel) t259_ok (CertHelpers.gc_cons (by decide +kernel) t260_ok (CertHelpers.gc_cons (by decide +kernel) t261_ok (CertHelpers.gc_cons (by decide +kernel) t262_ok (CertHelpers.gc_cons (by decide +kernel) t263_ok (CertHelpers.gc_cons (by decide +kernel) t264_ok (CertHelpers.gc_cons (by decide +kernel) t265_ok CertHelpers.gc_nil))))))))
def t36 : CertTree := (.branch false t248 [(0,t249),(1,t250),(3,t251),(4,t252),(5,t253),(6,t254),(7,t255),(8,t256)])
theorem t36_ok : checkTreeNode 11 72 3 [0,0,1,0,0,0,0,0,0,2] [] [] t36 = true :=
  CertHelpers.branch_ok (by decide +kernel) t248_ok
    (CertHelpers.gc_cons (by decide +kernel) t249_ok (CertHelpers.gc_cons (by decide +kernel) t250_ok (CertHelpers.gc_cons (by decide +kernel) t251_ok (CertHelpers.gc_cons (by decide +kernel) t252_ok (CertHelpers.gc_cons (by decide +kernel) t253_ok (CertHelpers.gc_cons (by decide +kernel) t254_ok (CertHelpers.gc_cons (by decide +kernel) t255_ok (CertHelpers.gc_cons (by decide +kernel) t256_ok CertHelpers.gc_nil))))))))
def t35 : CertTree := (.branch false t239 [(0,t240),(1,t241),(3,t242),(4,t243),(5,t244),(6,t245),(7,t246),(9,t247)])
theorem t35_ok : checkTreeNode 11 72 3 [0,0,1,0,0,0,0,0,2,0] [] [] t35 = true :=
  CertHelpers.branch_ok (by decide +kernel) t239_ok
    (CertHelpers.gc_cons (by decide +kernel) t240_ok (CertHelpers.gc_cons (by decide +kernel) t241_ok (CertHelpers.gc_cons (by decide +kernel) t242_ok (CertHelpers.gc_cons (by decide +kernel) t243_ok (CertHelpers.gc_cons (by decide +kernel) t244_ok (CertHelpers.gc_cons (by decide +kernel) t245_ok (CertHelpers.gc_cons (by decide +kernel) t246_ok (CertHelpers.gc_cons (by decide +kernel) t247_ok CertHelpers.gc_nil))))))))
def t26 : CertTree := (.branch false t185 [(0,t186),(2,t187),(3,t188),(4,t189),(5,t190),(6,t191),(7,t192),(8,t193)])
theorem t26_ok : checkTreeNode 11 72 3 [0,1,0,0,0,0,0,0,0,2] [] [] t26 = true :=
  CertHelpers.branch_ok (by decide +kernel) t185_ok
    (CertHelpers.gc_cons (by decide +kernel) t186_ok (CertHelpers.gc_cons (by decide +kernel) t187_ok (CertHelpers.gc_cons (by decide +kernel) t188_ok (CertHelpers.gc_cons (by decide +kernel) t189_ok (CertHelpers.gc_cons (by decide +kernel) t190_ok (CertHelpers.gc_cons (by decide +kernel) t191_ok (CertHelpers.gc_cons (by decide +kernel) t192_ok (CertHelpers.gc_cons (by decide +kernel) t193_ok CertHelpers.gc_nil))))))))
def t25 : CertTree := (.branch false t176 [(0,t177),(2,t178),(3,t179),(4,t180),(5,t181),(6,t182),(7,t183),(9,t184)])
theorem t25_ok : checkTreeNode 11 72 3 [0,1,0,0,0,0,0,0,2,0] [] [] t25 = true :=
  CertHelpers.branch_ok (by decide +kernel) t176_ok
    (CertHelpers.gc_cons (by decide +kernel) t177_ok (CertHelpers.gc_cons (by decide +kernel) t178_ok (CertHelpers.gc_cons (by decide +kernel) t179_ok (CertHelpers.gc_cons (by decide +kernel) t180_ok (CertHelpers.gc_cons (by decide +kernel) t181_ok (CertHelpers.gc_cons (by decide +kernel) t182_ok (CertHelpers.gc_cons (by decide +kernel) t183_ok (CertHelpers.gc_cons (by decide +kernel) t184_ok CertHelpers.gc_nil))))))))
def t24 : CertTree := (.branch false t167 [(0,t168),(2,t169),(3,t170),(4,t171),(5,t172),(6,t173),(8,t174),(9,t175)])
theorem t24_ok : checkTreeNode 11 72 3 [0,1,0,0,0,0,0,2,0,0] [] [] t24 = true :=
  CertHelpers.branch_ok (by decide +kernel) t167_ok
    (CertHelpers.gc_cons (by decide +kernel) t168_ok (CertHelpers.gc_cons (by decide +kernel) t169_ok (CertHelpers.gc_cons (by decide +kernel) t170_ok (CertHelpers.gc_cons (by decide +kernel) t171_ok (CertHelpers.gc_cons (by decide +kernel) t172_ok (CertHelpers.gc_cons (by decide +kernel) t173_ok (CertHelpers.gc_cons (by decide +kernel) t174_ok (CertHelpers.gc_cons (by decide +kernel) t175_ok CertHelpers.gc_nil))))))))
def t23 : CertTree := (.branch false t158 [(0,t159),(2,t160),(3,t161),(4,t162),(5,t163),(7,t164),(8,t165),(9,t166)])
theorem t23_ok : checkTreeNode 11 72 3 [0,1,0,0,0,0,2,0,0,0] [] [] t23 = true :=
  CertHelpers.branch_ok (by decide +kernel) t158_ok
    (CertHelpers.gc_cons (by decide +kernel) t159_ok (CertHelpers.gc_cons (by decide +kernel) t160_ok (CertHelpers.gc_cons (by decide +kernel) t161_ok (CertHelpers.gc_cons (by decide +kernel) t162_ok (CertHelpers.gc_cons (by decide +kernel) t163_ok (CertHelpers.gc_cons (by decide +kernel) t164_ok (CertHelpers.gc_cons (by decide +kernel) t165_ok (CertHelpers.gc_cons (by decide +kernel) t166_ok CertHelpers.gc_nil))))))))
def t22 : CertTree := (.branch false t149 [(0,t150),(2,t151),(3,t152),(4,t153),(6,t154),(7,t155),(8,t156),(9,t157)])
theorem t22_ok : checkTreeNode 11 72 3 [0,1,0,0,0,2,0,0,0,0] [] [] t22 = true :=
  CertHelpers.branch_ok (by decide +kernel) t149_ok
    (CertHelpers.gc_cons (by decide +kernel) t150_ok (CertHelpers.gc_cons (by decide +kernel) t151_ok (CertHelpers.gc_cons (by decide +kernel) t152_ok (CertHelpers.gc_cons (by decide +kernel) t153_ok (CertHelpers.gc_cons (by decide +kernel) t154_ok (CertHelpers.gc_cons (by decide +kernel) t155_ok (CertHelpers.gc_cons (by decide +kernel) t156_ok (CertHelpers.gc_cons (by decide +kernel) t157_ok CertHelpers.gc_nil))))))))
def t21 : CertTree := (.branch false t140 [(0,t141),(2,t142),(3,t143),(5,t144),(6,t145),(7,t146),(8,t147),(9,t148)])
theorem t21_ok : checkTreeNode 11 72 3 [0,1,0,0,2,0,0,0,0,0] [] [] t21 = true :=
  CertHelpers.branch_ok (by decide +kernel) t140_ok
    (CertHelpers.gc_cons (by decide +kernel) t141_ok (CertHelpers.gc_cons (by decide +kernel) t142_ok (CertHelpers.gc_cons (by decide +kernel) t143_ok (CertHelpers.gc_cons (by decide +kernel) t144_ok (CertHelpers.gc_cons (by decide +kernel) t145_ok (CertHelpers.gc_cons (by decide +kernel) t146_ok (CertHelpers.gc_cons (by decide +kernel) t147_ok (CertHelpers.gc_cons (by decide +kernel) t148_ok CertHelpers.gc_nil))))))))
def t20 : CertTree := (.branch false t131 [(0,t132),(2,t133),(4,t134),(5,t135),(6,t136),(7,t137),(8,t138),(9,t139)])
theorem t20_ok : checkTreeNode 11 72 3 [0,1,0,2,0,0,0,0,0,0] [] [] t20 = true :=
  CertHelpers.branch_ok (by decide +kernel) t131_ok
    (CertHelpers.gc_cons (by decide +kernel) t132_ok (CertHelpers.gc_cons (by decide +kernel) t133_ok (CertHelpers.gc_cons (by decide +kernel) t134_ok (CertHelpers.gc_cons (by decide +kernel) t135_ok (CertHelpers.gc_cons (by decide +kernel) t136_ok (CertHelpers.gc_cons (by decide +kernel) t137_ok (CertHelpers.gc_cons (by decide +kernel) t138_ok (CertHelpers.gc_cons (by decide +kernel) t139_ok CertHelpers.gc_nil))))))))
def t18 : CertTree := (.advance 0 2 t130)
theorem t18_ok : checkTreeNode 11 72 3 [2,1,0,0,0,0,0,0,0,0] [] [] t18 = true :=
  CertHelpers.adv_ok (by decide +kernel) t130_ok
def t14 : CertTree := (.branch false t103 [(1,t104),(2,t105),(3,t106),(4,t107),(5,t108),(6,t109),(8,t110),(9,t111)])
theorem t14_ok : checkTreeNode 11 72 3 [1,0,0,0,0,0,0,2,0,0] [] [] t14 = true :=
  CertHelpers.branch_ok (by decide +kernel) t103_ok
    (CertHelpers.gc_cons (by decide +kernel) t104_ok (CertHelpers.gc_cons (by decide +kernel) t105_ok (CertHelpers.gc_cons (by decide +kernel) t106_ok (CertHelpers.gc_cons (by decide +kernel) t107_ok (CertHelpers.gc_cons (by decide +kernel) t108_ok (CertHelpers.gc_cons (by decide +kernel) t109_ok (CertHelpers.gc_cons (by decide +kernel) t110_ok (CertHelpers.gc_cons (by decide +kernel) t111_ok CertHelpers.gc_nil))))))))
def t13 : CertTree := (.branch false t94 [(1,t95),(2,t96),(3,t97),(4,t98),(5,t99),(7,t100),(8,t101),(9,t102)])
theorem t13_ok : checkTreeNode 11 72 3 [1,0,0,0,0,0,2,0,0,0] [] [] t13 = true :=
  CertHelpers.branch_ok (by decide +kernel) t94_ok
    (CertHelpers.gc_cons (by decide +kernel) t95_ok (CertHelpers.gc_cons (by decide +kernel) t96_ok (CertHelpers.gc_cons (by decide +kernel) t97_ok (CertHelpers.gc_cons (by decide +kernel) t98_ok (CertHelpers.gc_cons (by decide +kernel) t99_ok (CertHelpers.gc_cons (by decide +kernel) t100_ok (CertHelpers.gc_cons (by decide +kernel) t101_ok (CertHelpers.gc_cons (by decide +kernel) t102_ok CertHelpers.gc_nil))))))))
def t12 : CertTree := (.branch false t85 [(1,t86),(2,t87),(3,t88),(4,t89),(6,t90),(7,t91),(8,t92),(9,t93)])
theorem t12_ok : checkTreeNode 11 72 3 [1,0,0,0,0,2,0,0,0,0] [] [] t12 = true :=
  CertHelpers.branch_ok (by decide +kernel) t85_ok
    (CertHelpers.gc_cons (by decide +kernel) t86_ok (CertHelpers.gc_cons (by decide +kernel) t87_ok (CertHelpers.gc_cons (by decide +kernel) t88_ok (CertHelpers.gc_cons (by decide +kernel) t89_ok (CertHelpers.gc_cons (by decide +kernel) t90_ok (CertHelpers.gc_cons (by decide +kernel) t91_ok (CertHelpers.gc_cons (by decide +kernel) t92_ok (CertHelpers.gc_cons (by decide +kernel) t93_ok CertHelpers.gc_nil))))))))
def t11 : CertTree := (.branch false t76 [(1,t77),(2,t78),(3,t79),(5,t80),(6,t81),(7,t82),(8,t83),(9,t84)])
theorem t11_ok : checkTreeNode 11 72 3 [1,0,0,0,2,0,0,0,0,0] [] [] t11 = true :=
  CertHelpers.branch_ok (by decide +kernel) t76_ok
    (CertHelpers.gc_cons (by decide +kernel) t77_ok (CertHelpers.gc_cons (by decide +kernel) t78_ok (CertHelpers.gc_cons (by decide +kernel) t79_ok (CertHelpers.gc_cons (by decide +kernel) t80_ok (CertHelpers.gc_cons (by decide +kernel) t81_ok (CertHelpers.gc_cons (by decide +kernel) t82_ok (CertHelpers.gc_cons (by decide +kernel) t83_ok (CertHelpers.gc_cons (by decide +kernel) t84_ok CertHelpers.gc_nil))))))))
def t10 : CertTree := (.branch false t67 [(1,t68),(2,t69),(4,t70),(5,t71),(6,t72),(7,t73),(8,t74),(9,t75)])
theorem t10_ok : checkTreeNode 11 72 3 [1,0,0,2,0,0,0,0,0,0] [] [] t10 = true :=
  CertHelpers.branch_ok (by decide +kernel) t67_ok
    (CertHelpers.gc_cons (by decide +kernel) t68_ok (CertHelpers.gc_cons (by decide +kernel) t69_ok (CertHelpers.gc_cons (by decide +kernel) t70_ok (CertHelpers.gc_cons (by decide +kernel) t71_ok (CertHelpers.gc_cons (by decide +kernel) t72_ok (CertHelpers.gc_cons (by decide +kernel) t73_ok (CertHelpers.gc_cons (by decide +kernel) t74_ok (CertHelpers.gc_cons (by decide +kernel) t75_ok CertHelpers.gc_nil))))))))
def t8 : CertTree := (.advance 0 2 t57)
theorem t8_ok : checkTreeNode 11 72 3 [1,2,0,0,0,0,0,0,0,0] [] [] t8 = true :=
  CertHelpers.adv_ok (by decide +kernel) t57_ok
end Pure11L72
