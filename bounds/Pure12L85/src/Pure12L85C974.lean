import CertHelpers
import Pure12L85C0
import Pure12L85C1
import Pure12L85C2
import Pure12L85C3
import Pure12L85C32
import Pure12L85C33
import Pure12L85C49
import Pure12L85C50
import Pure12L85C51
import Pure12L85C53
import Pure12L85C54
import Pure12L85C55
import Pure12L85C56
import Pure12L85C61
import Pure12L85C62
import Pure12L85C63
import Pure12L85C64
import Pure12L85C65
import Pure12L85C66
import Pure12L85C67
import Pure12L85C68
import Pure12L85C69
import Pure12L85C70
import Pure12L85C74
import Pure12L85C75
import Pure12L85C76
import Pure12L85C77
import Pure12L85C89
import Pure12L85C90
import Pure12L85C970
import Pure12L85C971
import Pure12L85C972
import Pure12L85C973

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000

namespace Pure12L85
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge
open LeapsInBounds.Golomb
def t232 : CertTree := (.advance 0 2 t1042)
theorem t232_ok : checkTreeNode 12 85 4 [3,1,0,0,0,0,0,0,0,0,2] [] [] t232 = true :=
  CertHelpers.adv_ok (by decide +kernel) t1042_ok
def t222 : CertTree := (.advance 0 2 t1014)
theorem t222_ok : checkTreeNode 12 85 4 [3,1,0,0,0,0,0,0,0,2,0] [] [] t222 = true :=
  CertHelpers.adv_ok (by decide +kernel) t1014_ok
def t159 : CertTree := (.branch false t920 [(1,t921),(2,t922),(3,t923),(4,t924),(5,t925),(6,t926),(7,t927),(8,t928)])
theorem t159_ok : checkTreeNode 12 85 4 [1,0,0,0,0,0,0,0,0,3,2] [] [] t159 = true :=
  CertHelpers.branch_ok (by decide +kernel) t920_ok
    (CertHelpers.gc_cons (by decide +kernel) t921_ok (CertHelpers.gc_cons (by decide +kernel) t922_ok (CertHelpers.gc_cons (by decide +kernel) t923_ok (CertHelpers.gc_cons (by decide +kernel) t924_ok (CertHelpers.gc_cons (by decide +kernel) t925_ok (CertHelpers.gc_cons (by decide +kernel) t926_ok (CertHelpers.gc_cons (by decide +kernel) t927_ok (CertHelpers.gc_cons (by decide +kernel) t928_ok CertHelpers.gc_nil))))))))
def t151 : CertTree := (.advance 0 2 t856)
theorem t151_ok : checkTreeNode 12 85 4 [1,3,0,0,0,0,0,0,0,0,2] [] [] t151 = true :=
  CertHelpers.adv_ok (by decide +kernel) t856_ok
def t149 : CertTree := (.branch false t847 [(1,t848),(2,t849),(3,t850),(4,t851),(5,t852),(6,t853),(7,t854),(8,t855)])
theorem t149_ok : checkTreeNode 12 85 4 [1,0,0,0,0,0,0,0,0,2,3] [] [] t149 = true :=
  CertHelpers.branch_ok (by decide +kernel) t847_ok
    (CertHelpers.gc_cons (by decide +kernel) t848_ok (CertHelpers.gc_cons (by decide +kernel) t849_ok (CertHelpers.gc_cons (by decide +kernel) t850_ok (CertHelpers.gc_cons (by decide +kernel) t851_ok (CertHelpers.gc_cons (by decide +kernel) t852_ok (CertHelpers.gc_cons (by decide +kernel) t853_ok (CertHelpers.gc_cons (by decide +kernel) t854_ok (CertHelpers.gc_cons (by decide +kernel) t855_ok CertHelpers.gc_nil))))))))
def t141 : CertTree := (.advance 0 2 t792)
theorem t141_ok : checkTreeNode 12 85 4 [1,3,0,0,0,0,0,0,0,2,0] [] [] t141 = true :=
  CertHelpers.adv_ok (by decide +kernel) t792_ok
def t129 : CertTree := (.branch false t728 [(1,t729),(2,t730),(3,t731),(4,t732),(5,t733),(6,t734),(8,t735),(9,t736)])
theorem t129_ok : checkTreeNode 12 85 4 [1,0,0,0,0,0,0,2,0,0,3] [] [] t129 = true :=
  CertHelpers.branch_ok (by decide +kernel) t728_ok
    (CertHelpers.gc_cons (by decide +kernel) t729_ok (CertHelpers.gc_cons (by decide +kernel) t730_ok (CertHelpers.gc_cons (by decide +kernel) t731_ok (CertHelpers.gc_cons (by decide +kernel) t732_ok (CertHelpers.gc_cons (by decide +kernel) t733_ok (CertHelpers.gc_cons (by decide +kernel) t734_ok (CertHelpers.gc_cons (by decide +kernel) t735_ok (CertHelpers.gc_cons (by decide +kernel) t736_ok CertHelpers.gc_nil))))))))
def t128 : CertTree := (.branch false t719 [(1,t720),(2,t721),(3,t722),(4,t723),(5,t724),(6,t725),(8,t726),(10,t727)])
theorem t128_ok : checkTreeNode 12 85 4 [1,0,0,0,0,0,0,2,0,3,0] [] [] t128 = true :=
  CertHelpers.branch_ok (by decide +kernel) t719_ok
    (CertHelpers.gc_cons (by decide +kernel) t720_ok (CertHelpers.gc_cons (by decide +kernel) t721_ok (CertHelpers.gc_cons (by decide +kernel) t722_ok (CertHelpers.gc_cons (by decide +kernel) t723_ok (CertHelpers.gc_cons (by decide +kernel) t724_ok (CertHelpers.gc_cons (by decide +kernel) t725_ok (CertHelpers.gc_cons (by decide +kernel) t726_ok (CertHelpers.gc_cons (by decide +kernel) t727_ok CertHelpers.gc_nil))))))))
def t119 : CertTree := (.branch false t673 [(1,t674),(2,t675),(3,t676),(4,t677),(5,t678),(7,t679),(8,t680),(9,t681)])
theorem t119_ok : checkTreeNode 12 85 4 [1,0,0,0,0,0,2,0,0,0,3] [] [] t119 = true :=
  CertHelpers.branch_ok (by decide +kernel) t673_ok
    (CertHelpers.gc_cons (by decide +kernel) t674_ok (CertHelpers.gc_cons (by decide +kernel) t675_ok (CertHelpers.gc_cons (by decide +kernel) t676_ok (CertHelpers.gc_cons (by decide +kernel) t677_ok (CertHelpers.gc_cons (by decide +kernel) t678_ok (CertHelpers.gc_cons (by decide +kernel) t679_ok (CertHelpers.gc_cons (by decide +kernel) t680_ok (CertHelpers.gc_cons (by decide +kernel) t681_ok CertHelpers.gc_nil))))))))
def t118 : CertTree := (.branch false t664 [(1,t665),(2,t666),(3,t667),(4,t668),(5,t669),(7,t670),(8,t671),(10,t672)])
theorem t118_ok : checkTreeNode 12 85 4 [1,0,0,0,0,0,2,0,0,3,0] [] [] t118 = true :=
  CertHelpers.branch_ok (by decide +kernel) t664_ok
    (CertHelpers.gc_cons (by decide +kernel) t665_ok (CertHelpers.gc_cons (by decide +kernel) t666_ok (CertHelpers.gc_cons (by decide +kernel) t667_ok (CertHelpers.gc_cons (by decide +kernel) t668_ok (CertHelpers.gc_cons (by decide +kernel) t669_ok (CertHelpers.gc_cons (by decide +kernel) t670_ok (CertHelpers.gc_cons (by decide +kernel) t671_ok (CertHelpers.gc_cons (by decide +kernel) t672_ok CertHelpers.gc_nil))))))))
def t109 : CertTree := (.branch false t609 [(1,t610),(2,t611),(3,t612),(4,t613),(6,t614),(7,t615),(8,t616),(9,t617)])
theorem t109_ok : checkTreeNode 12 85 4 [1,0,0,0,0,2,0,0,0,0,3] [] [] t109 = true :=
  CertHelpers.branch_ok (by decide +kernel) t609_ok
    (CertHelpers.gc_cons (by decide +kernel) t610_ok (CertHelpers.gc_cons (by decide +kernel) t611_ok (CertHelpers.gc_cons (by decide +kernel) t612_ok (CertHelpers.gc_cons (by decide +kernel) t613_ok (CertHelpers.gc_cons (by decide +kernel) t614_ok (CertHelpers.gc_cons (by decide +kernel) t615_ok (CertHelpers.gc_cons (by decide +kernel) t616_ok (CertHelpers.gc_cons (by decide +kernel) t617_ok CertHelpers.gc_nil))))))))
def t108 : CertTree := (.branch false t600 [(1,t601),(2,t602),(3,t603),(4,t604),(6,t605),(7,t606),(8,t607),(10,t608)])
theorem t108_ok : checkTreeNode 12 85 4 [1,0,0,0,0,2,0,0,0,3,0] [] [] t108 = true :=
  CertHelpers.branch_ok (by decide +kernel) t600_ok
    (CertHelpers.gc_cons (by decide +kernel) t601_ok (CertHelpers.gc_cons (by decide +kernel) t602_ok (CertHelpers.gc_cons (by decide +kernel) t603_ok (CertHelpers.gc_cons (by decide +kernel) t604_ok (CertHelpers.gc_cons (by decide +kernel) t605_ok (CertHelpers.gc_cons (by decide +kernel) t606_ok (CertHelpers.gc_cons (by decide +kernel) t607_ok (CertHelpers.gc_cons (by decide +kernel) t608_ok CertHelpers.gc_nil))))))))
def t99 : CertTree := (.branch false t545 [(1,t546),(2,t547),(3,t548),(5,t549),(6,t550),(7,t551),(8,t552),(9,t553)])
theorem t99_ok : checkTreeNode 12 85 4 [1,0,0,0,2,0,0,0,0,0,3] [] [] t99 = true :=
  CertHelpers.branch_ok (by decide +kernel) t545_ok
    (CertHelpers.gc_cons (by decide +kernel) t546_ok (CertHelpers.gc_cons (by decide +kernel) t547_ok (CertHelpers.gc_cons (by decide +kernel) t548_ok (CertHelpers.gc_cons (by decide +kernel) t549_ok (CertHelpers.gc_cons (by decide +kernel) t550_ok (CertHelpers.gc_cons (by decide +kernel) t551_ok (CertHelpers.gc_cons (by decide +kernel) t552_ok (CertHelpers.gc_cons (by decide +kernel) t553_ok CertHelpers.gc_nil))))))))
def t98 : CertTree := (.branch false t536 [(1,t537),(2,t538),(3,t539),(5,t540),(6,t541),(7,t542),(8,t543),(10,t544)])
theorem t98_ok : checkTreeNode 12 85 4 [1,0,0,0,2,0,0,0,0,3,0] [] [] t98 = true :=
  CertHelpers.branch_ok (by decide +kernel) t536_ok
    (CertHelpers.gc_cons (by decide +kernel) t537_ok (CertHelpers.gc_cons (by decide +kernel) t538_ok (CertHelpers.gc_cons (by decide +kernel) t539_ok (CertHelpers.gc_cons (by decide +kernel) t540_ok (CertHelpers.gc_cons (by decide +kernel) t541_ok (CertHelpers.gc_cons (by decide +kernel) t542_ok (CertHelpers.gc_cons (by decide +kernel) t543_ok (CertHelpers.gc_cons (by decide +kernel) t544_ok CertHelpers.gc_nil))))))))
def t89 : CertTree := (.branch false t490 [(1,t491),(2,t492),(4,t493),(5,t494),(6,t495),(7,t496),(8,t497),(9,t498)])
theorem t89_ok : checkTreeNode 12 85 4 [1,0,0,2,0,0,0,0,0,0,3] [] [] t89 = true :=
  CertHelpers.branch_ok (by decide +kernel) t490_ok
    (CertHelpers.gc_cons (by decide +kernel) t491_ok (CertHelpers.gc_cons (by decide +kernel) t492_ok (CertHelpers.gc_cons (by decide +kernel) t493_ok (CertHelpers.gc_cons (by decide +kernel) t494_ok (CertHelpers.gc_cons (by decide +kernel) t495_ok (CertHelpers.gc_cons (by decide +kernel) t496_ok (CertHelpers.gc_cons (by decide +kernel) t497_ok (CertHelpers.gc_cons (by decide +kernel) t498_ok CertHelpers.gc_nil))))))))
def t88 : CertTree := (.branch false t481 [(1,t482),(2,t483),(4,t484),(5,t485),(6,t486),(7,t487),(8,t488),(10,t489)])
theorem t88_ok : checkTreeNode 12 85 4 [1,0,0,2,0,0,0,0,0,3,0] [] [] t88 = true :=
  CertHelpers.branch_ok (by decide +kernel) t481_ok
    (CertHelpers.gc_cons (by decide +kernel) t482_ok (CertHelpers.gc_cons (by decide +kernel) t483_ok (CertHelpers.gc_cons (by decide +kernel) t484_ok (CertHelpers.gc_cons (by decide +kernel) t485_ok (CertHelpers.gc_cons (by decide +kernel) t486_ok (CertHelpers.gc_cons (by decide +kernel) t487_ok (CertHelpers.gc_cons (by decide +kernel) t488_ok (CertHelpers.gc_cons (by decide +kernel) t489_ok CertHelpers.gc_nil))))))))
def t53 : CertTree := (.branch false t311 [(1,t312),(2,t313),(3,t314),(5,t315),(6,t316),(7,t317),(8,t318),(9,t319),(10,t320)])
theorem t53_ok : checkTreeNode 12 85 3 [2,0,0,0,1,0,0,0,0,0,0] [] [] t53 = true :=
  CertHelpers.branch_ok (by decide +kernel) t311_ok
    (CertHelpers.gc_cons (by decide +kernel) t312_ok (CertHelpers.gc_cons (by decide +kernel) t313_ok (CertHelpers.gc_cons (by decide +kernel) t314_ok (CertHelpers.gc_cons (by decide +kernel) t315_ok (CertHelpers.gc_cons (by decide +kernel) t316_ok (CertHelpers.gc_cons (by decide +kernel) t317_ok (CertHelpers.gc_cons (by decide +kernel) t318_ok (CertHelpers.gc_cons (by decide +kernel) t319_ok (CertHelpers.gc_cons (by decide +kernel) t320_ok CertHelpers.gc_nil)))))))))
def t20 : CertTree := (.advance 0 2 t160)
theorem t20_ok : checkTreeNode 12 85 3 [2,1,0,0,0,0,0,0,0,0,0] [] [] t20 = true :=
  CertHelpers.adv_ok (by decide +kernel) t160_ok
def t9 : CertTree := (.advance 0 2 t69)
theorem t9_ok : checkTreeNode 12 85 3 [1,2,0,0,0,0,0,0,0,0,0] [] [] t9 = true :=
  CertHelpers.adv_ok (by decide +kernel) t69_ok
def t7 : CertTree := (.branch true t63 [(0,t64),(1,t65),(2,t66),(3,t67),(4,t68)])
theorem t7_ok : checkTreeNode 12 85 2 [0,0,0,0,0,1,0,0,0,0,0] [] [] t7 = true :=
  CertHelpers.branch_ok (by decide +kernel) t63_ok
    (CertHelpers.gc_cons (by decide +kernel) t64_ok (CertHelpers.gc_cons (by decide +kernel) t65_ok (CertHelpers.gc_cons (by decide +kernel) t66_ok (CertHelpers.gc_cons (by decide +kernel) t67_ok (CertHelpers.gc_cons (by decide +kernel) t68_ok CertHelpers.gc_nil)))))
def t5 : CertTree := (.branch false t41 [(0,t42),(1,t43),(2,t44),(4,t45),(5,t46),(6,t47),(7,t48),(8,t49),(9,t50),(10,t51)])
theorem t5_ok : checkTreeNode 12 85 2 [0,0,0,1,0,0,0,0,0,0,0] [] [] t5 = true :=
  CertHelpers.branch_ok (by decide +kernel) t41_ok
    (CertHelpers.gc_cons (by decide +kernel) t42_ok (CertHelpers.gc_cons (by decide +kernel) t43_ok (CertHelpers.gc_cons (by decide +kernel) t44_ok (CertHelpers.gc_cons (by decide +kernel) t45_ok (CertHelpers.gc_cons (by decide +kernel) t46_ok (CertHelpers.gc_cons (by decide +kernel) t47_ok (CertHelpers.gc_cons (by decide +kernel) t48_ok (CertHelpers.gc_cons (by decide +kernel) t49_ok (CertHelpers.gc_cons (by decide +kernel) t50_ok (CertHelpers.gc_cons (by decide +kernel) t51_ok CertHelpers.gc_nil))))))))))
def t4 : CertTree := (.branch false t30 [(0,t31),(1,t32),(3,t33),(4,t34),(5,t35),(6,t36),(7,t37),(8,t38),(9,t39),(10,t40)])
theorem t4_ok : checkTreeNode 12 85 2 [0,0,1,0,0,0,0,0,0,0,0] [] [] t4 = true :=
  CertHelpers.branch_ok (by decide +kernel) t30_ok
    (CertHelpers.gc_cons (by decide +kernel) t31_ok (CertHelpers.gc_cons (by decide +kernel) t32_ok (CertHelpers.gc_cons (by decide +kernel) t33_ok (CertHelpers.gc_cons (by decide +kernel) t34_ok (CertHelpers.gc_cons (by decide +kernel) t35_ok (CertHelpers.gc_cons (by decide +kernel) t36_ok (CertHelpers.gc_cons (by decide +kernel) t37_ok (CertHelpers.gc_cons (by decide +kernel) t38_ok (CertHelpers.gc_cons (by decide +kernel) t39_ok (CertHelpers.gc_cons (by decide +kernel) t40_ok CertHelpers.gc_nil))))))))))
end Pure12L85
