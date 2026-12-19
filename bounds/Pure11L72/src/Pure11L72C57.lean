import Pure11L72C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000

namespace Pure11L72
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge
open LeapsInBounds.Golomb
def t230335 : CertTree := (.conflictDup 3 6 6 9)
theorem t230335_ok : checkTreeNode 11 72 19 [1,13,2,8,11,6,18,3,4,5] [] [] t230335 = true := by
  decide +kernel
def t230334 : CertTree := (.dual 30 [(1,p 0xa94730839439c8),(2,p 0x54839839ca),(2,p 0x1e39cc),(1,p 0x39ce)] [])
theorem t230334_ok : checkTreeNode 11 72 19 [1,13,2,8,11,6,0,3,4,5] [18] [] t230334 = true := by
  decide +kernel
def t229850 : CertTree := (.branch false t230334 [(6,t230335)])
theorem t229850_ok : checkTreeNode 11 72 18 [1,13,2,8,11,6,0,3,4,5] [] [] t229850 = true := by
  dsimp only [t229850, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t230334_ok,t230335_ok]
  decide +kernel
def t228518 : CertTree := (.advance 4 6 t229850)
theorem t228518_ok : checkTreeNode 11 72 17 [1,13,2,8,11,6,0,3,4,5] [] [] t228518 = true := by
  dsimp only [t228518, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t229850_ok]
  decide +kernel
def t225927 : CertTree := (.advance 0 3 t228518)
theorem t225927_ok : checkTreeNode 11 72 16 [1,13,2,8,11,6,0,3,4,5] [] [] t225927 = true := by
  dsimp only [t225927, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t228518_ok]
  decide +kernel
def t220517 : CertTree := (.advance 1 3 t225927)
theorem t220517_ok : checkTreeNode 11 72 15 [1,13,2,8,11,6,0,3,4,5] [] [] t220517 = true := by
  dsimp only [t220517, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t225927_ok]
  decide +kernel
def t208114 : CertTree := (.conflictDup 3 6 6 10)
theorem t208114_ok : checkTreeNode 11 72 14 [1,0,2,8,11,6,13,3,4,5] [] [] t208114 = true := by
  decide +kernel
def t208113 : CertTree := (.advance 0 2 t220517)
theorem t208113_ok : checkTreeNode 11 72 14 [1,13,2,8,11,6,0,3,4,5] [] [] t208113 = true := by
  dsimp only [t208113, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t220517_ok]
  decide +kernel
def t208112 : CertTree := (.dual 30 [(1,p 0x54a39841ca1ce4162882),(2,p 0x2a41cc1ce5122082),(2,p 0xf1ce60e1882),(1,p 0x1ce70a1082)] [])
theorem t208112_ok : checkTreeNode 11 72 14 [1,0,2,8,11,6,0,3,4,5] [13] [] t208112 = true := by
  decide +kernel
def t184715 : CertTree := (.branch false t208112 [(1,t208113),(6,t208114)])
theorem t184715_ok : checkTreeNode 11 72 13 [1,0,2,8,11,6,0,3,4,5] [] [] t184715 = true := by
  dsimp only [t184715, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t208112_ok,t208113_ok,t208114_ok]
  decide +kernel
def t152703 : CertTree := (.dual 10002 [(833,p 0x1e394814a3122082),(834,p 0x1a314814a3122082)] [])
theorem t152703_ok : checkTreeNode 11 72 12 [1,0,2,8,0,6,11,3,4,5] [] [] t152703 = true := by
  decide +kernel
def t152702 : CertTree := (.advance 7 10 t184715)
theorem t152702_ok : checkTreeNode 11 72 12 [1,0,2,8,11,6,0,3,4,5] [] [] t152702 = true := by
  dsimp only [t152702, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t184715_ok]
  decide +kernel
def t152701 : CertTree := (.conflictDup 0 2 7 10)
theorem t152701_ok : checkTreeNode 11 72 12 [1,11,2,8,0,6,0,3,4,5] [] [] t152701 = true := by
  decide +kernel
def t152700 : CertTree := (.dual 30 [(1,p 0x1528e622394818a3162882),(2,p 0x1520e61e314814a3122082),(2,p 0x78e730d14a40e1882),(1,p 0x39ce14a50a1082)] [])
theorem t152700_ok : checkTreeNode 11 72 12 [1,0,2,8,0,6,0,3,4,5] [11] [] t152700 = true := by
  decide +kernel
def t152699 : CertTree := (.conflictDup 5 7 8 10)
theorem t152699_ok : checkTreeNode 11 72 12 [1,6,2,0,0,4,11,3,10,5] [] [] t152699 = true := by
  decide +kernel
def t152698 : CertTree := (.conflictDup 4 6 8 10)
theorem t152698_ok : checkTreeNode 11 72 12 [1,6,2,0,11,4,0,3,10,5] [] [] t152698 = true := by
  decide +kernel
def t152697 : CertTree := (.conflictDup 2 4 7 9)
theorem t152697_ok : checkTreeNode 11 72 12 [1,6,2,11,0,4,0,3,10,5] [] [] t152697 = true := by
  decide +kernel
def t152696 : CertTree := (.dual 30 [(1,p 0x1528e62278c41852082902),(2,p 0x1520e61e68a41842082102),(2,p 0xf1ce61a2908),(1,p 0x1ce7162108)] [])
theorem t152696_ok : checkTreeNode 11 72 12 [1,6,2,0,0,4,0,3,10,5] [11] [] t152696 = true := by
  decide +kernel
def t152695 : CertTree := (.conflictDup 4 6 7 9)
theorem t152695_ok : checkTreeNode 11 72 12 [1,6,2,0,10,4,0,3,11,5] [] [] t152695 = true := by
  decide +kernel
def t152694 : CertTree := (.conflictDup 4 6 6 8)
theorem t152694_ok : checkTreeNode 11 72 12 [1,6,2,0,10,4,11,3,0,5] [] [] t152694 = true := by
  decide +kernel
def t152693 : CertTree := (.dual 10000 [(769,p 0x2a525044839839ca),(1346,p 0x1529282241cc),(385,p 0x1529281e39cc)] [])
theorem t152693_ok : checkTreeNode 11 72 12 [1,6,2,11,10,4,0,3,0,5] [] [] t152693 = true := by
  decide +kernel
def t152692 : CertTree := (.dual 30 [(1,p 0x54a4a0a94730839478c41852082902),(2,p 0x54a4a0a90730739468a41842082102),(2,p 0x2a52503c73982908),(1,p 0x14948739c2108)] [])
theorem t152692_ok : checkTreeNode 11 72 12 [1,6,2,0,10,4,0,3,0,5] [11] [] t152692 = true := by
  decide +kernel
def t114562 : CertTree := (.dual 30 [(1,p 0xf1883162882),(2,p 0xd1483122082),(2,p 0x14840e1882),(1,p 0x10840a1082)] [])
theorem t114562_ok : checkTreeNode 11 72 11 [1,0,2,0,8,6,10,3,4,5] [] [] t114562 = true := by
  decide +kernel
def t114561 : CertTree := (.conflictDup 2 4 7 10)
theorem t114561_ok : checkTreeNode 11 72 11 [1,0,2,10,8,6,0,3,4,5] [] [] t114561 = true := by
  decide +kernel
def t114560 : CertTree := (.conflictDup 1 3 7 10)
theorem t114560_ok : checkTreeNode 11 72 11 [1,10,2,0,8,6,0,3,4,5] [] [] t114560 = true := by
  decide +kernel
def t114559 : CertTree := (.dual 30 [(1,p 0x1528e610728f1883162882),(2,p 0x1520e60e728d1483122082),(2,p 0x1e39cc14840e1882),(1,p 0x39ce10840a1082)] [])
theorem t114559_ok : checkTreeNode 11 72 11 [1,0,2,0,8,6,0,3,4,5] [10] [] t114559 = true := by
  decide +kernel
def t114558 : CertTree := (.branch false t152700 [(1,t152701),(4,t152702),(6,t152703)])
theorem t114558_ok : checkTreeNode 11 72 11 [1,0,2,8,0,6,0,3,4,5] [] [] t114558 = true := by
  dsimp only [t114558, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t152700_ok,t152701_ok,t152702_ok,t152703_ok]
  decide +kernel
def t114557 : CertTree := (.dual 10002 [(417,p 0xd1883122082),(1458,p 0xb14830e1882),(417,p 0x910830e1882)] [])
theorem t114557_ok : checkTreeNode 11 72 11 [1,0,2,0,6,8,10,3,4,5] [] [] t114557 = true := by
  decide +kernel
def t114556 : CertTree := (.conflictDup 2 4 7 10)
theorem t114556_ok : checkTreeNode 11 72 11 [1,0,2,10,6,8,0,3,4,5] [] [] t114556 = true := by
  decide +kernel
def t114555 : CertTree := (.conflictDup 1 3 7 10)
theorem t114555_ok : checkTreeNode 11 72 11 [1,10,2,0,6,8,0,3,4,5] [] [] t114555 = true := by
  decide +kernel
def t114554 : CertTree := (.dual 30 [(1,p 0x1528e610728f1883162882),(2,p 0x1520e60e728d1483122082),(2,p 0x1e39cc14840e1882),(1,p 0x39ce10840a1082)] [])
theorem t114554_ok : checkTreeNode 11 72 11 [1,0,2,0,6,8,0,3,4,5] [10] [] t114554 = true := by
  decide +kernel
def t114553 : CertTree := (.branch false t152696 [(3,t152697),(4,t152698),(6,t152699)])
theorem t114553_ok : checkTreeNode 11 72 11 [1,6,2,0,0,4,0,3,10,5] [] [] t114553 = true := by
  dsimp only [t114553, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t152696_ok,t152697_ok,t152698_ok,t152699_ok]
  decide +kernel
def t114552 : CertTree := (.dual 10001 [(1667,p 0x54a4a06922106),(3333,p 0x94a46922106)] [])
theorem t114552_ok : checkTreeNode 11 72 11 [1,6,2,0,0,4,10,3,0,5] [] [] t114552 = true := by
  decide +kernel
def t114551 : CertTree := (.branch false t152692 [(3,t152693),(6,t152694),(8,t152695)])
theorem t114551_ok : checkTreeNode 11 72 11 [1,6,2,0,10,4,0,3,0,5] [] [] t114551 = true := by
  dsimp only [t114551, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t152692_ok,t152693_ok,t152694_ok,t152695_ok]
  decide +kernel
def t114550 : CertTree := (.dual 4 [(1,p 0xa94941120e61a2948)] [])
theorem t114550_ok : checkTreeNode 11 72 11 [1,6,2,10,0,4,0,3,0,5] [] [] t114550 = true := by
  decide +kernel
def t114549 : CertTree := (.dual 30 [(1,p 0xa94941528e62278c41852082902),(2,p 0xa94941520e61e68a41842082102),(2,p 0xa94940f1ce61a2908),(1,p 0x52521ce7162108)] [])
theorem t114549_ok : checkTreeNode 11 72 11 [1,6,2,0,0,4,0,3,0,5] [10] [] t114549 = true := by
  decide +kernel
def t75809 : CertTree := (.branch false t114559 [(1,t114560),(3,t114561),(6,t114562)])
theorem t75809_ok : checkTreeNode 11 72 10 [1,0,2,0,8,6,0,3,4,5] [] [] t75809 = true := by
  dsimp only [t75809, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t114559_ok,t114560_ok,t114561_ok,t114562_ok]
  decide +kernel
def t75808 : CertTree := (.advance 2 4 t114558)
theorem t75808_ok : checkTreeNode 11 72 10 [1,0,2,8,0,6,0,3,4,5] [] [] t75808 = true := by
  dsimp only [t75808, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t114558_ok]
  decide +kernel
def t75807 : CertTree := (.branch false t114554 [(1,t114555),(3,t114556),(6,t114557)])
theorem t75807_ok : checkTreeNode 11 72 10 [1,0,2,0,6,8,0,3,4,5] [] [] t75807 = true := by
  dsimp only [t75807, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t114554_ok,t114555_ok,t114556_ok,t114557_ok]
  decide +kernel
def t75806 : CertTree := (.conflictDup 6 8 8 10)
theorem t75806_ok : checkTreeNode 11 72 10 [1,0,2,0,6,5,9,3,4,8] [] [] t75806 = true := by
  decide +kernel
def t75805 : CertTree := (.conflictDup 3 5 7 10)
theorem t75805_ok : checkTreeNode 11 72 10 [1,0,2,9,6,5,0,3,4,8] [] [] t75805 = true := by
  decide +kernel
def t75804 : CertTree := (.conflictDup 0 3 8 10)
theorem t75804_ok : checkTreeNode 11 72 10 [1,9,2,0,6,5,0,3,4,8] [] [] t75804 = true := by
  decide +kernel
def t75803 : CertTree := (.dual 30 [(1,p 0x1528e610728f1883162882),(2,p 0x1520e60e728d1483122082),(2,p 0x1e39cc14840e1882),(1,p 0x39ce10840a1082)] [])
theorem t75803_ok : checkTreeNode 11 72 10 [1,0,2,0,6,5,0,3,4,8] [9] [] t75803 = true := by
  decide +kernel
def t75802 : CertTree := (.conflictDup 6 8 8 10)
theorem t75802_ok : checkTreeNode 11 72 10 [1,0,2,0,5,6,9,3,4,8] [] [] t75802 = true := by
  decide +kernel
def t75801 : CertTree := (.conflictDup 2 4 4 6)
theorem t75801_ok : checkTreeNode 11 72 10 [1,0,2,9,5,6,0,3,4,8] [] [] t75801 = true := by
  decide +kernel
def t75800 : CertTree := (.conflictDup 0 3 8 10)
theorem t75800_ok : checkTreeNode 11 72 10 [1,9,2,0,5,6,0,3,4,8] [] [] t75800 = true := by
  decide +kernel
def t75799 : CertTree := (.dual 30 [(1,p 0x1528e610728f1883162882),(2,p 0x1520e60e728d1483122082),(2,p 0x1e39cc14840e1882),(1,p 0x39ce10840a1082)] [])
theorem t75799_ok : checkTreeNode 11 72 10 [1,0,2,0,5,6,0,3,4,8] [9] [] t75799 = true := by
  decide +kernel
def t75798 : CertTree := (.branch false t114549 [(3,t114550),(4,t114551),(6,t114552),(8,t114553)])
theorem t75798_ok : checkTreeNode 11 72 10 [1,6,2,0,0,4,0,3,0,5] [] [] t75798 = true := by
  dsimp only [t75798, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t114549_ok,t114550_ok,t114551_ok,t114552_ok,t114553_ok]
  decide +kernel
def t75797 : CertTree := (.conflictDup 6 8 8 10)
theorem t75797_ok : checkTreeNode 11 72 10 [1,0,2,0,6,4,9,3,5,7] [] [] t75797 = true := by
  decide +kernel
def t75796 : CertTree := (.conflictDup 3 5 7 10)
theorem t75796_ok : checkTreeNode 11 72 10 [1,0,2,9,6,4,0,3,5,7] [] [] t75796 = true := by
  decide +kernel
def t75795 : CertTree := (.conflictDup 0 3 8 10)
theorem t75795_ok : checkTreeNode 11 72 10 [1,9,2,0,6,4,0,3,5,7] [] [] t75795 = true := by
  decide +kernel
def t75794 : CertTree := (.dual 30 [(1,p 0x1528e610728f1883162882),(2,p 0x1520e60e728d1483122082),(2,p 0x1e39cc14840e1882),(1,p 0x39ce10840a1082)] [])
theorem t75794_ok : checkTreeNode 11 72 10 [1,0,2,0,6,4,0,3,5,7] [9] [] t75794 = true := by
  decide +kernel
def t42899 : CertTree := (.dual 30 [(1,p 0x44f1883162882),(2,p 0x3cd1483122082),(2,p 0xd14840e1882),(1,p 0xb10840a1082)] [])
theorem t42899_ok : checkTreeNode 11 72 9 [1,0,2,0,0,6,8,3,4,5] [] [] t42899 = true := by
  decide +kernel
def t42898 : CertTree := (.advance 8 10 t75809)
theorem t42898_ok : checkTreeNode 11 72 9 [1,0,2,0,8,6,0,3,4,5] [] [] t42898 = true := by
  dsimp only [t42898, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t75809_ok]
  decide +kernel
def t42897 : CertTree := (.advance 8 10 t75808)
theorem t42897_ok : checkTreeNode 11 72 9 [1,0,2,8,0,6,0,3,4,5] [] [] t42897 = true := by
  dsimp only [t42897, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t75808_ok]
  decide +kernel
def t42896 : CertTree := (.conflictDup 0 2 8 10)
theorem t42896_ok : checkTreeNode 11 72 9 [1,8,2,0,0,6,0,3,4,5] [] [] t42896 = true := by
  decide +kernel
def t42895 : CertTree := (.dual 30 [(1,p 0x2a51cc44f1883162882),(2,p 0x2a41cc3cd1483122082),(2,p 0x78e730d14840e1882),(1,p 0xe738b10840a1082)] [])
theorem t42895_ok : checkTreeNode 11 72 9 [1,0,2,0,0,6,0,3,4,5] [8] [] t42895 = true := by
  decide +kernel
def t42894 : CertTree := (.dual 4 [(1,p 0x78e628b14830e1882)] [])
theorem t42894_ok : checkTreeNode 11 72 9 [1,0,2,0,6,0,8,3,4,5] [] [] t42894 = true := by
  decide +kernel
def t42893 : CertTree := (.advance 8 10 t75807)
theorem t42893_ok : checkTreeNode 11 72 9 [1,0,2,0,6,8,0,3,4,5] [] [] t42893 = true := by
  dsimp only [t42893, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t75807_ok]
  decide +kernel
def t42892 : CertTree := (.dual 4 [(1,p 0x4cd18c50e1882),(1,p 0x1e318c),(1,p 0x318c)] [])
theorem t42892_ok : checkTreeNode 11 72 9 [1,0,2,8,6,0,0,3,4,5] [] [] t42892 = true := by
  decide +kernel
def t42891 : CertTree := (.conflictDup 0 2 8 10)
theorem t42891_ok : checkTreeNode 11 72 9 [1,8,2,0,6,0,0,3,4,5] [] [] t42891 = true := by
  decide +kernel
def t42890 : CertTree := (.dual 30 [(1,p 0x2aa90628f1883162882),(2,p 0x2a88e628d1483122082),(2,p 0x79e318a14840e1882),(1,p 0x1e318c10840a1082)] [])
theorem t42890_ok : checkTreeNode 11 72 9 [1,0,2,0,6,0,0,3,4,5] [8] [] t42890 = true := by
  decide +kernel
def t42889 : CertTree := (.conflictDup 5 7 7 10)
theorem t42889_ok : checkTreeNode 11 72 9 [1,0,2,0,0,5,8,3,4,6] [] [] t42889 = true := by
  decide +kernel
def t42888 : CertTree := (.conflictDup 4 6 7 10)
theorem t42888_ok : checkTreeNode 11 72 9 [1,0,2,0,8,5,0,3,4,6] [] [] t42888 = true := by
  decide +kernel
def t42887 : CertTree := (.conflictDup 2 4 8 10)
theorem t42887_ok : checkTreeNode 11 72 9 [1,0,2,8,0,5,0,3,4,6] [] [] t42887 = true := by
  decide +kernel
def t42886 : CertTree := (.conflictDup 1 3 8 10)
theorem t42886_ok : checkTreeNode 11 72 9 [1,8,2,0,0,5,0,3,4,6] [] [] t42886 = true := by
  decide +kernel
def t42885 : CertTree := (.dual 30 [(1,p 0x2a51cc44f1883162882),(2,p 0x2a41cc3cd1483122082),(2,p 0x78e730d14840e1882),(1,p 0xe738b10840a1082)] [])
theorem t42885_ok : checkTreeNode 11 72 9 [1,0,2,0,0,5,0,3,4,6] [8] [] t42885 = true := by
  decide +kernel
def t42884 : CertTree := (.branch false t75803 [(1,t75804),(3,t75805),(6,t75806)])
theorem t42884_ok : checkTreeNode 11 72 9 [1,0,2,0,6,5,0,3,4,8] [] [] t42884 = true := by
  dsimp only [t42884, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t75803_ok,t75804_ok,t75805_ok,t75806_ok]
  decide +kernel
def t42883 : CertTree := (.conflictDup 4 6 6 8)
theorem t42883_ok : checkTreeNode 11 72 9 [1,0,2,0,6,5,8,3,4,0] [] [] t42883 = true := by
  decide +kernel
def t42882 : CertTree := (.dual 30 [(1,p 0x54a524529054a39841ca1ce4162882),(2,p 0x2a529229482a41cc1ce5122082),(2,p 0x15294914a40f1ce60e1882),(1,p 0x2a52921ce70a1082),(9,p 0x5294)] [])
theorem t42882_ok : checkTreeNode 11 72 9 [1,0,2,8,6,5,0,3,4,0] [] [] t42882 = true := by
  decide +kernel
def t42881 : CertTree := (.conflictDup 0 3 4 6)
theorem t42881_ok : checkTreeNode 11 72 9 [1,8,2,0,6,5,0,3,4,0] [] [] t42881 = true := by
  decide +kernel
def t42880 : CertTree := (.dual 30 [(1,p 0x15294914a41528e610728f1883162882),(2,p 0x15294914a41520e60e728d1483122082),(2,p 0x2a529229481e39cc14840e1882),(1,p 0x54a52439ce10840a1082),(9,p 0x5294)] [])
theorem t42880_ok : checkTreeNode 11 72 9 [1,0,2,0,6,5,0,3,4,0] [8] [] t42880 = true := by
  decide +kernel
def t42879 : CertTree := (.dual 4 [(1,p 0x78e628b14830e1882)] [])
theorem t42879_ok : checkTreeNode 11 72 9 [1,0,2,0,5,0,8,3,4,6] [] [] t42879 = true := by
  decide +kernel
def t42878 : CertTree := (.conflictDup 4 6 7 10)
theorem t42878_ok : checkTreeNode 11 72 9 [1,0,2,0,5,8,0,3,4,6] [] [] t42878 = true := by
  decide +kernel
def t42877 : CertTree := (.conflictDup 2 4 8 10)
theorem t42877_ok : checkTreeNode 11 72 9 [1,0,2,8,5,0,0,3,4,6] [] [] t42877 = true := by
  decide +kernel
def t42876 : CertTree := (.conflictDup 1 3 8 10)
theorem t42876_ok : checkTreeNode 11 72 9 [1,8,2,0,5,0,0,3,4,6] [] [] t42876 = true := by
  decide +kernel
def t42875 : CertTree := (.dual 30 [(1,p 0x2aa90628f1883162882),(2,p 0x2a88e628d1483122082),(2,p 0x79e318a14840e1882),(1,p 0x1e318c10840a1082)] [])
theorem t42875_ok : checkTreeNode 11 72 9 [1,0,2,0,5,0,0,3,4,6] [8] [] t42875 = true := by
  decide +kernel
def t42874 : CertTree := (.branch false t75799 [(1,t75800),(3,t75801),(6,t75802)])
theorem t42874_ok : checkTreeNode 11 72 9 [1,0,2,0,5,6,0,3,4,8] [] [] t42874 = true := by
  dsimp only [t42874, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t75799_ok,t75800_ok,t75801_ok,t75802_ok]
  decide +kernel
def t42873 : CertTree := (.conflictDup 4 6 6 8)
theorem t42873_ok : checkTreeNode 11 72 9 [1,0,2,0,5,6,8,3,4,0] [] [] t42873 = true := by
  decide +kernel
def t42872 : CertTree := (.dual 30 [(1,p 0x54a524529054a39841ca1ce4162882),(2,p 0x2a529229482a41cc1ce5122082),(2,p 0x15294914a40f1ce60e1882),(1,p 0x2a52921ce70a1082),(9,p 0x5294)] [])
theorem t42872_ok : checkTreeNode 11 72 9 [1,0,2,8,5,6,0,3,4,0] [] [] t42872 = true := by
  decide +kernel
def t42871 : CertTree := (.conflictDup 0 3 4 6)
theorem t42871_ok : checkTreeNode 11 72 9 [1,8,2,0,5,6,0,3,4,0] [] [] t42871 = true := by
  decide +kernel
def t42870 : CertTree := (.dual 30 [(1,p 0x15294914a41528e610728f1883162882),(2,p 0x15294914a41520e60e728d1483122082),(2,p 0x2a529229481e39cc14840e1882),(1,p 0x54a52439ce10840a1082),(9,p 0x5294)] [])
theorem t42870_ok : checkTreeNode 11 72 9 [1,0,2,0,5,6,0,3,4,0] [8] [] t42870 = true := by
  decide +kernel
def t42869 : CertTree := (.advance 0 3 t75798)
theorem t42869_ok : checkTreeNode 11 72 9 [1,6,2,0,0,4,0,3,0,5] [] [] t42869 = true := by
  dsimp only [t42869, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t75798_ok]
  decide +kernel
def t42868 : CertTree := (.branch false t75794 [(1,t75795),(3,t75796),(6,t75797)])
theorem t42868_ok : checkTreeNode 11 72 9 [1,0,2,0,6,4,0,3,5,7] [] [] t42868 = true := by
  dsimp only [t42868, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t75794_ok,t75795_ok,t75796_ok,t75797_ok]
  decide +kernel
def t42867 : CertTree := (.dual 30 [(1,p 0xf1883162882),(2,p 0xd1483122082),(2,p 0x14840e1882),(1,p 0x10840a1082)] [])
theorem t42867_ok : checkTreeNode 11 72 9 [1,0,2,0,5,4,8,3,7,6] [] [] t42867 = true := by
  decide +kernel
def t42866 : CertTree := (.conflictDup 3 5 8 10)
theorem t42866_ok : checkTreeNode 11 72 9 [1,0,2,8,5,4,0,3,7,6] [] [] t42866 = true := by
  decide +kernel
def t42865 : CertTree := (.conflictDup 1 3 7 9)
theorem t42865_ok : checkTreeNode 11 72 9 [1,8,2,0,5,4,0,3,7,6] [] [] t42865 = true := by
  decide +kernel
def t42864 : CertTree := (.dual 30 [(1,p 0x1528e610728f1883162882),(2,p 0x1520e60e728d1483122082),(2,p 0x1e39cc14840e1882),(1,p 0x39ce10840a1082)] [])
theorem t42864_ok : checkTreeNode 11 72 9 [1,0,2,0,5,4,0,3,7,6] [8] [] t42864 = true := by
  decide +kernel
def t20676 : CertTree := (.branch false t42895 [(1,t42896),(3,t42897),(4,t42898),(6,t42899)])
theorem t20676_ok : checkTreeNode 11 72 8 [1,0,2,0,0,6,0,3,4,5] [] [] t20676 = true := by
  dsimp only [t20676, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t42895_ok,t42896_ok,t42897_ok,t42898_ok,t42899_ok]
  decide +kernel
def t20675 : CertTree := (.branch false t42890 [(1,t42891),(3,t42892),(5,t42893),(6,t42894)])
theorem t20675_ok : checkTreeNode 11 72 8 [1,0,2,0,6,0,0,3,4,5] [] [] t20675 = true := by
  dsimp only [t20675, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t42890_ok,t42891_ok,t42892_ok,t42893_ok,t42894_ok]
  decide +kernel
def t20674 : CertTree := (.branch false t42885 [(1,t42886),(3,t42887),(4,t42888),(6,t42889)])
theorem t20674_ok : checkTreeNode 11 72 8 [1,0,2,0,0,5,0,3,4,6] [] [] t20674 = true := by
  dsimp only [t20674, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t42885_ok,t42886_ok,t42887_ok,t42888_ok,t42889_ok]
  decide +kernel
def t20673 : CertTree := (.branch false t42880 [(1,t42881),(3,t42882),(6,t42883),(9,t42884)])
theorem t20673_ok : checkTreeNode 11 72 8 [1,0,2,0,6,5,0,3,4,0] [] [] t20673 = true := by
  dsimp only [t20673, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t42880_ok,t42881_ok,t42882_ok,t42883_ok,t42884_ok]
  decide +kernel
def t20672 : CertTree := (.branch false t42875 [(1,t42876),(3,t42877),(5,t42878),(6,t42879)])
theorem t20672_ok : checkTreeNode 11 72 8 [1,0,2,0,5,0,0,3,4,6] [] [] t20672 = true := by
  dsimp only [t20672, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t42875_ok,t42876_ok,t42877_ok,t42878_ok,t42879_ok]
  decide +kernel
def t20671 : CertTree := (.branch false t42870 [(1,t42871),(3,t42872),(6,t42873),(9,t42874)])
theorem t20671_ok : checkTreeNode 11 72 8 [1,0,2,0,5,6,0,3,4,0] [] [] t20671 = true := by
  dsimp only [t20671, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t42870_ok,t42871_ok,t42872_ok,t42873_ok,t42874_ok]
  decide +kernel
def t20670 : CertTree := (.conflictDup 5 7 8 10)
theorem t20670_ok : checkTreeNode 11 72 8 [1,0,2,0,0,4,7,3,6,5] [] [] t20670 = true := by
  decide +kernel
def t20669 : CertTree := (.conflictDup 4 6 8 10)
theorem t20669_ok : checkTreeNode 11 72 8 [1,0,2,0,7,4,0,3,6,5] [] [] t20669 = true := by
  decide +kernel
def t20668 : CertTree := (.conflictDup 2 4 7 9)
theorem t20668_ok : checkTreeNode 11 72 8 [1,0,2,7,0,4,0,3,6,5] [] [] t20668 = true := by
  decide +kernel
def t20667 : CertTree := (.conflictDup 1 3 7 9)
theorem t20667_ok : checkTreeNode 11 72 8 [1,7,2,0,0,4,0,3,6,5] [] [] t20667 = true := by
  decide +kernel
def t20666 : CertTree := (.dual 30 [(1,p 0x2a51cc44f1883162882),(2,p 0x2a41cc3cd1483122082),(2,p 0x78e730d14840e1882),(1,p 0xe738b10840a1082)] [])
theorem t20666_ok : checkTreeNode 11 72 8 [1,0,2,0,0,4,0,3,6,5] [7] [] t20666 = true := by
  decide +kernel
def t20665 : CertTree := (.conflictDup 4 6 7 9)
theorem t20665_ok : checkTreeNode 11 72 8 [1,0,2,0,6,4,0,3,7,5] [] [] t20665 = true := by
  decide +kernel
def t20664 : CertTree := (.conflictDup 4 6 6 8)
theorem t20664_ok : checkTreeNode 11 72 8 [1,0,2,0,6,4,7,3,0,5] [] [] t20664 = true := by
  decide +kernel
def t20663 : CertTree := (.dual 20 [(2,p 0x2a525054839841ca1ce4162882),(1,p 0x2a525020e70e1882),(4,p 0x4a52)] [])
theorem t20663_ok : checkTreeNode 11 72 8 [1,0,2,7,6,4,0,3,0,5] [] [] t20663 = true := by
  decide +kernel
def t20662 : CertTree := (.conflictDup 0 3 4 6)
theorem t20662_ok : checkTreeNode 11 72 8 [1,7,2,0,6,4,0,3,0,5] [] [] t20662 = true := by
  decide +kernel
def t20661 : CertTree := (.dual 30 [(1,p 0xa94941528e610728f1883162882),(2,p 0xa94941520e60e728d1483122082),(2,p 0x1529281e39cc14840e1882),(1,p 0xa4a439ce10840a1082)] [])
theorem t20661_ok : checkTreeNode 11 72 8 [1,0,2,0,6,4,0,3,0,5] [7] [] t20661 = true := by
  decide +kernel
def t20660 : CertTree := (.advance 1 3 t42869)
theorem t20660_ok : checkTreeNode 11 72 8 [1,6,2,0,0,4,0,3,0,5] [] [] t20660 = true := by
  dsimp only [t20660, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t42869_ok]
  decide +kernel
def t20659 : CertTree := (.conflictDup 5 7 8 10)
theorem t20659_ok : checkTreeNode 11 72 8 [1,0,2,0,0,4,7,3,5,6] [] [] t20659 = true := by
  decide +kernel
def t20658 : CertTree := (.conflictDup 4 6 8 10)
theorem t20658_ok : checkTreeNode 11 72 8 [1,0,2,0,7,4,0,3,5,6] [] [] t20658 = true := by
  decide +kernel
def t20657 : CertTree := (.dual 10002 [(833,p 0x1524e61a314818a3122082),(834,p 0x1320e61a314818a3122082)] [])
theorem t20657_ok : checkTreeNode 11 72 8 [1,0,2,7,0,4,0,3,5,6] [] [] t20657 = true := by
  decide +kernel
def t20656 : CertTree := (.conflictDup 0 2 7 9)
theorem t20656_ok : checkTreeNode 11 72 8 [1,7,2,0,0,4,0,3,5,6] [] [] t20656 = true := by
  decide +kernel
def t20655 : CertTree := (.dual 30 [(1,p 0x2a51cc44f1883162882),(2,p 0x2a41cc3cd1483122082),(2,p 0x78e730d14840e1882),(1,p 0xe738b10840a1082)] [])
theorem t20655_ok : checkTreeNode 11 72 8 [1,0,2,0,0,4,0,3,5,6] [7] [] t20655 = true := by
  decide +kernel
def t20654 : CertTree := (.advance 7 9 t42868)
theorem t20654_ok : checkTreeNode 11 72 8 [1,0,2,0,6,4,0,3,5,7] [] [] t20654 = true := by
  dsimp only [t20654, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t42868_ok]
  decide +kernel
def t20653 : CertTree := (.conflictDup 4 6 6 8)
theorem t20653_ok : checkTreeNode 11 72 8 [1,0,2,0,6,4,7,3,5,0] [] [] t20653 = true := by
  decide +kernel
def t20652 : CertTree := (.dual 30 [(1,p 0x54a524529054a39841ca1ce4162882),(2,p 0x2a529229482a41cc1ce5122082),(2,p 0x15294914a40f1ce60e1882),(1,p 0x2a52921ce70a1082),(9,p 0x5294)] [])
theorem t20652_ok : checkTreeNode 11 72 8 [1,0,2,7,6,4,0,3,5,0] [] [] t20652 = true := by
  decide +kernel
def t20651 : CertTree := (.conflictDup 0 2 7 9)
theorem t20651_ok : checkTreeNode 11 72 8 [1,7,2,0,6,4,0,3,5,0] [] [] t20651 = true := by
  decide +kernel
def t20650 : CertTree := (.dual 30 [(1,p 0x15294914a41528e610728f1883162882),(2,p 0x15294914a41520e60e728d1483122082),(2,p 0x2a529229481e39cc14840e1882),(1,p 0x54a52439ce10840a1082),(9,p 0x5294)] [])
theorem t20650_ok : checkTreeNode 11 72 8 [1,0,2,0,6,4,0,3,5,0] [7] [] t20650 = true := by
  decide +kernel
def t20649 : CertTree := (.branch false t42864 [(1,t42865),(3,t42866),(6,t42867)])
theorem t20649_ok : checkTreeNode 11 72 8 [1,0,2,0,5,4,0,3,7,6] [] [] t20649 = true := by
  dsimp only [t20649, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t42864_ok,t42865_ok,t42866_ok,t42867_ok]
  decide +kernel
def t20648 : CertTree := (.dual 30 [(1,p 0x2a5250292714930f1883162882),(2,p 0x15292814938d1483122082),(2,p 0x2a525014840e1882),(1,p 0x525210840a1082)] [])
theorem t20648_ok : checkTreeNode 11 72 8 [1,0,2,0,5,4,7,3,0,6] [] [] t20648 = true := by
  decide +kernel
def t20647 : CertTree := (.conflictDup 2 4 4 6)
theorem t20647_ok : checkTreeNode 11 72 8 [1,0,2,7,5,4,0,3,0,6] [] [] t20647 = true := by
  decide +kernel
def t20646 : CertTree := (.conflictDup 1 3 4 6)
theorem t20646_ok : checkTreeNode 11 72 8 [1,7,2,0,5,4,0,3,0,6] [] [] t20646 = true := by
  decide +kernel
def t20645 : CertTree := (.dual 30 [(1,p 0xa94941528e610728f1883162882),(2,p 0xa94941520e60e728d1483122082),(2,p 0x1529281e39cc14840e1882),(1,p 0xa4a439ce10840a1082)] [])
theorem t20645_ok : checkTreeNode 11 72 8 [1,0,2,0,5,4,0,3,0,6] [7] [] t20645 = true := by
  decide +kernel
def t7551 : CertTree := (.conflictDup 6 8 8 10)
theorem t7551_ok : checkTreeNode 11 72 7 [1,0,2,0,0,0,6,3,4,5] [] [] t7551 = true := by
  decide +kernel
def t7550 : CertTree := (.advance 7 9 t20676)
theorem t7550_ok : checkTreeNode 11 72 7 [1,0,2,0,0,6,0,3,4,5] [] [] t7550 = true := by
  dsimp only [t7550, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t20676_ok]
  decide +kernel
def t7549 : CertTree := (.advance 7 9 t20675)
theorem t7549_ok : checkTreeNode 11 72 7 [1,0,2,0,6,0,0,3,4,5] [] [] t7549 = true := by
  dsimp only [t7549, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t20675_ok]
  decide +kernel
def t7548 : CertTree := (.dual 10 [(1,p 0x2a99a314818a3122082),(1,p 0x2669a294814a30e1882),(1,p 0x318c)] [])
theorem t7548_ok : checkTreeNode 11 72 7 [1,0,2,6,0,0,0,3,4,5] [] [] t7548 = true := by
  decide +kernel
def t7547 : CertTree := (.conflictDup 0 3 8 10)
theorem t7547_ok : checkTreeNode 11 72 7 [1,6,2,0,0,0,0,3,4,5] [] [] t7547 = true := by
  decide +kernel
def t7546 : CertTree := (.dual 30 [(1,p 0x55544f1883162882),(2,p 0x5513cd1483122082),(2,p 0xf3cd14840e1882),(1,p 0xf34b10840a1082)] [])
theorem t7546_ok : checkTreeNode 11 72 7 [1,0,2,0,0,0,0,3,4,5] [6] [] t7546 = true := by
  decide +kernel
def t7545 : CertTree := (.advance 7 9 t20674)
theorem t7545_ok : checkTreeNode 11 72 7 [1,0,2,0,0,5,0,3,4,6] [] [] t7545 = true := by
  dsimp only [t7545, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t20674_ok]
  decide +kernel
def t7544 : CertTree := (.dual 30 [(1,p 0x15294914a40a51c528c44f1883162882),(2,p 0xa94a48a520528e3cd1483122082),(2,p 0x15294914a40d14840e1882),(1,p 0xa94a48b10840a1082),(9,p 0x5294)] [])
theorem t7544_ok : checkTreeNode 11 72 7 [1,0,2,0,0,5,6,3,4,0] [] [] t7544 = true := by
  decide +kernel
def t7543 : CertTree := (.advance 7 9 t20673)
theorem t7543_ok : checkTreeNode 11 72 7 [1,0,2,0,6,5,0,3,4,0] [] [] t7543 = true := by
  dsimp only [t7543, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t20673_ok]
  decide +kernel
def t7542 : CertTree := (.dual 10002 [(833,p 0x15294914a41524e61a314818a3122082),(834,p 0x15294914a41320e61a314814a3122082)] [])
theorem t7542_ok : checkTreeNode 11 72 7 [1,0,2,6,0,5,0,3,4,0] [] [] t7542 = true := by
  decide +kernel
def t7541 : CertTree := (.conflictDup 0 2 7 9)
theorem t7541_ok : checkTreeNode 11 72 7 [1,6,2,0,0,5,0,3,4,0] [] [] t7541 = true := by
  decide +kernel
def t7540 : CertTree := (.dual 30 [(1,p 0x2a529229482a51cc44f1883162882),(2,p 0x2a529229482a41cc3cd1483122082),(2,p 0xa94a48a52078e730d14840e1882),(1,p 0x1529490e738b10840a1082),(9,p 0x5294)] [])
theorem t7540_ok : checkTreeNode 11 72 7 [1,0,2,0,0,5,0,3,4,0] [6] [] t7540 = true := by
  decide +kernel
def t7539 : CertTree := (.advance 7 9 t20672)
theorem t7539_ok : checkTreeNode 11 72 7 [1,0,2,0,5,0,0,3,4,6] [] [] t7539 = true := by
  dsimp only [t7539, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t20672_ok]
  decide +kernel
def t7538 : CertTree := (.dual 4 [(1,p 0x15294914a40a51c78e628b14830e1882)] [])
theorem t7538_ok : checkTreeNode 11 72 7 [1,0,2,0,5,0,6,3,4,0] [] [] t7538 = true := by
  decide +kernel
def t7537 : CertTree := (.advance 7 9 t20671)
theorem t7537_ok : checkTreeNode 11 72 7 [1,0,2,0,5,6,0,3,4,0] [] [] t7537 = true := by
  dsimp only [t7537, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t20671_ok]
  decide +kernel
def t7536 : CertTree := (.dual 30 [(1,p 0x15294914a415548314398818c3162882),(2,p 0xa94a48a520aa2398a18c4122082),(2,p 0x54a52452903cf18c50e1882),(1,p 0xa94a48f18c60a1082),(9,p 0x5294)] [])
theorem t7536_ok : checkTreeNode 11 72 7 [1,0,2,6,5,0,0,3,4,0] [] [] t7536 = true := by
  decide +kernel
def t7535 : CertTree := (.conflictDup 0 2 7 9)
theorem t7535_ok : checkTreeNode 11 72 7 [1,6,2,0,5,0,0,3,4,0] [] [] t7535 = true := by
  decide +kernel
def t7534 : CertTree := (.dual 30 [(1,p 0x2a529229482aa90628f1883162882),(2,p 0x2a529229482a88e628d1483122082),(2,p 0xa94a48a52079e318a14840e1882),(1,p 0x1529491e318c10840a1082),(9,p 0x5294)] [])
theorem t7534_ok : checkTreeNode 11 72 7 [1,0,2,0,5,0,0,3,4,0] [6] [] t7534 = true := by
  decide +kernel
def t7533 : CertTree := (.branch false t20666 [(1,t20667),(3,t20668),(4,t20669),(6,t20670)])
theorem t7533_ok : checkTreeNode 11 72 7 [1,0,2,0,0,4,0,3,6,5] [] [] t7533 = true := by
  dsimp only [t7533, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t20666_ok,t20667_ok,t20668_ok,t20669_ok,t20670_ok]
  decide +kernel
def t7532 : CertTree := (.dual 10 [(1,p 0xa94940a49c4a4c44d1883122082),(1,p 0x2a4a5034910830e1882)] [])
theorem t7532_ok : checkTreeNode 11 72 7 [1,0,2,0,0,4,6,3,0,5] [] [] t7532 = true := by
  decide +kernel
def t7531 : CertTree := (.branch false t20661 [(1,t20662),(3,t20663),(6,t20664),(8,t20665)])
theorem t7531_ok : checkTreeNode 11 72 7 [1,0,2,0,6,4,0,3,0,5] [] [] t7531 = true := by
  dsimp only [t7531, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t20661_ok,t20662_ok,t20663_ok,t20664_ok,t20665_ok]
  decide +kernel
def t7530 : CertTree := (.dual 10002 [(1111,p 0xa94941524e61a314818a3122082),(556,p 0xa94941120e61a314818a3122082)] [])
theorem t7530_ok : checkTreeNode 11 72 7 [1,0,2,6,0,4,0,3,0,5] [] [] t7530 = true := by
  decide +kernel
def t7529 : CertTree := (.advance 0 2 t20660)
theorem t7529_ok : checkTreeNode 11 72 7 [1,6,2,0,0,4,0,3,0,5] [] [] t7529 = true := by
  dsimp only [t7529, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t20660_ok]
  decide +kernel
def t7528 : CertTree := (.dual 30 [(1,p 0x1529282a51cc44f1883162882),(2,p 0x1529282a41cc3cd1483122082),(2,p 0x54a4a078e730d14840e1882),(1,p 0x29290e738b10840a1082)] [])
theorem t7528_ok : checkTreeNode 11 72 7 [1,0,2,0,0,4,0,3,0,5] [6] [] t7528 = true := by
  decide +kernel
def t7527 : CertTree := (.branch false t20655 [(1,t20656),(3,t20657),(4,t20658),(6,t20659)])
theorem t7527_ok : checkTreeNode 11 72 7 [1,0,2,0,0,4,0,3,5,6] [] [] t7527 = true := by
  dsimp only [t7527, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t20655_ok,t20656_ok,t20657_ok,t20658_ok,t20659_ok]
  decide +kernel
def t7526 : CertTree := (.dual 30 [(1,p 0x15294914a40a51c528c44f1883162882),(2,p 0xa94a48a520528e3cd1483122082),(2,p 0x15294914a40d14840e1882),(1,p 0xa94a48b10840a1082),(9,p 0x5294)] [])
theorem t7526_ok : checkTreeNode 11 72 7 [1,0,2,0,0,4,6,3,5,0] [] [] t7526 = true := by
  decide +kernel
def t7525 : CertTree := (.branch false t20650 [(1,t20651),(3,t20652),(6,t20653),(9,t20654)])
theorem t7525_ok : checkTreeNode 11 72 7 [1,0,2,0,6,4,0,3,5,0] [] [] t7525 = true := by
  dsimp only [t7525, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t20650_ok,t20651_ok,t20652_ok,t20653_ok,t20654_ok]
  decide +kernel
def t7524 : CertTree := (.conflictDup 2 4 7 9)
theorem t7524_ok : checkTreeNode 11 72 7 [1,0,2,6,0,4,0,3,5,0] [] [] t7524 = true := by
  decide +kernel
def t7523 : CertTree := (.conflictDup 1 3 7 9)
theorem t7523_ok : checkTreeNode 11 72 7 [1,6,2,0,0,4,0,3,5,0] [] [] t7523 = true := by
  decide +kernel
def t7522 : CertTree := (.dual 30 [(1,p 0x2a529229482a51cc44f1883162882),(2,p 0x2a529229482a41cc3cd1483122082),(2,p 0xa94a48a52078e730d14840e1882),(1,p 0x1529490e738b10840a1082),(9,p 0x5294)] [])
theorem t7522_ok : checkTreeNode 11 72 7 [1,0,2,0,0,4,0,3,5,0] [6] [] t7522 = true := by
  decide +kernel
def t7521 : CertTree := (.branch false t20645 [(1,t20646),(3,t20647),(6,t20648),(8,t20649)])
theorem t7521_ok : checkTreeNode 11 72 7 [1,0,2,0,5,4,0,3,0,6] [] [] t7521 = true := by
  dsimp only [t7521, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t20645_ok,t20646_ok,t20647_ok,t20648_ok,t20649_ok]
  decide +kernel
def t7520 : CertTree := (.conflictDup 4 6 7 9)
theorem t7520_ok : checkTreeNode 11 72 7 [1,0,2,0,5,4,0,3,6,0] [] [] t7520 = true := by
  decide +kernel
def t7519 : CertTree := (.conflictDup 4 6 6 8)
theorem t7519_ok : checkTreeNode 11 72 7 [1,0,2,0,5,4,6,3,0,0] [] [] t7519 = true := by
  decide +kernel
def t7518 : CertTree := (.dual 30 [(1,p 0xaaa525054a39841ca1ce4162882),(2,p 0x55529282a41cc1ce5122082),(2,p 0x2aa94940f1ce60e1882),(1,p 0x2a52521ce70a1082),(9,p 0x5294)] [])
theorem t7518_ok : checkTreeNode 11 72 7 [1,0,2,6,5,4,0,3,0,0] [] [] t7518 = true := by
  decide +kernel
def t7517 : CertTree := (.conflictDup 0 3 4 6)
theorem t7517_ok : checkTreeNode 11 72 7 [1,6,2,0,5,4,0,3,0,0] [] [] t7517 = true := by
  decide +kernel
def t7516 : CertTree := (.dual 30 [(1,p 0x2aa94941528e610728f1883162882),(2,p 0x2aa94941520e60e728d1483122082),(2,p 0x55529281e39cc14840e1882),(1,p 0x54a4a439ce10840a1082),(9,p 0x5294)] [])
theorem t7516_ok : checkTreeNode 11 72 7 [1,0,2,0,5,4,0,3,0,0] [6] [] t7516 = true := by
  decide +kernel
def t2164 : CertTree := (.branch false t7546 [(1,t7547),(3,t7548),(4,t7549),(5,t7550),(6,t7551)])
theorem t2164_ok : checkTreeNode 11 72 6 [1,0,2,0,0,0,0,3,4,5] [] [] t2164 = true := by
  dsimp only [t2164, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t7546_ok,t7547_ok,t7548_ok,t7549_ok,t7550_ok,t7551_ok]
  decide +kernel
def t2163 : CertTree := (.dual 10001 [(833,p 0x2a5292294814a3913cd1483122082),(834,p 0x2a5292294814a3913cb14830e1882),(833,p 0x2a529234b10840a1082),(1667,p 0x5294)] [])
theorem t2163_ok : checkTreeNode 11 72 6 [1,0,2,0,0,0,5,3,4,0] [] [] t2163 = true := by
  decide +kernel
def t2162 : CertTree := (.branch false t7540 [(1,t7541),(3,t7542),(4,t7543),(6,t7544),(9,t7545)])
theorem t2162_ok : checkTreeNode 11 72 6 [1,0,2,0,0,5,0,3,4,0] [] [] t2162 = true := by
  dsimp only [t2162, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t7540_ok,t7541_ok,t7542_ok,t7543_ok,t7544_ok,t7545_ok]
  decide +kernel
def t2161 : CertTree := (.branch false t7534 [(1,t7535),(3,t7536),(5,t7537),(6,t7538),(9,t7539)])
theorem t2161_ok : checkTreeNode 11 72 6 [1,0,2,0,5,0,0,3,4,0] [] [] t2161 = true := by
  dsimp only [t2161, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t7534_ok,t7535_ok,t7536_ok,t7537_ok,t7538_ok,t7539_ok]
  decide +kernel
def t2160 : CertTree := (.conflictDup 2 4 7 9)
theorem t2160_ok : checkTreeNode 11 72 6 [1,0,2,5,0,0,0,3,4,0] [] [] t2160 = true := by
  decide +kernel
def t2159 : CertTree := (.conflictDup 1 3 7 9)
theorem t2159_ok : checkTreeNode 11 72 6 [1,5,2,0,0,0,0,3,4,0] [] [] t2159 = true := by
  decide +kernel
def t2158 : CertTree := (.dual 30 [(1,p 0x54a524529055544f1883162882),(2,p 0x54a52452905513cd1483122082),(2,p 0x15294914a40f3cd14840e1882),(1,p 0xa94a48f34b10840a1082),(9,p 0x5294)] [])
theorem t2158_ok : checkTreeNode 11 72 6 [1,0,2,0,0,0,0,3,4,0] [5] [] t2158 = true := by
  decide +kernel
def t2157 : CertTree := (.branch false t7528 [(1,t7529),(3,t7530),(4,t7531),(6,t7532),(8,t7533)])
theorem t2157_ok : checkTreeNode 11 72 6 [1,0,2,0,0,4,0,3,0,5] [] [] t2157 = true := by
  dsimp only [t2157, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t7528_ok,t7529_ok,t7530_ok,t7531_ok,t7532_ok,t7533_ok]
  decide +kernel
def t2156 : CertTree := (.branch false t7522 [(1,t7523),(3,t7524),(4,t7525),(6,t7526),(9,t7527)])
theorem t2156_ok : checkTreeNode 11 72 6 [1,0,2,0,0,4,0,3,5,0] [] [] t2156 = true := by
  dsimp only [t2156, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t7522_ok,t7523_ok,t7524_ok,t7525_ok,t7526_ok,t7527_ok]
  decide +kernel
def t2155 : CertTree := (.dual 9998 [(247,p 0x2aa94940a49c4a4c44d1483162882),(185,p 0x2aa94940a49c4a4c44b1483162882),(617,p 0x2aa94940a49c4a4c44b1483122082),(247,p 0x1554a4a0524e44b1483122082),(185,p 0x1554a4a0524e3cb1483122082),(62,p 0x2a4a5214a50e1882)] [])
theorem t2155_ok : checkTreeNode 11 72 6 [1,0,2,0,0,4,5,3,0,0] [] [] t2155 = true := by
  decide +kernel
def t2154 : CertTree := (.branch false t7516 [(1,t7517),(3,t7518),(6,t7519),(8,t7520),(9,t7521)])
theorem t2154_ok : checkTreeNode 11 72 6 [1,0,2,0,5,4,0,3,0,0] [] [] t2154 = true := by
  dsimp only [t2154, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t7516_ok,t7517_ok,t7518_ok,t7519_ok,t7520_ok,t7521_ok]
  decide +kernel
def t2153 : CertTree := (.dual 10002 [(833,p 0x2aa94941520e61e314818a3122082),(834,p 0x2aa94941320e61a314814a3122082),(416,p 0xaa64a50)] [])
theorem t2153_ok : checkTreeNode 11 72 6 [1,0,2,5,0,4,0,3,0,0] [] [] t2153 = true := by
  decide +kernel
def t2152 : CertTree := (.dual 80 [(1,p 0x2aa94941324e62268c41862083102),(4,p 0x2aa94941120e61a68c41842082102),(14,p 0xaaa4a504483986922106),(8,p 0x55325281a2108),(29,p 0x5294)] [])
theorem t2152_ok : checkTreeNode 11 72 6 [1,5,2,0,0,4,0,3,0,0] [] [] t2152 = true := by
  decide +kernel
def t2151 : CertTree := (.dual 30 [(1,p 0x55529282a51cc44f1883162882),(2,p 0x55529282a41cc3cd1483122082),(2,p 0x1554a4a078e730d14840e1882),(1,p 0x1529290e738b10840a1082),(9,p 0x5294)] [])
theorem t2151_ok : checkTreeNode 11 72 6 [1,0,2,0,0,4,0,3,0,0] [5] [] t2151 = true := by
  decide +kernel
def t430 : CertTree := (.branch false t2158 [(1,t2159),(3,t2160),(4,t2161),(5,t2162),(6,t2163),(9,t2164)])
theorem t430_ok : checkTreeNode 11 72 5 [1,0,2,0,0,0,0,3,4,0] [] [] t430 = true := by
  dsimp only [t430, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t2158_ok,t2159_ok,t2160_ok,t2161_ok,t2162_ok,t2163_ok,t2164_ok]
  decide +kernel
def t429 : CertTree := (.dual 9998 [(247,p 0x555292814939344d1483162882),(185,p 0x555292814939344b1483162882),(617,p 0x555292814939344b1483122082),(247,p 0x555292814939144b1483122082),(185,p 0x55529281493913cb1483122082),(62,p 0x2a4a5214a50e1882)] [])
theorem t429_ok : checkTreeNode 11 72 5 [1,0,2,0,0,0,4,3,0,0] [] [] t429 = true := by
  decide +kernel
def t428 : CertTree := (.branch false t2151 [(1,t2152),(3,t2153),(4,t2154),(6,t2155),(8,t2156),(9,t2157)])
theorem t428_ok : checkTreeNode 11 72 5 [1,0,2,0,0,4,0,3,0,0] [] [] t428 = true := by
  dsimp only [t428, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t2151_ok,t2152_ok,t2153_ok,t2154_ok,t2155_ok,t2156_ok,t2157_ok]
  decide +kernel
end Pure11L72
