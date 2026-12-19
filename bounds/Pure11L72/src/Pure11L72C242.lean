import Pure11L72C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000

namespace Pure11L72
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge
open LeapsInBounds.Golomb
def t217698 : CertTree := (.conflictDup 3 6 6 10)
theorem t217698_ok : checkTreeNode 11 72 14 [2,0,1,10,9,6,13,4,3,5] [] [] t217698 = true := by
  decide +kernel
def t217697 : CertTree := (.conflictDup 0 2 4 6)
theorem t217697_ok : checkTreeNode 11 72 14 [2,13,1,10,9,6,0,4,3,5] [] [] t217697 = true := by
  decide +kernel
def t217696 : CertTree := (.dual 30 [(1,p 0x54a39841ca1ce4162882),(2,p 0x2a41cc1ce5122082),(2,p 0xf1ce60e1882),(1,p 0x1ce70a1082)] [])
theorem t217696_ok : checkTreeNode 11 72 14 [2,0,1,10,9,6,0,4,3,5] [13] [] t217696 = true := by
  decide +kernel
def t217695 : CertTree := (.conflictDup 3 5 6 9)
theorem t217695_ok : checkTreeNode 11 72 14 [2,0,1,9,11,6,13,4,3,5] [] [] t217695 = true := by
  decide +kernel
def t217694 : CertTree := (.dual 2 [(2,p 0x39ce)] [])
theorem t217694_ok : checkTreeNode 11 72 14 [2,13,1,9,11,6,0,4,3,5] [] [] t217694 = true := by
  decide +kernel
def t217693 : CertTree := (.dual 30 [(1,p 0x54a39841ca1ce4162882),(2,p 0x2a41cc1ce5122082),(2,p 0xf1ce60e1882),(1,p 0x1ce70a1082)] [])
theorem t217693_ok : checkTreeNode 11 72 14 [2,0,1,9,11,6,0,4,3,5] [13] [] t217693 = true := by
  decide +kernel
def t217692 : CertTree := (.conflictDup 3 6 6 10)
theorem t217692_ok : checkTreeNode 11 72 14 [2,0,1,10,6,9,13,4,3,5] [] [] t217692 = true := by
  decide +kernel
def t217691 : CertTree := (.conflictDup 0 2 4 6)
theorem t217691_ok : checkTreeNode 11 72 14 [2,13,1,10,6,9,0,4,3,5] [] [] t217691 = true := by
  decide +kernel
def t217690 : CertTree := (.dual 30 [(1,p 0x54a39841ca1ce4162882),(2,p 0x2a41cc1ce5122082),(2,p 0xf1ce60e1882),(1,p 0x1ce70a1082)] [])
theorem t217690_ok : checkTreeNode 11 72 14 [2,0,1,10,6,9,0,4,3,5] [13] [] t217690 = true := by
  decide +kernel
def t203253 : CertTree := (.branch false t217696 [(1,t217697),(6,t217698)])
theorem t203253_ok : checkTreeNode 11 72 13 [2,0,1,10,9,6,0,4,3,5] [] [] t203253 = true := by
  dsimp only [t203253, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t217696_ok,t217697_ok,t217698_ok]
  decide +kernel
def t203252 : CertTree := (.branch false t217693 [(1,t217694),(6,t217695)])
theorem t203252_ok : checkTreeNode 11 72 13 [2,0,1,9,11,6,0,4,3,5] [] [] t203252 = true := by
  dsimp only [t203252, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t217693_ok,t217694_ok,t217695_ok]
  decide +kernel
def t203251 : CertTree := (.branch false t217690 [(1,t217691),(6,t217692)])
theorem t203251_ok : checkTreeNode 11 72 13 [2,0,1,10,6,9,0,4,3,5] [] [] t203251 = true := by
  dsimp only [t203251, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t217690_ok,t217691_ok,t217692_ok]
  decide +kernel
def t177138 : CertTree := (.advance 7 10 t203253)
theorem t177138_ok : checkTreeNode 11 72 12 [2,0,1,10,9,6,0,4,3,5] [] [] t177138 = true := by
  dsimp only [t177138, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t203253_ok]
  decide +kernel
def t177137 : CertTree := (.dual 10002 [(833,p 0x1a314818a3122082),(834,p 0x1a314814a3122082)] [])
theorem t177137_ok : checkTreeNode 11 72 12 [2,0,1,9,0,6,11,4,3,5] [] [] t177137 = true := by
  decide +kernel
def t177136 : CertTree := (.advance 7 10 t203252)
theorem t177136_ok : checkTreeNode 11 72 12 [2,0,1,9,11,6,0,4,3,5] [] [] t177136 = true := by
  dsimp only [t177136, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t203252_ok]
  decide +kernel
def t177135 : CertTree := (.conflictDup 1 3 7 10)
theorem t177135_ok : checkTreeNode 11 72 12 [2,11,1,9,0,6,0,4,3,5] [] [] t177135 = true := by
  decide +kernel
def t177134 : CertTree := (.dual 30 [(1,p 0x1528e622394818a3162882),(2,p 0x1520e61e314814a3122082),(2,p 0x78e730d14a40e1882),(1,p 0x39ce14a50a1082)] [])
theorem t177134_ok : checkTreeNode 11 72 12 [2,0,1,9,0,6,0,4,3,5] [11] [] t177134 = true := by
  decide +kernel
def t177133 : CertTree := (.advance 7 10 t203251)
theorem t177133_ok : checkTreeNode 11 72 12 [2,0,1,10,6,9,0,4,3,5] [] [] t177133 = true := by
  dsimp only [t177133, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t203251_ok]
  decide +kernel
def t142703 : CertTree := (.dual 10000 [(714,p 0xd1883122082),(1429,p 0xb10830e1882)] [])
theorem t142703_ok : checkTreeNode 11 72 11 [2,0,1,0,9,6,10,4,3,5] [] [] t142703 = true := by
  decide +kernel
def t142702 : CertTree := (.advance 2 4 t177138)
theorem t142702_ok : checkTreeNode 11 72 11 [2,0,1,10,9,6,0,4,3,5] [] [] t142702 = true := by
  dsimp only [t142702, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t177138_ok]
  decide +kernel
def t142701 : CertTree := (.conflictDup 0 2 7 10)
theorem t142701_ok : checkTreeNode 11 72 11 [2,10,1,0,9,6,0,4,3,5] [] [] t142701 = true := by
  decide +kernel
def t142700 : CertTree := (.dual 30 [(1,p 0x1528e610728f1883162882),(2,p 0x1520e60e728d1483122082),(2,p 0x1e39cc14840e1882),(1,p 0x39ce10840a1082)] [])
theorem t142700_ok : checkTreeNode 11 72 11 [2,0,1,0,9,6,0,4,3,5] [10] [] t142700 = true := by
  decide +kernel
def t142699 : CertTree := (.branch false t177134 [(1,t177135),(4,t177136),(6,t177137)])
theorem t142699_ok : checkTreeNode 11 72 11 [2,0,1,9,0,6,0,4,3,5] [] [] t142699 = true := by
  dsimp only [t142699, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t177134_ok,t177135_ok,t177136_ok,t177137_ok]
  decide +kernel
def t142698 : CertTree := (.dual 10000 [(714,p 0xd1883122082),(1429,p 0xb10830e1882)] [])
theorem t142698_ok : checkTreeNode 11 72 11 [2,0,1,0,6,9,10,4,3,5] [] [] t142698 = true := by
  decide +kernel
def t142697 : CertTree := (.advance 2 4 t177133)
theorem t142697_ok : checkTreeNode 11 72 11 [2,0,1,10,6,9,0,4,3,5] [] [] t142697 = true := by
  dsimp only [t142697, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t177133_ok]
  decide +kernel
def t142696 : CertTree := (.conflictDup 0 2 7 10)
theorem t142696_ok : checkTreeNode 11 72 11 [2,10,1,0,6,9,0,4,3,5] [] [] t142696 = true := by
  decide +kernel
def t142695 : CertTree := (.dual 30 [(1,p 0x1528e610728f1883162882),(2,p 0x1520e60e728d1483122082),(2,p 0x1e39cc14840e1882),(1,p 0x39ce10840a1082)] [])
theorem t142695_ok : checkTreeNode 11 72 11 [2,0,1,0,6,9,0,4,3,5] [10] [] t142695 = true := by
  decide +kernel
def t142694 : CertTree := (.conflictDup 5 7 7 9)
theorem t142694_ok : checkTreeNode 11 72 11 [2,0,1,6,0,9,4,10,3,5] [] [] t142694 = true := by
  decide +kernel
def t142693 : CertTree := (.dual 10003 [(714,p 0x2a520e2106162882),(715,p 0x2a520e2106122082)] [])
theorem t142693_ok : checkTreeNode 11 72 11 [2,0,1,6,10,9,4,0,3,5] [] [] t142693 = true := by
  decide +kernel
def t142692 : CertTree := (.conflictDup 0 3 5 7)
theorem t142692_ok : checkTreeNode 11 72 11 [2,10,1,6,0,9,4,0,3,5] [] [] t142692 = true := by
  decide +kernel
def t142691 : CertTree := (.dual 30 [(1,p 0x2a520e290622394818a3162882),(2,p 0x2a520e21061e314814a3122082),(2,p 0x14840d14a40e1882),(1,p 0x14a50a1082)] [])
theorem t142691_ok : checkTreeNode 11 72 11 [2,0,1,6,0,9,4,0,3,5] [10] [] t142691 = true := by
  decide +kernel
def t142690 : CertTree := (.conflictDup 5 7 7 10)
theorem t142690_ok : checkTreeNode 11 72 11 [2,0,1,0,7,4,10,6,3,5] [] [] t142690 = true := by
  decide +kernel
def t142689 : CertTree := (.conflictDup 2 4 4 6)
theorem t142689_ok : checkTreeNode 11 72 11 [2,0,1,10,7,4,0,6,3,5] [] [] t142689 = true := by
  decide +kernel
def t142688 : CertTree := (.conflictDup 1 3 4 6)
theorem t142688_ok : checkTreeNode 11 72 11 [2,10,1,0,7,4,0,6,3,5] [] [] t142688 = true := by
  decide +kernel
def t142687 : CertTree := (.dual 30 [(1,p 0x1528e610728f1883162882),(2,p 0x1520e60e728d1483122082),(2,p 0x1e39cc14840e1882),(1,p 0x39ce10840a1082)] [])
theorem t142687_ok : checkTreeNode 11 72 11 [2,0,1,0,7,4,0,6,3,5] [10] [] t142687 = true := by
  decide +kernel
def t142686 : CertTree := (.conflictDup 5 7 7 9)
theorem t142686_ok : checkTreeNode 11 72 11 [2,0,1,6,0,4,9,10,3,5] [] [] t142686 = true := by
  decide +kernel
def t142685 : CertTree := (.dual 5001 [(682,p 0x2a520e2106122082),(227,p 0x21080e1882)] [])
theorem t142685_ok : checkTreeNode 11 72 11 [2,0,1,6,10,4,9,0,3,5] [] [] t142685 = true := by
  decide +kernel
def t142684 : CertTree := (.conflictDup 0 3 5 7)
theorem t142684_ok : checkTreeNode 11 72 11 [2,10,1,6,0,4,9,0,3,5] [] [] t142684 = true := by
  decide +kernel
def t142683 : CertTree := (.dual 30 [(1,p 0x2a520e290622394818a3162882),(2,p 0x2a520e21061e314814a3122082),(2,p 0x14840d14a40e1882),(1,p 0x14a50a1082)] [])
theorem t142683_ok : checkTreeNode 11 72 11 [2,0,1,6,0,4,9,0,3,5] [10] [] t142683 = true := by
  decide +kernel
def t142682 : CertTree := (.conflictDup 5 7 7 10)
theorem t142682_ok : checkTreeNode 11 72 11 [2,0,1,0,7,4,10,5,3,6] [] [] t142682 = true := by
  decide +kernel
def t142681 : CertTree := (.conflictDup 2 4 4 6)
theorem t142681_ok : checkTreeNode 11 72 11 [2,0,1,10,7,4,0,5,3,6] [] [] t142681 = true := by
  decide +kernel
def t142680 : CertTree := (.conflictDup 1 3 4 6)
theorem t142680_ok : checkTreeNode 11 72 11 [2,10,1,0,7,4,0,5,3,6] [] [] t142680 = true := by
  decide +kernel
def t142679 : CertTree := (.dual 30 [(1,p 0x1528e610728f1883162882),(2,p 0x1520e60e728d1483122082),(2,p 0x1e39cc14840e1882),(1,p 0x39ce10840a1082)] [])
theorem t142679_ok : checkTreeNode 11 72 11 [2,0,1,0,7,4,0,5,3,6] [10] [] t142679 = true := by
  decide +kernel
def t103260 : CertTree := (.dual 9998 [(247,p 0x44d1483162882),(185,p 0x44b1483162882),(864,p 0x44b1483122082),(185,p 0x3cb1483122082),(62,p 0x14a50e1882)] [])
theorem t103260_ok : checkTreeNode 11 72 10 [2,0,1,0,0,6,9,4,3,5] [] [] t103260 = true := by
  decide +kernel
def t103259 : CertTree := (.branch false t142700 [(1,t142701),(3,t142702),(6,t142703)])
theorem t103259_ok : checkTreeNode 11 72 10 [2,0,1,0,9,6,0,4,3,5] [] [] t103259 = true := by
  dsimp only [t103259, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t142700_ok,t142701_ok,t142702_ok,t142703_ok]
  decide +kernel
def t103258 : CertTree := (.advance 2 4 t142699)
theorem t103258_ok : checkTreeNode 11 72 10 [2,0,1,9,0,6,0,4,3,5] [] [] t103258 = true := by
  dsimp only [t103258, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t142699_ok]
  decide +kernel
def t103257 : CertTree := (.conflictDup 0 3 7 10)
theorem t103257_ok : checkTreeNode 11 72 10 [2,9,1,0,0,6,0,4,3,5] [] [] t103257 = true := by
  decide +kernel
def t103256 : CertTree := (.dual 30 [(1,p 0x2a51cc44f1883162882),(2,p 0x2a41cc3cd1483122082),(2,p 0x78e730d14840e1882),(1,p 0xe738b10840a1082)] [])
theorem t103256_ok : checkTreeNode 11 72 10 [2,0,1,0,0,6,0,4,3,5] [9] [] t103256 = true := by
  decide +kernel
def t103255 : CertTree := (.dual 8 [(1,p 0x98e628b14830e1882),(1,p 0x68c628b14830e1882)] [])
theorem t103255_ok : checkTreeNode 11 72 10 [2,0,1,0,6,0,9,4,3,5] [] [] t103255 = true := by
  decide +kernel
def t103254 : CertTree := (.branch false t142695 [(1,t142696),(3,t142697),(6,t142698)])
theorem t103254_ok : checkTreeNode 11 72 10 [2,0,1,0,6,9,0,4,3,5] [] [] t103254 = true := by
  dsimp only [t103254, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t142695_ok,t142696_ok,t142697_ok,t142698_ok]
  decide +kernel
def t103253 : CertTree := (.dual 10002 [(417,p 0x154c6314318818c3122082),(625,p 0x55118c50e1882),(833,p 0x4cd18c50e1882),(417,p 0x44d18c50e1882),(2083,p 0x318c)] [])
theorem t103253_ok : checkTreeNode 11 72 10 [2,0,1,9,6,0,0,4,3,5] [] [] t103253 = true := by
  decide +kernel
def t103252 : CertTree := (.conflictDup 0 3 7 10)
theorem t103252_ok : checkTreeNode 11 72 10 [2,9,1,0,6,0,0,4,3,5] [] [] t103252 = true := by
  decide +kernel
def t103251 : CertTree := (.dual 30 [(1,p 0x2aa90628f1883162882),(2,p 0x2a88e628d1483122082),(2,p 0x79e318a14840e1882),(1,p 0x1e318c10840a1082)] [])
theorem t103251_ok : checkTreeNode 11 72 10 [2,0,1,0,6,0,0,4,3,5] [9] [] t103251 = true := by
  decide +kernel
def t103250 : CertTree := (.conflictDup 4 7 7 10)
theorem t103250_ok : checkTreeNode 11 72 10 [2,0,1,0,7,6,4,9,3,5] [] [] t103250 = true := by
  decide +kernel
def t103249 : CertTree := (.conflictDup 2 4 5 7)
theorem t103249_ok : checkTreeNode 11 72 10 [2,0,1,9,7,6,4,0,3,5] [] [] t103249 = true := by
  decide +kernel
def t103248 : CertTree := (.conflictDup 1 3 5 7)
theorem t103248_ok : checkTreeNode 11 72 10 [2,9,1,0,7,6,4,0,3,5] [] [] t103248 = true := by
  decide +kernel
def t103247 : CertTree := (.dual 30 [(1,p 0x2a520e290610828f1883162882),(2,p 0x15290710830d1483122082),(2,p 0x521014840e1882),(1,p 0x10840a1082)] [])
theorem t103247_ok : checkTreeNode 11 72 10 [2,0,1,0,7,6,4,0,3,5] [9] [] t103247 = true := by
  decide +kernel
def t103246 : CertTree := (.conflictDup 4 7 7 10)
theorem t103246_ok : checkTreeNode 11 72 10 [2,0,1,0,6,7,4,9,3,5] [] [] t103246 = true := by
  decide +kernel
def t103245 : CertTree := (.dual 30 [(1,p 0x54a41c520c2105162882),(2,p 0x2a520e2106122082),(2,p 0x29080e1882),(1,p 0xa1082)] [])
theorem t103245_ok : checkTreeNode 11 72 10 [2,0,1,9,6,7,4,0,3,5] [] [] t103245 = true := by
  decide +kernel
def t103244 : CertTree := (.conflictDup 0 2 5 7)
theorem t103244_ok : checkTreeNode 11 72 10 [2,9,1,0,6,7,4,0,3,5] [] [] t103244 = true := by
  decide +kernel
def t103243 : CertTree := (.dual 30 [(1,p 0x2a520e290610828f1883162882),(2,p 0x15290710830d1483122082),(2,p 0x521014840e1882),(1,p 0x10840a1082)] [])
theorem t103243_ok : checkTreeNode 11 72 10 [2,0,1,0,6,7,4,0,3,5] [9] [] t103243 = true := by
  decide +kernel
def t103242 : CertTree := (.dual 10002 [(833,p 0x99a314818a3122082),(834,p 0x89a314814a3122082)] [])
theorem t103242_ok : checkTreeNode 11 72 10 [2,0,1,6,0,0,4,9,3,5] [] [] t103242 = true := by
  decide +kernel
def t103241 : CertTree := (.branch false t142691 [(1,t142692),(4,t142693),(7,t142694)])
theorem t103241_ok : checkTreeNode 11 72 10 [2,0,1,6,0,9,4,0,3,5] [] [] t103241 = true := by
  dsimp only [t103241, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t142691_ok,t142692_ok,t142693_ok,t142694_ok]
  decide +kernel
def t103240 : CertTree := (.dual 10000 [(833,p 0x2a520e4c731439881cc3162882),(556,p 0xa94838f18c5122082)] [])
theorem t103240_ok : checkTreeNode 11 72 10 [2,0,1,6,9,0,4,0,3,5] [] [] t103240 = true := by
  decide +kernel
def t103239 : CertTree := (.dual 1 [(1,p 0x21081a294a)] [])
theorem t103239_ok : checkTreeNode 11 72 10 [2,9,1,6,0,0,4,0,3,5] [] [] t103239 = true := by
  decide +kernel
def t103238 : CertTree := (.dual 30 [(1,p 0x54a41caa2394818a3162882),(2,p 0x54a41c89e314814a3122082),(2,p 0x52103cd14a40e1882),(1,p 0xd14a50a1082)] [])
theorem t103238_ok : checkTreeNode 11 72 10 [2,0,1,6,0,0,4,0,3,5] [9] [] t103238 = true := by
  decide +kernel
def t103237 : CertTree := (.branch false t142687 [(1,t142688),(3,t142689),(6,t142690)])
theorem t103237_ok : checkTreeNode 11 72 10 [2,0,1,0,7,4,0,6,3,5] [] [] t103237 = true := by
  dsimp only [t103237, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t142687_ok,t142688_ok,t142689_ok,t142690_ok]
  decide +kernel
def t103236 : CertTree := (.conflictDup 4 7 7 10)
theorem t103236_ok : checkTreeNode 11 72 10 [2,0,1,0,7,4,6,9,3,5] [] [] t103236 = true := by
  decide +kernel
def t103235 : CertTree := (.conflictDup 2 4 5 7)
theorem t103235_ok : checkTreeNode 11 72 10 [2,0,1,9,7,4,6,0,3,5] [] [] t103235 = true := by
  decide +kernel
def t103234 : CertTree := (.conflictDup 1 3 5 7)
theorem t103234_ok : checkTreeNode 11 72 10 [2,9,1,0,7,4,6,0,3,5] [] [] t103234 = true := by
  decide +kernel
def t103233 : CertTree := (.dual 30 [(1,p 0x2a520e290610828f1883162882),(2,p 0x15290710830d1483122082),(2,p 0x521014840e1882),(1,p 0x10840a1082)] [])
theorem t103233_ok : checkTreeNode 11 72 10 [2,0,1,0,7,4,6,0,3,5] [9] [] t103233 = true := by
  decide +kernel
def t103232 : CertTree := (.conflictDup 4 7 7 10)
theorem t103232_ok : checkTreeNode 11 72 10 [2,0,1,0,6,4,7,9,3,5] [] [] t103232 = true := by
  decide +kernel
def t103231 : CertTree := (.conflictDup 2 4 4 6)
theorem t103231_ok : checkTreeNode 11 72 10 [2,0,1,9,6,4,7,0,3,5] [] [] t103231 = true := by
  decide +kernel
def t103230 : CertTree := (.conflictDup 0 2 5 7)
theorem t103230_ok : checkTreeNode 11 72 10 [2,9,1,0,6,4,7,0,3,5] [] [] t103230 = true := by
  decide +kernel
def t103229 : CertTree := (.dual 30 [(1,p 0x2a520e290610828f1883162882),(2,p 0x15290710830d1483122082),(2,p 0x521014840e1882),(1,p 0x10840a1082)] [])
theorem t103229_ok : checkTreeNode 11 72 10 [2,0,1,0,6,4,7,0,3,5] [9] [] t103229 = true := by
  decide +kernel
def t103228 : CertTree := (.dual 10002 [(833,p 0x1524e61a314818a3122082),(834,p 0x1320e61a314818a3122082)] [])
theorem t103228_ok : checkTreeNode 11 72 10 [2,0,1,6,0,4,0,9,3,5] [] [] t103228 = true := by
  decide +kernel
def t103227 : CertTree := (.branch false t142683 [(1,t142684),(4,t142685),(7,t142686)])
theorem t103227_ok : checkTreeNode 11 72 10 [2,0,1,6,0,4,9,0,3,5] [] [] t103227 = true := by
  dsimp only [t103227, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t142683_ok,t142684_ok,t142685_ok,t142686_ok]
  decide +kernel
def t103226 : CertTree := (.dual 10000 [(385,p 0x2aa92730739439c81ce3162882),(1153,p 0x55320e6122082),(385,p 0x39ce)] [])
theorem t103226_ok : checkTreeNode 11 72 10 [2,0,1,6,9,4,0,0,3,5] [] [] t103226 = true := by
  decide +kernel
def t103225 : CertTree := (.dual 5 [(1,p 0x5511ce61a2948),(1,p 0x44739c294a),(1,p 0x739c294a)] [])
theorem t103225_ok : checkTreeNode 11 72 10 [2,9,1,6,0,4,0,0,3,5] [] [] t103225 = true := by
  decide +kernel
def t103224 : CertTree := (.dual 30 [(1,p 0x55528e622394818a3162882),(2,p 0x55520e61e314814a3122082),(2,p 0x2a78e730d14a40e1882),(1,p 0x39ce14a50a1082)] [])
theorem t103224_ok : checkTreeNode 11 72 10 [2,0,1,6,0,4,0,0,3,5] [9] [] t103224 = true := by
  decide +kernel
def t103223 : CertTree := (.branch false t142679 [(1,t142680),(3,t142681),(6,t142682)])
theorem t103223_ok : checkTreeNode 11 72 10 [2,0,1,0,7,4,0,5,3,6] [] [] t103223 = true := by
  dsimp only [t103223, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t142679_ok,t142680_ok,t142681_ok,t142682_ok]
  decide +kernel
def t64057 : CertTree := (.branch false t103256 [(1,t103257),(3,t103258),(4,t103259),(6,t103260)])
theorem t64057_ok : checkTreeNode 11 72 9 [2,0,1,0,0,6,0,4,3,5] [] [] t64057 = true := by
  dsimp only [t64057, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t103256_ok,t103257_ok,t103258_ok,t103259_ok,t103260_ok]
  decide +kernel
def t64056 : CertTree := (.branch false t103251 [(1,t103252),(3,t103253),(5,t103254),(6,t103255)])
theorem t64056_ok : checkTreeNode 11 72 9 [2,0,1,0,6,0,0,4,3,5] [] [] t64056 = true := by
  dsimp only [t64056, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t103251_ok,t103252_ok,t103253_ok,t103254_ok,t103255_ok]
  decide +kernel
def t64055 : CertTree := (.conflictDup 5 7 7 10)
theorem t64055_ok : checkTreeNode 11 72 9 [2,0,1,0,0,5,8,4,3,6] [] [] t64055 = true := by
  decide +kernel
def t64054 : CertTree := (.conflictDup 4 6 7 10)
theorem t64054_ok : checkTreeNode 11 72 9 [2,0,1,0,8,5,0,4,3,6] [] [] t64054 = true := by
  decide +kernel
def t64053 : CertTree := (.conflictDup 2 4 8 10)
theorem t64053_ok : checkTreeNode 11 72 9 [2,0,1,8,0,5,0,4,3,6] [] [] t64053 = true := by
  decide +kernel
def t64052 : CertTree := (.conflictDup 1 3 8 10)
theorem t64052_ok : checkTreeNode 11 72 9 [2,8,1,0,0,5,0,4,3,6] [] [] t64052 = true := by
  decide +kernel
def t64051 : CertTree := (.dual 30 [(1,p 0x2a51cc44f1883162882),(2,p 0x2a41cc3cd1483122082),(2,p 0x78e730d14840e1882),(1,p 0xe738b10840a1082)] [])
theorem t64051_ok : checkTreeNode 11 72 9 [2,0,1,0,0,5,0,4,3,6] [8] [] t64051 = true := by
  decide +kernel
def t64050 : CertTree := (.dual 16 [(1,p 0x990628b14830e1882),(3,p 0x78c628b14830e1882)] [])
theorem t64050_ok : checkTreeNode 11 72 9 [2,0,1,0,5,0,8,4,3,6] [] [] t64050 = true := by
  decide +kernel
def t64049 : CertTree := (.conflictDup 4 6 7 10)
theorem t64049_ok : checkTreeNode 11 72 9 [2,0,1,0,5,8,0,4,3,6] [] [] t64049 = true := by
  decide +kernel
def t64048 : CertTree := (.conflictDup 2 4 8 10)
theorem t64048_ok : checkTreeNode 11 72 9 [2,0,1,8,5,0,0,4,3,6] [] [] t64048 = true := by
  decide +kernel
def t64047 : CertTree := (.conflictDup 1 3 8 10)
theorem t64047_ok : checkTreeNode 11 72 9 [2,8,1,0,5,0,0,4,3,6] [] [] t64047 = true := by
  decide +kernel
def t64046 : CertTree := (.dual 30 [(1,p 0x2aa90628f1883162882),(2,p 0x2a88e628d1483122082),(2,p 0x79e318a14840e1882),(1,p 0x1e318c10840a1082)] [])
theorem t64046_ok : checkTreeNode 11 72 9 [2,0,1,0,5,0,0,4,3,6] [8] [] t64046 = true := by
  decide +kernel
def t64045 : CertTree := (.branch false t103247 [(1,t103248),(3,t103249),(7,t103250)])
theorem t64045_ok : checkTreeNode 11 72 9 [2,0,1,0,7,6,4,0,3,5] [] [] t64045 = true := by
  dsimp only [t64045, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t103247_ok,t103248_ok,t103249_ok,t103250_ok]
  decide +kernel
def t64044 : CertTree := (.branch false t103243 [(1,t103244),(3,t103245),(7,t103246)])
theorem t64044_ok : checkTreeNode 11 72 9 [2,0,1,0,6,7,4,0,3,5] [] [] t64044 = true := by
  dsimp only [t64044, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t103243_ok,t103244_ok,t103245_ok,t103246_ok]
  decide +kernel
def t64043 : CertTree := (.branch false t103238 [(1,t103239),(4,t103240),(5,t103241),(7,t103242)])
theorem t64043_ok : checkTreeNode 11 72 9 [2,0,1,6,0,0,4,0,3,5] [] [] t64043 = true := by
  dsimp only [t64043, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t103238_ok,t103239_ok,t103240_ok,t103241_ok,t103242_ok]
  decide +kernel
def t64042 : CertTree := (.conflictDup 5 7 7 9)
theorem t64042_ok : checkTreeNode 11 72 9 [2,0,1,0,5,7,4,8,3,6] [] [] t64042 = true := by
  decide +kernel
def t64041 : CertTree := (.conflictDup 2 4 8 10)
theorem t64041_ok : checkTreeNode 11 72 9 [2,0,1,8,5,7,4,0,3,6] [] [] t64041 = true := by
  decide +kernel
def t64040 : CertTree := (.conflictDup 1 3 8 10)
theorem t64040_ok : checkTreeNode 11 72 9 [2,8,1,0,5,7,4,0,3,6] [] [] t64040 = true := by
  decide +kernel
def t64039 : CertTree := (.dual 30 [(1,p 0x2a520e290610828f1883162882),(2,p 0x15290710830d1483122082),(2,p 0x521014840e1882),(1,p 0x10840a1082)] [])
theorem t64039_ok : checkTreeNode 11 72 9 [2,0,1,0,5,7,4,0,3,6] [8] [] t64039 = true := by
  decide +kernel
def t64038 : CertTree := (.advance 7 9 t103237)
theorem t64038_ok : checkTreeNode 11 72 9 [2,0,1,0,7,4,0,6,3,5] [] [] t64038 = true := by
  dsimp only [t64038, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t103237_ok]
  decide +kernel
def t64037 : CertTree := (.branch false t103233 [(1,t103234),(3,t103235),(7,t103236)])
theorem t64037_ok : checkTreeNode 11 72 9 [2,0,1,0,7,4,6,0,3,5] [] [] t64037 = true := by
  dsimp only [t64037, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t103233_ok,t103234_ok,t103235_ok,t103236_ok]
  decide +kernel
def t64036 : CertTree := (.branch false t103229 [(1,t103230),(3,t103231),(7,t103232)])
theorem t64036_ok : checkTreeNode 11 72 9 [2,0,1,0,6,4,7,0,3,5] [] [] t64036 = true := by
  dsimp only [t64036, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t103229_ok,t103230_ok,t103231_ok,t103232_ok]
  decide +kernel
def t64035 : CertTree := (.branch false t103224 [(1,t103225),(4,t103226),(6,t103227),(7,t103228)])
theorem t64035_ok : checkTreeNode 11 72 9 [2,0,1,6,0,4,0,0,3,5] [] [] t64035 = true := by
  dsimp only [t64035, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t103224_ok,t103225_ok,t103226_ok,t103227_ok,t103228_ok]
  decide +kernel
def t64034 : CertTree := (.advance 8 10 t103223)
theorem t64034_ok : checkTreeNode 11 72 9 [2,0,1,0,7,4,0,5,3,6] [] [] t64034 = true := by
  dsimp only [t64034, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t103223_ok]
  decide +kernel
def t32991 : CertTree := (.advance 8 10 t64057)
theorem t32991_ok : checkTreeNode 11 72 8 [2,0,1,0,0,6,0,4,3,5] [] [] t32991 = true := by
  dsimp only [t32991, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t64057_ok]
  decide +kernel
def t32990 : CertTree := (.advance 8 10 t64056)
theorem t32990_ok : checkTreeNode 11 72 8 [2,0,1,0,6,0,0,4,3,5] [] [] t32990 = true := by
  dsimp only [t32990, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t64056_ok]
  decide +kernel
def t32989 : CertTree := (.branch false t64051 [(1,t64052),(3,t64053),(4,t64054),(6,t64055)])
theorem t32989_ok : checkTreeNode 11 72 8 [2,0,1,0,0,5,0,4,3,6] [] [] t32989 = true := by
  dsimp only [t32989, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t64051_ok,t64052_ok,t64053_ok,t64054_ok,t64055_ok]
  decide +kernel
def t32988 : CertTree := (.branch false t64046 [(1,t64047),(3,t64048),(5,t64049),(6,t64050)])
theorem t32988_ok : checkTreeNode 11 72 8 [2,0,1,0,5,0,0,4,3,6] [] [] t32988 = true := by
  dsimp only [t32988, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t64046_ok,t64047_ok,t64048_ok,t64049_ok,t64050_ok]
  decide +kernel
def t32987 : CertTree := (.conflictDup 5 7 7 9)
theorem t32987_ok : checkTreeNode 11 72 8 [2,0,1,0,0,6,4,7,3,5] [] [] t32987 = true := by
  decide +kernel
def t32986 : CertTree := (.advance 8 10 t64045)
theorem t32986_ok : checkTreeNode 11 72 8 [2,0,1,0,7,6,4,0,3,5] [] [] t32986 = true := by
  dsimp only [t32986, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t64045_ok]
  decide +kernel
def t32985 : CertTree := (.conflictDup 2 4 8 10)
theorem t32985_ok : checkTreeNode 11 72 8 [2,0,1,7,0,6,4,0,3,5] [] [] t32985 = true := by
  decide +kernel
def t32984 : CertTree := (.conflictDup 1 3 8 10)
theorem t32984_ok : checkTreeNode 11 72 8 [2,7,1,0,0,6,4,0,3,5] [] [] t32984 = true := by
  decide +kernel
def t32983 : CertTree := (.dual 30 [(1,p 0x54a41c520c44f1883162882),(2,p 0x54a41c420c3cd1483122082),(2,p 0x14840d14840e1882),(1,p 0xb10840a1082)] [])
theorem t32983_ok : checkTreeNode 11 72 8 [2,0,1,0,0,6,4,0,3,5] [7] [] t32983 = true := by
  decide +kernel
def t32982 : CertTree := (.dual 20 [(4,p 0x88e628b14830e1882),(1,p 0xb14830e1882)] [])
theorem t32982_ok : checkTreeNode 11 72 8 [2,0,1,0,6,0,4,7,3,5] [] [] t32982 = true := by
  decide +kernel
def t32981 : CertTree := (.advance 8 10 t64044)
theorem t32981_ok : checkTreeNode 11 72 8 [2,0,1,0,6,7,4,0,3,5] [] [] t32981 = true := by
  dsimp only [t32981, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t64044_ok]
  decide +kernel
def t32980 : CertTree := (.conflictDup 2 4 8 10)
theorem t32980_ok : checkTreeNode 11 72 8 [2,0,1,7,6,0,4,0,3,5] [] [] t32980 = true := by
  decide +kernel
def t32979 : CertTree := (.conflictDup 1 3 8 10)
theorem t32979_ok : checkTreeNode 11 72 8 [2,7,1,0,6,0,4,0,3,5] [] [] t32979 = true := by
  decide +kernel
def t32978 : CertTree := (.dual 30 [(1,p 0x54a41ca90628f1883162882),(2,p 0x54a41c88e628d1483122082),(2,p 0x29081e318a14840e1882),(1,p 0x318c10840a1082)] [])
theorem t32978_ok : checkTreeNode 11 72 8 [2,0,1,0,6,0,4,0,3,5] [7] [] t32978 = true := by
  decide +kernel
def t32977 : CertTree := (.advance 8 10 t64043)
theorem t32977_ok : checkTreeNode 11 72 8 [2,0,1,6,0,0,4,0,3,5] [] [] t32977 = true := by
  dsimp only [t32977, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t64043_ok]
  decide +kernel
def t32976 : CertTree := (.dual 20 [(4,p 0x88e628b14830e1882),(1,p 0xb14830e1882)] [])
theorem t32976_ok : checkTreeNode 11 72 8 [2,0,1,0,5,0,4,7,3,6] [] [] t32976 = true := by
  decide +kernel
def t32975 : CertTree := (.branch false t64039 [(1,t64040),(3,t64041),(7,t64042)])
theorem t32975_ok : checkTreeNode 11 72 8 [2,0,1,0,5,7,4,0,3,6] [] [] t32975 = true := by
  dsimp only [t32975, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t64039_ok,t64040_ok,t64041_ok,t64042_ok]
  decide +kernel
def t32974 : CertTree := (.dual 10002 [(476,p 0x2a520e4c831439881cc3162882),(238,p 0x2a520e3c731439881cc3162882),(715,p 0xa94838f1cc5122082)] [])
theorem t32974_ok : checkTreeNode 11 72 8 [2,0,1,7,5,0,4,0,3,6] [] [] t32974 = true := by
  decide +kernel
def t32973 : CertTree := (.conflictDup 0 2 8 10)
theorem t32973_ok : checkTreeNode 11 72 8 [2,7,1,0,5,0,4,0,3,6] [] [] t32973 = true := by
  decide +kernel
def t32972 : CertTree := (.dual 30 [(1,p 0x54a41ca90628f1883162882),(2,p 0x54a41c88e628d1483122082),(2,p 0x29081e318a14840e1882),(1,p 0x318c10840a1082)] [])
theorem t32972_ok : checkTreeNode 11 72 8 [2,0,1,0,5,0,4,0,3,6] [7] [] t32972 = true := by
  decide +kernel
def t32971 : CertTree := (.dual 30 [(1,p 0x44f1883162882),(2,p 0x3cd1483122082),(2,p 0xd14840e1882),(1,p 0xb10840a1082)] [])
theorem t32971_ok : checkTreeNode 11 72 8 [2,0,1,0,0,4,7,6,3,5] [] [] t32971 = true := by
  decide +kernel
def t32970 : CertTree := (.advance 8 10 t64038)
theorem t32970_ok : checkTreeNode 11 72 8 [2,0,1,0,7,4,0,6,3,5] [] [] t32970 = true := by
  dsimp only [t32970, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t64038_ok]
  decide +kernel
def t32969 : CertTree := (.conflictDup 2 4 8 10)
theorem t32969_ok : checkTreeNode 11 72 8 [2,0,1,7,0,4,0,6,3,5] [] [] t32969 = true := by
  decide +kernel
def t32968 : CertTree := (.conflictDup 1 3 8 10)
theorem t32968_ok : checkTreeNode 11 72 8 [2,7,1,0,0,4,0,6,3,5] [] [] t32968 = true := by
  decide +kernel
def t32967 : CertTree := (.dual 30 [(1,p 0x2a51cc44f1883162882),(2,p 0x2a41cc3cd1483122082),(2,p 0x78e730d14840e1882),(1,p 0xe738b10840a1082)] [])
theorem t32967_ok : checkTreeNode 11 72 8 [2,0,1,0,0,4,0,6,3,5] [7] [] t32967 = true := by
  decide +kernel
def t32966 : CertTree := (.conflictDup 5 7 7 9)
theorem t32966_ok : checkTreeNode 11 72 8 [2,0,1,0,0,4,6,7,3,5] [] [] t32966 = true := by
  decide +kernel
def t32965 : CertTree := (.advance 8 10 t64037)
theorem t32965_ok : checkTreeNode 11 72 8 [2,0,1,0,7,4,6,0,3,5] [] [] t32965 = true := by
  dsimp only [t32965, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t64037_ok]
  decide +kernel
def t32964 : CertTree := (.conflictDup 2 4 8 10)
theorem t32964_ok : checkTreeNode 11 72 8 [2,0,1,7,0,4,6,0,3,5] [] [] t32964 = true := by
  decide +kernel
def t32963 : CertTree := (.conflictDup 1 3 8 10)
theorem t32963_ok : checkTreeNode 11 72 8 [2,7,1,0,0,4,6,0,3,5] [] [] t32963 = true := by
  decide +kernel
def t32962 : CertTree := (.dual 30 [(1,p 0x54a41c520c44f1883162882),(2,p 0x54a41c420c3cd1483122082),(2,p 0x14840d14840e1882),(1,p 0xb10840a1082)] [])
theorem t32962_ok : checkTreeNode 11 72 8 [2,0,1,0,0,4,6,0,3,5] [7] [] t32962 = true := by
  decide +kernel
def t32961 : CertTree := (.conflictDup 4 6 7 9)
theorem t32961_ok : checkTreeNode 11 72 8 [2,0,1,0,6,4,0,7,3,5] [] [] t32961 = true := by
  decide +kernel
def t32960 : CertTree := (.advance 8 10 t64036)
theorem t32960_ok : checkTreeNode 11 72 8 [2,0,1,0,6,4,7,0,3,5] [] [] t32960 = true := by
  dsimp only [t32960, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t64036_ok]
  decide +kernel
def t32959 : CertTree := (.conflictDup 2 4 8 10)
theorem t32959_ok : checkTreeNode 11 72 8 [2,0,1,7,6,4,0,0,3,5] [] [] t32959 = true := by
  decide +kernel
def t32958 : CertTree := (.conflictDup 1 3 8 10)
theorem t32958_ok : checkTreeNode 11 72 8 [2,7,1,0,6,4,0,0,3,5] [] [] t32958 = true := by
  decide +kernel
def t32957 : CertTree := (.dual 30 [(1,p 0x55528e610728f1883162882),(2,p 0x55520e60e728d1483122082),(2,p 0xa9e39cc14840e1882),(1,p 0x39ce10840a1082)] [])
theorem t32957_ok : checkTreeNode 11 72 8 [2,0,1,0,6,4,0,0,3,5] [7] [] t32957 = true := by
  decide +kernel
def t32956 : CertTree := (.advance 8 10 t64035)
theorem t32956_ok : checkTreeNode 11 72 8 [2,0,1,6,0,4,0,0,3,5] [] [] t32956 = true := by
  dsimp only [t32956, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t64035_ok]
  decide +kernel
def t32955 : CertTree := (.dual 30 [(1,p 0x44f1883162882),(2,p 0x3cd1483122082),(2,p 0xd14840e1882),(1,p 0xb10840a1082)] [])
theorem t32955_ok : checkTreeNode 11 72 8 [2,0,1,0,0,4,7,5,3,6] [] [] t32955 = true := by
  decide +kernel
def t32954 : CertTree := (.advance 7 9 t64034)
theorem t32954_ok : checkTreeNode 11 72 8 [2,0,1,0,7,4,0,5,3,6] [] [] t32954 = true := by
  dsimp only [t32954, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t64034_ok]
  decide +kernel
def t32953 : CertTree := (.conflictDup 2 4 7 9)
theorem t32953_ok : checkTreeNode 11 72 8 [2,0,1,7,0,4,0,5,3,6] [] [] t32953 = true := by
  decide +kernel
def t32952 : CertTree := (.conflictDup 0 2 8 10)
theorem t32952_ok : checkTreeNode 11 72 8 [2,7,1,0,0,4,0,5,3,6] [] [] t32952 = true := by
  decide +kernel
def t32951 : CertTree := (.dual 30 [(1,p 0x2a51cc44f1883162882),(2,p 0x2a41cc3cd1483122082),(2,p 0x78e730d14840e1882),(1,p 0xe738b10840a1082)] [])
theorem t32951_ok : checkTreeNode 11 72 8 [2,0,1,0,0,4,0,5,3,6] [7] [] t32951 = true := by
  decide +kernel
def t32950 : CertTree := (.conflictDup 4 6 8 10)
theorem t32950_ok : checkTreeNode 11 72 8 [2,0,1,0,6,4,0,5,3,7] [] [] t32950 = true := by
  decide +kernel
def t32949 : CertTree := (.dual 30 [(1,p 0x54a5245290294714a30f1883162882),(2,p 0x2a5292294814a38d1483122082),(2,p 0x54a524529014840e1882),(1,p 0x2a529210840a1082),(9,p 0x5294)] [])
theorem t32949_ok : checkTreeNode 11 72 8 [2,0,1,0,6,4,7,5,3,0] [] [] t32949 = true := by
  decide +kernel
def t32948 : CertTree := (.conflictDup 2 4 7 9)
theorem t32948_ok : checkTreeNode 11 72 8 [2,0,1,7,6,4,0,5,3,0] [] [] t32948 = true := by
  decide +kernel
def t32947 : CertTree := (.conflictDup 1 3 7 9)
theorem t32947_ok : checkTreeNode 11 72 8 [2,7,1,0,6,4,0,5,3,0] [] [] t32947 = true := by
  decide +kernel
def t32946 : CertTree := (.dual 30 [(1,p 0x15294914a41528e610728f1883162882),(2,p 0x15294914a41520e60e728d1483122082),(2,p 0x2a529229481e39cc14840e1882),(1,p 0x54a52439ce10840a1082),(9,p 0x5294)] [])
theorem t32946_ok : checkTreeNode 11 72 8 [2,0,1,0,6,4,0,5,3,0] [7] [] t32946 = true := by
  decide +kernel
def t14209 : CertTree := (.dual 10 [(1,p 0x113cd1483122082),(1,p 0xf34b10830e1882),(1,p 0x1a294a)] [])
theorem t14209_ok : checkTreeNode 11 72 7 [2,0,1,0,0,0,6,4,3,5] [] [] t14209 = true := by
  decide +kernel
def t14208 : CertTree := (.advance 7 9 t32991)
theorem t14208_ok : checkTreeNode 11 72 7 [2,0,1,0,0,6,0,4,3,5] [] [] t14208 = true := by
  dsimp only [t14208, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t32991_ok]
  decide +kernel
def t14207 : CertTree := (.advance 7 9 t32990)
theorem t14207_ok : checkTreeNode 11 72 7 [2,0,1,0,6,0,0,4,3,5] [] [] t14207 = true := by
  dsimp only [t14207, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t32990_ok]
  decide +kernel
def t14206 : CertTree := (.conflictDup 2 4 7 9)
theorem t14206_ok : checkTreeNode 11 72 7 [2,0,1,6,0,0,0,4,3,5] [] [] t14206 = true := by
  decide +kernel
def t14205 : CertTree := (.conflictDup 0 2 8 10)
theorem t14205_ok : checkTreeNode 11 72 7 [2,6,1,0,0,0,0,4,3,5] [] [] t14205 = true := by
  decide +kernel
def t14204 : CertTree := (.dual 30 [(1,p 0x55544f1883162882),(2,p 0x5513cd1483122082),(2,p 0xf3cd14840e1882),(1,p 0xf34b10840a1082)] [])
theorem t14204_ok : checkTreeNode 11 72 7 [2,0,1,0,0,0,0,4,3,5] [6] [] t14204 = true := by
  decide +kernel
def t14203 : CertTree := (.advance 7 9 t32989)
theorem t14203_ok : checkTreeNode 11 72 7 [2,0,1,0,0,5,0,4,3,6] [] [] t14203 = true := by
  dsimp only [t14203, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t32989_ok]
  decide +kernel
def t14202 : CertTree := (.dual 30 [(1,p 0x15294914a40a51c528c44f1883162882),(2,p 0xa94a48a520528e3cd1483122082),(2,p 0x15294914a40d14840e1882),(1,p 0xa94a48b10840a1082),(9,p 0x5294)] [])
theorem t14202_ok : checkTreeNode 11 72 7 [2,0,1,0,0,5,6,4,3,0] [] [] t14202 = true := by
  decide +kernel
def t14201 : CertTree := (.dual 10 [(1,p 0x15294914a41524e610728d1883122082),(1,p 0x2a529229480e738910830e1882),(3,p 0x5294)] [])
theorem t14201_ok : checkTreeNode 11 72 7 [2,0,1,0,6,5,0,4,3,0] [] [] t14201 = true := by
  decide +kernel
def t14200 : CertTree := (.conflictDup 2 4 7 9)
theorem t14200_ok : checkTreeNode 11 72 7 [2,0,1,6,0,5,0,4,3,0] [] [] t14200 = true := by
  decide +kernel
def t14199 : CertTree := (.conflictDup 1 3 7 9)
theorem t14199_ok : checkTreeNode 11 72 7 [2,6,1,0,0,5,0,4,3,0] [] [] t14199 = true := by
  decide +kernel
def t14198 : CertTree := (.dual 30 [(1,p 0x2a529229482a51cc44f1883162882),(2,p 0x2a529229482a41cc3cd1483122082),(2,p 0xa94a48a52078e730d14840e1882),(1,p 0x1529490e738b10840a1082),(9,p 0x5294)] [])
theorem t14198_ok : checkTreeNode 11 72 7 [2,0,1,0,0,5,0,4,3,0] [6] [] t14198 = true := by
  decide +kernel
def t14197 : CertTree := (.advance 7 9 t32988)
theorem t14197_ok : checkTreeNode 11 72 7 [2,0,1,0,5,0,0,4,3,6] [] [] t14197 = true := by
  dsimp only [t14197, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t32988_ok]
  decide +kernel
def t14196 : CertTree := (.dual 9998 [(247,p 0x15294914a40a51c990628d1483162882),(185,p 0x15294914a40a51c990628b1483162882),(617,p 0x15294914a40a51c990628b1483122082),(247,p 0x15294914a40a51c890628b1483122082),(185,p 0x15294914a40a51c88e628b1483122082),(62,p 0x294a0e1882)] [])
theorem t14196_ok : checkTreeNode 11 72 7 [2,0,1,0,5,0,6,4,3,0] [] [] t14196 = true := by
  decide +kernel
def t14195 : CertTree := (.dual 40 [(3,p 0x15294914a41528e612728d1883162882),(1,p 0x2a5292294810738b14830e1882),(2,p 0x2a5292294810738910830e1882),(1,p 0x2a529229480e738910830e1882),(13,p 0x5294)] [])
theorem t14195_ok : checkTreeNode 11 72 7 [2,0,1,0,5,6,0,4,3,0] [] [] t14195 = true := by
  decide +kernel
def t14194 : CertTree := (.conflictDup 2 4 7 9)
theorem t14194_ok : checkTreeNode 11 72 7 [2,0,1,6,5,0,0,4,3,0] [] [] t14194 = true := by
  decide +kernel
def t14193 : CertTree := (.conflictDup 1 3 7 9)
theorem t14193_ok : checkTreeNode 11 72 7 [2,6,1,0,5,0,0,4,3,0] [] [] t14193 = true := by
  decide +kernel
def t14192 : CertTree := (.dual 30 [(1,p 0x2a529229482aa90628f1883162882),(2,p 0x2a529229482a88e628d1483122082),(2,p 0xa94a48a52079e318a14840e1882),(1,p 0x1529491e318c10840a1082),(9,p 0x5294)] [])
theorem t14192_ok : checkTreeNode 11 72 7 [2,0,1,0,5,0,0,4,3,0] [6] [] t14192 = true := by
  decide +kernel
def t14191 : CertTree := (.dual 10 [(1,p 0x113cd1483122082),(1,p 0xf34b10830e1882),(1,p 0x1a294a)] [])
theorem t14191_ok : checkTreeNode 11 72 7 [2,0,1,0,0,0,4,6,3,5] [] [] t14191 = true := by
  decide +kernel
def t14190 : CertTree := (.branch false t32983 [(1,t32984),(3,t32985),(4,t32986),(7,t32987)])
theorem t14190_ok : checkTreeNode 11 72 7 [2,0,1,0,0,6,4,0,3,5] [] [] t14190 = true := by
  dsimp only [t14190, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t32983_ok,t32984_ok,t32985_ok,t32986_ok,t32987_ok]
  decide +kernel
def t14189 : CertTree := (.branch false t32978 [(1,t32979),(3,t32980),(5,t32981),(7,t32982)])
theorem t14189_ok : checkTreeNode 11 72 7 [2,0,1,0,6,0,4,0,3,5] [] [] t14189 = true := by
  dsimp only [t14189, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t32978_ok,t32979_ok,t32980_ok,t32981_ok,t32982_ok]
  decide +kernel
def t14188 : CertTree := (.advance 2 4 t32977)
theorem t14188_ok : checkTreeNode 11 72 7 [2,0,1,6,0,0,4,0,3,5] [] [] t14188 = true := by
  dsimp only [t14188, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t32977_ok]
  decide +kernel
def t14187 : CertTree := (.conflictDup 0 2 8 10)
theorem t14187_ok : checkTreeNode 11 72 7 [2,6,1,0,0,0,4,0,3,5] [] [] t14187 = true := by
  decide +kernel
def t14186 : CertTree := (.dual 30 [(1,p 0xa94839544f1883162882),(2,p 0xa9483913cd1483122082),(2,p 0x52103cd14840e1882),(1,p 0x34b10840a1082)] [])
theorem t14186_ok : checkTreeNode 11 72 7 [2,0,1,0,0,0,4,0,3,5] [6] [] t14186 = true := by
  decide +kernel
def t14185 : CertTree := (.conflictDup 5 7 8 10)
theorem t14185_ok : checkTreeNode 11 72 7 [2,0,1,0,0,5,4,0,3,6] [] [] t14185 = true := by
  decide +kernel
def t14184 : CertTree := (.conflictDup 5 7 7 9)
theorem t14184_ok : checkTreeNode 11 72 7 [2,0,1,0,0,5,4,6,3,0] [] [] t14184 = true := by
  decide +kernel
def t14183 : CertTree := (.dual 9998 [(385,p 0x1529492a520e290614828f1c831a3082),(384,p 0x1529492a520e290614828f1c83162882),(769,p 0x2a529221080e1882)] [])
theorem t14183_ok : checkTreeNode 11 72 7 [2,0,1,0,6,5,4,0,3,0] [] [] t14183 = true := by
  decide +kernel
def t14182 : CertTree := (.dual 10000 [(385,p 0x1529492a520e25061e39481ca3162882),(1153,p 0x1529492a4a0e21061a314814a3122082),(5000,p 0x5294)] [])
theorem t14182_ok : checkTreeNode 11 72 7 [2,0,1,6,0,5,4,0,3,0] [] [] t14182 = true := by
  decide +kernel
def t14181 : CertTree := (.conflictDup 0 3 5 7)
theorem t14181_ok : checkTreeNode 11 72 7 [2,6,1,0,0,5,4,0,3,0] [] [] t14181 = true := by
  decide +kernel
def t14180 : CertTree := (.dual 30 [(1,p 0x2a529254a41c520c44f1883162882),(2,p 0x2a529254a41c420c3cd1483122082),(2,p 0x15294914840d14840e1882),(1,p 0xa94a48b10840a1082),(9,p 0x5294)] [])
theorem t14180_ok : checkTreeNode 11 72 7 [2,0,1,0,0,5,4,0,3,0] [6] [] t14180 = true := by
  decide +kernel
def t14179 : CertTree := (.branch false t32972 [(1,t32973),(3,t32974),(5,t32975),(7,t32976)])
theorem t14179_ok : checkTreeNode 11 72 7 [2,0,1,0,5,0,4,0,3,6] [] [] t14179 = true := by
  dsimp only [t14179, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t32972_ok,t32973_ok,t32974_ok,t32975_ok,t32976_ok]
  decide +kernel
def t14178 : CertTree := (.dual 9998 [(247,p 0x15294914a40a51c990628d1483162882),(185,p 0x15294914a40a51c990628b1483162882),(617,p 0x15294914a40a51c990628b1483122082),(247,p 0x15294914a40a51c890628b1483122082),(185,p 0x15294914a40a51c88e628b1483122082),(62,p 0x294a0e1882)] [])
theorem t14178_ok : checkTreeNode 11 72 7 [2,0,1,0,5,0,4,6,3,0] [] [] t14178 = true := by
  decide +kernel
def t14177 : CertTree := (.dual 9998 [(385,p 0x1529492a520e290614828f1c831a3082),(384,p 0x1529492a520e290614828f1c83162882),(769,p 0x2a529221080e1882)] [])
theorem t14177_ok : checkTreeNode 11 72 7 [2,0,1,0,5,6,4,0,3,0] [] [] t14177 = true := by
  decide +kernel
def t14176 : CertTree := (.dual 10000 [(385,p 0x1529492a520e4c731439881cc3162882),(1153,p 0xa94a495250722318a18c4122082),(385,p 0xa528318c),(4615,p 0x5294)] [])
theorem t14176_ok : checkTreeNode 11 72 7 [2,0,1,6,5,0,4,0,3,0] [] [] t14176 = true := by
  decide +kernel
def t14175 : CertTree := (.dual 4 [(1,p 0xa94a49325071e398a2c420c2104),(2,p 0x5294)] [])
theorem t14175_ok : checkTreeNode 11 72 7 [2,6,1,0,5,0,4,0,3,0] [] [] t14175 = true := by
  decide +kernel
def t14174 : CertTree := (.dual 30 [(1,p 0x2a529254a41ca90628f1883162882),(2,p 0x2a529254a41c88e628d1483122082),(2,p 0x2a529229081e318a14840e1882),(1,p 0x54a524318c10840a1082),(9,p 0x5294)] [])
theorem t14174_ok : checkTreeNode 11 72 7 [2,0,1,0,5,0,4,0,3,0] [6] [] t14174 = true := by
  decide +kernel
def t14173 : CertTree := (.branch false t32967 [(1,t32968),(3,t32969),(4,t32970),(6,t32971)])
theorem t14173_ok : checkTreeNode 11 72 7 [2,0,1,0,0,4,0,6,3,5] [] [] t14173 = true := by
  dsimp only [t14173, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t32967_ok,t32968_ok,t32969_ok,t32970_ok,t32971_ok]
  decide +kernel
def t14172 : CertTree := (.branch false t32962 [(1,t32963),(3,t32964),(4,t32965),(7,t32966)])
theorem t14172_ok : checkTreeNode 11 72 7 [2,0,1,0,0,4,6,0,3,5] [] [] t14172 = true := by
  dsimp only [t14172, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t32962_ok,t32963_ok,t32964_ok,t32965_ok,t32966_ok]
  decide +kernel
def t14171 : CertTree := (.branch false t32957 [(1,t32958),(3,t32959),(6,t32960),(7,t32961)])
theorem t14171_ok : checkTreeNode 11 72 7 [2,0,1,0,6,4,0,0,3,5] [] [] t14171 = true := by
  dsimp only [t14171, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t32957_ok,t32958_ok,t32959_ok,t32960_ok,t32961_ok]
  decide +kernel
def t14170 : CertTree := (.advance 2 4 t32956)
theorem t14170_ok : checkTreeNode 11 72 7 [2,0,1,6,0,4,0,0,3,5] [] [] t14170 = true := by
  dsimp only [t14170, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t32956_ok]
  decide +kernel
def t14169 : CertTree := (.conflictDup 0 2 8 10)
theorem t14169_ok : checkTreeNode 11 72 7 [2,6,1,0,0,4,0,0,3,5] [] [] t14169 = true := by
  decide +kernel
def t14168 : CertTree := (.dual 30 [(1,p 0xaaa51cc44f1883162882),(2,p 0xaaa41cc3cd1483122082),(2,p 0x2a78e730d14840e1882),(1,p 0xe738b10840a1082)] [])
theorem t14168_ok : checkTreeNode 11 72 7 [2,0,1,0,0,4,0,0,3,5] [6] [] t14168 = true := by
  decide +kernel
def t14167 : CertTree := (.branch false t32951 [(1,t32952),(3,t32953),(4,t32954),(6,t32955)])
theorem t14167_ok : checkTreeNode 11 72 7 [2,0,1,0,0,4,0,5,3,6] [] [] t14167 = true := by
  dsimp only [t14167, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t32951_ok,t32952_ok,t32953_ok,t32954_ok,t32955_ok]
  decide +kernel
def t14166 : CertTree := (.dual 30 [(1,p 0x15294914a40a51c528c44f1883162882),(2,p 0xa94a48a520528e3cd1483122082),(2,p 0x15294914a40d14840e1882),(1,p 0xa94a48b10840a1082),(9,p 0x5294)] [])
theorem t14166_ok : checkTreeNode 11 72 7 [2,0,1,0,0,4,6,5,3,0] [] [] t14166 = true := by
  decide +kernel
def t14165 : CertTree := (.branch false t32946 [(1,t32947),(3,t32948),(6,t32949),(9,t32950)])
theorem t14165_ok : checkTreeNode 11 72 7 [2,0,1,0,6,4,0,5,3,0] [] [] t14165 = true := by
  dsimp only [t14165, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t32946_ok,t32947_ok,t32948_ok,t32949_ok,t32950_ok]
  decide +kernel
def t14164 : CertTree := (.dual 10002 [(833,p 0x15294914a41524e61a314818a3122082),(834,p 0x15294914a41320e61a314814a3122082)] [])
theorem t14164_ok : checkTreeNode 11 72 7 [2,0,1,6,0,4,0,5,3,0] [] [] t14164 = true := by
  decide +kernel
def t14163 : CertTree := (.conflictDup 0 2 7 9)
theorem t14163_ok : checkTreeNode 11 72 7 [2,6,1,0,0,4,0,5,3,0] [] [] t14163 = true := by
  decide +kernel
def t14162 : CertTree := (.dual 30 [(1,p 0x2a529229482a51cc44f1883162882),(2,p 0x2a529229482a41cc3cd1483122082),(2,p 0xa94a48a52078e730d14840e1882),(1,p 0x1529490e738b10840a1082),(9,p 0x5294)] [])
theorem t14162_ok : checkTreeNode 11 72 7 [2,0,1,0,0,4,0,5,3,0] [6] [] t14162 = true := by
  decide +kernel
def t14161 : CertTree := (.conflictDup 5 7 8 10)
theorem t14161_ok : checkTreeNode 11 72 7 [2,0,1,0,0,4,5,0,3,6] [] [] t14161 = true := by
  decide +kernel
def t14160 : CertTree := (.conflictDup 5 7 7 9)
theorem t14160_ok : checkTreeNode 11 72 7 [2,0,1,0,0,4,5,6,3,0] [] [] t14160 = true := by
  decide +kernel
def t14159 : CertTree := (.dual 10000 [(714,p 0x1529492a520e290614828f1c831a3082),(715,p 0x2a529225080e1882),(3571,p 0x5294)] [])
theorem t14159_ok : checkTreeNode 11 72 7 [2,0,1,0,6,4,5,0,3,0] [] [] t14159 = true := by
  decide +kernel
def t14158 : CertTree := (.dual 10000 [(385,p 0x1529492a520e25061e39481ca3162882),(1153,p 0x1529492a4a0e21061a314814a3122082),(5000,p 0x5294)] [])
theorem t14158_ok : checkTreeNode 11 72 7 [2,0,1,6,0,4,5,0,3,0] [] [] t14158 = true := by
  decide +kernel
def t14157 : CertTree := (.conflictDup 0 3 5 7)
theorem t14157_ok : checkTreeNode 11 72 7 [2,6,1,0,0,4,5,0,3,0] [] [] t14157 = true := by
  decide +kernel
def t14156 : CertTree := (.dual 30 [(1,p 0x2a529254a41c520c44f1883162882),(2,p 0x2a529254a41c420c3cd1483122082),(2,p 0x15294914840d14840e1882),(1,p 0xa94a48b10840a1082),(9,p 0x5294)] [])
theorem t14156_ok : checkTreeNode 11 72 7 [2,0,1,0,0,4,5,0,3,0] [6] [] t14156 = true := by
  decide +kernel
def t14155 : CertTree := (.conflictDup 4 6 8 10)
theorem t14155_ok : checkTreeNode 11 72 7 [2,0,1,0,5,4,0,0,3,6] [] [] t14155 = true := by
  decide +kernel
def t14154 : CertTree := (.conflictDup 4 6 7 9)
theorem t14154_ok : checkTreeNode 11 72 7 [2,0,1,0,5,4,0,6,3,0] [] [] t14154 = true := by
  decide +kernel
def t14153 : CertTree := (.dual 10000 [(714,p 0x1529492a520e290614828f1c831a3082),(715,p 0x2a529225080e1882),(3571,p 0x5294)] [])
theorem t14153_ok : checkTreeNode 11 72 7 [2,0,1,0,5,4,6,0,3,0] [] [] t14153 = true := by
  decide +kernel
def t14152 : CertTree := (.dual 30 [(1,p 0xa94a49554a39841ca1ce4162882),(2,p 0x54a524aaa41cc1ce5122082),(2,p 0x2a529254f1ce60e1882),(1,p 0x2a52921ce70a1082),(9,p 0x5294)] [])
theorem t14152_ok : checkTreeNode 11 72 7 [2,0,1,6,5,4,0,0,3,0] [] [] t14152 = true := by
  decide +kernel
def t14151 : CertTree := (.conflictDup 0 3 4 6)
theorem t14151_ok : checkTreeNode 11 72 7 [2,6,1,0,5,4,0,0,3,0] [] [] t14151 = true := by
  decide +kernel
def t14150 : CertTree := (.dual 30 [(1,p 0x2a529255528e610728f1883162882),(2,p 0x2a529255520e60e728d1483122082),(2,p 0x54a524a9e39cc14840e1882),(1,p 0x54a52439ce10840a1082),(9,p 0x5294)] [])
theorem t14150_ok : checkTreeNode 11 72 7 [2,0,1,0,5,4,0,0,3,0] [6] [] t14150 = true := by
  decide +kernel
def t4666 : CertTree := (.branch false t14204 [(1,t14205),(3,t14206),(4,t14207),(5,t14208),(6,t14209)])
theorem t4666_ok : checkTreeNode 11 72 6 [2,0,1,0,0,0,0,4,3,5] [] [] t4666 = true := by
  dsimp only [t4666, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t14204_ok,t14205_ok,t14206_ok,t14207_ok,t14208_ok,t14209_ok]
  decide +kernel
def t4665 : CertTree := (.dual 9998 [(247,p 0x2a5292294814a39344d1483162882),(185,p 0x2a5292294814a39344b1483162882),(617,p 0x2a5292294814a39344b1483122082),(247,p 0x2a5292294814a39144b1483122082),(185,p 0x2a5292294814a3913cb1483122082),(62,p 0x529414a50e1882)] [])
theorem t4665_ok : checkTreeNode 11 72 6 [2,0,1,0,0,0,5,4,3,0] [] [] t4665 = true := by
  decide +kernel
def t4664 : CertTree := (.branch false t14198 [(1,t14199),(3,t14200),(4,t14201),(6,t14202),(9,t14203)])
theorem t4664_ok : checkTreeNode 11 72 6 [2,0,1,0,0,5,0,4,3,0] [] [] t4664 = true := by
  dsimp only [t4664, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t14198_ok,t14199_ok,t14200_ok,t14201_ok,t14202_ok,t14203_ok]
  decide +kernel
def t4663 : CertTree := (.branch false t14192 [(1,t14193),(3,t14194),(5,t14195),(6,t14196),(9,t14197)])
theorem t4663_ok : checkTreeNode 11 72 6 [2,0,1,0,5,0,0,4,3,0] [] [] t4663 = true := by
  dsimp only [t4663, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t14192_ok,t14193_ok,t14194_ok,t14195_ok,t14196_ok,t14197_ok]
  decide +kernel
def t4662 : CertTree := (.dual 10002 [(556,p 0x2a529229482a99e314818a3122082),(555,p 0x2a529229482a89a314818a3122082),(556,p 0x2a529229482679a314814a3122082),(3889,p 0x5294)] [])
theorem t4662_ok : checkTreeNode 11 72 6 [2,0,1,5,0,0,0,4,3,0] [] [] t4662 = true := by
  decide +kernel
def t4661 : CertTree := (.conflictDup 0 2 7 9)
theorem t4661_ok : checkTreeNode 11 72 6 [2,5,1,0,0,0,0,4,3,0] [] [] t4661 = true := by
  decide +kernel
def t4660 : CertTree := (.dual 30 [(1,p 0x54a524529055544f1883162882),(2,p 0x54a52452905513cd1483122082),(2,p 0x15294914a40f3cd14840e1882),(1,p 0xa94a48f34b10840a1082),(9,p 0x5294)] [])
theorem t4660_ok : checkTreeNode 11 72 6 [2,0,1,0,0,0,0,4,3,0] [5] [] t4660 = true := by
  decide +kernel
def t4659 : CertTree := (.branch false t14186 [(1,t14187),(3,t14188),(4,t14189),(5,t14190),(7,t14191)])
theorem t4659_ok : checkTreeNode 11 72 6 [2,0,1,0,0,0,4,0,3,5] [] [] t4659 = true := by
  dsimp only [t4659, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t14186_ok,t14187_ok,t14188_ok,t14189_ok,t14190_ok,t14191_ok]
  decide +kernel
def t4658 : CertTree := (.dual 9998 [(247,p 0x2a5292294814a39344d1483162882),(185,p 0x2a5292294814a39344b1483162882),(617,p 0x2a5292294814a39344b1483122082),(247,p 0x2a5292294814a39144b1483122082),(185,p 0x2a5292294814a3913cb1483122082),(62,p 0x529414a50e1882)] [])
theorem t4658_ok : checkTreeNode 11 72 6 [2,0,1,0,0,0,4,5,3,0] [] [] t4658 = true := by
  decide +kernel
def t4657 : CertTree := (.branch false t14180 [(1,t14181),(3,t14182),(4,t14183),(7,t14184),(9,t14185)])
theorem t4657_ok : checkTreeNode 11 72 6 [2,0,1,0,0,5,4,0,3,0] [] [] t4657 = true := by
  dsimp only [t4657, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t14180_ok,t14181_ok,t14182_ok,t14183_ok,t14184_ok,t14185_ok]
  decide +kernel
def t4656 : CertTree := (.branch false t14174 [(1,t14175),(3,t14176),(5,t14177),(7,t14178),(9,t14179)])
theorem t4656_ok : checkTreeNode 11 72 6 [2,0,1,0,5,0,4,0,3,0] [] [] t4656 = true := by
  dsimp only [t4656, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t14174_ok,t14175_ok,t14176_ok,t14177_ok,t14178_ok,t14179_ok]
  decide +kernel
def t4655 : CertTree := (.dual 10000 [(385,p 0x2a529254a41c99e39481ca3162882),(1153,p 0x2a529254941c89a314814a3122082),(385,p 0xa528318c),(4615,p 0x5294)] [])
theorem t4655_ok : checkTreeNode 11 72 6 [2,0,1,5,0,0,4,0,3,0] [] [] t4655 = true := by
  decide +kernel
def t4654 : CertTree := (.dual 10000 [(769,p 0x2a529254941c89e58a41852082102),(769,p 0x2a52924c941c79e58841842082102),(770,p 0x2a529244841c7962108),(769,p 0x529421081e294a),(769,p 0xa528294a),(3077,p 0x5294)] [])
theorem t4654_ok : checkTreeNode 11 72 6 [2,5,1,0,0,0,4,0,3,0] [] [] t4654 = true := by
  decide +kernel
def t4653 : CertTree := (.dual 30 [(1,p 0x54a524a94839544f1883162882),(2,p 0x54a524a9483913cd1483122082),(2,p 0x54a52452103cd14840e1882),(1,p 0x2a529234b10840a1082),(9,p 0x5294)] [])
theorem t4653_ok : checkTreeNode 11 72 6 [2,0,1,0,0,0,4,0,3,0] [5] [] t4653 = true := by
  decide +kernel
def t4652 : CertTree := (.branch false t14168 [(1,t14169),(3,t14170),(4,t14171),(6,t14172),(7,t14173)])
theorem t4652_ok : checkTreeNode 11 72 6 [2,0,1,0,0,4,0,0,3,5] [] [] t4652 = true := by
  dsimp only [t4652, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t14168_ok,t14169_ok,t14170_ok,t14171_ok,t14172_ok,t14173_ok]
  decide +kernel
def t4651 : CertTree := (.branch false t14162 [(1,t14163),(3,t14164),(4,t14165),(6,t14166),(9,t14167)])
theorem t4651_ok : checkTreeNode 11 72 6 [2,0,1,0,0,4,0,5,3,0] [] [] t4651 = true := by
  dsimp only [t4651, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t14162_ok,t14163_ok,t14164_ok,t14165_ok,t14166_ok,t14167_ok]
  decide +kernel
def t4650 : CertTree := (.branch false t14156 [(1,t14157),(3,t14158),(4,t14159),(7,t14160),(9,t14161)])
theorem t4650_ok : checkTreeNode 11 72 6 [2,0,1,0,0,4,5,0,3,0] [] [] t4650 = true := by
  dsimp only [t4650, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t14156_ok,t14157_ok,t14158_ok,t14159_ok,t14160_ok,t14161_ok]
  decide +kernel
def t4649 : CertTree := (.branch false t14150 [(1,t14151),(3,t14152),(6,t14153),(7,t14154),(9,t14155)])
theorem t4649_ok : checkTreeNode 11 72 6 [2,0,1,0,5,4,0,0,3,0] [] [] t4649 = true := by
  dsimp only [t4649, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t14150_ok,t14151_ok,t14152_ok,t14153_ok,t14154_ok,t14155_ok]
  decide +kernel
def t4648 : CertTree := (.dual 10000 [(1207,p 0x2a529255324e61e314818a3122082),(172,p 0x2a529255320e61a314818a3122082),(173,p 0x1529492678e730d14a4122082),(172,p 0x2a529244f1ce60e1882)] [])
theorem t4648_ok : checkTreeNode 11 72 6 [2,0,1,5,0,4,0,0,3,0] [] [] t4648 = true := by
  decide +kernel
def t4647 : CertTree := (.dual 2 [(1,p 0xa94a4933c73986922106)] [])
theorem t4647_ok : checkTreeNode 11 72 6 [2,5,1,0,0,4,0,0,3,0] [] [] t4647 = true := by
  decide +kernel
def t4646 : CertTree := (.dual 30 [(1,p 0x54a524aaa51cc44f1883162882),(2,p 0x54a524aaa41cc3cd1483122082),(2,p 0x1529492a78e730d14840e1882),(1,p 0x1529490e738b10840a1082),(9,p 0x5294)] [])
theorem t4646_ok : checkTreeNode 11 72 6 [2,0,1,0,0,4,0,0,3,0] [5] [] t4646 = true := by
  decide +kernel
def t1174 : CertTree := (.branch false t4660 [(1,t4661),(3,t4662),(4,t4663),(5,t4664),(6,t4665),(9,t4666)])
theorem t1174_ok : checkTreeNode 11 72 5 [2,0,1,0,0,0,0,4,3,0] [] [] t1174 = true := by
  dsimp only [t1174, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t4660_ok,t4661_ok,t4662_ok,t4663_ok,t4664_ok,t4665_ok,t4666_ok]
  decide +kernel
def t1173 : CertTree := (.branch false t4653 [(1,t4654),(3,t4655),(4,t4656),(5,t4657),(7,t4658),(9,t4659)])
theorem t1173_ok : checkTreeNode 11 72 5 [2,0,1,0,0,0,4,0,3,0] [] [] t1173 = true := by
  dsimp only [t1173, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t4653_ok,t4654_ok,t4655_ok,t4656_ok,t4657_ok,t4658_ok,t4659_ok]
  decide +kernel
def t1172 : CertTree := (.branch false t4646 [(1,t4647),(3,t4648),(4,t4649),(6,t4650),(7,t4651),(9,t4652)])
theorem t1172_ok : checkTreeNode 11 72 5 [2,0,1,0,0,4,0,0,3,0] [] [] t1172 = true := by
  dsimp only [t1172, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t4646_ok,t4647_ok,t4648_ok,t4649_ok,t4650_ok,t4651_ok,t4652_ok]
  decide +kernel
end Pure11L72
