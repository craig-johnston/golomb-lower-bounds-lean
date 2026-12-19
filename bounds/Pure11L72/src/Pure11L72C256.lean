import Pure11L72C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000

namespace Pure11L72
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge
open LeapsInBounds.Golomb
def t229594 : CertTree := (.conflictDup 3 5 7 10)
theorem t229594_ok : checkTreeNode 11 72 17 [3,7,1,16,6,12,2,13,4,5] [] [] t229594 = true := by
  decide +kernel
def t229593 : CertTree := (.dual 30 [(1,p 0x78c41852082902),(2,p 0x68a41842082102),(2,p 0x2908),(1,p 0x2108)] [])
theorem t229593_ok : checkTreeNode 11 72 17 [3,7,1,0,6,12,2,13,4,5] [16] [] t229593 = true := by
  decide +kernel
def t227985 : CertTree := (.branch false t229593 [(3,t229594)])
theorem t227985_ok : checkTreeNode 11 72 16 [3,7,1,0,6,12,2,13,4,5] [] [] t227985 = true := by
  dsimp only [t227985, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t229593_ok,t229594_ok]
  decide +kernel
def t224843 : CertTree := (.conflictDup 4 6 7 9)
theorem t224843_ok : checkTreeNode 11 72 15 [3,6,1,0,5,14,2,11,8,4] [] [] t224843 = true := by
  decide +kernel
def t224842 : CertTree := (.conflictDup 3 5 7 9)
theorem t224842_ok : checkTreeNode 11 72 15 [3,6,1,14,5,0,2,11,8,4] [] [] t224842 = true := by
  decide +kernel
def t224841 : CertTree := (.dual 30 [(1,p 0x54831478c41852082902),(2,p 0x44731468a41842082102),(2,p 0x3c63142908),(1,p 0x63182108)] [])
theorem t224841_ok : checkTreeNode 11 72 15 [3,6,1,0,5,0,2,11,8,4] [14] [] t224841 = true := by
  decide +kernel
def t224840 : CertTree := (.conflictDup 4 6 6 8)
theorem t224840_ok : checkTreeNode 11 72 15 [3,6,1,0,5,11,2,14,8,4] [] [] t224840 = true := by
  decide +kernel
def t224839 : CertTree := (.dual 2 [(1,p 0x22420e)] [])
theorem t224839_ok : checkTreeNode 11 72 15 [3,6,1,14,5,11,2,0,8,4] [] [] t224839 = true := by
  decide +kernel
def t224838 : CertTree := (.dual 2 [(1,p 0x44841c2108)] [])
theorem t224838_ok : checkTreeNode 11 72 15 [3,6,1,0,5,11,2,0,8,4] [14] [] t224838 = true := by
  decide +kernel
def t224837 : CertTree := (.advance 6 8 t227985)
theorem t224837_ok : checkTreeNode 11 72 15 [3,7,1,0,6,12,2,13,4,5] [] [] t224837 = true := by
  dsimp only [t224837, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t227985_ok]
  decide +kernel
def t217845 : CertTree := (.conflictDup 4 7 7 10)
theorem t217845_ok : checkTreeNode 11 72 14 [3,7,1,0,6,13,2,12,5,4] [] [] t217845 = true := by
  decide +kernel
def t217844 : CertTree := (.conflictDup 1 4 7 10)
theorem t217844_ok : checkTreeNode 11 72 14 [3,7,1,13,6,0,2,12,5,4] [] [] t217844 = true := by
  decide +kernel
def t217843 : CertTree := (.dual 30 [(1,p 0x54831478c41852082902),(2,p 0x44731468a41842082102),(2,p 0x3c63142908),(1,p 0x63182108)] [])
theorem t217843_ok : checkTreeNode 11 72 14 [3,7,1,0,6,0,2,12,5,4] [13] [] t217843 = true := by
  decide +kernel
def t217842 : CertTree := (.conflictDup 4 6 7 9)
theorem t217842_ok : checkTreeNode 11 72 14 [3,7,1,0,6,12,2,13,5,4] [] [] t217842 = true := by
  decide +kernel
def t217841 : CertTree := (.conflictDup 2 4 5 7)
theorem t217841_ok : checkTreeNode 11 72 14 [3,7,1,13,6,12,2,0,5,4] [] [] t217841 = true := by
  decide +kernel
def t217840 : CertTree := (.dual 6 [(1,p 0x54a41c58a41842082102)] [])
theorem t217840_ok : checkTreeNode 11 72 14 [3,7,1,0,6,12,2,0,5,4] [13] [] t217840 = true := by
  decide +kernel
def t217839 : CertTree := (.conflictDup 1 4 7 9)
theorem t217839_ok : checkTreeNode 11 72 14 [3,11,1,6,0,8,2,13,5,4] [] [] t217839 = true := by
  decide +kernel
def t217838 : CertTree := (.conflictDup 0 4 4 6)
theorem t217838_ok : checkTreeNode 11 72 14 [3,11,1,6,13,8,2,0,5,4] [] [] t217838 = true := by
  decide +kernel
def t217837 : CertTree := (.dual 30 [(1,p 0x1529071483111ca40c51852882942),(2,p 0x54a41c420c3c62902946),(2,p 0x29081a2948),(1,p 0x294a)] [])
theorem t217837_ok : checkTreeNode 11 72 14 [3,11,1,6,0,8,2,0,5,4] [13] [] t217837 = true := by
  decide +kernel
def t217836 : CertTree := (.branch false t224841 [(3,t224842),(5,t224843)])
theorem t217836_ok : checkTreeNode 11 72 14 [3,6,1,0,5,0,2,11,8,4] [] [] t217836 = true := by
  dsimp only [t217836, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t224841_ok,t224842_ok,t224843_ok]
  decide +kernel
def t217835 : CertTree := (.branch false t224838 [(3,t224839),(7,t224840)])
theorem t217835_ok : checkTreeNode 11 72 14 [3,6,1,0,5,11,2,0,8,4] [] [] t217835 = true := by
  dsimp only [t217835, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t224838_ok,t224839_ok,t224840_ok]
  decide +kernel
def t217834 : CertTree := (.advance 5 7 t224837)
theorem t217834_ok : checkTreeNode 11 72 14 [3,7,1,0,6,12,2,13,4,5] [] [] t217834 = true := by
  dsimp only [t217834, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t224837_ok]
  decide +kernel
def t217833 : CertTree := (.conflictDup 2 4 5 7)
theorem t217833_ok : checkTreeNode 11 72 14 [3,7,1,13,6,12,2,0,4,5] [] [] t217833 = true := by
  decide +kernel
def t217832 : CertTree := (.dual 30 [(1,p 0x15290714830841478c41852082902),(2,p 0xa94838841868a41842082102),(2,p 0xa4202908),(1,p 0x2108)] [])
theorem t217832_ok : checkTreeNode 11 72 14 [3,7,1,0,6,12,2,0,4,5] [13] [] t217832 = true := by
  decide +kernel
def t203462 : CertTree := (.branch false t217843 [(3,t217844),(5,t217845)])
theorem t203462_ok : checkTreeNode 11 72 13 [3,7,1,0,6,0,2,12,5,4] [] [] t203462 = true := by
  dsimp only [t203462, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t217843_ok,t217844_ok,t217845_ok]
  decide +kernel
def t203461 : CertTree := (.branch false t217840 [(3,t217841),(7,t217842)])
theorem t203461_ok : checkTreeNode 11 72 13 [3,7,1,0,6,12,2,0,5,4] [] [] t203461 = true := by
  dsimp only [t203461, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t217840_ok,t217841_ok,t217842_ok]
  decide +kernel
def t203460 : CertTree := (.dual 10002 [(1667,p 0x1529071e398a),(3333,p 0x318c)] [])
theorem t203460_ok : checkTreeNode 11 72 13 [3,7,1,12,6,0,2,0,5,4] [] [] t203460 = true := by
  decide +kernel
def t203459 : CertTree := (.dual 10001 [(667,p 0x2a520e44831468a41852082902),(666,p 0x1525071e398a2c520c2904),(1334,p 0x21081a318a)] [])
theorem t203459_ok : checkTreeNode 11 72 13 [3,7,1,0,6,0,2,0,5,4] [12] [] t203459 = true := by
  decide +kernel
def t203458 : CertTree := (.branch false t217837 [(4,t217838),(7,t217839)])
theorem t203458_ok : checkTreeNode 11 72 13 [3,11,1,6,0,8,2,0,5,4] [] [] t203458 = true := by
  dsimp only [t203458, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t217837_ok,t217838_ok,t217839_ok]
  decide +kernel
def t203457 : CertTree := (.advance 6 8 t217836)
theorem t203457_ok : checkTreeNode 11 72 13 [3,6,1,0,5,0,2,11,8,4] [] [] t203457 = true := by
  dsimp only [t203457, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t217836_ok]
  decide +kernel
def t203456 : CertTree := (.advance 5 7 t217835)
theorem t203456_ok : checkTreeNode 11 72 13 [3,6,1,0,5,11,2,0,8,4] [] [] t203456 = true := by
  dsimp only [t203456, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t217835_ok]
  decide +kernel
def t203455 : CertTree := (.dual 5 [(1,p 0x1e398a2c520c2104)] [])
theorem t203455_ok : checkTreeNode 11 72 13 [3,7,1,0,6,0,2,12,4,5] [] [] t203455 = true := by
  decide +kernel
def t203454 : CertTree := (.branch false t217832 [(3,t217833),(7,t217834)])
theorem t203454_ok : checkTreeNode 11 72 13 [3,7,1,0,6,12,2,0,4,5] [] [] t203454 = true := by
  dsimp only [t203454, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t217832_ok,t217833_ok,t217834_ok]
  decide +kernel
def t203453 : CertTree := (.dual 10002 [(1667,p 0x1529071e398a),(3333,p 0x318c)] [])
theorem t203453_ok : checkTreeNode 11 72 13 [3,7,1,12,6,0,2,0,4,5] [] [] t203453 = true := by
  decide +kernel
def t203452 : CertTree := (.dual 30 [(1,p 0x2a520e54831478c41852082902),(2,p 0x2a520e44731468a41842082102),(2,p 0x52103c63142908),(1,p 0x63182108)] [])
theorem t203452_ok : checkTreeNode 11 72 13 [3,7,1,0,6,0,2,0,4,5] [12] [] t203452 = true := by
  decide +kernel
def t177414 : CertTree := (.branch false t203459 [(3,t203460),(5,t203461),(7,t203462)])
theorem t177414_ok : checkTreeNode 11 72 12 [3,7,1,0,6,0,2,0,5,4] [] [] t177414 = true := by
  dsimp only [t177414, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t203459_ok,t203460_ok,t203461_ok,t203462_ok]
  decide +kernel
def t177413 : CertTree := (.dual 10002 [(833,p 0x1a314818a3122082),(834,p 0x1a314814a3122082)] [])
theorem t177413_ok : checkTreeNode 11 72 12 [3,0,1,6,0,8,2,11,5,4] [] [] t177413 = true := by
  decide +kernel
def t177412 : CertTree := (.dual 10 [(1,p 0x54a41c520c21051a3082)] [])
theorem t177412_ok : checkTreeNode 11 72 12 [3,0,1,6,11,8,2,0,5,4] [] [] t177412 = true := by
  decide +kernel
def t177411 : CertTree := (.advance 1 3 t203458)
theorem t177411_ok : checkTreeNode 11 72 12 [3,11,1,6,0,8,2,0,5,4] [] [] t177411 = true := by
  dsimp only [t177411, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t203458_ok]
  decide +kernel
def t177410 : CertTree := (.dual 30 [(1,p 0x2a520e290622394818a3162882),(2,p 0x2a520e21061e314814a3122082),(2,p 0x14840d14a40e1882),(1,p 0x14a50a1082)] [])
theorem t177410_ok : checkTreeNode 11 72 12 [3,0,1,6,0,8,2,0,5,4] [11] [] t177410 = true := by
  decide +kernel
def t177409 : CertTree := (.advance 8 10 t203457)
theorem t177409_ok : checkTreeNode 11 72 12 [3,6,1,0,5,0,2,11,8,4] [] [] t177409 = true := by
  dsimp only [t177409, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t203457_ok]
  decide +kernel
def t177408 : CertTree := (.advance 8 10 t203456)
theorem t177408_ok : checkTreeNode 11 72 12 [3,6,1,0,5,11,2,0,8,4] [] [] t177408 = true := by
  dsimp only [t177408, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t203456_ok]
  decide +kernel
def t177407 : CertTree := (.conflictDup 2 4 8 10)
theorem t177407_ok : checkTreeNode 11 72 12 [3,6,1,11,5,0,2,0,8,4] [] [] t177407 = true := by
  decide +kernel
def t177406 : CertTree := (.dual 30 [(1,p 0x2a520e54831478c41852082902),(2,p 0x2a520e44731468a41842082102),(2,p 0x52103c63142908),(1,p 0x63182108)] [])
theorem t177406_ok : checkTreeNode 11 72 12 [3,6,1,0,5,0,2,0,8,4] [11] [] t177406 = true := by
  decide +kernel
def t177405 : CertTree := (.branch false t203452 [(3,t203453),(5,t203454),(7,t203455)])
theorem t177405_ok : checkTreeNode 11 72 12 [3,7,1,0,6,0,2,0,4,5] [] [] t177405 = true := by
  dsimp only [t177405, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t203452_ok,t203453_ok,t203454_ok,t203455_ok]
  decide +kernel
def t143101 : CertTree := (.conflictDup 4 7 7 9)
theorem t143101_ok : checkTreeNode 11 72 11 [3,0,1,0,7,6,2,10,5,4] [] [] t143101 = true := by
  decide +kernel
def t143100 : CertTree := (.dual 30 [(1,p 0x54a41c520c2105162882),(2,p 0x2a520e2106122082),(2,p 0x29080e1882),(1,p 0xa1082)] [])
theorem t143100_ok : checkTreeNode 11 72 11 [3,0,1,10,7,6,2,0,5,4] [] [] t143100 = true := by
  decide +kernel
def t143099 : CertTree := (.conflictDup 0 2 4 6)
theorem t143099_ok : checkTreeNode 11 72 11 [3,10,1,0,7,6,2,0,5,4] [] [] t143099 = true := by
  decide +kernel
def t143098 : CertTree := (.dual 30 [(1,p 0x2a520e290610828f1883162882),(2,p 0x15290710830d1483122082),(2,p 0x521014840e1882),(1,p 0x10840a1082)] [])
theorem t143098_ok : checkTreeNode 11 72 11 [3,0,1,0,7,6,2,0,5,4] [10] [] t143098 = true := by
  decide +kernel
def t143097 : CertTree := (.advance 0 3 t177414)
theorem t143097_ok : checkTreeNode 11 72 11 [3,7,1,0,6,0,2,0,5,4] [] [] t143097 = true := by
  dsimp only [t143097, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t177414_ok]
  decide +kernel
def t143096 : CertTree := (.branch false t177410 [(1,t177411),(4,t177412),(7,t177413)])
theorem t143096_ok : checkTreeNode 11 72 11 [3,0,1,6,0,8,2,0,5,4] [] [] t143096 = true := by
  dsimp only [t143096, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t177410_ok,t177411_ok,t177412_ok,t177413_ok]
  decide +kernel
def t143095 : CertTree := (.branch false t177406 [(3,t177407),(5,t177408),(7,t177409)])
theorem t143095_ok : checkTreeNode 11 72 11 [3,6,1,0,5,0,2,0,8,4] [] [] t143095 = true := by
  dsimp only [t143095, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t177406_ok,t177407_ok,t177408_ok,t177409_ok]
  decide +kernel
def t143094 : CertTree := (.dual 30 [(1,p 0xf1883162882),(2,p 0xd1483122082),(2,p 0x14840e1882),(1,p 0x10840a1082)] [])
theorem t143094_ok : checkTreeNode 11 72 11 [3,0,1,0,7,6,2,10,4,5] [] [] t143094 = true := by
  decide +kernel
def t143093 : CertTree := (.dual 30 [(1,p 0x54a41c520c2105162882),(2,p 0x2a520e2106122082),(2,p 0x29080e1882),(1,p 0xa1082)] [])
theorem t143093_ok : checkTreeNode 11 72 11 [3,0,1,10,7,6,2,0,4,5] [] [] t143093 = true := by
  decide +kernel
def t143092 : CertTree := (.conflictDup 0 2 4 6)
theorem t143092_ok : checkTreeNode 11 72 11 [3,10,1,0,7,6,2,0,4,5] [] [] t143092 = true := by
  decide +kernel
def t143091 : CertTree := (.dual 30 [(1,p 0x2a520e290610828f1883162882),(2,p 0x15290710830d1483122082),(2,p 0x521014840e1882),(1,p 0x10840a1082)] [])
theorem t143091_ok : checkTreeNode 11 72 11 [3,0,1,0,7,6,2,0,4,5] [10] [] t143091 = true := by
  decide +kernel
def t143090 : CertTree := (.advance 0 3 t177405)
theorem t143090_ok : checkTreeNode 11 72 11 [3,7,1,0,6,0,2,0,4,5] [] [] t143090 = true := by
  dsimp only [t143090, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t177405_ok]
  decide +kernel
def t103677 : CertTree := (.branch false t143098 [(1,t143099),(3,t143100),(7,t143101)])
theorem t103677_ok : checkTreeNode 11 72 10 [3,0,1,0,7,6,2,0,5,4] [] [] t103677 = true := by
  dsimp only [t103677, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t143098_ok,t143099_ok,t143100_ok,t143101_ok]
  decide +kernel
def t103676 : CertTree := (.advance 0 2 t143097)
theorem t103676_ok : checkTreeNode 11 72 10 [3,7,1,0,6,0,2,0,5,4] [] [] t103676 = true := by
  dsimp only [t103676, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t143097_ok]
  decide +kernel
def t103675 : CertTree := (.advance 5 7 t143096)
theorem t103675_ok : checkTreeNode 11 72 10 [3,0,1,6,0,8,2,0,5,4] [] [] t103675 = true := by
  dsimp only [t103675, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t143096_ok]
  decide +kernel
def t103674 : CertTree := (.conflictDup 4 7 7 9)
theorem t103674_ok : checkTreeNode 11 72 10 [3,0,1,0,8,5,2,9,6,4] [] [] t103674 = true := by
  decide +kernel
def t103673 : CertTree := (.conflictDup 2 4 8 10)
theorem t103673_ok : checkTreeNode 11 72 10 [3,0,1,9,8,5,2,0,6,4] [] [] t103673 = true := by
  decide +kernel
def t103672 : CertTree := (.conflictDup 1 3 8 10)
theorem t103672_ok : checkTreeNode 11 72 10 [3,9,1,0,8,5,2,0,6,4] [] [] t103672 = true := by
  decide +kernel
def t103671 : CertTree := (.dual 30 [(1,p 0x2a520e290610828f1883162882),(2,p 0x15290710830d1483122082),(2,p 0x521014840e1882),(1,p 0x10840a1082)] [])
theorem t103671_ok : checkTreeNode 11 72 10 [3,0,1,0,8,5,2,0,6,4] [9] [] t103671 = true := by
  decide +kernel
def t103670 : CertTree := (.advance 0 3 t143095)
theorem t103670_ok : checkTreeNode 11 72 10 [3,6,1,0,5,0,2,0,8,4] [] [] t103670 = true := by
  dsimp only [t103670, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t143095_ok]
  decide +kernel
def t103669 : CertTree := (.branch false t143091 [(1,t143092),(3,t143093),(7,t143094)])
theorem t103669_ok : checkTreeNode 11 72 10 [3,0,1,0,7,6,2,0,4,5] [] [] t103669 = true := by
  dsimp only [t103669, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t143091_ok,t143092_ok,t143093_ok,t143094_ok]
  decide +kernel
def t103668 : CertTree := (.advance 0 2 t143090)
theorem t103668_ok : checkTreeNode 11 72 10 [3,7,1,0,6,0,2,0,4,5] [] [] t103668 = true := by
  dsimp only [t103668, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t143090_ok]
  decide +kernel
def t64605 : CertTree := (.advance 8 10 t103677)
theorem t64605_ok : checkTreeNode 11 72 9 [3,0,1,0,7,6,2,0,5,4] [] [] t64605 = true := by
  dsimp only [t64605, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t103677_ok]
  decide +kernel
def t64604 : CertTree := (.advance 8 10 t103676)
theorem t64604_ok : checkTreeNode 11 72 9 [3,7,1,0,6,0,2,0,5,4] [] [] t64604 = true := by
  dsimp only [t64604, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t103676_ok]
  decide +kernel
def t64603 : CertTree := (.dual 30 [(1,p 0xaa2394818a3162882),(2,p 0x89e314814a3122082),(2,p 0x3cd14a40e1882),(1,p 0xd14a50a1082)] [])
theorem t64603_ok : checkTreeNode 11 72 9 [3,0,1,6,0,0,2,8,5,4] [] [] t64603 = true := by
  decide +kernel
def t64602 : CertTree := (.advance 8 10 t103675)
theorem t64602_ok : checkTreeNode 11 72 9 [3,0,1,6,0,8,2,0,5,4] [] [] t64602 = true := by
  dsimp only [t64602, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t103675_ok]
  decide +kernel
def t64601 : CertTree := (.dual 10000 [(833,p 0x2a520e4c731439881cc3162882),(556,p 0xa94838f18c5122082)] [])
theorem t64601_ok : checkTreeNode 11 72 9 [3,0,1,6,8,0,2,0,5,4] [] [] t64601 = true := by
  decide +kernel
def t64600 : CertTree := (.conflictDup 1 3 8 10)
theorem t64600_ok : checkTreeNode 11 72 9 [3,8,1,6,0,0,2,0,5,4] [] [] t64600 = true := by
  decide +kernel
def t64599 : CertTree := (.dual 30 [(1,p 0x54a41caa2394818a3162882),(2,p 0x54a41c89e314814a3122082),(2,p 0x52103cd14a40e1882),(1,p 0xd14a50a1082)] [])
theorem t64599_ok : checkTreeNode 11 72 9 [3,0,1,6,0,0,2,0,5,4] [8] [] t64599 = true := by
  decide +kernel
def t64598 : CertTree := (.conflictDup 6 8 8 10)
theorem t64598_ok : checkTreeNode 11 72 9 [3,0,1,0,0,5,2,8,6,4] [] [] t64598 = true := by
  decide +kernel
def t64597 : CertTree := (.branch false t103671 [(1,t103672),(3,t103673),(7,t103674)])
theorem t64597_ok : checkTreeNode 11 72 9 [3,0,1,0,8,5,2,0,6,4] [] [] t64597 = true := by
  dsimp only [t64597, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t103671_ok,t103672_ok,t103673_ok,t103674_ok]
  decide +kernel
def t64596 : CertTree := (.dual 100 [(4,p 0x2a520e29061e39481ca3122082),(4,p 0x2a520e25061e39481ca3122082),(4,p 0x2a520e25061e314818a3122082),(7,p 0xe1882)] [])
theorem t64596_ok : checkTreeNode 11 72 9 [3,0,1,8,0,5,2,0,6,4] [] [] t64596 = true := by
  decide +kernel
def t64595 : CertTree := (.dual 2 [(1,p 0x44841c5922106),(1,p 0x294a)] [])
theorem t64595_ok : checkTreeNode 11 72 9 [3,8,1,0,0,5,2,0,6,4] [] [] t64595 = true := by
  decide +kernel
def t64594 : CertTree := (.dual 30 [(1,p 0x54a41c520c44f1883162882),(2,p 0x54a41c420c3cd1483122082),(2,p 0x14840d14840e1882),(1,p 0xb10840a1082)] [])
theorem t64594_ok : checkTreeNode 11 72 9 [3,0,1,0,0,5,2,0,6,4] [8] [] t64594 = true := by
  decide +kernel
def t64593 : CertTree := (.conflictDup 6 8 8 10)
theorem t64593_ok : checkTreeNode 11 72 9 [3,0,1,0,5,7,2,8,6,4] [] [] t64593 = true := by
  decide +kernel
def t64592 : CertTree := (.conflictDup 2 4 5 7)
theorem t64592_ok : checkTreeNode 11 72 9 [3,0,1,8,5,7,2,0,6,4] [] [] t64592 = true := by
  decide +kernel
def t64591 : CertTree := (.conflictDup 1 3 5 7)
theorem t64591_ok : checkTreeNode 11 72 9 [3,8,1,0,5,7,2,0,6,4] [] [] t64591 = true := by
  decide +kernel
def t64590 : CertTree := (.dual 30 [(1,p 0x2a520e290610828f1883162882),(2,p 0x15290710830d1483122082),(2,p 0x521014840e1882),(1,p 0x10840a1082)] [])
theorem t64590_ok : checkTreeNode 11 72 9 [3,0,1,0,5,7,2,0,6,4] [8] [] t64590 = true := by
  decide +kernel
def t64589 : CertTree := (.advance 0 2 t103670)
theorem t64589_ok : checkTreeNode 11 72 9 [3,6,1,0,5,0,2,0,8,4] [] [] t64589 = true := by
  dsimp only [t64589, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t103670_ok]
  decide +kernel
def t64588 : CertTree := (.conflictDup 0 3 6 8)
theorem t64588_ok : checkTreeNode 11 72 9 [3,6,1,0,5,0,2,8,0,4] [] [] t64588 = true := by
  decide +kernel
def t64587 : CertTree := (.conflictDup 0 3 5 7)
theorem t64587_ok : checkTreeNode 11 72 9 [3,6,1,0,5,8,2,0,0,4] [] [] t64587 = true := by
  decide +kernel
def t64586 : CertTree := (.conflictDup 0 2 2 4)
theorem t64586_ok : checkTreeNode 11 72 9 [3,6,1,8,5,0,2,0,0,4] [] [] t64586 = true := by
  decide +kernel
def t64585 : CertTree := (.dual 30 [(1,p 0xaaa520e54831478c41852082902),(2,p 0xaaa520e44731468a41842082102),(2,p 0x2a52103c63142908),(1,p 0x1494863182108)] [])
theorem t64585_ok : checkTreeNode 11 72 9 [3,6,1,0,5,0,2,0,0,4] [8] [] t64585 = true := by
  decide +kernel
def t64584 : CertTree := (.advance 8 10 t103669)
theorem t64584_ok : checkTreeNode 11 72 9 [3,0,1,0,7,6,2,0,4,5] [] [] t64584 = true := by
  dsimp only [t64584, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t103669_ok]
  decide +kernel
def t64583 : CertTree := (.advance 8 10 t103668)
theorem t64583_ok : checkTreeNode 11 72 9 [3,7,1,0,6,0,2,0,4,5] [] [] t64583 = true := by
  dsimp only [t64583, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t103668_ok]
  decide +kernel
def t64582 : CertTree := (.conflictDup 6 8 8 10)
theorem t64582_ok : checkTreeNode 11 72 9 [3,0,1,0,0,5,2,8,4,6] [] [] t64582 = true := by
  decide +kernel
def t64581 : CertTree := (.dual 10003 [(667,p 0x2a520e290612828f1c83162082),(1333,p 0x890838910830e1882)] [])
theorem t64581_ok : checkTreeNode 11 72 9 [3,0,1,0,8,5,2,0,4,6] [] [] t64581 = true := by
  decide +kernel
def t64580 : CertTree := (.dual 100 [(4,p 0x2a520e29061e39481ca3122082),(4,p 0x2a520e25061e39481ca3122082),(4,p 0x2a520e25061e314818a3122082),(7,p 0xe1882)] [])
theorem t64580_ok : checkTreeNode 11 72 9 [3,0,1,8,0,5,2,0,4,6] [] [] t64580 = true := by
  decide +kernel
def t64579 : CertTree := (.dual 10000 [(3333,p 0x4c841c6922106),(3334,p 0x162108)] [])
theorem t64579_ok : checkTreeNode 11 72 9 [3,8,1,0,0,5,2,0,4,6] [] [] t64579 = true := by
  decide +kernel
def t64578 : CertTree := (.dual 30 [(1,p 0x54a41c520c44f1883162882),(2,p 0x54a41c420c3cd1483122082),(2,p 0x14840d14840e1882),(1,p 0xb10840a1082)] [])
theorem t64578_ok : checkTreeNode 11 72 9 [3,0,1,0,0,5,2,0,4,6] [8] [] t64578 = true := by
  decide +kernel
def t33654 : CertTree := (.conflictDup 6 8 8 10)
theorem t33654_ok : checkTreeNode 11 72 8 [3,0,1,0,0,6,2,7,5,4] [] [] t33654 = true := by
  decide +kernel
def t33653 : CertTree := (.advance 5 7 t64605)
theorem t33653_ok : checkTreeNode 11 72 8 [3,0,1,0,7,6,2,0,5,4] [] [] t33653 = true := by
  dsimp only [t33653, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t64605_ok]
  decide +kernel
def t33652 : CertTree := (.conflictDup 2 4 5 7)
theorem t33652_ok : checkTreeNode 11 72 8 [3,0,1,7,0,6,2,0,5,4] [] [] t33652 = true := by
  decide +kernel
def t33651 : CertTree := (.conflictDup 1 3 5 7)
theorem t33651_ok : checkTreeNode 11 72 8 [3,7,1,0,0,6,2,0,5,4] [] [] t33651 = true := by
  decide +kernel
def t33650 : CertTree := (.dual 30 [(1,p 0x54a41c520c44f1883162882),(2,p 0x54a41c420c3cd1483122082),(2,p 0x14840d14840e1882),(1,p 0xb10840a1082)] [])
theorem t33650_ok : checkTreeNode 11 72 8 [3,0,1,0,0,6,2,0,5,4] [7] [] t33650 = true := by
  decide +kernel
def t33649 : CertTree := (.conflictDup 6 8 8 10)
theorem t33649_ok : checkTreeNode 11 72 8 [3,0,1,0,6,0,2,7,5,4] [] [] t33649 = true := by
  decide +kernel
def t33648 : CertTree := (.conflictDup 5 7 8 10)
theorem t33648_ok : checkTreeNode 11 72 8 [3,0,1,0,6,7,2,0,5,4] [] [] t33648 = true := by
  decide +kernel
def t33647 : CertTree := (.dual 10000 [(833,p 0x2a520e44731439881cc3162882),(417,p 0x2a520e3c7314318818c3162882),(1667,p 0x4210)] [])
theorem t33647_ok : checkTreeNode 11 72 8 [3,0,1,7,6,0,2,0,5,4] [] [] t33647 = true := by
  decide +kernel
def t33646 : CertTree := (.advance 1 3 t64604)
theorem t33646_ok : checkTreeNode 11 72 8 [3,7,1,0,6,0,2,0,5,4] [] [] t33646 = true := by
  dsimp only [t33646, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t64604_ok]
  decide +kernel
def t33645 : CertTree := (.dual 30 [(1,p 0x54a41ca90628f1883162882),(2,p 0x54a41c88e628d1483122082),(2,p 0x29081e318a14840e1882),(1,p 0x318c10840a1082)] [])
theorem t33645_ok : checkTreeNode 11 72 8 [3,0,1,0,6,0,2,0,5,4] [7] [] t33645 = true := by
  decide +kernel
def t33644 : CertTree := (.branch false t64599 [(1,t64600),(4,t64601),(5,t64602),(7,t64603)])
theorem t33644_ok : checkTreeNode 11 72 8 [3,0,1,6,0,0,2,0,5,4] [] [] t33644 = true := by
  dsimp only [t33644, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t64599_ok,t64600_ok,t64601_ok,t64602_ok,t64603_ok]
  decide +kernel
def t33643 : CertTree := (.branch false t64594 [(1,t64595),(3,t64596),(4,t64597),(7,t64598)])
theorem t33643_ok : checkTreeNode 11 72 8 [3,0,1,0,0,5,2,0,6,4] [] [] t33643 = true := by
  dsimp only [t33643, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t64594_ok,t64595_ok,t64596_ok,t64597_ok,t64598_ok]
  decide +kernel
def t33642 : CertTree := (.dual 10000 [(417,p 0x88e628b1483162882),(1250,p 0x88e628b14830e1882),(416,p 0x78e628b14830e1882)] [])
theorem t33642_ok : checkTreeNode 11 72 8 [3,0,1,0,5,0,2,7,6,4] [] [] t33642 = true := by
  decide +kernel
def t33641 : CertTree := (.branch false t64590 [(1,t64591),(3,t64592),(7,t64593)])
theorem t33641_ok : checkTreeNode 11 72 8 [3,0,1,0,5,7,2,0,6,4] [] [] t33641 = true := by
  dsimp only [t33641, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t64590_ok,t64591_ok,t64592_ok,t64593_ok]
  decide +kernel
def t33640 : CertTree := (.dual 10000 [(833,p 0x2a520e44731439881cc3162882),(417,p 0x2a520e3c7314318818c3162882),(1667,p 0x4210)] [])
theorem t33640_ok : checkTreeNode 11 72 8 [3,0,1,7,5,0,2,0,6,4] [] [] t33640 = true := by
  decide +kernel
def t33639 : CertTree := (.conflictDup 0 2 8 10)
theorem t33639_ok : checkTreeNode 11 72 8 [3,7,1,0,5,0,2,0,6,4] [] [] t33639 = true := by
  decide +kernel
def t33638 : CertTree := (.dual 30 [(1,p 0x54a41ca90628f1883162882),(2,p 0x54a41c88e628d1483122082),(2,p 0x29081e318a14840e1882),(1,p 0x318c10840a1082)] [])
theorem t33638_ok : checkTreeNode 11 72 8 [3,0,1,0,5,0,2,0,6,4] [7] [] t33638 = true := by
  decide +kernel
def t33637 : CertTree := (.branch false t64585 [(3,t64586),(5,t64587),(7,t64588),(8,t64589)])
theorem t33637_ok : checkTreeNode 11 72 8 [3,6,1,0,5,0,2,0,0,4] [] [] t33637 = true := by
  dsimp only [t33637, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t64585_ok,t64586_ok,t64587_ok,t64588_ok,t64589_ok]
  decide +kernel
def t33636 : CertTree := (.conflictDup 6 8 8 10)
theorem t33636_ok : checkTreeNode 11 72 8 [3,0,1,0,0,6,2,7,4,5] [] [] t33636 = true := by
  decide +kernel
def t33635 : CertTree := (.advance 5 7 t64584)
theorem t33635_ok : checkTreeNode 11 72 8 [3,0,1,0,7,6,2,0,4,5] [] [] t33635 = true := by
  dsimp only [t33635, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t64584_ok]
  decide +kernel
def t33634 : CertTree := (.conflictDup 2 4 5 7)
theorem t33634_ok : checkTreeNode 11 72 8 [3,0,1,7,0,6,2,0,4,5] [] [] t33634 = true := by
  decide +kernel
def t33633 : CertTree := (.conflictDup 1 3 5 7)
theorem t33633_ok : checkTreeNode 11 72 8 [3,7,1,0,0,6,2,0,4,5] [] [] t33633 = true := by
  decide +kernel
def t33632 : CertTree := (.dual 30 [(1,p 0x54a41c520c44f1883162882),(2,p 0x54a41c420c3cd1483122082),(2,p 0x14840d14840e1882),(1,p 0xb10840a1082)] [])
theorem t33632_ok : checkTreeNode 11 72 8 [3,0,1,0,0,6,2,0,4,5] [7] [] t33632 = true := by
  decide +kernel
def t33631 : CertTree := (.conflictDup 6 8 8 10)
theorem t33631_ok : checkTreeNode 11 72 8 [3,0,1,0,6,0,2,7,4,5] [] [] t33631 = true := by
  decide +kernel
def t33630 : CertTree := (.conflictDup 5 7 8 10)
theorem t33630_ok : checkTreeNode 11 72 8 [3,0,1,0,6,7,2,0,4,5] [] [] t33630 = true := by
  decide +kernel
def t33629 : CertTree := (.dual 10000 [(833,p 0x2a520e44731439881cc3162882),(417,p 0x2a520e3c7314318818c3162882),(1667,p 0x4210)] [])
theorem t33629_ok : checkTreeNode 11 72 8 [3,0,1,7,6,0,2,0,4,5] [] [] t33629 = true := by
  decide +kernel
def t33628 : CertTree := (.advance 1 3 t64583)
theorem t33628_ok : checkTreeNode 11 72 8 [3,7,1,0,6,0,2,0,4,5] [] [] t33628 = true := by
  dsimp only [t33628, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t64583_ok]
  decide +kernel
def t33627 : CertTree := (.dual 30 [(1,p 0x54a41ca90628f1883162882),(2,p 0x54a41c88e628d1483122082),(2,p 0x29081e318a14840e1882),(1,p 0x318c10840a1082)] [])
theorem t33627_ok : checkTreeNode 11 72 8 [3,0,1,0,6,0,2,0,4,5] [7] [] t33627 = true := by
  decide +kernel
def t33626 : CertTree := (.branch false t64578 [(1,t64579),(3,t64580),(4,t64581),(7,t64582)])
theorem t33626_ok : checkTreeNode 11 72 8 [3,0,1,0,0,5,2,0,4,6] [] [] t33626 = true := by
  dsimp only [t33626, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t64578_ok,t64579_ok,t64580_ok,t64581_ok,t64582_ok]
  decide +kernel
def t33625 : CertTree := (.dual 10000 [(417,p 0x88e628b1483162882),(1250,p 0x88e628b14830e1882),(416,p 0x78e628b14830e1882)] [])
theorem t33625_ok : checkTreeNode 11 72 8 [3,0,1,0,5,0,2,7,4,6] [] [] t33625 = true := by
  decide +kernel
def t33624 : CertTree := (.dual 13 [(1,p 0x2a520e290614828f1c831a2882),(1,p 0x21080e1882)] [])
theorem t33624_ok : checkTreeNode 11 72 8 [3,0,1,0,5,7,2,0,4,6] [] [] t33624 = true := by
  decide +kernel
def t33623 : CertTree := (.dual 10000 [(833,p 0x2a520e44731439881cc3162882),(417,p 0x2a520e3c7314318818c3162882),(1667,p 0x4210)] [])
theorem t33623_ok : checkTreeNode 11 72 8 [3,0,1,7,5,0,2,0,4,6] [] [] t33623 = true := by
  decide +kernel
def t33622 : CertTree := (.conflictDup 0 2 8 10)
theorem t33622_ok : checkTreeNode 11 72 8 [3,7,1,0,5,0,2,0,4,6] [] [] t33622 = true := by
  decide +kernel
def t33621 : CertTree := (.dual 30 [(1,p 0x54a41ca90628f1883162882),(2,p 0x54a41c88e628d1483122082),(2,p 0x29081e318a14840e1882),(1,p 0x318c10840a1082)] [])
theorem t33621_ok : checkTreeNode 11 72 8 [3,0,1,0,5,0,2,0,4,6] [7] [] t33621 = true := by
  decide +kernel
def t14739 : CertTree := (.dual 10001 [(102,p 0x153cb1483122082),(408,p 0x113cb1483122082),(1225,p 0x113cb14830e1882),(102,p 0x112cb14830e1882),(306,p 0xf2cb14830e1882),(102,p 0xf2c910830e1882)] [])
theorem t14739_ok : checkTreeNode 11 72 7 [3,0,1,0,0,0,2,6,5,4] [] [] t14739 = true := by
  decide +kernel
def t14738 : CertTree := (.branch false t33650 [(1,t33651),(3,t33652),(4,t33653),(7,t33654)])
theorem t14738_ok : checkTreeNode 11 72 7 [3,0,1,0,0,6,2,0,5,4] [] [] t14738 = true := by
  dsimp only [t14738, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t33650_ok,t33651_ok,t33652_ok,t33653_ok,t33654_ok]
  decide +kernel
def t14737 : CertTree := (.branch false t33645 [(1,t33646),(3,t33647),(5,t33648),(7,t33649)])
theorem t14737_ok : checkTreeNode 11 72 7 [3,0,1,0,6,0,2,0,5,4] [] [] t14737 = true := by
  dsimp only [t14737, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t33645_ok,t33646_ok,t33647_ok,t33648_ok,t33649_ok]
  decide +kernel
def t14736 : CertTree := (.advance 2 4 t33644)
theorem t14736_ok : checkTreeNode 11 72 7 [3,0,1,6,0,0,2,0,5,4] [] [] t14736 = true := by
  dsimp only [t14736, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t33644_ok]
  decide +kernel
def t14735 : CertTree := (.conflictDup 0 2 8 10)
theorem t14735_ok : checkTreeNode 11 72 7 [3,6,1,0,0,0,2,0,5,4] [] [] t14735 = true := by
  decide +kernel
def t14734 : CertTree := (.dual 30 [(1,p 0xa94839544f1883162882),(2,p 0xa9483913cd1483122082),(2,p 0x52103cd14840e1882),(1,p 0x34b10840a1082)] [])
theorem t14734_ok : checkTreeNode 11 72 7 [3,0,1,0,0,0,2,0,5,4] [6] [] t14734 = true := by
  decide +kernel
def t14733 : CertTree := (.advance 5 7 t33643)
theorem t14733_ok : checkTreeNode 11 72 7 [3,0,1,0,0,5,2,0,6,4] [] [] t14733 = true := by
  dsimp only [t14733, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t33643_ok]
  decide +kernel
def t14732 : CertTree := (.dual 10003 [(541,p 0xa94940a49c524c44f1883162882),(405,p 0xa94940a49c524c44b1483122082),(811,p 0x2a4a5034910830e1882)] [])
theorem t14732_ok : checkTreeNode 11 72 7 [3,0,1,0,0,5,2,6,0,4] [] [] t14732 = true := by
  decide +kernel
def t14731 : CertTree := (.dual 9998 [(513,p 0xaaa520e290614828f1c831a3082),(256,p 0xaaa520e290614828f1c83162082),(769,p 0x1521080e1882)] [])
theorem t14731_ok : checkTreeNode 11 72 7 [3,0,1,0,6,5,2,0,0,4] [] [] t14731 = true := by
  decide +kernel
def t14730 : CertTree := (.conflictDup 2 4 5 7)
theorem t14730_ok : checkTreeNode 11 72 7 [3,0,1,6,0,5,2,0,0,4] [] [] t14730 = true := by
  decide +kernel
def t14729 : CertTree := (.conflictDup 1 3 5 7)
theorem t14729_ok : checkTreeNode 11 72 7 [3,6,1,0,0,5,2,0,0,4] [] [] t14729 = true := by
  decide +kernel
def t14728 : CertTree := (.dual 30 [(1,p 0x1554a41c520c44f1883162882),(2,p 0x1554a41c420c3cd1483122082),(2,p 0xa94840d14840e1882),(1,p 0x14948b10840a1082)] [])
theorem t14728_ok : checkTreeNode 11 72 7 [3,0,1,0,0,5,2,0,0,4] [6] [] t14728 = true := by
  decide +kernel
def t14727 : CertTree := (.branch false t33638 [(1,t33639),(3,t33640),(5,t33641),(7,t33642)])
theorem t14727_ok : checkTreeNode 11 72 7 [3,0,1,0,5,0,2,0,6,4] [] [] t14727 = true := by
  dsimp only [t14727, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t33638_ok,t33639_ok,t33640_ok,t33641_ok,t33642_ok]
  decide +kernel
def t14726 : CertTree := (.dual 10002 [(1111,p 0xa94940a49c890628b1483162082),(556,p 0xa94940a49c890628b14830e1882)] [])
theorem t14726_ok : checkTreeNode 11 72 7 [3,0,1,0,5,0,2,6,0,4] [] [] t14726 = true := by
  decide +kernel
def t14725 : CertTree := (.dual 9998 [(513,p 0xaaa520e290614828f1c831a3082),(256,p 0xaaa520e290614828f1c83162082),(769,p 0x1521080e1882)] [])
theorem t14725_ok : checkTreeNode 11 72 7 [3,0,1,0,5,6,2,0,0,4] [] [] t14725 = true := by
  decide +kernel
def t14724 : CertTree := (.dual 8 [(1,p 0xaaa520e3c731439881cc3162882)] [])
theorem t14724_ok : checkTreeNode 11 72 7 [3,0,1,6,5,0,2,0,0,4] [] [] t14724 = true := by
  decide +kernel
def t14723 : CertTree := (.advance 1 3 t33637)
theorem t14723_ok : checkTreeNode 11 72 7 [3,6,1,0,5,0,2,0,0,4] [] [] t14723 = true := by
  dsimp only [t14723, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t33637_ok]
  decide +kernel
def t14722 : CertTree := (.dual 30 [(1,p 0x1554a41ca90628f1883162882),(2,p 0x1554a41c88e628d1483122082),(2,p 0x1529081e318a14840e1882),(1,p 0xa4a4318c10840a1082)] [])
theorem t14722_ok : checkTreeNode 11 72 7 [3,0,1,0,5,0,2,0,0,4] [6] [] t14722 = true := by
  decide +kernel
def t14721 : CertTree := (.dual 10001 [(102,p 0x153cb1483122082),(408,p 0x113cb1483122082),(1225,p 0x113cb14830e1882),(102,p 0x112cb14830e1882),(306,p 0xf2cb14830e1882),(102,p 0xf2c910830e1882)] [])
theorem t14721_ok : checkTreeNode 11 72 7 [3,0,1,0,0,0,2,6,4,5] [] [] t14721 = true := by
  decide +kernel
def t14720 : CertTree := (.branch false t33632 [(1,t33633),(3,t33634),(4,t33635),(7,t33636)])
theorem t14720_ok : checkTreeNode 11 72 7 [3,0,1,0,0,6,2,0,4,5] [] [] t14720 = true := by
  dsimp only [t14720, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t33632_ok,t33633_ok,t33634_ok,t33635_ok,t33636_ok]
  decide +kernel
def t14719 : CertTree := (.branch false t33627 [(1,t33628),(3,t33629),(5,t33630),(7,t33631)])
theorem t14719_ok : checkTreeNode 11 72 7 [3,0,1,0,6,0,2,0,4,5] [] [] t14719 = true := by
  dsimp only [t14719, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t33627_ok,t33628_ok,t33629_ok,t33630_ok,t33631_ok]
  decide +kernel
def t14718 : CertTree := (.dual 10000 [(526,p 0x54a41c99e39481ca3162882),(827,p 0x54a41c89e294814a3122082),(76,p 0xf14a5121882),(225,p 0x73181884)] [])
theorem t14718_ok : checkTreeNode 11 72 7 [3,0,1,6,0,0,2,0,4,5] [] [] t14718 = true := by
  decide +kernel
def t14717 : CertTree := (.conflictDup 0 2 8 10)
theorem t14717_ok : checkTreeNode 11 72 7 [3,6,1,0,0,0,2,0,4,5] [] [] t14717 = true := by
  decide +kernel
def t14716 : CertTree := (.dual 30 [(1,p 0xa94839544f1883162882),(2,p 0xa9483913cd1483122082),(2,p 0x52103cd14840e1882),(1,p 0x34b10840a1082)] [])
theorem t14716_ok : checkTreeNode 11 72 7 [3,0,1,0,0,0,2,0,4,5] [6] [] t14716 = true := by
  decide +kernel
def t14715 : CertTree := (.advance 5 7 t33626)
theorem t14715_ok : checkTreeNode 11 72 7 [3,0,1,0,0,5,2,0,4,6] [] [] t14715 = true := by
  dsimp only [t14715, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t33626_ok]
  decide +kernel
def t14714 : CertTree := (.dual 30 [(1,p 0x15294914a40a51c528c44f1883162882),(2,p 0xa94a48a520528e3cd1483122082),(2,p 0x15294914a40d14840e1882),(1,p 0xa94a48b10840a1082),(9,p 0x5294)] [])
theorem t14714_ok : checkTreeNode 11 72 7 [3,0,1,0,0,5,2,6,4,0] [] [] t14714 = true := by
  decide +kernel
def t14713 : CertTree := (.dual 9998 [(385,p 0x1529492a520e290614828f1c831a3082),(384,p 0x1529492a520e290614828f1c83162882),(769,p 0x2a529221080e1882)] [])
theorem t14713_ok : checkTreeNode 11 72 7 [3,0,1,0,6,5,2,0,4,0] [] [] t14713 = true := by
  decide +kernel
def t14712 : CertTree := (.conflictDup 2 4 5 7)
theorem t14712_ok : checkTreeNode 11 72 7 [3,0,1,6,0,5,2,0,4,0] [] [] t14712 = true := by
  decide +kernel
def t14711 : CertTree := (.conflictDup 1 3 5 7)
theorem t14711_ok : checkTreeNode 11 72 7 [3,6,1,0,0,5,2,0,4,0] [] [] t14711 = true := by
  decide +kernel
def t14710 : CertTree := (.dual 30 [(1,p 0x2a529254a41c520c44f1883162882),(2,p 0x2a529254a41c420c3cd1483122082),(2,p 0x15294914840d14840e1882),(1,p 0xa94a48b10840a1082),(9,p 0x5294)] [])
theorem t14710_ok : checkTreeNode 11 72 7 [3,0,1,0,0,5,2,0,4,0] [6] [] t14710 = true := by
  decide +kernel
def t14709 : CertTree := (.branch false t33621 [(1,t33622),(3,t33623),(5,t33624),(7,t33625)])
theorem t14709_ok : checkTreeNode 11 72 7 [3,0,1,0,5,0,2,0,4,6] [] [] t14709 = true := by
  dsimp only [t14709, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t33621_ok,t33622_ok,t33623_ok,t33624_ok,t33625_ok]
  decide +kernel
def t14708 : CertTree := (.dual 30 [(1,p 0x15294914a40a51ca90628f1883162882),(2,p 0x15294914a40a51c88e628d1483122082),(2,p 0x2a529229481e318a14840e1882),(1,p 0x54a524318c10840a1082),(9,p 0x5294)] [])
theorem t14708_ok : checkTreeNode 11 72 7 [3,0,1,0,5,0,2,6,4,0] [] [] t14708 = true := by
  decide +kernel
def t14707 : CertTree := (.dual 9998 [(385,p 0x1529492a520e290614828f1c831a3082),(384,p 0x1529492a520e290614828f1c83162882),(769,p 0x2a529221080e1882)] [])
theorem t14707_ok : checkTreeNode 11 72 7 [3,0,1,0,5,6,2,0,4,0] [] [] t14707 = true := by
  decide +kernel
def t14706 : CertTree := (.dual 30 [(1,p 0x1529492a520e548314398818c3162882),(2,p 0xa94a495290722398a18c4122082),(2,p 0x15294914840f18c50e1882),(1,p 0x2a529218c60a1082),(9,p 0x5294)] [])
theorem t14706_ok : checkTreeNode 11 72 7 [3,0,1,6,5,0,2,0,4,0] [] [] t14706 = true := by
  decide +kernel
def t14705 : CertTree := (.dual 4 [(1,p 0xa94a49325071e398a2c420c2104),(2,p 0x5294)] [])
theorem t14705_ok : checkTreeNode 11 72 7 [3,6,1,0,5,0,2,0,4,0] [] [] t14705 = true := by
  decide +kernel
def t14704 : CertTree := (.dual 30 [(1,p 0x2a529254a41ca90628f1883162882),(2,p 0x2a529254a41c88e628d1483122082),(2,p 0x2a529229081e318a14840e1882),(1,p 0x54a524318c10840a1082),(9,p 0x5294)] [])
theorem t14704_ok : checkTreeNode 11 72 7 [3,0,1,0,5,0,2,0,4,0] [6] [] t14704 = true := by
  decide +kernel
def t4921 : CertTree := (.branch false t14734 [(1,t14735),(3,t14736),(4,t14737),(5,t14738),(7,t14739)])
theorem t4921_ok : checkTreeNode 11 72 6 [3,0,1,0,0,0,2,0,5,4] [] [] t4921 = true := by
  dsimp only [t4921, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t14734_ok,t14735_ok,t14736_ok,t14737_ok,t14738_ok,t14739_ok]
  decide +kernel
def t4920 : CertTree := (.dual 6 [(1,p 0x15292814939144b1483122082)] [])
theorem t4920_ok : checkTreeNode 11 72 6 [3,0,1,0,0,0,2,5,0,4] [] [] t4920 = true := by
  decide +kernel
def t4919 : CertTree := (.branch false t14728 [(1,t14729),(3,t14730),(4,t14731),(7,t14732),(8,t14733)])
theorem t4919_ok : checkTreeNode 11 72 6 [3,0,1,0,0,5,2,0,0,4] [] [] t4919 = true := by
  dsimp only [t4919, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t14728_ok,t14729_ok,t14730_ok,t14731_ok,t14732_ok,t14733_ok]
  decide +kernel
def t4918 : CertTree := (.branch false t14722 [(1,t14723),(3,t14724),(5,t14725),(7,t14726),(8,t14727)])
theorem t4918_ok : checkTreeNode 11 72 6 [3,0,1,0,5,0,2,0,0,4] [] [] t4918 = true := by
  dsimp only [t4918, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t14722_ok,t14723_ok,t14724_ok,t14725_ok,t14726_ok,t14727_ok]
  decide +kernel
def t4917 : CertTree := (.dual 10000 [(154,p 0x1554a41ca9e39481ca3162882),(308,p 0x1554a41c99e39481ca3162882),(153,p 0x1554a41c99e39481ca3162082),(616,p 0x1554a41c89e294814a3122082),(307,p 0x2a890838f14a5121882),(1231,p 0x4a52)] [])
theorem t4917_ok : checkTreeNode 11 72 6 [3,0,1,5,0,0,2,0,0,4] [] [] t4917 = true := by
  decide +kernel
def t4916 : CertTree := (.dual 2 [(1,p 0x55121071e5922106),(1,p 0x294a)] [])
theorem t4916_ok : checkTreeNode 11 72 6 [3,5,1,0,0,0,2,0,0,4] [] [] t4916 = true := by
  decide +kernel
def t4915 : CertTree := (.dual 30 [(1,p 0x2aa94839544f1883162882),(2,p 0x2aa9483913cd1483122082),(2,p 0x2a52103cd14840e1882),(1,p 0x525234b10840a1082)] [])
theorem t4915_ok : checkTreeNode 11 72 6 [3,0,1,0,0,0,2,0,0,4] [5] [] t4915 = true := by
  decide +kernel
def t4914 : CertTree := (.branch false t14716 [(1,t14717),(3,t14718),(4,t14719),(5,t14720),(7,t14721)])
theorem t4914_ok : checkTreeNode 11 72 6 [3,0,1,0,0,0,2,0,4,5] [] [] t4914 = true := by
  dsimp only [t4914, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t14716_ok,t14717_ok,t14718_ok,t14719_ok,t14720_ok,t14721_ok]
  decide +kernel
def t4913 : CertTree := (.dual 9998 [(247,p 0x2a5292294814a39344d1483162882),(185,p 0x2a5292294814a39344b1483162882),(617,p 0x2a5292294814a39344b1483122082),(247,p 0x2a5292294814a39144b1483122082),(185,p 0x2a5292294814a3913cb1483122082),(62,p 0x529414a50e1882)] [])
theorem t4913_ok : checkTreeNode 11 72 6 [3,0,1,0,0,0,2,5,4,0] [] [] t4913 = true := by
  decide +kernel
def t4912 : CertTree := (.branch false t14710 [(1,t14711),(3,t14712),(4,t14713),(7,t14714),(9,t14715)])
theorem t4912_ok : checkTreeNode 11 72 6 [3,0,1,0,0,5,2,0,4,0] [] [] t4912 = true := by
  dsimp only [t4912, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t14710_ok,t14711_ok,t14712_ok,t14713_ok,t14714_ok,t14715_ok]
  decide +kernel
def t4911 : CertTree := (.branch false t14704 [(1,t14705),(3,t14706),(5,t14707),(7,t14708),(9,t14709)])
theorem t4911_ok : checkTreeNode 11 72 6 [3,0,1,0,5,0,2,0,4,0] [] [] t4911 = true := by
  dsimp only [t4911, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t14704_ok,t14705_ok,t14706_ok,t14707_ok,t14708_ok,t14709_ok]
  decide +kernel
def t4910 : CertTree := (.dual 10000 [(385,p 0x2a529254a41c99e39481ca3162882),(1153,p 0x2a529254941c89a314814a3122082),(385,p 0xa528318c),(4615,p 0x5294)] [])
theorem t4910_ok : checkTreeNode 11 72 6 [3,0,1,5,0,0,2,0,4,0] [] [] t4910 = true := by
  decide +kernel
def t4909 : CertTree := (.dual 10000 [(769,p 0x2a529254941c89e58a41852082102),(769,p 0x2a52924c941c79e58841842082102),(770,p 0x2a529244841c7962108),(769,p 0x529421081e294a),(769,p 0xa528294a),(3077,p 0x5294)] [])
theorem t4909_ok : checkTreeNode 11 72 6 [3,5,1,0,0,0,2,0,4,0] [] [] t4909 = true := by
  decide +kernel
def t4908 : CertTree := (.dual 30 [(1,p 0x54a524a94839544f1883162882),(2,p 0x54a524a9483913cd1483122082),(2,p 0x54a52452103cd14840e1882),(1,p 0x2a529234b10840a1082),(9,p 0x5294)] [])
theorem t4908_ok : checkTreeNode 11 72 6 [3,0,1,0,0,0,2,0,4,0] [5] [] t4908 = true := by
  decide +kernel
def t1280 : CertTree := (.dual 30 [(1,p 0x55529072a89e31062cb),(2,p 0x55529072279a2906249),(2,p 0x54a42079a29081c7),(1,p 0xa4a46962108145),(9,p 0x3)] [])
theorem t1280_ok : checkTreeNode 11 72 5 [0,0,1,0,0,0,2,0,0,3] [4] [] t1280 = true := by
  decide +kernel
def t1263 : CertTree := (.branch false t4915 [(1,t4916),(3,t4917),(4,t4918),(5,t4919),(7,t4920),(8,t4921)])
theorem t1263_ok : checkTreeNode 11 72 5 [3,0,1,0,0,0,2,0,0,4] [] [] t1263 = true := by
  dsimp only [t1263, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t4915_ok,t4916_ok,t4917_ok,t4918_ok,t4919_ok,t4920_ok,t4921_ok]
  decide +kernel
def t1262 : CertTree := (.branch false t4908 [(1,t4909),(3,t4910),(4,t4911),(5,t4912),(7,t4913),(9,t4914)])
theorem t1262_ok : checkTreeNode 11 72 5 [3,0,1,0,0,0,2,0,4,0] [] [] t1262 = true := by
  dsimp only [t1262, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t4908_ok,t4909_ok,t4910_ok,t4911_ok,t4912_ok,t4913_ok,t4914_ok]
  decide +kernel
end Pure11L72
