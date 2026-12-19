import Pure11L72C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000

namespace Pure11L72
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge
open LeapsInBounds.Golomb
def t227993 : CertTree := (.dual 2 [(1,p 0x122106)] [])
theorem t227993_ok : checkTreeNode 11 72 16 [3,10,1,0,7,5,4,15,2,6] [] [] t227993 = true := by
  decide +kernel
def t227992 : CertTree := (.conflictDup 2 4 4 7)
theorem t227992_ok : checkTreeNode 11 72 16 [3,10,1,15,7,5,4,0,2,6] [] [] t227992 = true := by
  decide +kernel
def t227991 : CertTree := (.dual 30 [(1,p 0x15290714830841478c41852082902),(2,p 0xa94838841868a41842082102),(2,p 0xa4202908),(1,p 0x2108)] [])
theorem t227991_ok : checkTreeNode 11 72 16 [3,10,1,0,7,5,4,0,2,6] [15] [] t227991 = true := by
  decide +kernel
def t224853 : CertTree := (.branch false t227991 [(3,t227992),(7,t227993)])
theorem t224853_ok : checkTreeNode 11 72 15 [3,10,1,0,7,5,4,0,2,6] [] [] t224853 = true := by
  dsimp only [t224853, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t227991_ok,t227992_ok,t227993_ok]
  decide +kernel
def t217880 : CertTree := (.conflictDup 1 4 7 10)
theorem t217880_ok : checkTreeNode 11 72 14 [3,11,1,8,0,6,4,13,2,5] [] [] t217880 = true := by
  decide +kernel
def t217879 : CertTree := (.conflictDup 0 4 4 7)
theorem t217879_ok : checkTreeNode 11 72 14 [3,11,1,8,13,6,4,0,2,5] [] [] t217879 = true := by
  decide +kernel
def t217878 : CertTree := (.dual 30 [(1,p 0x1529071483111ca40c51852882942),(2,p 0x54a41c420c3c62902946),(2,p 0x29081a2948),(1,p 0x294a)] [])
theorem t217878_ok : checkTreeNode 11 72 14 [3,11,1,8,0,6,4,0,2,5] [13] [] t217878 = true := by
  decide +kernel
def t217877 : CertTree := (.conflictDup 4 7 7 10)
theorem t217877_ok : checkTreeNode 11 72 14 [3,8,1,0,6,10,4,13,2,5] [] [] t217877 = true := by
  decide +kernel
def t217876 : CertTree := (.conflictDup 2 4 5 7)
theorem t217876_ok : checkTreeNode 11 72 14 [3,8,1,13,6,10,4,0,2,5] [] [] t217876 = true := by
  decide +kernel
def t217875 : CertTree := (.dual 30 [(1,p 0x15290714830841478c41852082902),(2,p 0xa94838841868a41842082102),(2,p 0xa4202908),(1,p 0x2108)] [])
theorem t217875_ok : checkTreeNode 11 72 14 [3,8,1,0,6,10,4,0,2,5] [13] [] t217875 = true := by
  decide +kernel
def t217874 : CertTree := (.advance 0 3 t224853)
theorem t217874_ok : checkTreeNode 11 72 14 [3,10,1,0,7,5,4,0,2,6] [] [] t217874 = true := by
  dsimp only [t217874, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t224853_ok]
  decide +kernel
def t217873 : CertTree := (.conflictDup 1 4 7 10)
theorem t217873_ok : checkTreeNode 11 72 14 [3,11,1,8,0,4,6,13,2,5] [] [] t217873 = true := by
  decide +kernel
def t217872 : CertTree := (.conflictDup 0 4 4 7)
theorem t217872_ok : checkTreeNode 11 72 14 [3,11,1,8,13,4,6,0,2,5] [] [] t217872 = true := by
  decide +kernel
def t217871 : CertTree := (.dual 30 [(1,p 0x1529071483111ca40c51852882942),(2,p 0x54a41c420c3c62902946),(2,p 0x29081a2948),(1,p 0x294a)] [])
theorem t217871_ok : checkTreeNode 11 72 14 [3,11,1,8,0,4,6,0,2,5] [13] [] t217871 = true := by
  decide +kernel
def t203499 : CertTree := (.branch false t217878 [(4,t217879),(7,t217880)])
theorem t203499_ok : checkTreeNode 11 72 13 [3,11,1,8,0,6,4,0,2,5] [] [] t203499 = true := by
  dsimp only [t203499, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t217878_ok,t217879_ok,t217880_ok]
  decide +kernel
def t203498 : CertTree := (.branch false t217875 [(3,t217876),(7,t217877)])
theorem t203498_ok : checkTreeNode 11 72 13 [3,8,1,0,6,10,4,0,2,5] [] [] t203498 = true := by
  dsimp only [t203498, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t217875_ok,t217876_ok,t217877_ok]
  decide +kernel
def t203497 : CertTree := (.advance 0 2 t217874)
theorem t203497_ok : checkTreeNode 11 72 13 [3,10,1,0,7,5,4,0,2,6] [] [] t203497 = true := by
  dsimp only [t203497, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t217874_ok]
  decide +kernel
def t203496 : CertTree := (.conflictDup 2 6 6 10)
theorem t203496_ok : checkTreeNode 11 72 13 [3,0,1,9,11,4,12,6,2,5] [] [] t203496 = true := by
  decide +kernel
def t203495 : CertTree := (.conflictDup 1 3 7 10)
theorem t203495_ok : checkTreeNode 11 72 13 [3,12,1,9,11,4,0,6,2,5] [] [] t203495 = true := by
  decide +kernel
def t203494 : CertTree := (.dual 30 [(1,p 0x54a39841ca1ce4162882),(2,p 0x2a41cc1ce5122082),(2,p 0xf1ce60e1882),(1,p 0x1ce70a1082)] [])
theorem t203494_ok : checkTreeNode 11 72 13 [3,0,1,9,11,4,0,6,2,5] [12] [] t203494 = true := by
  decide +kernel
def t203493 : CertTree := (.branch false t217871 [(4,t217872),(7,t217873)])
theorem t203493_ok : checkTreeNode 11 72 13 [3,11,1,8,0,4,6,0,2,5] [] [] t203493 = true := by
  dsimp only [t203493, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t217871_ok,t217872_ok,t217873_ok]
  decide +kernel
def t177486 : CertTree := (.dual 30 [(1,p 0x22394818a3162882),(2,p 0x1e314814a3122082),(2,p 0xd14a40e1882),(1,p 0x14a50a1082)] [])
theorem t177486_ok : checkTreeNode 11 72 12 [3,0,1,8,0,6,4,11,2,5] [] [] t177486 = true := by
  decide +kernel
def t177485 : CertTree := (.dual 9998 [(385,p 0x2a520e2506162882),(1153,p 0x2a4a0e2106122082)] [])
theorem t177485_ok : checkTreeNode 11 72 12 [3,0,1,8,11,6,4,0,2,5] [] [] t177485 = true := by
  decide +kernel
def t177484 : CertTree := (.advance 1 3 t203499)
theorem t177484_ok : checkTreeNode 11 72 12 [3,11,1,8,0,6,4,0,2,5] [] [] t177484 = true := by
  dsimp only [t177484, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t203499_ok]
  decide +kernel
def t177483 : CertTree := (.dual 30 [(1,p 0x2a520e290622394818a3162882),(2,p 0x2a520e21061e314814a3122082),(2,p 0x14840d14a40e1882),(1,p 0x14a50a1082)] [])
theorem t177483_ok : checkTreeNode 11 72 12 [3,0,1,8,0,6,4,0,2,5] [11] [] t177483 = true := by
  decide +kernel
def t177482 : CertTree := (.advance 0 3 t203498)
theorem t177482_ok : checkTreeNode 11 72 12 [3,8,1,0,6,10,4,0,2,5] [] [] t177482 = true := by
  dsimp only [t177482, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t203498_ok]
  decide +kernel
def t177481 : CertTree := (.advance 4 6 t203497)
theorem t177481_ok : checkTreeNode 11 72 12 [3,10,1,0,7,5,4,0,2,6] [] [] t177481 = true := by
  dsimp only [t177481, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t203497_ok]
  decide +kernel
def t177480 : CertTree := (.dual 30 [(1,p 0x22394818a3162882),(2,p 0x1e314814a3122082),(2,p 0xd14a40e1882),(1,p 0x14a50a1082)] [])
theorem t177480_ok : checkTreeNode 11 72 12 [3,0,1,9,0,4,11,6,2,5] [] [] t177480 = true := by
  decide +kernel
def t177479 : CertTree := (.branch false t203494 [(1,t203495),(6,t203496)])
theorem t177479_ok : checkTreeNode 11 72 12 [3,0,1,9,11,4,0,6,2,5] [] [] t177479 = true := by
  dsimp only [t177479, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t203494_ok,t203495_ok,t203496_ok]
  decide +kernel
def t177478 : CertTree := (.dual 8 [(1,p 0x2239cc3452902946),(1,p 0x447398314a),(2,p 0x739c294a)] [])
theorem t177478_ok : checkTreeNode 11 72 12 [3,11,1,9,0,4,0,6,2,5] [] [] t177478 = true := by
  decide +kernel
def t177477 : CertTree := (.dual 30 [(1,p 0x1528e622394818a3162882),(2,p 0x1520e61e314814a3122082),(2,p 0x78e730d14a40e1882),(1,p 0x39ce14a50a1082)] [])
theorem t177477_ok : checkTreeNode 11 72 12 [3,0,1,9,0,4,0,6,2,5] [11] [] t177477 = true := by
  decide +kernel
def t177476 : CertTree := (.dual 10002 [(833,p 0x1a314818a3122082),(834,p 0x1a314814a3122082)] [])
theorem t177476_ok : checkTreeNode 11 72 12 [3,0,1,8,0,4,6,11,2,5] [] [] t177476 = true := by
  decide +kernel
def t177475 : CertTree := (.dual 10 [(1,p 0x54a41c520c21051a3082)] [])
theorem t177475_ok : checkTreeNode 11 72 12 [3,0,1,8,11,4,6,0,2,5] [] [] t177475 = true := by
  decide +kernel
def t177474 : CertTree := (.advance 1 3 t203493)
theorem t177474_ok : checkTreeNode 11 72 12 [3,11,1,8,0,4,6,0,2,5] [] [] t177474 = true := by
  dsimp only [t177474, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t203493_ok]
  decide +kernel
def t177473 : CertTree := (.dual 30 [(1,p 0x2a520e290622394818a3162882),(2,p 0x2a520e21061e314814a3122082),(2,p 0x14840d14a40e1882),(1,p 0x14a50a1082)] [])
theorem t177473_ok : checkTreeNode 11 72 12 [3,0,1,8,0,4,6,0,2,5] [11] [] t177473 = true := by
  decide +kernel
def t143202 : CertTree := (.branch false t177483 [(1,t177484),(4,t177485),(7,t177486)])
theorem t143202_ok : checkTreeNode 11 72 11 [3,0,1,8,0,6,4,0,2,5] [] [] t143202 = true := by
  dsimp only [t143202, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t177483_ok,t177484_ok,t177485_ok,t177486_ok]
  decide +kernel
def t143201 : CertTree := (.conflictDup 0 3 7 9)
theorem t143201_ok : checkTreeNode 11 72 11 [3,8,1,0,6,0,4,10,2,5] [] [] t143201 = true := by
  decide +kernel
def t143200 : CertTree := (.advance 0 2 t177482)
theorem t143200_ok : checkTreeNode 11 72 11 [3,8,1,0,6,10,4,0,2,5] [] [] t143200 = true := by
  dsimp only [t143200, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t177482_ok]
  decide +kernel
def t143199 : CertTree := (.conflictDup 0 2 2 4)
theorem t143199_ok : checkTreeNode 11 72 11 [3,8,1,10,6,0,4,0,2,5] [] [] t143199 = true := by
  decide +kernel
def t143198 : CertTree := (.dual 30 [(1,p 0x2a520e54831478c41852082902),(2,p 0x2a520e44731468a41842082102),(2,p 0x52103c63142908),(1,p 0x63182108)] [])
theorem t143198_ok : checkTreeNode 11 72 11 [3,8,1,0,6,0,4,0,2,5] [10] [] t143198 = true := by
  decide +kernel
def t143197 : CertTree := (.conflictDup 4 6 7 9)
theorem t143197_ok : checkTreeNode 11 72 11 [3,0,1,0,7,5,4,10,2,6] [] [] t143197 = true := by
  decide +kernel
def t143196 : CertTree := (.dual 30 [(1,p 0x54a41c520c2105162882),(2,p 0x2a520e2106122082),(2,p 0x29080e1882),(1,p 0xa1082)] [])
theorem t143196_ok : checkTreeNode 11 72 11 [3,0,1,10,7,5,4,0,2,6] [] [] t143196 = true := by
  decide +kernel
def t143195 : CertTree := (.advance 1 3 t177481)
theorem t143195_ok : checkTreeNode 11 72 11 [3,10,1,0,7,5,4,0,2,6] [] [] t143195 = true := by
  dsimp only [t143195, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t177481_ok]
  decide +kernel
def t143194 : CertTree := (.dual 30 [(1,p 0x2a520e290610828f1883162882),(2,p 0x15290710830d1483122082),(2,p 0x521014840e1882),(1,p 0x10840a1082)] [])
theorem t143194_ok : checkTreeNode 11 72 11 [3,0,1,0,7,5,4,0,2,6] [10] [] t143194 = true := by
  decide +kernel
def t143193 : CertTree := (.branch false t177477 [(1,t177478),(4,t177479),(6,t177480)])
theorem t143193_ok : checkTreeNode 11 72 11 [3,0,1,9,0,4,0,6,2,5] [] [] t143193 = true := by
  dsimp only [t143193, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t177477_ok,t177478_ok,t177479_ok,t177480_ok]
  decide +kernel
def t143192 : CertTree := (.branch false t177473 [(1,t177474),(4,t177475),(7,t177476)])
theorem t143192_ok : checkTreeNode 11 72 11 [3,0,1,8,0,4,6,0,2,5] [] [] t143192 = true := by
  dsimp only [t143192, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t177473_ok,t177474_ok,t177475_ok,t177476_ok]
  decide +kernel
def t103815 : CertTree := (.dual 30 [(1,p 0xf1883162882),(2,p 0xd1483122082),(2,p 0x14840e1882),(1,p 0x10840a1082)] [])
theorem t103815_ok : checkTreeNode 11 72 10 [3,0,1,0,8,6,4,9,2,5] [] [] t103815 = true := by
  decide +kernel
def t103814 : CertTree := (.conflictDup 2 4 5 7)
theorem t103814_ok : checkTreeNode 11 72 10 [3,0,1,9,8,6,4,0,2,5] [] [] t103814 = true := by
  decide +kernel
def t103813 : CertTree := (.conflictDup 1 3 5 7)
theorem t103813_ok : checkTreeNode 11 72 10 [3,9,1,0,8,6,4,0,2,5] [] [] t103813 = true := by
  decide +kernel
def t103812 : CertTree := (.dual 30 [(1,p 0x2a520e290610828f1883162882),(2,p 0x15290710830d1483122082),(2,p 0x521014840e1882),(1,p 0x10840a1082)] [])
theorem t103812_ok : checkTreeNode 11 72 10 [3,0,1,0,8,6,4,0,2,5] [9] [] t103812 = true := by
  decide +kernel
def t103811 : CertTree := (.advance 5 7 t143202)
theorem t103811_ok : checkTreeNode 11 72 10 [3,0,1,8,0,6,4,0,2,5] [] [] t103811 = true := by
  dsimp only [t103811, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t143202_ok]
  decide +kernel
def t103810 : CertTree := (.dual 30 [(1,p 0xf1883162882),(2,p 0xd1483122082),(2,p 0x14840e1882),(1,p 0x10840a1082)] [])
theorem t103810_ok : checkTreeNode 11 72 10 [3,0,1,0,6,8,4,9,2,5] [] [] t103810 = true := by
  decide +kernel
def t103809 : CertTree := (.dual 30 [(1,p 0x54a41c520c2105162882),(2,p 0x2a520e2106122082),(2,p 0x29080e1882),(1,p 0xa1082)] [])
theorem t103809_ok : checkTreeNode 11 72 10 [3,0,1,9,6,8,4,0,2,5] [] [] t103809 = true := by
  decide +kernel
def t103808 : CertTree := (.conflictDup 0 2 5 7)
theorem t103808_ok : checkTreeNode 11 72 10 [3,9,1,0,6,8,4,0,2,5] [] [] t103808 = true := by
  decide +kernel
def t103807 : CertTree := (.dual 30 [(1,p 0x2a520e290610828f1883162882),(2,p 0x15290710830d1483122082),(2,p 0x521014840e1882),(1,p 0x10840a1082)] [])
theorem t103807_ok : checkTreeNode 11 72 10 [3,0,1,0,6,8,4,0,2,5] [9] [] t103807 = true := by
  decide +kernel
def t103806 : CertTree := (.branch false t143198 [(3,t143199),(5,t143200),(7,t143201)])
theorem t103806_ok : checkTreeNode 11 72 10 [3,8,1,0,6,0,4,0,2,5] [] [] t103806 = true := by
  dsimp only [t103806, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t143198_ok,t143199_ok,t143200_ok,t143201_ok]
  decide +kernel
def t103805 : CertTree := (.branch false t143194 [(1,t143195),(3,t143196),(7,t143197)])
theorem t103805_ok : checkTreeNode 11 72 10 [3,0,1,0,7,5,4,0,2,6] [] [] t103805 = true := by
  dsimp only [t103805, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t143194_ok,t143195_ok,t143196_ok,t143197_ok]
  decide +kernel
def t103804 : CertTree := (.conflictDup 5 7 7 9)
theorem t103804_ok : checkTreeNode 11 72 10 [3,0,1,0,5,7,4,9,2,6] [] [] t103804 = true := by
  decide +kernel
def t103803 : CertTree := (.dual 30 [(1,p 0x54a41c520c2105162882),(2,p 0x2a520e2106122082),(2,p 0x29080e1882),(1,p 0xa1082)] [])
theorem t103803_ok : checkTreeNode 11 72 10 [3,0,1,9,5,7,4,0,2,6] [] [] t103803 = true := by
  decide +kernel
def t103802 : CertTree := (.conflictDup 0 2 4 6)
theorem t103802_ok : checkTreeNode 11 72 10 [3,9,1,0,5,7,4,0,2,6] [] [] t103802 = true := by
  decide +kernel
def t103801 : CertTree := (.dual 30 [(1,p 0x2a520e290610828f1883162882),(2,p 0x15290710830d1483122082),(2,p 0x521014840e1882),(1,p 0x10840a1082)] [])
theorem t103801_ok : checkTreeNode 11 72 10 [3,0,1,0,5,7,4,0,2,6] [9] [] t103801 = true := by
  decide +kernel
def t103800 : CertTree := (.conflictDup 5 7 7 10)
theorem t103800_ok : checkTreeNode 11 72 10 [3,0,1,0,0,4,9,6,2,5] [] [] t103800 = true := by
  decide +kernel
def t103799 : CertTree := (.conflictDup 4 6 7 10)
theorem t103799_ok : checkTreeNode 11 72 10 [3,0,1,0,9,4,0,6,2,5] [] [] t103799 = true := by
  decide +kernel
def t103798 : CertTree := (.advance 2 4 t143193)
theorem t103798_ok : checkTreeNode 11 72 10 [3,0,1,9,0,4,0,6,2,5] [] [] t103798 = true := by
  dsimp only [t103798, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t143193_ok]
  decide +kernel
def t103797 : CertTree := (.conflictDup 0 3 7 10)
theorem t103797_ok : checkTreeNode 11 72 10 [3,9,1,0,0,4,0,6,2,5] [] [] t103797 = true := by
  decide +kernel
def t103796 : CertTree := (.dual 30 [(1,p 0x2a51cc44f1883162882),(2,p 0x2a41cc3cd1483122082),(2,p 0x78e730d14840e1882),(1,p 0xe738b10840a1082)] [])
theorem t103796_ok : checkTreeNode 11 72 10 [3,0,1,0,0,4,0,6,2,5] [9] [] t103796 = true := by
  decide +kernel
def t103795 : CertTree := (.dual 30 [(1,p 0xf1883162882),(2,p 0xd1483122082),(2,p 0x14840e1882),(1,p 0x10840a1082)] [])
theorem t103795_ok : checkTreeNode 11 72 10 [3,0,1,0,8,4,6,9,2,5] [] [] t103795 = true := by
  decide +kernel
def t103794 : CertTree := (.conflictDup 2 4 5 7)
theorem t103794_ok : checkTreeNode 11 72 10 [3,0,1,9,8,4,6,0,2,5] [] [] t103794 = true := by
  decide +kernel
def t103793 : CertTree := (.conflictDup 1 3 5 7)
theorem t103793_ok : checkTreeNode 11 72 10 [3,9,1,0,8,4,6,0,2,5] [] [] t103793 = true := by
  decide +kernel
def t103792 : CertTree := (.dual 30 [(1,p 0x2a520e290610828f1883162882),(2,p 0x15290710830d1483122082),(2,p 0x521014840e1882),(1,p 0x10840a1082)] [])
theorem t103792_ok : checkTreeNode 11 72 10 [3,0,1,0,8,4,6,0,2,5] [9] [] t103792 = true := by
  decide +kernel
def t103791 : CertTree := (.advance 5 7 t143192)
theorem t103791_ok : checkTreeNode 11 72 10 [3,0,1,8,0,4,6,0,2,5] [] [] t103791 = true := by
  dsimp only [t103791, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t143192_ok]
  decide +kernel
def t103790 : CertTree := (.dual 30 [(1,p 0xf1883162882),(2,p 0xd1483122082),(2,p 0x14840e1882),(1,p 0x10840a1082)] [])
theorem t103790_ok : checkTreeNode 11 72 10 [3,0,1,0,6,4,8,9,2,5] [] [] t103790 = true := by
  decide +kernel
def t103789 : CertTree := (.conflictDup 2 4 4 6)
theorem t103789_ok : checkTreeNode 11 72 10 [3,0,1,9,6,4,8,0,2,5] [] [] t103789 = true := by
  decide +kernel
def t103788 : CertTree := (.conflictDup 0 2 5 7)
theorem t103788_ok : checkTreeNode 11 72 10 [3,9,1,0,6,4,8,0,2,5] [] [] t103788 = true := by
  decide +kernel
def t103787 : CertTree := (.dual 30 [(1,p 0x2a520e290610828f1883162882),(2,p 0x15290710830d1483122082),(2,p 0x521014840e1882),(1,p 0x10840a1082)] [])
theorem t103787_ok : checkTreeNode 11 72 10 [3,0,1,0,6,4,8,0,2,5] [9] [] t103787 = true := by
  decide +kernel
def t103786 : CertTree := (.conflictDup 5 7 7 10)
theorem t103786_ok : checkTreeNode 11 72 10 [3,0,1,0,0,4,9,5,2,6] [] [] t103786 = true := by
  decide +kernel
def t103785 : CertTree := (.conflictDup 4 6 7 10)
theorem t103785_ok : checkTreeNode 11 72 10 [3,0,1,0,9,4,0,5,2,6] [] [] t103785 = true := by
  decide +kernel
def t103784 : CertTree := (.dual 10002 [(833,p 0x1524e61a314818a3122082),(834,p 0x1320e61a314814a3122082)] [])
theorem t103784_ok : checkTreeNode 11 72 10 [3,0,1,9,0,4,0,5,2,6] [] [] t103784 = true := by
  decide +kernel
def t103783 : CertTree := (.conflictDup 0 3 7 10)
theorem t103783_ok : checkTreeNode 11 72 10 [3,9,1,0,0,4,0,5,2,6] [] [] t103783 = true := by
  decide +kernel
def t103782 : CertTree := (.dual 30 [(1,p 0x2a51cc44f1883162882),(2,p 0x2a41cc3cd1483122082),(2,p 0x78e730d14840e1882),(1,p 0xe738b10840a1082)] [])
theorem t103782_ok : checkTreeNode 11 72 10 [3,0,1,0,0,4,0,5,2,6] [9] [] t103782 = true := by
  decide +kernel
def t64794 : CertTree := (.conflictDup 5 7 7 9)
theorem t64794_ok : checkTreeNode 11 72 9 [3,0,1,0,0,6,4,8,2,5] [] [] t64794 = true := by
  decide +kernel
def t64793 : CertTree := (.branch false t103812 [(1,t103813),(3,t103814),(7,t103815)])
theorem t64793_ok : checkTreeNode 11 72 9 [3,0,1,0,8,6,4,0,2,5] [] [] t64793 = true := by
  dsimp only [t64793, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t103812_ok,t103813_ok,t103814_ok,t103815_ok]
  decide +kernel
def t64792 : CertTree := (.advance 2 4 t103811)
theorem t64792_ok : checkTreeNode 11 72 9 [3,0,1,8,0,6,4,0,2,5] [] [] t64792 = true := by
  dsimp only [t64792, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t103811_ok]
  decide +kernel
def t64791 : CertTree := (.dual 2 [(1,p 0x94205922106),(1,p 0x294a)] [])
theorem t64791_ok : checkTreeNode 11 72 9 [3,8,1,0,0,6,4,0,2,5] [] [] t64791 = true := by
  decide +kernel
def t64790 : CertTree := (.dual 30 [(1,p 0x54a41c520c44f1883162882),(2,p 0x54a41c420c3cd1483122082),(2,p 0x14840d14840e1882),(1,p 0xb10840a1082)] [])
theorem t64790_ok : checkTreeNode 11 72 9 [3,0,1,0,0,6,4,0,2,5] [8] [] t64790 = true := by
  decide +kernel
def t64789 : CertTree := (.dual 16 [(1,p 0x990628b14830e1882),(3,p 0x78c628b14830e1882)] [])
theorem t64789_ok : checkTreeNode 11 72 9 [3,0,1,0,6,0,4,8,2,5] [] [] t64789 = true := by
  decide +kernel
def t64788 : CertTree := (.branch false t103807 [(1,t103808),(3,t103809),(7,t103810)])
theorem t64788_ok : checkTreeNode 11 72 9 [3,0,1,0,6,8,4,0,2,5] [] [] t64788 = true := by
  dsimp only [t64788, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t103807_ok,t103808_ok,t103809_ok,t103810_ok]
  decide +kernel
def t64787 : CertTree := (.dual 10000 [(833,p 0x2a520e4c731439881cc3162882),(556,p 0xa94838f18c5122082)] [])
theorem t64787_ok : checkTreeNode 11 72 9 [3,0,1,8,6,0,4,0,2,5] [] [] t64787 = true := by
  decide +kernel
def t64786 : CertTree := (.advance 1 3 t103806)
theorem t64786_ok : checkTreeNode 11 72 9 [3,8,1,0,6,0,4,0,2,5] [] [] t64786 = true := by
  dsimp only [t64786, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t103806_ok]
  decide +kernel
def t64785 : CertTree := (.dual 30 [(1,p 0x54a41ca90628f1883162882),(2,p 0x54a41c88e628d1483122082),(2,p 0x29081e318a14840e1882),(1,p 0x318c10840a1082)] [])
theorem t64785_ok : checkTreeNode 11 72 9 [3,0,1,0,6,0,4,0,2,5] [8] [] t64785 = true := by
  decide +kernel
def t64784 : CertTree := (.advance 5 7 t103805)
theorem t64784_ok : checkTreeNode 11 72 9 [3,0,1,0,7,5,4,0,2,6] [] [] t64784 = true := by
  dsimp only [t64784, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t103805_ok]
  decide +kernel
def t64783 : CertTree := (.branch false t103801 [(1,t103802),(3,t103803),(7,t103804)])
theorem t64783_ok : checkTreeNode 11 72 9 [3,0,1,0,5,7,4,0,2,6] [] [] t64783 = true := by
  dsimp only [t64783, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t103801_ok,t103802_ok,t103803_ok,t103804_ok]
  decide +kernel
def t64782 : CertTree := (.branch false t103796 [(1,t103797),(3,t103798),(4,t103799),(6,t103800)])
theorem t64782_ok : checkTreeNode 11 72 9 [3,0,1,0,0,4,0,6,2,5] [] [] t64782 = true := by
  dsimp only [t64782, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t103796_ok,t103797_ok,t103798_ok,t103799_ok,t103800_ok]
  decide +kernel
def t64781 : CertTree := (.conflictDup 5 7 7 9)
theorem t64781_ok : checkTreeNode 11 72 9 [3,0,1,0,0,4,6,8,2,5] [] [] t64781 = true := by
  decide +kernel
def t64780 : CertTree := (.branch false t103792 [(1,t103793),(3,t103794),(7,t103795)])
theorem t64780_ok : checkTreeNode 11 72 9 [3,0,1,0,8,4,6,0,2,5] [] [] t64780 = true := by
  dsimp only [t64780, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t103792_ok,t103793_ok,t103794_ok,t103795_ok]
  decide +kernel
def t64779 : CertTree := (.advance 2 4 t103791)
theorem t64779_ok : checkTreeNode 11 72 9 [3,0,1,8,0,4,6,0,2,5] [] [] t64779 = true := by
  dsimp only [t64779, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t103791_ok]
  decide +kernel
def t64778 : CertTree := (.dual 2 [(1,p 0x94206922106)] [])
theorem t64778_ok : checkTreeNode 11 72 9 [3,8,1,0,0,4,6,0,2,5] [] [] t64778 = true := by
  decide +kernel
def t64777 : CertTree := (.dual 30 [(1,p 0x54a41c520c44f1883162882),(2,p 0x54a41c420c3cd1483122082),(2,p 0x14840d14840e1882),(1,p 0xb10840a1082)] [])
theorem t64777_ok : checkTreeNode 11 72 9 [3,0,1,0,0,4,6,0,2,5] [8] [] t64777 = true := by
  decide +kernel
def t64776 : CertTree := (.conflictDup 4 6 7 9)
theorem t64776_ok : checkTreeNode 11 72 9 [3,0,1,0,6,4,0,8,2,5] [] [] t64776 = true := by
  decide +kernel
def t64775 : CertTree := (.branch false t103787 [(1,t103788),(3,t103789),(7,t103790)])
theorem t64775_ok : checkTreeNode 11 72 9 [3,0,1,0,6,4,8,0,2,5] [] [] t64775 = true := by
  dsimp only [t64775, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t103787_ok,t103788_ok,t103789_ok,t103790_ok]
  decide +kernel
def t64774 : CertTree := (.dual 30 [(1,p 0x1554a39841ca1ce4162882),(2,p 0xaaa41cc1ce5122082),(2,p 0x54f1ce60e1882),(1,p 0x1ce70a1082)] [])
theorem t64774_ok : checkTreeNode 11 72 9 [3,0,1,8,6,4,0,0,2,5] [] [] t64774 = true := by
  decide +kernel
def t64773 : CertTree := (.dual 2 [(1,p 0x131ce7122106),(1,p 0x39ce)] [])
theorem t64773_ok : checkTreeNode 11 72 9 [3,8,1,0,6,4,0,0,2,5] [] [] t64773 = true := by
  decide +kernel
def t64772 : CertTree := (.dual 30 [(1,p 0x55528e610728f1883162882),(2,p 0x55520e60e728d1483122082),(2,p 0xa9e39cc14840e1882),(1,p 0x39ce10840a1082)] [])
theorem t64772_ok : checkTreeNode 11 72 9 [3,0,1,0,6,4,0,0,2,5] [8] [] t64772 = true := by
  decide +kernel
def t64771 : CertTree := (.branch false t103782 [(1,t103783),(3,t103784),(4,t103785),(6,t103786)])
theorem t64771_ok : checkTreeNode 11 72 9 [3,0,1,0,0,4,0,5,2,6] [] [] t64771 = true := by
  dsimp only [t64771, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t103782_ok,t103783_ok,t103784_ok,t103785_ok,t103786_ok]
  decide +kernel
def t33908 : CertTree := (.branch false t64790 [(1,t64791),(3,t64792),(4,t64793),(7,t64794)])
theorem t33908_ok : checkTreeNode 11 72 8 [3,0,1,0,0,6,4,0,2,5] [] [] t33908 = true := by
  dsimp only [t33908, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t64790_ok,t64791_ok,t64792_ok,t64793_ok,t64794_ok]
  decide +kernel
def t33907 : CertTree := (.branch false t64785 [(1,t64786),(3,t64787),(5,t64788),(7,t64789)])
theorem t33907_ok : checkTreeNode 11 72 8 [3,0,1,0,6,0,4,0,2,5] [] [] t33907 = true := by
  dsimp only [t33907, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t64785_ok,t64786_ok,t64787_ok,t64788_ok,t64789_ok]
  decide +kernel
def t33906 : CertTree := (.conflictDup 5 7 7 9)
theorem t33906_ok : checkTreeNode 11 72 8 [3,0,1,0,0,5,4,7,2,6] [] [] t33906 = true := by
  decide +kernel
def t33905 : CertTree := (.advance 8 10 t64784)
theorem t33905_ok : checkTreeNode 11 72 8 [3,0,1,0,7,5,4,0,2,6] [] [] t33905 = true := by
  dsimp only [t33905, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t64784_ok]
  decide +kernel
def t33904 : CertTree := (.conflictDup 2 4 8 10)
theorem t33904_ok : checkTreeNode 11 72 8 [3,0,1,7,0,5,4,0,2,6] [] [] t33904 = true := by
  decide +kernel
def t33903 : CertTree := (.conflictDup 1 3 8 10)
theorem t33903_ok : checkTreeNode 11 72 8 [3,7,1,0,0,5,4,0,2,6] [] [] t33903 = true := by
  decide +kernel
def t33902 : CertTree := (.dual 30 [(1,p 0x54a41c520c44f1883162882),(2,p 0x54a41c420c3cd1483122082),(2,p 0x14840d14840e1882),(1,p 0xb10840a1082)] [])
theorem t33902_ok : checkTreeNode 11 72 8 [3,0,1,0,0,5,4,0,2,6] [7] [] t33902 = true := by
  decide +kernel
def t33901 : CertTree := (.dual 10000 [(417,p 0x88e628b1483162882),(1250,p 0x88e628b14830e1882),(416,p 0x78e628b14830e1882)] [])
theorem t33901_ok : checkTreeNode 11 72 8 [3,0,1,0,5,0,4,7,2,6] [] [] t33901 = true := by
  decide +kernel
def t33900 : CertTree := (.advance 8 10 t64783)
theorem t33900_ok : checkTreeNode 11 72 8 [3,0,1,0,5,7,4,0,2,6] [] [] t33900 = true := by
  dsimp only [t33900, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t64783_ok]
  decide +kernel
def t33899 : CertTree := (.conflictDup 2 4 8 10)
theorem t33899_ok : checkTreeNode 11 72 8 [3,0,1,7,5,0,4,0,2,6] [] [] t33899 = true := by
  decide +kernel
def t33898 : CertTree := (.conflictDup 1 3 8 10)
theorem t33898_ok : checkTreeNode 11 72 8 [3,7,1,0,5,0,4,0,2,6] [] [] t33898 = true := by
  decide +kernel
def t33897 : CertTree := (.dual 30 [(1,p 0x54a41ca90628f1883162882),(2,p 0x54a41c88e628d1483122082),(2,p 0x29081e318a14840e1882),(1,p 0x318c10840a1082)] [])
theorem t33897_ok : checkTreeNode 11 72 8 [3,0,1,0,5,0,4,0,2,6] [7] [] t33897 = true := by
  decide +kernel
def t33896 : CertTree := (.advance 7 9 t64782)
theorem t33896_ok : checkTreeNode 11 72 8 [3,0,1,0,0,4,0,6,2,5] [] [] t33896 = true := by
  dsimp only [t33896, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t64782_ok]
  decide +kernel
def t33895 : CertTree := (.branch false t64777 [(1,t64778),(3,t64779),(4,t64780),(7,t64781)])
theorem t33895_ok : checkTreeNode 11 72 8 [3,0,1,0,0,4,6,0,2,5] [] [] t33895 = true := by
  dsimp only [t33895, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t64777_ok,t64778_ok,t64779_ok,t64780_ok,t64781_ok]
  decide +kernel
def t33894 : CertTree := (.branch false t64772 [(1,t64773),(3,t64774),(6,t64775),(7,t64776)])
theorem t33894_ok : checkTreeNode 11 72 8 [3,0,1,0,6,4,0,0,2,5] [] [] t33894 = true := by
  dsimp only [t33894, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t64772_ok,t64773_ok,t64774_ok,t64775_ok,t64776_ok]
  decide +kernel
def t33893 : CertTree := (.advance 8 10 t64771)
theorem t33893_ok : checkTreeNode 11 72 8 [3,0,1,0,0,4,0,5,2,6] [] [] t33893 = true := by
  dsimp only [t33893, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t64771_ok]
  decide +kernel
def t33892 : CertTree := (.conflictDup 5 7 7 9)
theorem t33892_ok : checkTreeNode 11 72 8 [3,0,1,0,0,4,5,7,2,6] [] [] t33892 = true := by
  decide +kernel
def t33891 : CertTree := (.dual 11 [(1,p 0x2a520e290612828f1c83162082),(2,p 0x1884)] [])
theorem t33891_ok : checkTreeNode 11 72 8 [3,0,1,0,7,4,5,0,2,6] [] [] t33891 = true := by
  decide +kernel
def t33890 : CertTree := (.conflictDup 2 4 8 10)
theorem t33890_ok : checkTreeNode 11 72 8 [3,0,1,7,0,4,5,0,2,6] [] [] t33890 = true := by
  decide +kernel
def t33889 : CertTree := (.conflictDup 1 3 8 10)
theorem t33889_ok : checkTreeNode 11 72 8 [3,7,1,0,0,4,5,0,2,6] [] [] t33889 = true := by
  decide +kernel
def t33888 : CertTree := (.dual 30 [(1,p 0x54a41c520c44f1883162882),(2,p 0x54a41c420c3cd1483122082),(2,p 0x14840d14840e1882),(1,p 0xb10840a1082)] [])
theorem t33888_ok : checkTreeNode 11 72 8 [3,0,1,0,0,4,5,0,2,6] [7] [] t33888 = true := by
  decide +kernel
def t33887 : CertTree := (.conflictDup 4 6 7 9)
theorem t33887_ok : checkTreeNode 11 72 8 [3,0,1,0,5,4,0,7,2,6] [] [] t33887 = true := by
  decide +kernel
def t33886 : CertTree := (.dual 13 [(1,p 0x2a520e290614828f1c831a2882),(1,p 0x21080e1882)] [])
theorem t33886_ok : checkTreeNode 11 72 8 [3,0,1,0,5,4,7,0,2,6] [] [] t33886 = true := by
  decide +kernel
def t33885 : CertTree := (.conflictDup 2 4 8 10)
theorem t33885_ok : checkTreeNode 11 72 8 [3,0,1,7,5,4,0,0,2,6] [] [] t33885 = true := by
  decide +kernel
def t33884 : CertTree := (.conflictDup 1 3 8 10)
theorem t33884_ok : checkTreeNode 11 72 8 [3,7,1,0,5,4,0,0,2,6] [] [] t33884 = true := by
  decide +kernel
def t33883 : CertTree := (.dual 30 [(1,p 0x55528e610728f1883162882),(2,p 0x55520e60e728d1483122082),(2,p 0xa9e39cc14840e1882),(1,p 0x39ce10840a1082)] [])
theorem t33883_ok : checkTreeNode 11 72 8 [3,0,1,0,5,4,0,0,2,6] [7] [] t33883 = true := by
  decide +kernel
def t14990 : CertTree := (.dual 10001 [(102,p 0x153cb1483122082),(408,p 0x113cb1483122082),(1225,p 0x113cb14830e1882),(102,p 0x112cb14830e1882),(306,p 0xf2cb14830e1882),(102,p 0xf2c910830e1882)] [])
theorem t14990_ok : checkTreeNode 11 72 7 [3,0,1,0,0,0,4,6,2,5] [] [] t14990 = true := by
  decide +kernel
def t14989 : CertTree := (.advance 8 10 t33908)
theorem t14989_ok : checkTreeNode 11 72 7 [3,0,1,0,0,6,4,0,2,5] [] [] t14989 = true := by
  dsimp only [t14989, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t33908_ok]
  decide +kernel
def t14988 : CertTree := (.advance 8 10 t33907)
theorem t14988_ok : checkTreeNode 11 72 7 [3,0,1,0,6,0,4,0,2,5] [] [] t14988 = true := by
  dsimp only [t14988, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t33907_ok]
  decide +kernel
def t14987 : CertTree := (.conflictDup 2 4 8 10)
theorem t14987_ok : checkTreeNode 11 72 7 [3,0,1,6,0,0,4,0,2,5] [] [] t14987 = true := by
  decide +kernel
def t14986 : CertTree := (.conflictDup 1 3 8 10)
theorem t14986_ok : checkTreeNode 11 72 7 [3,6,1,0,0,0,4,0,2,5] [] [] t14986 = true := by
  decide +kernel
def t14985 : CertTree := (.dual 30 [(1,p 0xa94839544f1883162882),(2,p 0xa9483913cd1483122082),(2,p 0x52103cd14840e1882),(1,p 0x34b10840a1082)] [])
theorem t14985_ok : checkTreeNode 11 72 7 [3,0,1,0,0,0,4,0,2,5] [6] [] t14985 = true := by
  decide +kernel
def t14984 : CertTree := (.branch false t33902 [(1,t33903),(3,t33904),(4,t33905),(7,t33906)])
theorem t14984_ok : checkTreeNode 11 72 7 [3,0,1,0,0,5,4,0,2,6] [] [] t14984 = true := by
  dsimp only [t14984, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t33902_ok,t33903_ok,t33904_ok,t33905_ok,t33906_ok]
  decide +kernel
def t14983 : CertTree := (.dual 30 [(1,p 0x15294914a40a51c528c44f1883162882),(2,p 0xa94a48a520528e3cd1483122082),(2,p 0x15294914a40d14840e1882),(1,p 0xa94a48b10840a1082),(9,p 0x5294)] [])
theorem t14983_ok : checkTreeNode 11 72 7 [3,0,1,0,0,5,4,6,2,0] [] [] t14983 = true := by
  decide +kernel
def t14982 : CertTree := (.dual 9998 [(385,p 0x1529492a520e290614828f1c831a3082),(384,p 0x1529492a520e290614828f1c83162882),(769,p 0x2a529221080e1882)] [])
theorem t14982_ok : checkTreeNode 11 72 7 [3,0,1,0,6,5,4,0,2,0] [] [] t14982 = true := by
  decide +kernel
def t14981 : CertTree := (.dual 10000 [(385,p 0x1529492a520e25061e39481ca3162882),(1153,p 0x1529492a4a0e21061a314814a3122082),(5000,p 0x5294)] [])
theorem t14981_ok : checkTreeNode 11 72 7 [3,0,1,6,0,5,4,0,2,0] [] [] t14981 = true := by
  decide +kernel
def t14980 : CertTree := (.conflictDup 0 2 5 7)
theorem t14980_ok : checkTreeNode 11 72 7 [3,6,1,0,0,5,4,0,2,0] [] [] t14980 = true := by
  decide +kernel
def t14979 : CertTree := (.dual 30 [(1,p 0x2a529254a41c520c44f1883162882),(2,p 0x2a529254a41c420c3cd1483122082),(2,p 0x15294914840d14840e1882),(1,p 0xa94a48b10840a1082),(9,p 0x5294)] [])
theorem t14979_ok : checkTreeNode 11 72 7 [3,0,1,0,0,5,4,0,2,0] [6] [] t14979 = true := by
  decide +kernel
def t14978 : CertTree := (.branch false t33897 [(1,t33898),(3,t33899),(5,t33900),(7,t33901)])
theorem t14978_ok : checkTreeNode 11 72 7 [3,0,1,0,5,0,4,0,2,6] [] [] t14978 = true := by
  dsimp only [t14978, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t33897_ok,t33898_ok,t33899_ok,t33900_ok,t33901_ok]
  decide +kernel
def t14977 : CertTree := (.dual 9998 [(247,p 0x15294914a40a51c990628d1483162882),(185,p 0x15294914a40a51c990628b1483162882),(617,p 0x15294914a40a51c990628b1483122082),(247,p 0x15294914a40a51c890628b1483122082),(185,p 0x15294914a40a51c88e628b1483122082),(62,p 0x294a0e1882)] [])
theorem t14977_ok : checkTreeNode 11 72 7 [3,0,1,0,5,0,4,6,2,0] [] [] t14977 = true := by
  decide +kernel
def t14976 : CertTree := (.dual 9998 [(385,p 0x1529492a520e290614828f1c831a3082),(384,p 0x1529492a520e290614828f1c83162882),(769,p 0x2a529221080e1882)] [])
theorem t14976_ok : checkTreeNode 11 72 7 [3,0,1,0,5,6,4,0,2,0] [] [] t14976 = true := by
  decide +kernel
def t14975 : CertTree := (.dual 30 [(1,p 0x1529492a520e548314398818c3162882),(2,p 0xa94a495290722398a18c4122082),(2,p 0x15294914840f18c50e1882),(1,p 0x2a529218c60a1082),(9,p 0x5294)] [])
theorem t14975_ok : checkTreeNode 11 72 7 [3,0,1,6,5,0,4,0,2,0] [] [] t14975 = true := by
  decide +kernel
def t14974 : CertTree := (.dual 5 [(1,p 0xa94a49525071e398a2c520c2104),(1,p 0x54a524318c)] [])
theorem t14974_ok : checkTreeNode 11 72 7 [3,6,1,0,5,0,4,0,2,0] [] [] t14974 = true := by
  decide +kernel
def t14973 : CertTree := (.dual 30 [(1,p 0x2a529254a41ca90628f1883162882),(2,p 0x2a529254a41c88e628d1483122082),(2,p 0x2a529229081e318a14840e1882),(1,p 0x54a524318c10840a1082),(9,p 0x5294)] [])
theorem t14973_ok : checkTreeNode 11 72 7 [3,0,1,0,5,0,4,0,2,0] [6] [] t14973 = true := by
  decide +kernel
def t14972 : CertTree := (.advance 8 10 t33896)
theorem t14972_ok : checkTreeNode 11 72 7 [3,0,1,0,0,4,0,6,2,5] [] [] t14972 = true := by
  dsimp only [t14972, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t33896_ok]
  decide +kernel
def t14971 : CertTree := (.advance 8 10 t33895)
theorem t14971_ok : checkTreeNode 11 72 7 [3,0,1,0,0,4,6,0,2,5] [] [] t14971 = true := by
  dsimp only [t14971, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t33895_ok]
  decide +kernel
def t14970 : CertTree := (.advance 8 10 t33894)
theorem t14970_ok : checkTreeNode 11 72 7 [3,0,1,0,6,4,0,0,2,5] [] [] t14970 = true := by
  dsimp only [t14970, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t33894_ok]
  decide +kernel
def t14969 : CertTree := (.conflictDup 2 4 8 10)
theorem t14969_ok : checkTreeNode 11 72 7 [3,0,1,6,0,4,0,0,2,5] [] [] t14969 = true := by
  decide +kernel
def t14968 : CertTree := (.conflictDup 1 3 8 10)
theorem t14968_ok : checkTreeNode 11 72 7 [3,6,1,0,0,4,0,0,2,5] [] [] t14968 = true := by
  decide +kernel
def t14967 : CertTree := (.dual 30 [(1,p 0xaaa51cc44f1883162882),(2,p 0xaaa41cc3cd1483122082),(2,p 0x2a78e730d14840e1882),(1,p 0xe738b10840a1082)] [])
theorem t14967_ok : checkTreeNode 11 72 7 [3,0,1,0,0,4,0,0,2,5] [6] [] t14967 = true := by
  decide +kernel
def t14966 : CertTree := (.advance 7 9 t33893)
theorem t14966_ok : checkTreeNode 11 72 7 [3,0,1,0,0,4,0,5,2,6] [] [] t14966 = true := by
  dsimp only [t14966, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t33893_ok]
  decide +kernel
def t14965 : CertTree := (.dual 30 [(1,p 0x15294914a40a51c528c44f1883162882),(2,p 0xa94a48a520528e3cd1483122082),(2,p 0x15294914a40d14840e1882),(1,p 0xa94a48b10840a1082),(9,p 0x5294)] [])
theorem t14965_ok : checkTreeNode 11 72 7 [3,0,1,0,0,4,6,5,2,0] [] [] t14965 = true := by
  decide +kernel
def t14964 : CertTree := (.dual 10 [(1,p 0x15294914a41524e610728d1883122082),(1,p 0x2a529229480e738910830e1882),(3,p 0x5294)] [])
theorem t14964_ok : checkTreeNode 11 72 7 [3,0,1,0,6,4,0,5,2,0] [] [] t14964 = true := by
  decide +kernel
def t14963 : CertTree := (.conflictDup 2 4 7 9)
theorem t14963_ok : checkTreeNode 11 72 7 [3,0,1,6,0,4,0,5,2,0] [] [] t14963 = true := by
  decide +kernel
def t14962 : CertTree := (.conflictDup 1 3 7 9)
theorem t14962_ok : checkTreeNode 11 72 7 [3,6,1,0,0,4,0,5,2,0] [] [] t14962 = true := by
  decide +kernel
def t14961 : CertTree := (.dual 30 [(1,p 0x2a529229482a51cc44f1883162882),(2,p 0x2a529229482a41cc3cd1483122082),(2,p 0xa94a48a52078e730d14840e1882),(1,p 0x1529490e738b10840a1082),(9,p 0x5294)] [])
theorem t14961_ok : checkTreeNode 11 72 7 [3,0,1,0,0,4,0,5,2,0] [6] [] t14961 = true := by
  decide +kernel
def t14960 : CertTree := (.branch false t33888 [(1,t33889),(3,t33890),(4,t33891),(7,t33892)])
theorem t14960_ok : checkTreeNode 11 72 7 [3,0,1,0,0,4,5,0,2,6] [] [] t14960 = true := by
  dsimp only [t14960, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t33888_ok,t33889_ok,t33890_ok,t33891_ok,t33892_ok]
  decide +kernel
def t14959 : CertTree := (.dual 30 [(1,p 0x15294914a40a51c528c44f1883162882),(2,p 0xa94a48a520528e3cd1483122082),(2,p 0x15294914a40d14840e1882),(1,p 0xa94a48b10840a1082),(9,p 0x5294)] [])
theorem t14959_ok : checkTreeNode 11 72 7 [3,0,1,0,0,4,5,6,2,0] [] [] t14959 = true := by
  decide +kernel
def t14958 : CertTree := (.dual 9998 [(385,p 0x1529492a520e290614828f1c831a3082),(384,p 0x1529492a520e290614828f1c83162882),(769,p 0x2a529221080e1882)] [])
theorem t14958_ok : checkTreeNode 11 72 7 [3,0,1,0,6,4,5,0,2,0] [] [] t14958 = true := by
  decide +kernel
def t14957 : CertTree := (.dual 10000 [(385,p 0x1529492a520e25061e39481ca3162882),(1153,p 0x1529492a4a0e21061a314814a3122082),(5000,p 0x5294)] [])
theorem t14957_ok : checkTreeNode 11 72 7 [3,0,1,6,0,4,5,0,2,0] [] [] t14957 = true := by
  decide +kernel
def t14956 : CertTree := (.conflictDup 0 2 5 7)
theorem t14956_ok : checkTreeNode 11 72 7 [3,6,1,0,0,4,5,0,2,0] [] [] t14956 = true := by
  decide +kernel
def t14955 : CertTree := (.dual 30 [(1,p 0x2a529254a41c520c44f1883162882),(2,p 0x2a529254a41c420c3cd1483122082),(2,p 0x15294914840d14840e1882),(1,p 0xa94a48b10840a1082),(9,p 0x5294)] [])
theorem t14955_ok : checkTreeNode 11 72 7 [3,0,1,0,0,4,5,0,2,0] [6] [] t14955 = true := by
  decide +kernel
def t14954 : CertTree := (.branch false t33883 [(1,t33884),(3,t33885),(6,t33886),(7,t33887)])
theorem t14954_ok : checkTreeNode 11 72 7 [3,0,1,0,5,4,0,0,2,6] [] [] t14954 = true := by
  dsimp only [t14954, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t33883_ok,t33884_ok,t33885_ok,t33886_ok,t33887_ok]
  decide +kernel
def t14953 : CertTree := (.dual 10 [(1,p 0x15294914a41524e612728d1883162882),(1,p 0x54a5241884),(2,p 0x2a5292)] [])
theorem t14953_ok : checkTreeNode 11 72 7 [3,0,1,0,5,4,0,6,2,0] [] [] t14953 = true := by
  decide +kernel
def t14952 : CertTree := (.dual 9998 [(385,p 0x1529492a520e290614828f1c831a3082),(384,p 0x1529492a520e290614828f1c83162882),(769,p 0x2a529221080e1882)] [])
theorem t14952_ok : checkTreeNode 11 72 7 [3,0,1,0,5,4,6,0,2,0] [] [] t14952 = true := by
  decide +kernel
def t14951 : CertTree := (.dual 30 [(1,p 0xa94a49554a39841ca1ce4162882),(2,p 0x54a524aaa41cc1ce5122082),(2,p 0x2a529254f1ce60e1882),(1,p 0x2a52921ce70a1082),(9,p 0x5294)] [])
theorem t14951_ok : checkTreeNode 11 72 7 [3,0,1,6,5,4,0,0,2,0] [] [] t14951 = true := by
  decide +kernel
def t14950 : CertTree := (.conflictDup 0 2 4 6)
theorem t14950_ok : checkTreeNode 11 72 7 [3,6,1,0,5,4,0,0,2,0] [] [] t14950 = true := by
  decide +kernel
def t14949 : CertTree := (.dual 30 [(1,p 0x2a529255528e610728f1883162882),(2,p 0x2a529255520e60e728d1483122082),(2,p 0x54a524a9e39cc14840e1882),(1,p 0x54a52439ce10840a1082),(9,p 0x5294)] [])
theorem t14949_ok : checkTreeNode 11 72 7 [3,0,1,0,5,4,0,0,2,0] [6] [] t14949 = true := by
  decide +kernel
def t5082 : CertTree := (.dual 4 [(1,p 0x4cf34b14830e1882),(1,p 0x318c)] [])
theorem t5082_ok : checkTreeNode 11 72 6 [3,0,1,0,0,0,0,4,2,5] [] [] t5082 = true := by
  decide +kernel
def t5081 : CertTree := (.dual 30 [(1,p 0x2a5292294814a39544f1883162882),(2,p 0x2a5292294814a3913cd1483122082),(2,p 0x54a52452903cd14840e1882),(1,p 0x2a529234b10840a1082),(9,p 0x5294)] [])
theorem t5081_ok : checkTreeNode 11 72 6 [3,0,1,0,0,0,5,4,2,0] [] [] t5081 = true := by
  decide +kernel
def t5080 : CertTree := (.dual 10000 [(476,p 0x2a529229482a51cc4cd1883162082),(476,p 0x2a529229482a49cc3cd1883122082),(953,p 0xa94a48a52039ce34910830e1882),(2857,p 0x5294)] [])
theorem t5080_ok : checkTreeNode 11 72 6 [3,0,1,0,0,5,0,4,2,0] [] [] t5080 = true := by
  decide +kernel
def t5079 : CertTree := (.dual 8 [(2,p 0x2a529229482678c628b14830e1882),(1,p 0x54a524318c)] [])
theorem t5079_ok : checkTreeNode 11 72 6 [3,0,1,0,5,0,0,4,2,0] [] [] t5079 = true := by
  decide +kernel
def t5078 : CertTree := (.conflictDup 2 4 7 9)
theorem t5078_ok : checkTreeNode 11 72 6 [3,0,1,5,0,0,0,4,2,0] [] [] t5078 = true := by
  decide +kernel
def t5077 : CertTree := (.conflictDup 1 3 7 9)
theorem t5077_ok : checkTreeNode 11 72 6 [3,5,1,0,0,0,0,4,2,0] [] [] t5077 = true := by
  decide +kernel
def t5076 : CertTree := (.dual 30 [(1,p 0x54a524529055544f1883162882),(2,p 0x54a52452905513cd1483122082),(2,p 0x15294914a40f3cd14840e1882),(1,p 0xa94a48f34b10840a1082),(9,p 0x5294)] [])
theorem t5076_ok : checkTreeNode 11 72 6 [3,0,1,0,0,0,0,4,2,0] [5] [] t5076 = true := by
  decide +kernel
def t5075 : CertTree := (.branch false t14985 [(1,t14986),(3,t14987),(4,t14988),(5,t14989),(7,t14990)])
theorem t5075_ok : checkTreeNode 11 72 6 [3,0,1,0,0,0,4,0,2,5] [] [] t5075 = true := by
  dsimp only [t5075, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t14985_ok,t14986_ok,t14987_ok,t14988_ok,t14989_ok,t14990_ok]
  decide +kernel
def t5074 : CertTree := (.dual 9998 [(247,p 0x2a5292294814a39344d1483162882),(185,p 0x2a5292294814a39344b1483162882),(617,p 0x2a5292294814a39344b1483122082),(247,p 0x2a5292294814a39144b1483122082),(185,p 0x2a5292294814a3913cb1483122082),(62,p 0x529414a50e1882)] [])
theorem t5074_ok : checkTreeNode 11 72 6 [3,0,1,0,0,0,4,5,2,0] [] [] t5074 = true := by
  decide +kernel
def t5073 : CertTree := (.branch false t14979 [(1,t14980),(3,t14981),(4,t14982),(7,t14983),(9,t14984)])
theorem t5073_ok : checkTreeNode 11 72 6 [3,0,1,0,0,5,4,0,2,0] [] [] t5073 = true := by
  dsimp only [t5073, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t14979_ok,t14980_ok,t14981_ok,t14982_ok,t14983_ok,t14984_ok]
  decide +kernel
def t5072 : CertTree := (.branch false t14973 [(1,t14974),(3,t14975),(5,t14976),(7,t14977),(9,t14978)])
theorem t5072_ok : checkTreeNode 11 72 6 [3,0,1,0,5,0,4,0,2,0] [] [] t5072 = true := by
  dsimp only [t5072, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t14973_ok,t14974_ok,t14975_ok,t14976_ok,t14977_ok,t14978_ok]
  decide +kernel
def t5071 : CertTree := (.dual 10000 [(385,p 0x2a529254a41c99e39481ca3162882),(1153,p 0x2a529254941c89a314814a3122082),(385,p 0xa528318c),(4615,p 0x5294)] [])
theorem t5071_ok : checkTreeNode 11 72 6 [3,0,1,5,0,0,4,0,2,0] [] [] t5071 = true := by
  decide +kernel
def t5070 : CertTree := (.dual 9 [(1,p 0x2a529254941c79e58a41842082102),(1,p 0xa94a49325071e6922106),(1,p 0x54a5246962108),(1,p 0x1529491a294a)] [])
theorem t5070_ok : checkTreeNode 11 72 6 [3,5,1,0,0,0,4,0,2,0] [] [] t5070 = true := by
  decide +kernel
def t5069 : CertTree := (.dual 30 [(1,p 0x54a524a94839544f1883162882),(2,p 0x54a524a9483913cd1483122082),(2,p 0x54a52452103cd14840e1882),(1,p 0x2a529234b10840a1082),(9,p 0x5294)] [])
theorem t5069_ok : checkTreeNode 11 72 6 [3,0,1,0,0,0,4,0,2,0] [5] [] t5069 = true := by
  decide +kernel
def t5068 : CertTree := (.branch false t14967 [(1,t14968),(3,t14969),(4,t14970),(6,t14971),(7,t14972)])
theorem t5068_ok : checkTreeNode 11 72 6 [3,0,1,0,0,4,0,0,2,5] [] [] t5068 = true := by
  dsimp only [t5068, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t14967_ok,t14968_ok,t14969_ok,t14970_ok,t14971_ok,t14972_ok]
  decide +kernel
def t5067 : CertTree := (.branch false t14961 [(1,t14962),(3,t14963),(4,t14964),(6,t14965),(9,t14966)])
theorem t5067_ok : checkTreeNode 11 72 6 [3,0,1,0,0,4,0,5,2,0] [] [] t5067 = true := by
  dsimp only [t5067, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t14961_ok,t14962_ok,t14963_ok,t14964_ok,t14965_ok,t14966_ok]
  decide +kernel
def t5066 : CertTree := (.branch false t14955 [(1,t14956),(3,t14957),(4,t14958),(7,t14959),(9,t14960)])
theorem t5066_ok : checkTreeNode 11 72 6 [3,0,1,0,0,4,5,0,2,0] [] [] t5066 = true := by
  dsimp only [t5066, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t14955_ok,t14956_ok,t14957_ok,t14958_ok,t14959_ok,t14960_ok]
  decide +kernel
def t5065 : CertTree := (.branch false t14949 [(1,t14950),(3,t14951),(6,t14952),(7,t14953),(9,t14954)])
theorem t5065_ok : checkTreeNode 11 72 6 [3,0,1,0,5,4,0,0,2,0] [] [] t5065 = true := by
  dsimp only [t5065, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t14949_ok,t14950_ok,t14951_ok,t14952_ok,t14953_ok,t14954_ok]
  decide +kernel
def t5064 : CertTree := (.dual 10000 [(1207,p 0x2a529255324e61e314818a3122082),(172,p 0x2a529255320e61a314818a3122082),(173,p 0x1529492678e730d14a4122082),(172,p 0x2a529244f1ce60e1882)] [])
theorem t5064_ok : checkTreeNode 11 72 6 [3,0,1,5,0,4,0,0,2,0] [] [] t5064 = true := by
  decide +kernel
def t5063 : CertTree := (.dual 2 [(1,p 0xa94a4933c73986922106)] [])
theorem t5063_ok : checkTreeNode 11 72 6 [3,5,1,0,0,4,0,0,2,0] [] [] t5063 = true := by
  decide +kernel
def t5062 : CertTree := (.dual 30 [(1,p 0x54a524aaa51cc44f1883162882),(2,p 0x54a524aaa41cc3cd1483122082),(2,p 0x1529492a78e730d14840e1882),(1,p 0x1529490e738b10840a1082),(9,p 0x5294)] [])
theorem t5062_ok : checkTreeNode 11 72 6 [3,0,1,0,0,4,0,0,2,0] [5] [] t5062 = true := by
  decide +kernel
def t1355 : CertTree := (.conflictDup 2 4 8 10)
theorem t1355_ok : checkTreeNode 11 72 5 [0,0,1,4,0,0,0,0,2,3] [] [] t1355 = true := by
  decide +kernel
def t1354 : CertTree := (.conflictDup 1 3 8 10)
theorem t1354_ok : checkTreeNode 11 72 5 [0,4,1,0,0,0,0,0,2,3] [] [] t1354 = true := by
  decide +kernel
def t1352 : CertTree := (.dual 30 [(1,p 0x2aaaa89e31062cb),(2,p 0x2aaa279a2906249),(2,p 0xa9e79a29081c7),(1,p 0x1e6962108145),(9,p 0x3)] [])
theorem t1352_ok : checkTreeNode 11 72 5 [0,0,1,0,0,0,0,0,2,3] [4] [] t1352 = true := by
  decide +kernel
def t1326 : CertTree := (.branch false t5076 [(1,t5077),(3,t5078),(4,t5079),(5,t5080),(6,t5081),(9,t5082)])
theorem t1326_ok : checkTreeNode 11 72 5 [3,0,1,0,0,0,0,4,2,0] [] [] t1326 = true := by
  dsimp only [t1326, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t5076_ok,t5077_ok,t5078_ok,t5079_ok,t5080_ok,t5081_ok,t5082_ok]
  decide +kernel
def t1325 : CertTree := (.branch false t5069 [(1,t5070),(3,t5071),(4,t5072),(5,t5073),(7,t5074),(9,t5075)])
theorem t1325_ok : checkTreeNode 11 72 5 [3,0,1,0,0,0,4,0,2,0] [] [] t1325 = true := by
  dsimp only [t1325, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t5069_ok,t5070_ok,t5071_ok,t5072_ok,t5073_ok,t5074_ok,t5075_ok]
  decide +kernel
def t1324 : CertTree := (.branch false t5062 [(1,t5063),(3,t5064),(4,t5065),(6,t5066),(7,t5067),(9,t5068)])
theorem t1324_ok : checkTreeNode 11 72 5 [3,0,1,0,0,4,0,0,2,0] [] [] t1324 = true := by
  dsimp only [t1324, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t5062_ok,t5063_ok,t5064_ok,t5065_ok,t5066_ok,t5067_ok,t5068_ok]
  decide +kernel
end Pure11L72
