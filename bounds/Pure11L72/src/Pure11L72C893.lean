import Pure11L72C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000

namespace Pure11L72
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge
open LeapsInBounds.Golomb
def t229603 : CertTree := (.conflictDup 2 5 7 10)
theorem t229603_ok : checkTreeNode 11 72 17 [4,10,1,8,12,6,7,16,2,3] [] [] t229603 = true := by
  decide +kernel
def t229602 : CertTree := (.dual 30 [(1,p 0xa94838a418420a),(2,p 0x54a41c420c),(2,p 0x5210)] [])
theorem t229602_ok : checkTreeNode 11 72 17 [4,10,1,8,12,6,7,0,2,3] [16] [] t229602 = true := by
  decide +kernel
def t228000 : CertTree := (.branch false t229602 [(7,t229603)])
theorem t228000_ok : checkTreeNode 11 72 16 [4,10,1,8,12,6,7,0,2,3] [] [] t228000 = true := by
  dsimp only [t228000, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t229602_ok,t229603_ok]
  decide +kernel
def t224864 : CertTree := (.conflictDup 2 5 7 10)
theorem t224864_ok : checkTreeNode 11 72 15 [4,11,1,8,10,7,6,14,2,3] [] [] t224864 = true := by
  decide +kernel
def t224863 : CertTree := (.dual 30 [(1,p 0xa94838a418420a),(2,p 0x54a41c420c),(2,p 0x5210)] [])
theorem t224863_ok : checkTreeNode 11 72 15 [4,11,1,8,10,7,6,0,2,3] [14] [] t224863 = true := by
  decide +kernel
def t224862 : CertTree := (.advance 0 3 t228000)
theorem t224862_ok : checkTreeNode 11 72 15 [4,10,1,8,12,6,7,0,2,3] [] [] t224862 = true := by
  dsimp only [t224862, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t228000_ok]
  decide +kernel
def t224861 : CertTree := (.conflictDup 2 4 7 9)
theorem t224861_ok : checkTreeNode 11 72 15 [4,7,1,14,6,10,9,13,2,3] [] [] t224861 = true := by
  decide +kernel
def t224860 : CertTree := (.dual 1 [(1,p 0x2108)] [])
theorem t224860_ok : checkTreeNode 11 72 15 [4,7,1,0,6,10,9,13,2,3] [14] [] t224860 = true := by
  decide +kernel
def t217922 : CertTree := (.branch false t224863 [(7,t224864)])
theorem t217922_ok : checkTreeNode 11 72 14 [4,11,1,8,10,7,6,0,2,3] [] [] t217922 = true := by
  dsimp only [t217922, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t224863_ok,t224864_ok]
  decide +kernel
def t217921 : CertTree := (.conflictDup 5 7 7 9)
theorem t217921_ok : checkTreeNode 11 72 14 [4,7,1,0,10,9,6,13,2,3] [] [] t217921 = true := by
  decide +kernel
def t217920 : CertTree := (.conflictDup 0 4 4 7)
theorem t217920_ok : checkTreeNode 11 72 14 [4,7,1,13,10,9,6,0,2,3] [] [] t217920 = true := by
  decide +kernel
def t217919 : CertTree := (.dual 6 [(1,p 0x54a41c58a41842082102)] [])
theorem t217919_ok : checkTreeNode 11 72 14 [4,7,1,0,10,9,6,0,2,3] [13] [] t217919 = true := by
  decide +kernel
def t217918 : CertTree := (.conflictDup 4 6 6 8)
theorem t217918_ok : checkTreeNode 11 72 14 [4,7,1,0,9,10,6,13,2,3] [] [] t217918 = true := by
  decide +kernel
def t217917 : CertTree := (.conflictDup 0 4 4 7)
theorem t217917_ok : checkTreeNode 11 72 14 [4,7,1,13,9,10,6,0,2,3] [] [] t217917 = true := by
  decide +kernel
def t217916 : CertTree := (.dual 6 [(1,p 0x54a41c58a41842082102)] [])
theorem t217916_ok : checkTreeNode 11 72 14 [4,7,1,0,9,10,6,0,2,3] [13] [] t217916 = true := by
  decide +kernel
def t217915 : CertTree := (.conflictDup 2 6 6 10)
theorem t217915_ok : checkTreeNode 11 72 14 [4,0,1,10,8,6,13,7,2,3] [] [] t217915 = true := by
  decide +kernel
def t217914 : CertTree := (.conflictDup 1 3 4 6)
theorem t217914_ok : checkTreeNode 11 72 14 [4,13,1,10,8,6,0,7,2,3] [] [] t217914 = true := by
  decide +kernel
def t217913 : CertTree := (.dual 30 [(1,p 0x54a39841ca1ce4162882),(2,p 0x2a41cc1ce5122082),(2,p 0xf1ce60e1882),(1,p 0x1ce70a1082)] [])
theorem t217913_ok : checkTreeNode 11 72 14 [4,0,1,10,8,6,0,7,2,3] [13] [] t217913 = true := by
  decide +kernel
def t217912 : CertTree := (.advance 0 2 t224862)
theorem t217912_ok : checkTreeNode 11 72 14 [4,10,1,8,12,6,7,0,2,3] [] [] t217912 = true := by
  dsimp only [t217912, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t224862_ok]
  decide +kernel
def t217911 : CertTree := (.conflictDup 2 6 6 10)
theorem t217911_ok : checkTreeNode 11 72 14 [4,0,1,10,6,8,13,7,2,3] [] [] t217911 = true := by
  decide +kernel
def t217910 : CertTree := (.conflictDup 1 3 4 6)
theorem t217910_ok : checkTreeNode 11 72 14 [4,13,1,10,6,8,0,7,2,3] [] [] t217910 = true := by
  decide +kernel
def t217909 : CertTree := (.dual 30 [(1,p 0x54a39841ca1ce4162882),(2,p 0x2a41cc1ce5122082),(2,p 0xf1ce60e1882),(1,p 0x1ce70a1082)] [])
theorem t217909_ok : checkTreeNode 11 72 14 [4,0,1,10,6,8,0,7,2,3] [13] [] t217909 = true := by
  decide +kernel
def t217908 : CertTree := (.branch false t224860 [(3,t224861)])
theorem t217908_ok : checkTreeNode 11 72 14 [4,7,1,0,6,10,9,13,2,3] [] [] t217908 = true := by
  dsimp only [t217908, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t224860_ok,t224861_ok]
  decide +kernel
def t217907 : CertTree := (.conflictDup 3 5 5 7)
theorem t217907_ok : checkTreeNode 11 72 14 [4,7,1,13,6,10,9,0,2,3] [] [] t217907 = true := by
  decide +kernel
def t217906 : CertTree := (.dual 6 [(1,p 0x54a41c58a41842082102)] [])
theorem t217906_ok : checkTreeNode 11 72 14 [4,7,1,0,6,10,9,0,2,3] [13] [] t217906 = true := by
  decide +kernel
def t217905 : CertTree := (.conflictDup 4 6 7 9)
theorem t217905_ok : checkTreeNode 11 72 14 [4,7,1,0,6,9,10,13,2,3] [] [] t217905 = true := by
  decide +kernel
def t217904 : CertTree := (.conflictDup 3 5 5 7)
theorem t217904_ok : checkTreeNode 11 72 14 [4,7,1,13,6,9,10,0,2,3] [] [] t217904 = true := by
  decide +kernel
def t217903 : CertTree := (.dual 6 [(1,p 0x54a41c58a41842082102)] [])
theorem t217903_ok : checkTreeNode 11 72 14 [4,7,1,0,6,9,10,0,2,3] [13] [] t217903 = true := by
  decide +kernel
def t203540 : CertTree := (.advance 5 7 t217922)
theorem t203540_ok : checkTreeNode 11 72 13 [4,11,1,8,10,7,6,0,2,3] [] [] t203540 = true := by
  dsimp only [t203540, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t217922_ok]
  decide +kernel
def t203539 : CertTree := (.conflictDup 0 2 7 9)
theorem t203539_ok : checkTreeNode 11 72 13 [4,10,1,8,0,7,6,12,2,3] [] [] t203539 = true := by
  decide +kernel
def t203538 : CertTree := (.conflictDup 1 4 4 6)
theorem t203538_ok : checkTreeNode 11 72 13 [4,10,1,8,12,7,6,0,2,3] [] [] t203538 = true := by
  decide +kernel
def t203537 : CertTree := (.dual 30 [(1,p 0x1529071483111ca40c51852882942),(2,p 0x54a41c420c3c62902946),(2,p 0x29081a2948),(1,p 0x294a)] [])
theorem t203537_ok : checkTreeNode 11 72 13 [4,10,1,8,0,7,6,0,2,3] [12] [] t203537 = true := by
  decide +kernel
def t203536 : CertTree := (.branch false t217919 [(3,t217920),(7,t217921)])
theorem t203536_ok : checkTreeNode 11 72 13 [4,7,1,0,10,9,6,0,2,3] [] [] t203536 = true := by
  dsimp only [t203536, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t217919_ok,t217920_ok,t217921_ok]
  decide +kernel
def t203535 : CertTree := (.branch false t217916 [(3,t217917),(7,t217918)])
theorem t203535_ok : checkTreeNode 11 72 13 [4,7,1,0,9,10,6,0,2,3] [] [] t203535 = true := by
  dsimp only [t203535, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t217916_ok,t217917_ok,t217918_ok]
  decide +kernel
def t203534 : CertTree := (.branch false t217913 [(1,t217914),(6,t217915)])
theorem t203534_ok : checkTreeNode 11 72 13 [4,0,1,10,8,6,0,7,2,3] [] [] t203534 = true := by
  dsimp only [t203534, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t217913_ok,t217914_ok,t217915_ok]
  decide +kernel
def t203533 : CertTree := (.conflictDup 0 2 7 9)
theorem t203533_ok : checkTreeNode 11 72 13 [4,10,1,8,0,6,7,12,2,3] [] [] t203533 = true := by
  decide +kernel
def t203532 : CertTree := (.advance 5 7 t217912)
theorem t203532_ok : checkTreeNode 11 72 13 [4,10,1,8,12,6,7,0,2,3] [] [] t203532 = true := by
  dsimp only [t203532, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t217912_ok]
  decide +kernel
def t203531 : CertTree := (.dual 30 [(1,p 0x1529071483111ca40c51852882942),(2,p 0x54a41c420c3c62902946),(2,p 0x29081a2948),(1,p 0x294a)] [])
theorem t203531_ok : checkTreeNode 11 72 13 [4,10,1,8,0,6,7,0,2,3] [12] [] t203531 = true := by
  decide +kernel
def t203530 : CertTree := (.conflictDup 3 6 6 9)
theorem t203530_ok : checkTreeNode 11 72 13 [4,0,1,7,10,6,12,9,2,3] [] [] t203530 = true := by
  decide +kernel
def t203529 : CertTree := (.conflictDup 0 2 4 6)
theorem t203529_ok : checkTreeNode 11 72 13 [4,12,1,7,10,6,0,9,2,3] [] [] t203529 = true := by
  decide +kernel
def t203528 : CertTree := (.dual 30 [(1,p 0x54a39841ca1ce4162882),(2,p 0x2a41cc1ce5122082),(2,p 0xf1ce60e1882),(1,p 0x1ce70a1082)] [])
theorem t203528_ok : checkTreeNode 11 72 13 [4,0,1,7,10,6,0,9,2,3] [12] [] t203528 = true := by
  decide +kernel
def t203527 : CertTree := (.branch false t217909 [(1,t217910),(6,t217911)])
theorem t203527_ok : checkTreeNode 11 72 13 [4,0,1,10,6,8,0,7,2,3] [] [] t203527 = true := by
  dsimp only [t203527, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t217909_ok,t217910_ok,t217911_ok]
  decide +kernel
def t203526 : CertTree := (.branch false t217906 [(3,t217907),(7,t217908)])
theorem t203526_ok : checkTreeNode 11 72 13 [4,7,1,0,6,10,9,0,2,3] [] [] t203526 = true := by
  dsimp only [t203526, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t217906_ok,t217907_ok,t217908_ok]
  decide +kernel
def t203525 : CertTree := (.branch false t217903 [(3,t217904),(7,t217905)])
theorem t203525_ok : checkTreeNode 11 72 13 [4,7,1,0,6,9,10,0,2,3] [] [] t203525 = true := by
  dsimp only [t203525, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t217903_ok,t217904_ok,t217905_ok]
  decide +kernel
def t177570 : CertTree := (.conflictDup 5 7 7 9)
theorem t177570_ok : checkTreeNode 11 72 12 [4,0,1,9,8,7,6,11,2,3] [] [] t177570 = true := by
  decide +kernel
def t177569 : CertTree := (.conflictDup 1 4 4 7)
theorem t177569_ok : checkTreeNode 11 72 12 [4,11,1,9,8,7,6,0,2,3] [] [] t177569 = true := by
  decide +kernel
def t177568 : CertTree := (.dual 30 [(1,p 0x54a41c520c2105162882),(2,p 0x2a520e2106122082),(2,p 0x29080e1882),(1,p 0xa1082)] [])
theorem t177568_ok : checkTreeNode 11 72 12 [4,0,1,9,8,7,6,0,2,3] [11] [] t177568 = true := by
  decide +kernel
def t177567 : CertTree := (.conflictDup 5 7 7 9)
theorem t177567_ok : checkTreeNode 11 72 12 [4,0,1,8,10,7,6,11,2,3] [] [] t177567 = true := by
  decide +kernel
def t177566 : CertTree := (.advance 1 3 t203540)
theorem t177566_ok : checkTreeNode 11 72 12 [4,11,1,8,10,7,6,0,2,3] [] [] t177566 = true := by
  dsimp only [t177566, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t203540_ok]
  decide +kernel
def t177565 : CertTree := (.dual 30 [(1,p 0x54a41c520c2105162882),(2,p 0x2a520e2106122082),(2,p 0x29080e1882),(1,p 0xa1082)] [])
theorem t177565_ok : checkTreeNode 11 72 12 [4,0,1,8,10,7,6,0,2,3] [11] [] t177565 = true := by
  decide +kernel
def t177564 : CertTree := (.branch false t203537 [(4,t203538),(7,t203539)])
theorem t177564_ok : checkTreeNode 11 72 12 [4,10,1,8,0,7,6,0,2,3] [] [] t177564 = true := by
  dsimp only [t177564, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t203537_ok,t203538_ok,t203539_ok]
  decide +kernel
def t177563 : CertTree := (.conflictDup 3 5 7 10)
theorem t177563_ok : checkTreeNode 11 72 12 [4,0,1,9,7,8,6,11,2,3] [] [] t177563 = true := by
  decide +kernel
def t177562 : CertTree := (.conflictDup 1 4 4 7)
theorem t177562_ok : checkTreeNode 11 72 12 [4,11,1,9,7,8,6,0,2,3] [] [] t177562 = true := by
  decide +kernel
def t177561 : CertTree := (.dual 30 [(1,p 0x54a41c520c2105162882),(2,p 0x2a520e2106122082),(2,p 0x29080e1882),(1,p 0xa1082)] [])
theorem t177561_ok : checkTreeNode 11 72 12 [4,0,1,9,7,8,6,0,2,3] [11] [] t177561 = true := by
  decide +kernel
def t177560 : CertTree := (.conflictDup 5 7 7 10)
theorem t177560_ok : checkTreeNode 11 72 12 [4,8,1,0,7,10,6,11,2,3] [] [] t177560 = true := by
  decide +kernel
def t177559 : CertTree := (.conflictDup 0 2 2 4)
theorem t177559_ok : checkTreeNode 11 72 12 [4,8,1,11,7,10,6,0,2,3] [] [] t177559 = true := by
  decide +kernel
def t177558 : CertTree := (.dual 30 [(1,p 0x15290714830841478c41852082902),(2,p 0xa94838841868a41842082102),(2,p 0xa4202908),(1,p 0x2108)] [])
theorem t177558_ok : checkTreeNode 11 72 12 [4,8,1,0,7,10,6,0,2,3] [11] [] t177558 = true := by
  decide +kernel
def t177557 : CertTree := (.conflictDup 4 6 6 9)
theorem t177557_ok : checkTreeNode 11 72 12 [4,0,1,7,10,9,6,11,2,3] [] [] t177557 = true := by
  decide +kernel
def t177556 : CertTree := (.conflictDup 0 2 5 7)
theorem t177556_ok : checkTreeNode 11 72 12 [4,11,1,7,10,9,6,0,2,3] [] [] t177556 = true := by
  decide +kernel
def t177555 : CertTree := (.dual 30 [(1,p 0x54a41c520c2105162882),(2,p 0x2a520e2106122082),(2,p 0x29080e1882),(1,p 0xa1082)] [])
theorem t177555_ok : checkTreeNode 11 72 12 [4,0,1,7,10,9,6,0,2,3] [11] [] t177555 = true := by
  decide +kernel
def t177554 : CertTree := (.advance 0 3 t203536)
theorem t177554_ok : checkTreeNode 11 72 12 [4,7,1,0,10,9,6,0,2,3] [] [] t177554 = true := by
  dsimp only [t177554, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t203536_ok]
  decide +kernel
def t177553 : CertTree := (.advance 0 3 t203535)
theorem t177553_ok : checkTreeNode 11 72 12 [4,7,1,0,9,10,6,0,2,3] [] [] t177553 = true := by
  dsimp only [t177553, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t203535_ok]
  decide +kernel
def t177552 : CertTree := (.advance 7 10 t203534)
theorem t177552_ok : checkTreeNode 11 72 12 [4,0,1,10,8,6,0,7,2,3] [] [] t177552 = true := by
  dsimp only [t177552, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t203534_ok]
  decide +kernel
def t177551 : CertTree := (.conflictDup 5 7 7 9)
theorem t177551_ok : checkTreeNode 11 72 12 [4,0,1,9,8,6,7,11,2,3] [] [] t177551 = true := by
  decide +kernel
def t177550 : CertTree := (.conflictDup 1 4 4 7)
theorem t177550_ok : checkTreeNode 11 72 12 [4,11,1,9,8,6,7,0,2,3] [] [] t177550 = true := by
  decide +kernel
def t177549 : CertTree := (.dual 30 [(1,p 0x54a41c520c2105162882),(2,p 0x2a520e2106122082),(2,p 0x29080e1882),(1,p 0xa1082)] [])
theorem t177549_ok : checkTreeNode 11 72 12 [4,0,1,9,8,6,7,0,2,3] [11] [] t177549 = true := by
  decide +kernel
def t177548 : CertTree := (.conflictDup 4 6 7 10)
theorem t177548_ok : checkTreeNode 11 72 12 [4,0,1,8,10,6,7,11,2,3] [] [] t177548 = true := by
  decide +kernel
def t177547 : CertTree := (.conflictDup 0 3 4 6)
theorem t177547_ok : checkTreeNode 11 72 12 [4,11,1,8,10,6,7,0,2,3] [] [] t177547 = true := by
  decide +kernel
def t177546 : CertTree := (.dual 30 [(1,p 0x54a41c520c2105162882),(2,p 0x2a520e2106122082),(2,p 0x29080e1882),(1,p 0xa1082)] [])
theorem t177546_ok : checkTreeNode 11 72 12 [4,0,1,8,10,6,7,0,2,3] [11] [] t177546 = true := by
  decide +kernel
def t177545 : CertTree := (.branch false t203531 [(4,t203532),(7,t203533)])
theorem t177545_ok : checkTreeNode 11 72 12 [4,10,1,8,0,6,7,0,2,3] [] [] t177545 = true := by
  dsimp only [t177545, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t203531_ok,t203532_ok,t203533_ok]
  decide +kernel
def t177544 : CertTree := (.conflictDup 3 5 7 10)
theorem t177544_ok : checkTreeNode 11 72 12 [4,0,1,9,7,6,8,11,2,3] [] [] t177544 = true := by
  decide +kernel
def t177543 : CertTree := (.conflictDup 1 4 4 7)
theorem t177543_ok : checkTreeNode 11 72 12 [4,11,1,9,7,6,8,0,2,3] [] [] t177543 = true := by
  decide +kernel
def t177542 : CertTree := (.dual 30 [(1,p 0x54a41c520c2105162882),(2,p 0x2a520e2106122082),(2,p 0x29080e1882),(1,p 0xa1082)] [])
theorem t177542_ok : checkTreeNode 11 72 12 [4,0,1,9,7,6,8,0,2,3] [11] [] t177542 = true := by
  decide +kernel
def t177541 : CertTree := (.branch false t203528 [(1,t203529),(6,t203530)])
theorem t177541_ok : checkTreeNode 11 72 12 [4,0,1,7,10,6,0,9,2,3] [] [] t177541 = true := by
  dsimp only [t177541, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t203528_ok,t203529_ok,t203530_ok]
  decide +kernel
def t177540 : CertTree := (.conflictDup 4 6 7 10)
theorem t177540_ok : checkTreeNode 11 72 12 [4,0,1,7,10,6,9,11,2,3] [] [] t177540 = true := by
  decide +kernel
def t177539 : CertTree := (.conflictDup 0 2 5 7)
theorem t177539_ok : checkTreeNode 11 72 12 [4,11,1,7,10,6,9,0,2,3] [] [] t177539 = true := by
  decide +kernel
def t177538 : CertTree := (.dual 30 [(1,p 0x54a41c520c2105162882),(2,p 0x2a520e2106122082),(2,p 0x29080e1882),(1,p 0xa1082)] [])
theorem t177538_ok : checkTreeNode 11 72 12 [4,0,1,7,10,6,9,0,2,3] [11] [] t177538 = true := by
  decide +kernel
def t177537 : CertTree := (.advance 7 10 t203527)
theorem t177537_ok : checkTreeNode 11 72 12 [4,0,1,10,6,8,0,7,2,3] [] [] t177537 = true := by
  dsimp only [t177537, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t203527_ok]
  decide +kernel
def t177536 : CertTree := (.conflictDup 4 6 7 10)
theorem t177536_ok : checkTreeNode 11 72 12 [4,8,1,0,6,10,7,11,2,3] [] [] t177536 = true := by
  decide +kernel
def t177535 : CertTree := (.conflictDup 3 5 5 7)
theorem t177535_ok : checkTreeNode 11 72 12 [4,8,1,11,6,10,7,0,2,3] [] [] t177535 = true := by
  decide +kernel
def t177534 : CertTree := (.dual 30 [(1,p 0x15290714830841478c41852082902),(2,p 0xa94838841868a41842082102),(2,p 0xa4202908),(1,p 0x2108)] [])
theorem t177534_ok : checkTreeNode 11 72 12 [4,8,1,0,6,10,7,0,2,3] [11] [] t177534 = true := by
  decide +kernel
def t177533 : CertTree := (.advance 0 3 t203526)
theorem t177533_ok : checkTreeNode 11 72 12 [4,7,1,0,6,10,9,0,2,3] [] [] t177533 = true := by
  dsimp only [t177533, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t203526_ok]
  decide +kernel
def t177532 : CertTree := (.advance 0 3 t203525)
theorem t177532_ok : checkTreeNode 11 72 12 [4,7,1,0,6,9,10,0,2,3] [] [] t177532 = true := by
  dsimp only [t177532, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t203525_ok]
  decide +kernel
def t143413 : CertTree := (.branch false t177568 [(1,t177569),(7,t177570)])
theorem t143413_ok : checkTreeNode 11 72 11 [4,0,1,9,8,7,6,0,2,3] [] [] t143413 = true := by
  dsimp only [t143413, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t177568_ok,t177569_ok,t177570_ok]
  decide +kernel
def t143412 : CertTree := (.dual 10002 [(833,p 0x1e314818a3122082),(834,p 0x1e294814a3122082)] [])
theorem t143412_ok : checkTreeNode 11 72 11 [4,0,1,8,0,7,6,10,2,3] [] [] t143412 = true := by
  decide +kernel
def t143411 : CertTree := (.branch false t177565 [(1,t177566),(7,t177567)])
theorem t143411_ok : checkTreeNode 11 72 11 [4,0,1,8,10,7,6,0,2,3] [] [] t143411 = true := by
  dsimp only [t143411, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t177565_ok,t177566_ok,t177567_ok]
  decide +kernel
def t143410 : CertTree := (.advance 1 3 t177564)
theorem t143410_ok : checkTreeNode 11 72 11 [4,10,1,8,0,7,6,0,2,3] [] [] t143410 = true := by
  dsimp only [t143410, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t177564_ok]
  decide +kernel
def t143409 : CertTree := (.dual 30 [(1,p 0x2a520e290622394818a3162882),(2,p 0x2a520e21061e314814a3122082),(2,p 0x14840d14a40e1882),(1,p 0x14a50a1082)] [])
theorem t143409_ok : checkTreeNode 11 72 11 [4,0,1,8,0,7,6,0,2,3] [10] [] t143409 = true := by
  decide +kernel
def t143408 : CertTree := (.branch false t177561 [(1,t177562),(7,t177563)])
theorem t143408_ok : checkTreeNode 11 72 11 [4,0,1,9,7,8,6,0,2,3] [] [] t143408 = true := by
  dsimp only [t143408, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t177561_ok,t177562_ok,t177563_ok]
  decide +kernel
def t143407 : CertTree := (.conflictDup 3 5 7 10)
theorem t143407_ok : checkTreeNode 11 72 11 [4,0,1,8,7,0,6,10,2,3] [] [] t143407 = true := by
  decide +kernel
def t143406 : CertTree := (.conflictDup 2 5 5 7)
theorem t143406_ok : checkTreeNode 11 72 11 [4,0,1,8,7,10,6,0,2,3] [] [] t143406 = true := by
  decide +kernel
def t143405 : CertTree := (.conflictDup 0 3 3 5)
theorem t143405_ok : checkTreeNode 11 72 11 [4,10,1,8,7,0,6,0,2,3] [] [] t143405 = true := by
  decide +kernel
def t143404 : CertTree := (.dual 30 [(1,p 0x2a520e548314398818c3162882),(2,p 0x15290722398a18c4122082),(2,p 0x14840f18c50e1882),(1,p 0x18c60a1082)] [])
theorem t143404_ok : checkTreeNode 11 72 11 [4,0,1,8,7,0,6,0,2,3] [10] [] t143404 = true := by
  decide +kernel
def t143403 : CertTree := (.conflictDup 0 2 7 9)
theorem t143403_ok : checkTreeNode 11 72 11 [4,8,1,0,7,0,6,10,2,3] [] [] t143403 = true := by
  decide +kernel
def t143402 : CertTree := (.branch false t177558 [(3,t177559),(7,t177560)])
theorem t143402_ok : checkTreeNode 11 72 11 [4,8,1,0,7,10,6,0,2,3] [] [] t143402 = true := by
  dsimp only [t143402, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t177558_ok,t177559_ok,t177560_ok]
  decide +kernel
def t143401 : CertTree := (.dual 10002 [(1667,p 0x1529071e398a),(3333,p 0x318c)] [])
theorem t143401_ok : checkTreeNode 11 72 11 [4,8,1,10,7,0,6,0,2,3] [] [] t143401 = true := by
  decide +kernel
def t143400 : CertTree := (.dual 30 [(1,p 0x2a520e54831478c41852082902),(2,p 0x2a520e44731468a41842082102),(2,p 0x52103c63142908),(1,p 0x63182108)] [])
theorem t143400_ok : checkTreeNode 11 72 11 [4,8,1,0,7,0,6,0,2,3] [10] [] t143400 = true := by
  decide +kernel
def t143399 : CertTree := (.conflictDup 5 7 7 10)
theorem t143399_ok : checkTreeNode 11 72 11 [4,0,1,7,0,9,6,10,2,3] [] [] t143399 = true := by
  decide +kernel
def t143398 : CertTree := (.branch false t177555 [(1,t177556),(7,t177557)])
theorem t143398_ok : checkTreeNode 11 72 11 [4,0,1,7,10,9,6,0,2,3] [] [] t143398 = true := by
  dsimp only [t143398, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t177555_ok,t177556_ok,t177557_ok]
  decide +kernel
def t143397 : CertTree := (.conflictDup 0 3 5 7)
theorem t143397_ok : checkTreeNode 11 72 11 [4,10,1,7,0,9,6,0,2,3] [] [] t143397 = true := by
  decide +kernel
def t143396 : CertTree := (.dual 30 [(1,p 0x2a520e290622394818a3162882),(2,p 0x2a520e21061e314814a3122082),(2,p 0x14840d14a40e1882),(1,p 0x14a50a1082)] [])
theorem t143396_ok : checkTreeNode 11 72 11 [4,0,1,7,0,9,6,0,2,3] [10] [] t143396 = true := by
  decide +kernel
def t143395 : CertTree := (.conflictDup 3 5 6 8)
theorem t143395_ok : checkTreeNode 11 72 11 [4,0,1,7,9,0,6,10,2,3] [] [] t143395 = true := by
  decide +kernel
def t143394 : CertTree := (.conflictDup 3 5 5 7)
theorem t143394_ok : checkTreeNode 11 72 11 [4,0,1,7,9,10,6,0,2,3] [] [] t143394 = true := by
  decide +kernel
def t143393 : CertTree := (.dual 6 [(1,p 0x54a41c78e62863103186)] [])
theorem t143393_ok : checkTreeNode 11 72 11 [4,10,1,7,9,0,6,0,2,3] [] [] t143393 = true := by
  decide +kernel
def t143392 : CertTree := (.dual 30 [(1,p 0x2a520e548314398818c3162882),(2,p 0x15290722398a18c4122082),(2,p 0x14840f18c50e1882),(1,p 0x18c60a1082)] [])
theorem t143392_ok : checkTreeNode 11 72 11 [4,0,1,7,9,0,6,0,2,3] [10] [] t143392 = true := by
  decide +kernel
def t143391 : CertTree := (.conflictDup 5 7 7 10)
theorem t143391_ok : checkTreeNode 11 72 11 [4,7,1,0,0,9,6,10,2,3] [] [] t143391 = true := by
  decide +kernel
def t143390 : CertTree := (.advance 0 2 t177554)
theorem t143390_ok : checkTreeNode 11 72 11 [4,7,1,0,10,9,6,0,2,3] [] [] t143390 = true := by
  dsimp only [t143390, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t177554_ok]
  decide +kernel
def t143389 : CertTree := (.conflictDup 0 2 2 4)
theorem t143389_ok : checkTreeNode 11 72 11 [4,7,1,10,0,9,6,0,2,3] [] [] t143389 = true := by
  decide +kernel
def t143388 : CertTree := (.dual 30 [(1,p 0x2a520e29062278c41852082902),(2,p 0x2a520e21061e68a41842082102),(2,p 0x29081a2908),(1,p 0x162108)] [])
theorem t143388_ok : checkTreeNode 11 72 11 [4,7,1,0,0,9,6,0,2,3] [10] [] t143388 = true := by
  decide +kernel
def t143387 : CertTree := (.conflictDup 0 3 7 9)
theorem t143387_ok : checkTreeNode 11 72 11 [4,7,1,0,9,0,6,10,2,3] [] [] t143387 = true := by
  decide +kernel
def t143386 : CertTree := (.advance 0 2 t177553)
theorem t143386_ok : checkTreeNode 11 72 11 [4,7,1,0,9,10,6,0,2,3] [] [] t143386 = true := by
  dsimp only [t143386, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t177553_ok]
  decide +kernel
def t143385 : CertTree := (.conflictDup 0 2 2 4)
theorem t143385_ok : checkTreeNode 11 72 11 [4,7,1,10,9,0,6,0,2,3] [] [] t143385 = true := by
  decide +kernel
def t143384 : CertTree := (.dual 30 [(1,p 0x2a520e54831478c41852082902),(2,p 0x2a520e44731468a41842082102),(2,p 0x52103c63142908),(1,p 0x63182108)] [])
theorem t143384_ok : checkTreeNode 11 72 11 [4,7,1,0,9,0,6,0,2,3] [10] [] t143384 = true := by
  decide +kernel
def t143383 : CertTree := (.dual 10002 [(417,p 0xd1883122082),(1458,p 0xb14830e1882),(417,p 0x910830e1882)] [])
theorem t143383_ok : checkTreeNode 11 72 11 [4,0,1,0,8,6,10,7,2,3] [] [] t143383 = true := by
  decide +kernel
def t143382 : CertTree := (.advance 2 4 t177552)
theorem t143382_ok : checkTreeNode 11 72 11 [4,0,1,10,8,6,0,7,2,3] [] [] t143382 = true := by
  dsimp only [t143382, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t177552_ok]
  decide +kernel
def t143381 : CertTree := (.conflictDup 0 2 4 6)
theorem t143381_ok : checkTreeNode 11 72 11 [4,10,1,0,8,6,0,7,2,3] [] [] t143381 = true := by
  decide +kernel
def t143380 : CertTree := (.dual 30 [(1,p 0x1528e610728f1883162882),(2,p 0x1520e60e728d1483122082),(2,p 0x1e39cc14840e1882),(1,p 0x39ce10840a1082)] [])
theorem t143380_ok : checkTreeNode 11 72 11 [4,0,1,0,8,6,0,7,2,3] [10] [] t143380 = true := by
  decide +kernel
def t143379 : CertTree := (.branch false t177549 [(1,t177550),(7,t177551)])
theorem t143379_ok : checkTreeNode 11 72 11 [4,0,1,9,8,6,7,0,2,3] [] [] t143379 = true := by
  dsimp only [t143379, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t177549_ok,t177550_ok,t177551_ok]
  decide +kernel
def t143378 : CertTree := (.dual 10002 [(833,p 0x1e314818a3122082),(834,p 0x1e294814a3122082)] [])
theorem t143378_ok : checkTreeNode 11 72 11 [4,0,1,8,0,6,7,10,2,3] [] [] t143378 = true := by
  decide +kernel
def t143377 : CertTree := (.branch false t177546 [(1,t177547),(7,t177548)])
theorem t143377_ok : checkTreeNode 11 72 11 [4,0,1,8,10,6,7,0,2,3] [] [] t143377 = true := by
  dsimp only [t143377, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t177546_ok,t177547_ok,t177548_ok]
  decide +kernel
def t143376 : CertTree := (.advance 1 3 t177545)
theorem t143376_ok : checkTreeNode 11 72 11 [4,10,1,8,0,6,7,0,2,3] [] [] t143376 = true := by
  dsimp only [t143376, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t177545_ok]
  decide +kernel
def t143375 : CertTree := (.dual 30 [(1,p 0x2a520e290622394818a3162882),(2,p 0x2a520e21061e314814a3122082),(2,p 0x14840d14a40e1882),(1,p 0x14a50a1082)] [])
theorem t143375_ok : checkTreeNode 11 72 11 [4,0,1,8,0,6,7,0,2,3] [10] [] t143375 = true := by
  decide +kernel
def t143374 : CertTree := (.branch false t177542 [(1,t177543),(7,t177544)])
theorem t143374_ok : checkTreeNode 11 72 11 [4,0,1,9,7,6,8,0,2,3] [] [] t143374 = true := by
  dsimp only [t143374, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t177542_ok,t177543_ok,t177544_ok]
  decide +kernel
def t143373 : CertTree := (.conflictDup 3 5 7 10)
theorem t143373_ok : checkTreeNode 11 72 11 [4,0,1,8,7,6,0,10,2,3] [] [] t143373 = true := by
  decide +kernel
def t143372 : CertTree := (.conflictDup 2 5 5 7)
theorem t143372_ok : checkTreeNode 11 72 11 [4,0,1,8,7,6,10,0,2,3] [] [] t143372 = true := by
  decide +kernel
def t143371 : CertTree := (.conflictDup 0 3 3 5)
theorem t143371_ok : checkTreeNode 11 72 11 [4,10,1,8,7,6,0,0,2,3] [] [] t143371 = true := by
  decide +kernel
def t143370 : CertTree := (.dual 30 [(1,p 0x1554a39841ca1ce4162882),(2,p 0xaaa41cc1ce5122082),(2,p 0x54f1ce60e1882),(1,p 0x1ce70a1082)] [])
theorem t143370_ok : checkTreeNode 11 72 11 [4,0,1,8,7,6,0,0,2,3] [10] [] t143370 = true := by
  decide +kernel
def t143369 : CertTree := (.dual 10002 [(1111,p 0x1e314818a3122082),(556,p 0x1a294814a3122082)] [])
theorem t143369_ok : checkTreeNode 11 72 11 [4,0,1,7,0,6,10,9,2,3] [] [] t143369 = true := by
  decide +kernel
def t143368 : CertTree := (.advance 7 9 t177541)
theorem t143368_ok : checkTreeNode 11 72 11 [4,0,1,7,10,6,0,9,2,3] [] [] t143368 = true := by
  dsimp only [t143368, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t177541_ok]
  decide +kernel
def t143367 : CertTree := (.conflictDup 0 2 7 10)
theorem t143367_ok : checkTreeNode 11 72 11 [4,10,1,7,0,6,0,9,2,3] [] [] t143367 = true := by
  decide +kernel
def t143366 : CertTree := (.dual 30 [(1,p 0x1528e622394818a3162882),(2,p 0x1520e61e314814a3122082),(2,p 0x78e730d14a40e1882),(1,p 0x39ce14a50a1082)] [])
theorem t143366_ok : checkTreeNode 11 72 11 [4,0,1,7,0,6,0,9,2,3] [10] [] t143366 = true := by
  decide +kernel
def t143365 : CertTree := (.conflictDup 5 7 7 10)
theorem t143365_ok : checkTreeNode 11 72 11 [4,0,1,7,0,6,9,10,2,3] [] [] t143365 = true := by
  decide +kernel
def t143364 : CertTree := (.branch false t177538 [(1,t177539),(7,t177540)])
theorem t143364_ok : checkTreeNode 11 72 11 [4,0,1,7,10,6,9,0,2,3] [] [] t143364 = true := by
  dsimp only [t143364, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t177538_ok,t177539_ok,t177540_ok]
  decide +kernel
def t143363 : CertTree := (.conflictDup 0 3 5 7)
theorem t143363_ok : checkTreeNode 11 72 11 [4,10,1,7,0,6,9,0,2,3] [] [] t143363 = true := by
  decide +kernel
def t143362 : CertTree := (.dual 30 [(1,p 0x2a520e290622394818a3162882),(2,p 0x2a520e21061e314814a3122082),(2,p 0x14840d14a40e1882),(1,p 0x14a50a1082)] [])
theorem t143362_ok : checkTreeNode 11 72 11 [4,0,1,7,0,6,9,0,2,3] [10] [] t143362 = true := by
  decide +kernel
def t143361 : CertTree := (.conflictDup 4 6 7 10)
theorem t143361_ok : checkTreeNode 11 72 11 [4,0,1,7,9,6,0,10,2,3] [] [] t143361 = true := by
  decide +kernel
def t143360 : CertTree := (.conflictDup 3 5 5 7)
theorem t143360_ok : checkTreeNode 11 72 11 [4,0,1,7,9,6,10,0,2,3] [] [] t143360 = true := by
  decide +kernel
def t143359 : CertTree := (.conflictDup 0 3 4 6)
theorem t143359_ok : checkTreeNode 11 72 11 [4,10,1,7,9,6,0,0,2,3] [] [] t143359 = true := by
  decide +kernel
def t143358 : CertTree := (.dual 30 [(1,p 0x1554a39841ca1ce4162882),(2,p 0xaaa41cc1ce5122082),(2,p 0x54f1ce60e1882),(1,p 0x1ce70a1082)] [])
theorem t143358_ok : checkTreeNode 11 72 11 [4,0,1,7,9,6,0,0,2,3] [10] [] t143358 = true := by
  decide +kernel
def t143357 : CertTree := (.dual 4 [(1,p 0xb14830e1882)] [])
theorem t143357_ok : checkTreeNode 11 72 11 [4,0,1,0,6,8,10,7,2,3] [] [] t143357 = true := by
  decide +kernel
def t143356 : CertTree := (.advance 2 4 t177537)
theorem t143356_ok : checkTreeNode 11 72 11 [4,0,1,10,6,8,0,7,2,3] [] [] t143356 = true := by
  dsimp only [t143356, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t177537_ok]
  decide +kernel
def t143355 : CertTree := (.conflictDup 0 2 4 6)
theorem t143355_ok : checkTreeNode 11 72 11 [4,10,1,0,6,8,0,7,2,3] [] [] t143355 = true := by
  decide +kernel
def t143354 : CertTree := (.dual 30 [(1,p 0x1528e610728f1883162882),(2,p 0x1520e60e728d1483122082),(2,p 0x1e39cc14840e1882),(1,p 0x39ce10840a1082)] [])
theorem t143354_ok : checkTreeNode 11 72 11 [4,0,1,0,6,8,0,7,2,3] [10] [] t143354 = true := by
  decide +kernel
def t143353 : CertTree := (.conflictDup 2 5 7 10)
theorem t143353_ok : checkTreeNode 11 72 11 [4,0,1,8,6,0,7,10,2,3] [] [] t143353 = true := by
  decide +kernel
def t143352 : CertTree := (.dual 8 [(1,p 0x2a520e2506162882)] [])
theorem t143352_ok : checkTreeNode 11 72 11 [4,0,1,8,6,10,7,0,2,3] [] [] t143352 = true := by
  decide +kernel
def t143351 : CertTree := (.conflictDup 0 2 3 5)
theorem t143351_ok : checkTreeNode 11 72 11 [4,10,1,8,6,0,7,0,2,3] [] [] t143351 = true := by
  decide +kernel
def t143350 : CertTree := (.dual 30 [(1,p 0x2a520e548314398818c3162882),(2,p 0x15290722398a18c4122082),(2,p 0x14840f18c50e1882),(1,p 0x18c60a1082)] [])
theorem t143350_ok : checkTreeNode 11 72 11 [4,0,1,8,6,0,7,0,2,3] [10] [] t143350 = true := by
  decide +kernel
def t143349 : CertTree := (.conflictDup 0 2 7 9)
theorem t143349_ok : checkTreeNode 11 72 11 [4,8,1,0,6,0,7,10,2,3] [] [] t143349 = true := by
  decide +kernel
def t143348 : CertTree := (.branch false t177534 [(3,t177535),(7,t177536)])
theorem t143348_ok : checkTreeNode 11 72 11 [4,8,1,0,6,10,7,0,2,3] [] [] t143348 = true := by
  dsimp only [t143348, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t177534_ok,t177535_ok,t177536_ok]
  decide +kernel
def t143347 : CertTree := (.dual 6 [(1,p 0x54a41c78e62863103186)] [])
theorem t143347_ok : checkTreeNode 11 72 11 [4,8,1,10,6,0,7,0,2,3] [] [] t143347 = true := by
  decide +kernel
def t143346 : CertTree := (.dual 30 [(1,p 0x2a520e54831478c41852082902),(2,p 0x2a520e44731468a41842082102),(2,p 0x52103c63142908),(1,p 0x63182108)] [])
theorem t143346_ok : checkTreeNode 11 72 11 [4,8,1,0,6,0,7,0,2,3] [10] [] t143346 = true := by
  decide +kernel
def t143345 : CertTree := (.conflictDup 2 5 7 10)
theorem t143345_ok : checkTreeNode 11 72 11 [4,0,1,8,6,7,0,10,2,3] [] [] t143345 = true := by
  decide +kernel
def t143344 : CertTree := (.dual 8 [(1,p 0x2a520e2506162882)] [])
theorem t143344_ok : checkTreeNode 11 72 11 [4,0,1,8,6,7,10,0,2,3] [] [] t143344 = true := by
  decide +kernel
def t143343 : CertTree := (.conflictDup 0 2 3 5)
theorem t143343_ok : checkTreeNode 11 72 11 [4,10,1,8,6,7,0,0,2,3] [] [] t143343 = true := by
  decide +kernel
def t143342 : CertTree := (.dual 30 [(1,p 0x1554a39841ca1ce4162882),(2,p 0xaaa41cc1ce5122082),(2,p 0x54f1ce60e1882),(1,p 0x1ce70a1082)] [])
theorem t143342_ok : checkTreeNode 11 72 11 [4,0,1,8,6,7,0,0,2,3] [10] [] t143342 = true := by
  decide +kernel
def t143341 : CertTree := (.conflictDup 0 3 7 9)
theorem t143341_ok : checkTreeNode 11 72 11 [4,7,1,0,6,0,9,10,2,3] [] [] t143341 = true := by
  decide +kernel
def t143340 : CertTree := (.advance 0 2 t177533)
theorem t143340_ok : checkTreeNode 11 72 11 [4,7,1,0,6,10,9,0,2,3] [] [] t143340 = true := by
  dsimp only [t143340, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t177533_ok]
  decide +kernel
def t143339 : CertTree := (.conflictDup 0 2 2 4)
theorem t143339_ok : checkTreeNode 11 72 11 [4,7,1,10,6,0,9,0,2,3] [] [] t143339 = true := by
  decide +kernel
def t143338 : CertTree := (.dual 30 [(1,p 0x2a520e54831478c41852082902),(2,p 0x2a520e44731468a41842082102),(2,p 0x52103c63142908),(1,p 0x63182108)] [])
theorem t143338_ok : checkTreeNode 11 72 11 [4,7,1,0,6,0,9,0,2,3] [10] [] t143338 = true := by
  decide +kernel
def t143337 : CertTree := (.conflictDup 4 6 7 10)
theorem t143337_ok : checkTreeNode 11 72 11 [4,7,1,0,6,9,0,10,2,3] [] [] t143337 = true := by
  decide +kernel
def t143336 : CertTree := (.advance 0 2 t177532)
theorem t143336_ok : checkTreeNode 11 72 11 [4,7,1,0,6,9,10,0,2,3] [] [] t143336 = true := by
  dsimp only [t143336, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t177532_ok]
  decide +kernel
def t143335 : CertTree := (.conflictDup 0 2 2 4)
theorem t143335_ok : checkTreeNode 11 72 11 [4,7,1,10,6,9,0,0,2,3] [] [] t143335 = true := by
  decide +kernel
def t143334 : CertTree := (.dual 30 [(1,p 0x2aa94730839478c41852082902),(2,p 0x2aa90730739468a41842082102),(2,p 0x153c73982908),(1,p 0x739c2108)] [])
theorem t143334_ok : checkTreeNode 11 72 11 [4,7,1,0,6,9,0,0,2,3] [10] [] t143334 = true := by
  decide +kernel
def t104013 : CertTree := (.conflictDup 4 6 6 8)
theorem t104013_ok : checkTreeNode 11 72 10 [4,0,1,0,8,7,6,9,2,3] [] [] t104013 = true := by
  decide +kernel
def t104012 : CertTree := (.advance 2 4 t143413)
theorem t104012_ok : checkTreeNode 11 72 10 [4,0,1,9,8,7,6,0,2,3] [] [] t104012 = true := by
  dsimp only [t104012, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t143413_ok]
  decide +kernel
def t104011 : CertTree := (.conflictDup 0 2 5 7)
theorem t104011_ok : checkTreeNode 11 72 10 [4,9,1,0,8,7,6,0,2,3] [] [] t104011 = true := by
  decide +kernel
def t104010 : CertTree := (.dual 30 [(1,p 0x2a520e290610828f1883162882),(2,p 0x15290710830d1483122082),(2,p 0x521014840e1882),(1,p 0x10840a1082)] [])
theorem t104010_ok : checkTreeNode 11 72 10 [4,0,1,0,8,7,6,0,2,3] [9] [] t104010 = true := by
  decide +kernel
def t104009 : CertTree := (.branch false t143409 [(1,t143410),(4,t143411),(7,t143412)])
theorem t104009_ok : checkTreeNode 11 72 10 [4,0,1,8,0,7,6,0,2,3] [] [] t104009 = true := by
  dsimp only [t104009, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t143409_ok,t143410_ok,t143411_ok,t143412_ok]
  decide +kernel
def t104008 : CertTree := (.conflictDup 5 7 7 10)
theorem t104008_ok : checkTreeNode 11 72 10 [4,0,1,0,7,8,6,9,2,3] [] [] t104008 = true := by
  decide +kernel
def t104007 : CertTree := (.advance 2 4 t143408)
theorem t104007_ok : checkTreeNode 11 72 10 [4,0,1,9,7,8,6,0,2,3] [] [] t104007 = true := by
  dsimp only [t104007, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t143408_ok]
  decide +kernel
def t104006 : CertTree := (.conflictDup 0 3 5 7)
theorem t104006_ok : checkTreeNode 11 72 10 [4,9,1,0,7,8,6,0,2,3] [] [] t104006 = true := by
  decide +kernel
def t104005 : CertTree := (.dual 30 [(1,p 0x2a520e290610828f1883162882),(2,p 0x15290710830d1483122082),(2,p 0x521014840e1882),(1,p 0x10840a1082)] [])
theorem t104005_ok : checkTreeNode 11 72 10 [4,0,1,0,7,8,6,0,2,3] [9] [] t104005 = true := by
  decide +kernel
def t104004 : CertTree := (.branch false t143404 [(1,t143405),(5,t143406),(7,t143407)])
theorem t104004_ok : checkTreeNode 11 72 10 [4,0,1,8,7,0,6,0,2,3] [] [] t104004 = true := by
  dsimp only [t104004, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t143404_ok,t143405_ok,t143406_ok,t143407_ok]
  decide +kernel
def t104003 : CertTree := (.branch false t143400 [(3,t143401),(5,t143402),(7,t143403)])
theorem t104003_ok : checkTreeNode 11 72 10 [4,8,1,0,7,0,6,0,2,3] [] [] t104003 = true := by
  dsimp only [t104003, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t143400_ok,t143401_ok,t143402_ok,t143403_ok]
  decide +kernel
def t104002 : CertTree := (.dual 10002 [(1000,p 0x99e314818a3122082),(667,p 0x79a294814a3122082)] [])
theorem t104002_ok : checkTreeNode 11 72 10 [4,0,1,7,0,0,6,9,2,3] [] [] t104002 = true := by
  decide +kernel
def t104001 : CertTree := (.branch false t143396 [(1,t143397),(4,t143398),(7,t143399)])
theorem t104001_ok : checkTreeNode 11 72 10 [4,0,1,7,0,9,6,0,2,3] [] [] t104001 = true := by
  dsimp only [t104001, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t143396_ok,t143397_ok,t143398_ok,t143399_ok]
  decide +kernel
def t104000 : CertTree := (.branch false t143392 [(1,t143393),(5,t143394),(7,t143395)])
theorem t104000_ok : checkTreeNode 11 72 10 [4,0,1,7,9,0,6,0,2,3] [] [] t104000 = true := by
  dsimp only [t104000, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t143392_ok,t143393_ok,t143394_ok,t143395_ok]
  decide +kernel
def t103999 : CertTree := (.dual 5 [(1,p 0xa92838f3452902946),(1,p 0x1a294a),(1,p 0x318c)] [])
theorem t103999_ok : checkTreeNode 11 72 10 [4,9,1,7,0,0,6,0,2,3] [] [] t103999 = true := by
  decide +kernel
def t103998 : CertTree := (.dual 30 [(1,p 0x54a41caa2394818a3162882),(2,p 0x54a41c89e314814a3122082),(2,p 0x52103cd14a40e1882),(1,p 0xd14a50a1082)] [])
theorem t103998_ok : checkTreeNode 11 72 10 [4,0,1,7,0,0,6,0,2,3] [9] [] t103998 = true := by
  decide +kernel
def t103997 : CertTree := (.conflictDup 0 2 7 9)
theorem t103997_ok : checkTreeNode 11 72 10 [4,7,1,0,0,0,6,9,2,3] [] [] t103997 = true := by
  decide +kernel
def t103996 : CertTree := (.branch false t143388 [(3,t143389),(4,t143390),(7,t143391)])
theorem t103996_ok : checkTreeNode 11 72 10 [4,7,1,0,0,9,6,0,2,3] [] [] t103996 = true := by
  dsimp only [t103996, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t143388_ok,t143389_ok,t143390_ok,t143391_ok]
  decide +kernel
def t103995 : CertTree := (.branch false t143384 [(3,t143385),(5,t143386),(7,t143387)])
theorem t103995_ok : checkTreeNode 11 72 10 [4,7,1,0,9,0,6,0,2,3] [] [] t103995 = true := by
  dsimp only [t103995, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t143384_ok,t143385_ok,t143386_ok,t143387_ok]
  decide +kernel
def t103994 : CertTree := (.dual 10000 [(3333,p 0x14840f2c52902946),(3334,p 0x318c)] [])
theorem t103994_ok : checkTreeNode 11 72 10 [4,7,1,9,0,0,6,0,2,3] [] [] t103994 = true := by
  decide +kernel
def t103993 : CertTree := (.dual 30 [(1,p 0x54a41caa278c41852082902),(2,p 0x54a41c89e68a41842082102),(2,p 0xa42079a2908),(1,p 0x6962108)] [])
theorem t103993_ok : checkTreeNode 11 72 10 [4,7,1,0,0,0,6,0,2,3] [9] [] t103993 = true := by
  decide +kernel
def t103992 : CertTree := (.branch false t143380 [(1,t143381),(3,t143382),(6,t143383)])
theorem t103992_ok : checkTreeNode 11 72 10 [4,0,1,0,8,6,0,7,2,3] [] [] t103992 = true := by
  dsimp only [t103992, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t143380_ok,t143381_ok,t143382_ok,t143383_ok]
  decide +kernel
def t103991 : CertTree := (.conflictDup 4 6 7 10)
theorem t103991_ok : checkTreeNode 11 72 10 [4,0,1,0,8,6,7,9,2,3] [] [] t103991 = true := by
  decide +kernel
def t103990 : CertTree := (.advance 2 4 t143379)
theorem t103990_ok : checkTreeNode 11 72 10 [4,0,1,9,8,6,7,0,2,3] [] [] t103990 = true := by
  dsimp only [t103990, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t143379_ok]
  decide +kernel
def t103989 : CertTree := (.conflictDup 0 2 5 7)
theorem t103989_ok : checkTreeNode 11 72 10 [4,9,1,0,8,6,7,0,2,3] [] [] t103989 = true := by
  decide +kernel
def t103988 : CertTree := (.dual 30 [(1,p 0x2a520e290610828f1883162882),(2,p 0x15290710830d1483122082),(2,p 0x521014840e1882),(1,p 0x10840a1082)] [])
theorem t103988_ok : checkTreeNode 11 72 10 [4,0,1,0,8,6,7,0,2,3] [9] [] t103988 = true := by
  decide +kernel
def t103987 : CertTree := (.branch false t143375 [(1,t143376),(4,t143377),(7,t143378)])
theorem t103987_ok : checkTreeNode 11 72 10 [4,0,1,8,0,6,7,0,2,3] [] [] t103987 = true := by
  dsimp only [t103987, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t143375_ok,t143376_ok,t143377_ok,t143378_ok]
  decide +kernel
def t103986 : CertTree := (.conflictDup 5 7 7 10)
theorem t103986_ok : checkTreeNode 11 72 10 [4,0,1,0,7,6,8,9,2,3] [] [] t103986 = true := by
  decide +kernel
def t103985 : CertTree := (.advance 2 4 t143374)
theorem t103985_ok : checkTreeNode 11 72 10 [4,0,1,9,7,6,8,0,2,3] [] [] t103985 = true := by
  dsimp only [t103985, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t143374_ok]
  decide +kernel
def t103984 : CertTree := (.conflictDup 0 3 5 7)
theorem t103984_ok : checkTreeNode 11 72 10 [4,9,1,0,7,6,8,0,2,3] [] [] t103984 = true := by
  decide +kernel
def t103983 : CertTree := (.dual 30 [(1,p 0x2a520e290610828f1883162882),(2,p 0x15290710830d1483122082),(2,p 0x521014840e1882),(1,p 0x10840a1082)] [])
theorem t103983_ok : checkTreeNode 11 72 10 [4,0,1,0,7,6,8,0,2,3] [9] [] t103983 = true := by
  decide +kernel
def t103982 : CertTree := (.branch false t143370 [(1,t143371),(6,t143372),(7,t143373)])
theorem t103982_ok : checkTreeNode 11 72 10 [4,0,1,8,7,6,0,0,2,3] [] [] t103982 = true := by
  dsimp only [t103982, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t143370_ok,t143371_ok,t143372_ok,t143373_ok]
  decide +kernel
def t103981 : CertTree := (.branch false t143366 [(1,t143367),(4,t143368),(6,t143369)])
theorem t103981_ok : checkTreeNode 11 72 10 [4,0,1,7,0,6,0,9,2,3] [] [] t103981 = true := by
  dsimp only [t103981, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t143366_ok,t143367_ok,t143368_ok,t143369_ok]
  decide +kernel
def t103980 : CertTree := (.branch false t143362 [(1,t143363),(4,t143364),(7,t143365)])
theorem t103980_ok : checkTreeNode 11 72 10 [4,0,1,7,0,6,9,0,2,3] [] [] t103980 = true := by
  dsimp only [t103980, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t143362_ok,t143363_ok,t143364_ok,t143365_ok]
  decide +kernel
def t103979 : CertTree := (.branch false t143358 [(1,t143359),(6,t143360),(7,t143361)])
theorem t103979_ok : checkTreeNode 11 72 10 [4,0,1,7,9,6,0,0,2,3] [] [] t103979 = true := by
  dsimp only [t103979, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t143358_ok,t143359_ok,t143360_ok,t143361_ok]
  decide +kernel
def t103978 : CertTree := (.dual 10000 [(3333,p 0x54f1ce61a2948),(3334,p 0x39ce)] [])
theorem t103978_ok : checkTreeNode 11 72 10 [4,9,1,7,0,6,0,0,2,3] [] [] t103978 = true := by
  decide +kernel
def t103977 : CertTree := (.dual 30 [(1,p 0x55528e622394818a3162882),(2,p 0x55520e61e314814a3122082),(2,p 0x2a78e730d14a40e1882),(1,p 0x39ce14a50a1082)] [])
theorem t103977_ok : checkTreeNode 11 72 10 [4,0,1,7,0,6,0,0,2,3] [9] [] t103977 = true := by
  decide +kernel
def t103976 : CertTree := (.branch false t143354 [(1,t143355),(3,t143356),(6,t143357)])
theorem t103976_ok : checkTreeNode 11 72 10 [4,0,1,0,6,8,0,7,2,3] [] [] t103976 = true := by
  dsimp only [t103976, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t143354_ok,t143355_ok,t143356_ok,t143357_ok]
  decide +kernel
def t103975 : CertTree := (.conflictDup 4 6 7 10)
theorem t103975_ok : checkTreeNode 11 72 10 [4,0,1,0,6,8,7,9,2,3] [] [] t103975 = true := by
  decide +kernel
def t103974 : CertTree := (.conflictDup 3 5 5 7)
theorem t103974_ok : checkTreeNode 11 72 10 [4,0,1,9,6,8,7,0,2,3] [] [] t103974 = true := by
  decide +kernel
def t103973 : CertTree := (.conflictDup 0 3 4 6)
theorem t103973_ok : checkTreeNode 11 72 10 [4,9,1,0,6,8,7,0,2,3] [] [] t103973 = true := by
  decide +kernel
def t103972 : CertTree := (.dual 30 [(1,p 0x2a520e290610828f1883162882),(2,p 0x15290710830d1483122082),(2,p 0x521014840e1882),(1,p 0x10840a1082)] [])
theorem t103972_ok : checkTreeNode 11 72 10 [4,0,1,0,6,8,7,0,2,3] [9] [] t103972 = true := by
  decide +kernel
def t103971 : CertTree := (.branch false t143350 [(1,t143351),(5,t143352),(7,t143353)])
theorem t103971_ok : checkTreeNode 11 72 10 [4,0,1,8,6,0,7,0,2,3] [] [] t103971 = true := by
  dsimp only [t103971, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t143350_ok,t143351_ok,t143352_ok,t143353_ok]
  decide +kernel
def t103970 : CertTree := (.branch false t143346 [(3,t143347),(5,t143348),(7,t143349)])
theorem t103970_ok : checkTreeNode 11 72 10 [4,8,1,0,6,0,7,0,2,3] [] [] t103970 = true := by
  dsimp only [t103970, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t143346_ok,t143347_ok,t143348_ok,t143349_ok]
  decide +kernel
def t103969 : CertTree := (.dual 16 [(4,p 0xb14830e1882)] [])
theorem t103969_ok : checkTreeNode 11 72 10 [4,0,1,0,6,7,8,9,2,3] [] [] t103969 = true := by
  decide +kernel
def t103968 : CertTree := (.conflictDup 3 5 5 7)
theorem t103968_ok : checkTreeNode 11 72 10 [4,0,1,9,6,7,8,0,2,3] [] [] t103968 = true := by
  decide +kernel
def t103967 : CertTree := (.conflictDup 0 2 4 6)
theorem t103967_ok : checkTreeNode 11 72 10 [4,9,1,0,6,7,8,0,2,3] [] [] t103967 = true := by
  decide +kernel
def t103966 : CertTree := (.dual 30 [(1,p 0x2a520e290610828f1883162882),(2,p 0x15290710830d1483122082),(2,p 0x521014840e1882),(1,p 0x10840a1082)] [])
theorem t103966_ok : checkTreeNode 11 72 10 [4,0,1,0,6,7,8,0,2,3] [9] [] t103966 = true := by
  decide +kernel
def t103965 : CertTree := (.branch false t143342 [(1,t143343),(6,t143344),(7,t143345)])
theorem t103965_ok : checkTreeNode 11 72 10 [4,0,1,8,6,7,0,0,2,3] [] [] t103965 = true := by
  dsimp only [t103965, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t143342_ok,t143343_ok,t143344_ok,t143345_ok]
  decide +kernel
def t103964 : CertTree := (.conflictDup 0 2 7 9)
theorem t103964_ok : checkTreeNode 11 72 10 [4,7,1,0,6,0,0,9,2,3] [] [] t103964 = true := by
  decide +kernel
def t103963 : CertTree := (.branch false t143338 [(3,t143339),(5,t143340),(7,t143341)])
theorem t103963_ok : checkTreeNode 11 72 10 [4,7,1,0,6,0,9,0,2,3] [] [] t103963 = true := by
  dsimp only [t103963, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t143338_ok,t143339_ok,t143340_ok,t143341_ok]
  decide +kernel
def t103962 : CertTree := (.branch false t143334 [(3,t143335),(6,t143336),(7,t143337)])
theorem t103962_ok : checkTreeNode 11 72 10 [4,7,1,0,6,9,0,0,2,3] [] [] t103962 = true := by
  dsimp only [t103962, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t143334_ok,t143335_ok,t143336_ok,t143337_ok]
  decide +kernel
def t103961 : CertTree := (.dual 10000 [(3333,p 0x2a79a318a),(3334,p 0x1e318c)] [])
theorem t103961_ok : checkTreeNode 11 72 10 [4,7,1,9,6,0,0,0,2,3] [] [] t103961 = true := by
  decide +kernel
def t103960 : CertTree := (.dual 30 [(1,p 0x55554831478c41852082902),(2,p 0x55544731468a41842082102),(2,p 0x54f3c63142908),(1,p 0x3c63182108)] [])
theorem t103960_ok : checkTreeNode 11 72 10 [4,7,1,0,6,0,0,0,2,3] [9] [] t103960 = true := by
  decide +kernel
def t64968 : CertTree := (.conflictDup 5 7 7 10)
theorem t64968_ok : checkTreeNode 11 72 9 [4,0,1,0,0,7,6,8,2,3] [] [] t64968 = true := by
  decide +kernel
def t64967 : CertTree := (.branch false t104010 [(1,t104011),(3,t104012),(7,t104013)])
theorem t64967_ok : checkTreeNode 11 72 9 [4,0,1,0,8,7,6,0,2,3] [] [] t64967 = true := by
  dsimp only [t64967, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t104010_ok,t104011_ok,t104012_ok,t104013_ok]
  decide +kernel
def t64966 : CertTree := (.advance 2 4 t104009)
theorem t64966_ok : checkTreeNode 11 72 9 [4,0,1,8,0,7,6,0,2,3] [] [] t64966 = true := by
  dsimp only [t64966, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t104009_ok]
  decide +kernel
def t64965 : CertTree := (.conflictDup 0 3 5 7)
theorem t64965_ok : checkTreeNode 11 72 9 [4,8,1,0,0,7,6,0,2,3] [] [] t64965 = true := by
  decide +kernel
def t64964 : CertTree := (.dual 30 [(1,p 0x54a41c520c44f1883162882),(2,p 0x54a41c420c3cd1483122082),(2,p 0x14840d14840e1882),(1,p 0xb10840a1082)] [])
theorem t64964_ok : checkTreeNode 11 72 9 [4,0,1,0,0,7,6,0,2,3] [8] [] t64964 = true := by
  decide +kernel
def t64963 : CertTree := (.dual 16 [(1,p 0x990628b14830e1882),(3,p 0x78c628b14830e1882)] [])
theorem t64963_ok : checkTreeNode 11 72 9 [4,0,1,0,7,0,6,8,2,3] [] [] t64963 = true := by
  decide +kernel
def t64962 : CertTree := (.branch false t104005 [(1,t104006),(3,t104007),(7,t104008)])
theorem t64962_ok : checkTreeNode 11 72 9 [4,0,1,0,7,8,6,0,2,3] [] [] t64962 = true := by
  dsimp only [t64962, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t104005_ok,t104006_ok,t104007_ok,t104008_ok]
  decide +kernel
def t64961 : CertTree := (.advance 2 4 t104004)
theorem t64961_ok : checkTreeNode 11 72 9 [4,0,1,8,7,0,6,0,2,3] [] [] t64961 = true := by
  dsimp only [t64961, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t104004_ok]
  decide +kernel
def t64960 : CertTree := (.advance 1 3 t104003)
theorem t64960_ok : checkTreeNode 11 72 9 [4,8,1,0,7,0,6,0,2,3] [] [] t64960 = true := by
  dsimp only [t64960, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t104003_ok]
  decide +kernel
def t64959 : CertTree := (.dual 30 [(1,p 0x54a41ca90628f1883162882),(2,p 0x54a41c88e628d1483122082),(2,p 0x29081e318a14840e1882),(1,p 0x318c10840a1082)] [])
theorem t64959_ok : checkTreeNode 11 72 9 [4,0,1,0,7,0,6,0,2,3] [8] [] t64959 = true := by
  decide +kernel
def t64958 : CertTree := (.branch false t103998 [(1,t103999),(4,t104000),(5,t104001),(7,t104002)])
theorem t64958_ok : checkTreeNode 11 72 9 [4,0,1,7,0,0,6,0,2,3] [] [] t64958 = true := by
  dsimp only [t64958, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t103998_ok,t103999_ok,t104000_ok,t104001_ok,t104002_ok]
  decide +kernel
def t64957 : CertTree := (.branch false t103993 [(3,t103994),(4,t103995),(5,t103996),(7,t103997)])
theorem t64957_ok : checkTreeNode 11 72 9 [4,7,1,0,0,0,6,0,2,3] [] [] t64957 = true := by
  dsimp only [t64957, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t103993_ok,t103994_ok,t103995_ok,t103996_ok,t103997_ok]
  decide +kernel
def t64956 : CertTree := (.dual 9999 [(278,p 0x44d1483122082),(833,p 0x3cd1483122082),(278,p 0x3cb14830e1882),(555,p 0x3c910830e1882)] [])
theorem t64956_ok : checkTreeNode 11 72 9 [4,0,1,0,0,6,8,7,2,3] [] [] t64956 = true := by
  decide +kernel
def t64955 : CertTree := (.advance 7 9 t103992)
theorem t64955_ok : checkTreeNode 11 72 9 [4,0,1,0,8,6,0,7,2,3] [] [] t64955 = true := by
  dsimp only [t64955, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t103992_ok]
  decide +kernel
def t64954 : CertTree := (.conflictDup 2 4 7 9)
theorem t64954_ok : checkTreeNode 11 72 9 [4,0,1,8,0,6,0,7,2,3] [] [] t64954 = true := by
  decide +kernel
def t64953 : CertTree := (.conflictDup 0 2 7 10)
theorem t64953_ok : checkTreeNode 11 72 9 [4,8,1,0,0,6,0,7,2,3] [] [] t64953 = true := by
  decide +kernel
def t64952 : CertTree := (.dual 30 [(1,p 0x2a51cc44f1883162882),(2,p 0x2a41cc3cd1483122082),(2,p 0x78e730d14840e1882),(1,p 0xe738b10840a1082)] [])
theorem t64952_ok : checkTreeNode 11 72 9 [4,0,1,0,0,6,0,7,2,3] [8] [] t64952 = true := by
  decide +kernel
def t64951 : CertTree := (.conflictDup 5 7 7 10)
theorem t64951_ok : checkTreeNode 11 72 9 [4,0,1,0,0,6,7,8,2,3] [] [] t64951 = true := by
  decide +kernel
def t64950 : CertTree := (.branch false t103988 [(1,t103989),(3,t103990),(7,t103991)])
theorem t64950_ok : checkTreeNode 11 72 9 [4,0,1,0,8,6,7,0,2,3] [] [] t64950 = true := by
  dsimp only [t64950, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t103988_ok,t103989_ok,t103990_ok,t103991_ok]
  decide +kernel
def t64949 : CertTree := (.advance 2 4 t103987)
theorem t64949_ok : checkTreeNode 11 72 9 [4,0,1,8,0,6,7,0,2,3] [] [] t64949 = true := by
  dsimp only [t64949, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t103987_ok]
  decide +kernel
def t64948 : CertTree := (.conflictDup 0 3 5 7)
theorem t64948_ok : checkTreeNode 11 72 9 [4,8,1,0,0,6,7,0,2,3] [] [] t64948 = true := by
  decide +kernel
def t64947 : CertTree := (.dual 30 [(1,p 0x54a41c520c44f1883162882),(2,p 0x54a41c420c3cd1483122082),(2,p 0x14840d14840e1882),(1,p 0xb10840a1082)] [])
theorem t64947_ok : checkTreeNode 11 72 9 [4,0,1,0,0,6,7,0,2,3] [8] [] t64947 = true := by
  decide +kernel
def t64946 : CertTree := (.conflictDup 4 6 7 10)
theorem t64946_ok : checkTreeNode 11 72 9 [4,0,1,0,7,6,0,8,2,3] [] [] t64946 = true := by
  decide +kernel
def t64945 : CertTree := (.branch false t103983 [(1,t103984),(3,t103985),(7,t103986)])
theorem t64945_ok : checkTreeNode 11 72 9 [4,0,1,0,7,6,8,0,2,3] [] [] t64945 = true := by
  dsimp only [t64945, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t103983_ok,t103984_ok,t103985_ok,t103986_ok]
  decide +kernel
def t64944 : CertTree := (.advance 2 4 t103982)
theorem t64944_ok : checkTreeNode 11 72 9 [4,0,1,8,7,6,0,0,2,3] [] [] t64944 = true := by
  dsimp only [t64944, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t103982_ok]
  decide +kernel
def t64943 : CertTree := (.conflictDup 0 3 4 6)
theorem t64943_ok : checkTreeNode 11 72 9 [4,8,1,0,7,6,0,0,2,3] [] [] t64943 = true := by
  decide +kernel
def t64942 : CertTree := (.dual 30 [(1,p 0x55528e610728f1883162882),(2,p 0x55520e60e728d1483122082),(2,p 0xa9e39cc14840e1882),(1,p 0x39ce10840a1082)] [])
theorem t64942_ok : checkTreeNode 11 72 9 [4,0,1,0,7,6,0,0,2,3] [8] [] t64942 = true := by
  decide +kernel
def t64941 : CertTree := (.branch false t103977 [(1,t103978),(4,t103979),(6,t103980),(7,t103981)])
theorem t64941_ok : checkTreeNode 11 72 9 [4,0,1,7,0,6,0,0,2,3] [] [] t64941 = true := by
  dsimp only [t64941, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t103977_ok,t103978_ok,t103979_ok,t103980_ok,t103981_ok]
  decide +kernel
def t64940 : CertTree := (.dual 16 [(1,p 0x990628b14830e1882),(3,p 0x78c628b14830e1882)] [])
theorem t64940_ok : checkTreeNode 11 72 9 [4,0,1,0,6,0,8,7,2,3] [] [] t64940 = true := by
  decide +kernel
def t64939 : CertTree := (.advance 7 9 t103976)
theorem t64939_ok : checkTreeNode 11 72 9 [4,0,1,0,6,8,0,7,2,3] [] [] t64939 = true := by
  dsimp only [t64939, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t103976_ok]
  decide +kernel
def t64938 : CertTree := (.conflictDup 2 4 7 9)
theorem t64938_ok : checkTreeNode 11 72 9 [4,0,1,8,6,0,0,7,2,3] [] [] t64938 = true := by
  decide +kernel
def t64937 : CertTree := (.conflictDup 0 2 7 10)
theorem t64937_ok : checkTreeNode 11 72 9 [4,8,1,0,6,0,0,7,2,3] [] [] t64937 = true := by
  decide +kernel
def t64936 : CertTree := (.dual 30 [(1,p 0x2aa90628f1883162882),(2,p 0x2a88e628d1483122082),(2,p 0x79e318a14840e1882),(1,p 0x1e318c10840a1082)] [])
theorem t64936_ok : checkTreeNode 11 72 9 [4,0,1,0,6,0,0,7,2,3] [8] [] t64936 = true := by
  decide +kernel
def t64935 : CertTree := (.dual 16 [(1,p 0x990628b14830e1882),(3,p 0x78c628b14830e1882)] [])
theorem t64935_ok : checkTreeNode 11 72 9 [4,0,1,0,6,0,7,8,2,3] [] [] t64935 = true := by
  decide +kernel
def t64934 : CertTree := (.branch false t103972 [(1,t103973),(3,t103974),(7,t103975)])
theorem t64934_ok : checkTreeNode 11 72 9 [4,0,1,0,6,8,7,0,2,3] [] [] t64934 = true := by
  dsimp only [t64934, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t103972_ok,t103973_ok,t103974_ok,t103975_ok]
  decide +kernel
def t64933 : CertTree := (.advance 2 4 t103971)
theorem t64933_ok : checkTreeNode 11 72 9 [4,0,1,8,6,0,7,0,2,3] [] [] t64933 = true := by
  dsimp only [t64933, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t103971_ok]
  decide +kernel
def t64932 : CertTree := (.advance 1 3 t103970)
theorem t64932_ok : checkTreeNode 11 72 9 [4,8,1,0,6,0,7,0,2,3] [] [] t64932 = true := by
  dsimp only [t64932, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t103970_ok]
  decide +kernel
def t64931 : CertTree := (.dual 30 [(1,p 0x54a41ca90628f1883162882),(2,p 0x54a41c88e628d1483122082),(2,p 0x29081e318a14840e1882),(1,p 0x318c10840a1082)] [])
theorem t64931_ok : checkTreeNode 11 72 9 [4,0,1,0,6,0,7,0,2,3] [8] [] t64931 = true := by
  decide +kernel
def t64930 : CertTree := (.conflictDup 4 6 7 10)
theorem t64930_ok : checkTreeNode 11 72 9 [4,0,1,0,6,7,0,8,2,3] [] [] t64930 = true := by
  decide +kernel
def t64929 : CertTree := (.branch false t103966 [(1,t103967),(3,t103968),(7,t103969)])
theorem t64929_ok : checkTreeNode 11 72 9 [4,0,1,0,6,7,8,0,2,3] [] [] t64929 = true := by
  dsimp only [t64929, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t103966_ok,t103967_ok,t103968_ok,t103969_ok]
  decide +kernel
def t64928 : CertTree := (.advance 2 4 t103965)
theorem t64928_ok : checkTreeNode 11 72 9 [4,0,1,8,6,7,0,0,2,3] [] [] t64928 = true := by
  dsimp only [t64928, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t103965_ok]
  decide +kernel
def t64927 : CertTree := (.conflictDup 0 3 4 6)
theorem t64927_ok : checkTreeNode 11 72 9 [4,8,1,0,6,7,0,0,2,3] [] [] t64927 = true := by
  decide +kernel
def t64926 : CertTree := (.dual 30 [(1,p 0x55528e610728f1883162882),(2,p 0x55520e60e728d1483122082),(2,p 0xa9e39cc14840e1882),(1,p 0x39ce10840a1082)] [])
theorem t64926_ok : checkTreeNode 11 72 9 [4,0,1,0,6,7,0,0,2,3] [8] [] t64926 = true := by
  decide +kernel
def t64925 : CertTree := (.branch false t103960 [(3,t103961),(5,t103962),(6,t103963),(7,t103964)])
theorem t64925_ok : checkTreeNode 11 72 9 [4,7,1,0,6,0,0,0,2,3] [] [] t64925 = true := by
  dsimp only [t64925, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t103960_ok,t103961_ok,t103962_ok,t103963_ok,t103964_ok]
  decide +kernel
def t33981 : CertTree := (.dual 9 [(1,p 0x133cb1483121882),(1,p 0xf34b14830e1882)] [])
theorem t33981_ok : checkTreeNode 11 72 8 [4,0,1,0,0,0,6,7,2,3] [] [] t33981 = true := by
  decide +kernel
def t33980 : CertTree := (.branch false t64964 [(1,t64965),(3,t64966),(4,t64967),(7,t64968)])
theorem t33980_ok : checkTreeNode 11 72 8 [4,0,1,0,0,7,6,0,2,3] [] [] t33980 = true := by
  dsimp only [t33980, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t64964_ok,t64965_ok,t64966_ok,t64967_ok,t64968_ok]
  decide +kernel
def t33979 : CertTree := (.branch false t64959 [(1,t64960),(3,t64961),(5,t64962),(7,t64963)])
theorem t33979_ok : checkTreeNode 11 72 8 [4,0,1,0,7,0,6,0,2,3] [] [] t33979 = true := by
  dsimp only [t33979, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t64959_ok,t64960_ok,t64961_ok,t64962_ok,t64963_ok]
  decide +kernel
def t33978 : CertTree := (.advance 2 4 t64958)
theorem t33978_ok : checkTreeNode 11 72 8 [4,0,1,7,0,0,6,0,2,3] [] [] t33978 = true := by
  dsimp only [t33978, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t64958_ok]
  decide +kernel
def t33977 : CertTree := (.advance 1 3 t64957)
theorem t33977_ok : checkTreeNode 11 72 8 [4,7,1,0,0,0,6,0,2,3] [] [] t33977 = true := by
  dsimp only [t33977, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t64957_ok]
  decide +kernel
def t33976 : CertTree := (.dual 30 [(1,p 0xa94839544f1883162882),(2,p 0xa9483913cd1483122082),(2,p 0x52103cd14840e1882),(1,p 0x34b10840a1082)] [])
theorem t33976_ok : checkTreeNode 11 72 8 [4,0,1,0,0,0,6,0,2,3] [7] [] t33976 = true := by
  decide +kernel
def t33975 : CertTree := (.branch false t64952 [(1,t64953),(3,t64954),(4,t64955),(6,t64956)])
theorem t33975_ok : checkTreeNode 11 72 8 [4,0,1,0,0,6,0,7,2,3] [] [] t33975 = true := by
  dsimp only [t33975, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t64952_ok,t64953_ok,t64954_ok,t64955_ok,t64956_ok]
  decide +kernel
def t33974 : CertTree := (.branch false t64947 [(1,t64948),(3,t64949),(4,t64950),(7,t64951)])
theorem t33974_ok : checkTreeNode 11 72 8 [4,0,1,0,0,6,7,0,2,3] [] [] t33974 = true := by
  dsimp only [t33974, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t64947_ok,t64948_ok,t64949_ok,t64950_ok,t64951_ok]
  decide +kernel
def t33973 : CertTree := (.branch false t64942 [(1,t64943),(3,t64944),(6,t64945),(7,t64946)])
theorem t33973_ok : checkTreeNode 11 72 8 [4,0,1,0,7,6,0,0,2,3] [] [] t33973 = true := by
  dsimp only [t33973, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t64942_ok,t64943_ok,t64944_ok,t64945_ok,t64946_ok]
  decide +kernel
def t33972 : CertTree := (.advance 2 4 t64941)
theorem t33972_ok : checkTreeNode 11 72 8 [4,0,1,7,0,6,0,0,2,3] [] [] t33972 = true := by
  dsimp only [t33972, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t64941_ok]
  decide +kernel
def t33971 : CertTree := (.dual 2 [(1,p 0x133c73986922106)] [])
theorem t33971_ok : checkTreeNode 11 72 8 [4,7,1,0,0,6,0,0,2,3] [] [] t33971 = true := by
  decide +kernel
def t33970 : CertTree := (.dual 30 [(1,p 0xaaa51cc44f1883162882),(2,p 0xaaa41cc3cd1483122082),(2,p 0x2a78e730d14840e1882),(1,p 0xe738b10840a1082)] [])
theorem t33970_ok : checkTreeNode 11 72 8 [4,0,1,0,0,6,0,0,2,3] [7] [] t33970 = true := by
  decide +kernel
def t33969 : CertTree := (.branch false t64936 [(1,t64937),(3,t64938),(5,t64939),(6,t64940)])
theorem t33969_ok : checkTreeNode 11 72 8 [4,0,1,0,6,0,0,7,2,3] [] [] t33969 = true := by
  dsimp only [t33969, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t64936_ok,t64937_ok,t64938_ok,t64939_ok,t64940_ok]
  decide +kernel
def t33968 : CertTree := (.branch false t64931 [(1,t64932),(3,t64933),(5,t64934),(7,t64935)])
theorem t33968_ok : checkTreeNode 11 72 8 [4,0,1,0,6,0,7,0,2,3] [] [] t33968 = true := by
  dsimp only [t33968, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t64931_ok,t64932_ok,t64933_ok,t64934_ok,t64935_ok]
  decide +kernel
def t33967 : CertTree := (.branch false t64926 [(1,t64927),(3,t64928),(6,t64929),(7,t64930)])
theorem t33967_ok : checkTreeNode 11 72 8 [4,0,1,0,6,7,0,0,2,3] [] [] t33967 = true := by
  dsimp only [t33967, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t64926_ok,t64927_ok,t64928_ok,t64929_ok,t64930_ok]
  decide +kernel
def t33966 : CertTree := (.dual 6 [(1,p 0x5553c7314318818c3122082)] [])
theorem t33966_ok : checkTreeNode 11 72 8 [4,0,1,7,6,0,0,0,2,3] [] [] t33966 = true := by
  decide +kernel
def t33965 : CertTree := (.advance 1 3 t64925)
theorem t33965_ok : checkTreeNode 11 72 8 [4,7,1,0,6,0,0,0,2,3] [] [] t33965 = true := by
  dsimp only [t33965, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t64925_ok]
  decide +kernel
def t33964 : CertTree := (.dual 30 [(1,p 0xaaaa90628f1883162882),(2,p 0xaaa88e628d1483122082),(2,p 0x2a79e318a14840e1882),(1,p 0x1e318c10840a1082)] [])
theorem t33964_ok : checkTreeNode 11 72 8 [4,0,1,0,6,0,0,0,2,3] [7] [] t33964 = true := by
  decide +kernel
def t15057 : CertTree := (.branch false t33976 [(1,t33977),(3,t33978),(4,t33979),(5,t33980),(7,t33981)])
theorem t15057_ok : checkTreeNode 11 72 7 [4,0,1,0,0,0,6,0,2,3] [] [] t15057 = true := by
  dsimp only [t15057, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t33976_ok,t33977_ok,t33978_ok,t33979_ok,t33980_ok,t33981_ok]
  decide +kernel
def t15056 : CertTree := (.branch false t33970 [(1,t33971),(3,t33972),(4,t33973),(6,t33974),(7,t33975)])
theorem t15056_ok : checkTreeNode 11 72 7 [4,0,1,0,0,6,0,0,2,3] [] [] t15056 = true := by
  dsimp only [t15056, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t33970_ok,t33971_ok,t33972_ok,t33973_ok,t33974_ok,t33975_ok]
  decide +kernel
def t15055 : CertTree := (.branch false t33964 [(1,t33965),(3,t33966),(5,t33967),(6,t33968),(7,t33969)])
theorem t15055_ok : checkTreeNode 11 72 7 [4,0,1,0,6,0,0,0,2,3] [] [] t15055 = true := by
  dsimp only [t15055, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t33964_ok,t33965_ok,t33966_ok,t33967_ok,t33968_ok,t33969_ok]
  decide +kernel
end Pure11L72
