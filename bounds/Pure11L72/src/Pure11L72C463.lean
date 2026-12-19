import Pure11L72C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000

namespace Pure11L72
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge
open LeapsInBounds.Golomb
def t229948 : CertTree := (.conflictDup 3 5 7 10)
theorem t229948_ok : checkTreeNode 11 72 18 [1,5,10,14,8,4,7,2,17,3] [] [] t229948 = true := by
  decide +kernel
def t229947 : CertTree := (.dual 30 [(1,p 0xa94940a49c524c),(2,p 0x54a4a0524e),(2,p 0x2a5250),(1,p 0x5252)] [])
theorem t229947_ok : checkTreeNode 11 72 18 [1,5,10,14,8,4,7,2,0,3] [17] [] t229947 = true := by
  decide +kernel
def t228863 : CertTree := (.conflictDup 2 4 5 9)
theorem t228863_ok : checkTreeNode 11 72 17 [1,5,16,8,14,4,11,2,7,3] [] [] t228863 = true := by
  decide +kernel
def t228862 : CertTree := (.dual 30 [(1,p 0x34518828c2),(2,p 0x2c418820c2),(2,p 0x1c318818c2)] [])
theorem t228862_ok : checkTreeNode 11 72 17 [1,5,0,8,14,4,11,2,7,3] [16] [] t228862 = true := by
  decide +kernel
def t228861 : CertTree := (.branch false t229947 [(8,t229948)])
theorem t228861_ok : checkTreeNode 11 72 17 [1,5,10,14,8,4,7,2,0,3] [] [] t228861 = true := by
  dsimp only [t228861, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t229947_ok,t229948_ok]
  decide +kernel
def t226479 : CertTree := (.conflictDup 2 4 6 10)
theorem t226479_ok : checkTreeNode 11 72 16 [1,6,15,12,5,4,14,2,8,3] [] [] t226479 = true := by
  decide +kernel
def t226478 : CertTree := (.dual 30 [(1,p 0x34518828c2),(2,p 0x2c418820c2),(2,p 0x1c318818c2)] [])
theorem t226478_ok : checkTreeNode 11 72 16 [1,6,0,12,5,4,14,2,8,3] [15] [] t226478 = true := by
  decide +kernel
def t226477 : CertTree := (.branch false t228862 [(2,t228863)])
theorem t226477_ok : checkTreeNode 11 72 16 [1,5,0,8,14,4,11,2,7,3] [] [] t226477 = true := by
  dsimp only [t226477, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t228862_ok,t228863_ok]
  decide +kernel
def t226476 : CertTree := (.advance 0 3 t228861)
theorem t226476_ok : checkTreeNode 11 72 16 [1,5,10,14,8,4,7,2,0,3] [] [] t226476 = true := by
  dsimp only [t226476, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t228861_ok]
  decide +kernel
def t221772 : CertTree := (.branch false t226478 [(2,t226479)])
theorem t221772_ok : checkTreeNode 11 72 15 [1,6,0,12,5,4,14,2,8,3] [] [] t221772 = true := by
  dsimp only [t221772, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t226478_ok,t226479_ok]
  decide +kernel
def t221771 : CertTree := (.conflictDup 0 3 3 6)
theorem t221771_ok : checkTreeNode 11 72 15 [1,6,14,12,5,4,0,2,8,3] [] [] t221771 = true := by
  decide +kernel
def t221770 : CertTree := (.dual 4 [(1,p 0x2241cc1c318818c2)] [])
theorem t221770_ok : checkTreeNode 11 72 15 [1,6,0,12,5,4,0,2,8,3] [14] [] t221770 = true := by
  decide +kernel
def t221769 : CertTree := (.conflictDup 1 3 5 7)
theorem t221769_ok : checkTreeNode 11 72 15 [1,6,12,0,5,4,14,2,8,3] [] [] t221769 = true := by
  decide +kernel
def t221768 : CertTree := (.conflictDup 0 3 3 5)
theorem t221768_ok : checkTreeNode 11 72 15 [1,6,12,14,5,4,0,2,8,3] [] [] t221768 = true := by
  decide +kernel
def t221767 : CertTree := (.dual 1 [(1,p 0x739c2108)] [])
theorem t221767_ok : checkTreeNode 11 72 15 [1,6,12,0,5,4,0,2,8,3] [14] [] t221767 = true := by
  decide +kernel
def t221766 : CertTree := (.advance 5 7 t226477)
theorem t221766_ok : checkTreeNode 11 72 15 [1,5,0,8,14,4,11,2,7,3] [] [] t221766 = true := by
  dsimp only [t221766, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t226477_ok]
  decide +kernel
def t221765 : CertTree := (.conflictDup 0 3 6 9)
theorem t221765_ok : checkTreeNode 11 72 15 [1,5,14,8,0,4,11,2,7,3] [] [] t221765 = true := by
  decide +kernel
def t221764 : CertTree := (.dual 30 [(1,p 0x22394834518828c2),(2,p 0x1e31482c418820c2),(2,p 0x1a29481c318818c2),(1,p 0x294a)] [])
theorem t221764_ok : checkTreeNode 11 72 15 [1,5,0,8,0,4,11,2,7,3] [14] [] t221764 = true := by
  decide +kernel
def t221763 : CertTree := (.conflictDup 4 7 7 10)
theorem t221763_ok : checkTreeNode 11 72 15 [1,5,0,10,8,4,7,2,14,3] [] [] t221763 = true := by
  decide +kernel
def t221762 : CertTree := (.conflictDup 1 3 4 7)
theorem t221762_ok : checkTreeNode 11 72 15 [1,5,14,10,8,4,7,2,0,3] [] [] t221762 = true := by
  decide +kernel
def t221761 : CertTree := (.dual 30 [(1,p 0xa94940a49c524c34518828c2),(2,p 0x54a4a0524e2c418820c2),(2,p 0x2a52501c318818c2),(1,p 0x5252)] [])
theorem t221761_ok : checkTreeNode 11 72 15 [1,5,0,10,8,4,7,2,0,3] [14] [] t221761 = true := by
  decide +kernel
def t221760 : CertTree := (.conflictDup 4 7 7 10)
theorem t221760_ok : checkTreeNode 11 72 15 [1,5,10,0,8,4,7,2,14,3] [] [] t221760 = true := by
  decide +kernel
def t221759 : CertTree := (.advance 1 3 t226476)
theorem t221759_ok : checkTreeNode 11 72 15 [1,5,10,14,8,4,7,2,0,3] [] [] t221759 = true := by
  dsimp only [t221759, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t226476_ok]
  decide +kernel
def t221758 : CertTree := (.dual 30 [(1,p 0x15292814938a49878c41852082902),(2,p 0xa94940a49c68a41842082102),(2,p 0x54a4a02908),(1,p 0xa4a42108)] [])
theorem t221758_ok : checkTreeNode 11 72 15 [1,5,10,0,8,4,7,2,0,3] [14] [] t221758 = true := by
  decide +kernel
def t210812 : CertTree := (.branch false t221770 [(2,t221771),(6,t221772)])
theorem t210812_ok : checkTreeNode 11 72 14 [1,6,0,12,5,4,0,2,8,3] [] [] t210812 = true := by
  dsimp only [t210812, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t221770_ok,t221771_ok,t221772_ok]
  decide +kernel
def t210811 : CertTree := (.branch false t221767 [(3,t221768),(6,t221769)])
theorem t210811_ok : checkTreeNode 11 72 14 [1,6,12,0,5,4,0,2,8,3] [] [] t210811 = true := by
  dsimp only [t210811, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t221767_ok,t221768_ok,t221769_ok]
  decide +kernel
def t210810 : CertTree := (.conflictDup 3 5 6 8)
theorem t210810_ok : checkTreeNode 11 72 14 [1,0,7,5,10,4,13,2,6,3] [] [] t210810 = true := by
  decide +kernel
def t210809 : CertTree := (.conflictDup 0 2 4 6)
theorem t210809_ok : checkTreeNode 11 72 14 [1,13,7,5,10,4,0,2,6,3] [] [] t210809 = true := by
  decide +kernel
def t210808 : CertTree := (.dual 30 [(1,p 0x54a39841ca1ce4162882),(2,p 0x2a41cc1ce5122082),(2,p 0xf1ce60e1882),(1,p 0x1ce70a1082)] [])
theorem t210808_ok : checkTreeNode 11 72 14 [1,0,7,5,10,4,0,2,6,3] [13] [] t210808 = true := by
  decide +kernel
def t210807 : CertTree := (.conflictDup 3 6 6 9)
theorem t210807_ok : checkTreeNode 11 72 14 [1,0,5,7,10,4,13,2,6,3] [] [] t210807 = true := by
  decide +kernel
def t210806 : CertTree := (.conflictDup 0 2 4 6)
theorem t210806_ok : checkTreeNode 11 72 14 [1,13,5,7,10,4,0,2,6,3] [] [] t210806 = true := by
  decide +kernel
def t210805 : CertTree := (.dual 30 [(1,p 0x54a39841ca1ce4162882),(2,p 0x2a41cc1ce5122082),(2,p 0xf1ce60e1882),(1,p 0x1ce70a1082)] [])
theorem t210805_ok : checkTreeNode 11 72 14 [1,0,5,7,10,4,0,2,6,3] [13] [] t210805 = true := by
  decide +kernel
def t210804 : CertTree := (.branch false t221764 [(2,t221765),(4,t221766)])
theorem t210804_ok : checkTreeNode 11 72 14 [1,5,0,8,0,4,11,2,7,3] [] [] t210804 = true := by
  dsimp only [t210804, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t221764_ok,t221765_ok,t221766_ok]
  decide +kernel
def t210803 : CertTree := (.conflictDup 4 6 6 8)
theorem t210803_ok : checkTreeNode 11 72 14 [1,5,0,8,11,4,13,2,7,3] [] [] t210803 = true := by
  decide +kernel
def t210802 : CertTree := (.conflictDup 0 3 3 5)
theorem t210802_ok : checkTreeNode 11 72 14 [1,5,13,8,11,4,0,2,7,3] [] [] t210802 = true := by
  decide +kernel
def t210801 : CertTree := (.dual 5 [(1,p 0x2641cc24318818c2)] [])
theorem t210801_ok : checkTreeNode 11 72 14 [1,5,0,8,11,4,0,2,7,3] [13] [] t210801 = true := by
  decide +kernel
def t210800 : CertTree := (.conflictDup 0 4 6 10)
theorem t210800_ok : checkTreeNode 11 72 14 [1,5,11,8,0,4,13,2,7,3] [] [] t210800 = true := by
  decide +kernel
def t210799 : CertTree := (.conflictDup 0 3 4 6)
theorem t210799_ok : checkTreeNode 11 72 14 [1,5,11,8,13,4,0,2,7,3] [] [] t210799 = true := by
  decide +kernel
def t210798 : CertTree := (.dual 10001 [(1429,p 0x1320e61a3148),(1428,p 0xf1ce61a2948)] [])
theorem t210798_ok : checkTreeNode 11 72 14 [1,5,11,8,0,4,0,2,7,3] [13] [] t210798 = true := by
  decide +kernel
def t210797 : CertTree := (.branch false t221761 [(2,t221762),(8,t221763)])
theorem t210797_ok : checkTreeNode 11 72 14 [1,5,0,10,8,4,7,2,0,3] [] [] t210797 = true := by
  dsimp only [t210797, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t221761_ok,t221762_ok,t221763_ok]
  decide +kernel
def t210796 : CertTree := (.branch false t221758 [(3,t221759),(8,t221760)])
theorem t210796_ok : checkTreeNode 11 72 14 [1,5,10,0,8,4,7,2,0,3] [] [] t210796 = true := by
  dsimp only [t210796, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t221758_ok,t221759_ok,t221760_ok]
  decide +kernel
def t210795 : CertTree := (.conflictDup 3 5 8 10)
theorem t210795_ok : checkTreeNode 11 72 14 [1,5,0,9,7,4,8,2,13,3] [] [] t210795 = true := by
  decide +kernel
def t210794 : CertTree := (.conflictDup 0 3 4 7)
theorem t210794_ok : checkTreeNode 11 72 14 [1,5,13,9,7,4,8,2,0,3] [] [] t210794 = true := by
  decide +kernel
def t210793 : CertTree := (.dual 30 [(1,p 0xa94940a49c524c34518828c2),(2,p 0x54a4a0524e2c418820c2),(2,p 0x2a52501c318818c2),(1,p 0x5252)] [])
theorem t210793_ok : checkTreeNode 11 72 14 [1,5,0,9,7,4,8,2,0,3] [13] [] t210793 = true := by
  decide +kernel
def t189553 : CertTree := (.conflictDup 3 6 8 10)
theorem t189553_ok : checkTreeNode 11 72 13 [1,7,10,6,5,4,0,2,12,3] [] [] t189553 = true := by
  decide +kernel
def t189552 : CertTree := (.conflictDup 0 3 5 8)
theorem t189552_ok : checkTreeNode 11 72 13 [1,7,10,6,5,4,12,2,0,3] [] [] t189552 = true := by
  decide +kernel
def t189551 : CertTree := (.dual 30 [(1,p 0x54a4a0a94730839439c8),(2,p 0x2a525054839839ca),(2,p 0x1529281e39cc),(1,p 0xa4a439ce)] [])
theorem t189551_ok : checkTreeNode 11 72 13 [1,7,10,6,5,4,0,2,0,3] [12] [] t189551 = true := by
  decide +kernel
def t189550 : CertTree := (.dual 5 [(1,p 0xd1c318818c2),(1,p 0x58e18c4)] [])
theorem t189550_ok : checkTreeNode 11 72 13 [1,6,0,0,5,4,12,2,8,3] [] [] t189550 = true := by
  decide +kernel
def t189549 : CertTree := (.advance 7 10 t210812)
theorem t189549_ok : checkTreeNode 11 72 13 [1,6,0,12,5,4,0,2,8,3] [] [] t189549 = true := by
  dsimp only [t189549, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t210812_ok]
  decide +kernel
def t189548 : CertTree := (.advance 7 10 t210811)
theorem t189548_ok : checkTreeNode 11 72 13 [1,6,12,0,5,4,0,2,8,3] [] [] t189548 = true := by
  dsimp only [t189548, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t210811_ok]
  decide +kernel
def t189547 : CertTree := (.dual 1 [(1,p 0x1ce71218c6)] [])
theorem t189547_ok : checkTreeNode 11 72 13 [1,6,0,0,5,4,0,2,8,3] [12] [] t189547 = true := by
  decide +kernel
def t189546 : CertTree := (.branch false t210808 [(1,t210809),(6,t210810)])
theorem t189546_ok : checkTreeNode 11 72 13 [1,0,7,5,10,4,0,2,6,3] [] [] t189546 = true := by
  dsimp only [t189546, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t210808_ok,t210809_ok,t210810_ok]
  decide +kernel
def t189545 : CertTree := (.conflictDup 2 4 6 8)
theorem t189545_ok : checkTreeNode 11 72 13 [1,6,9,5,0,4,12,2,8,3] [] [] t189545 = true := by
  decide +kernel
def t189544 : CertTree := (.conflictDup 0 3 4 6)
theorem t189544_ok : checkTreeNode 11 72 13 [1,6,9,5,12,4,0,2,8,3] [] [] t189544 = true := by
  decide +kernel
def t189543 : CertTree := (.dual 30 [(1,p 0xa9473111ca40c51852882942),(2,p 0x2a41cc3c62902946),(2,p 0xf1ce61a2948),(1,p 0x739c294a)] [])
theorem t189543_ok : checkTreeNode 11 72 13 [1,6,9,5,0,4,0,2,8,3] [12] [] t189543 = true := by
  decide +kernel
def t189542 : CertTree := (.branch false t210805 [(1,t210806),(6,t210807)])
theorem t189542_ok : checkTreeNode 11 72 13 [1,0,5,7,10,4,0,2,6,3] [] [] t189542 = true := by
  dsimp only [t189542, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t210805_ok,t210806_ok,t210807_ok]
  decide +kernel
def t189541 : CertTree := (.advance 6 8 t210804)
theorem t189541_ok : checkTreeNode 11 72 13 [1,5,0,8,0,4,11,2,7,3] [] [] t189541 = true := by
  dsimp only [t189541, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t210804_ok]
  decide +kernel
def t189540 : CertTree := (.branch false t210801 [(2,t210802),(6,t210803)])
theorem t189540_ok : checkTreeNode 11 72 13 [1,5,0,8,11,4,0,2,7,3] [] [] t189540 = true := by
  dsimp only [t189540, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t210801_ok,t210802_ok,t210803_ok]
  decide +kernel
def t189539 : CertTree := (.branch false t210798 [(4,t210799),(6,t210800)])
theorem t189539_ok : checkTreeNode 11 72 13 [1,5,11,8,0,4,0,2,7,3] [] [] t189539 = true := by
  dsimp only [t189539, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t210798_ok,t210799_ok,t210800_ok]
  decide +kernel
def t189538 : CertTree := (.advance 5 8 t210797)
theorem t189538_ok : checkTreeNode 11 72 13 [1,5,0,10,8,4,7,2,0,3] [] [] t189538 = true := by
  dsimp only [t189538, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t210797_ok]
  decide +kernel
def t189537 : CertTree := (.advance 5 8 t210796)
theorem t189537_ok : checkTreeNode 11 72 13 [1,5,10,0,8,4,7,2,0,3] [] [] t189537 = true := by
  dsimp only [t189537, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t210796_ok]
  decide +kernel
def t189536 : CertTree := (.conflictDup 4 6 7 9)
theorem t189536_ok : checkTreeNode 11 72 13 [1,5,0,8,10,4,7,2,12,3] [] [] t189536 = true := by
  decide +kernel
def t189535 : CertTree := (.conflictDup 0 3 3 5)
theorem t189535_ok : checkTreeNode 11 72 13 [1,5,12,8,10,4,7,2,0,3] [] [] t189535 = true := by
  decide +kernel
def t189534 : CertTree := (.dual 30 [(1,p 0xa94940a49c524c34518828c2),(2,p 0x54a4a0524e2c418820c2),(2,p 0x2a52501c318818c2),(1,p 0x5252)] [])
theorem t189534_ok : checkTreeNode 11 72 13 [1,5,0,8,10,4,7,2,0,3] [12] [] t189534 = true := by
  decide +kernel
def t189533 : CertTree := (.conflictDup 1 3 8 10)
theorem t189533_ok : checkTreeNode 11 72 13 [1,5,10,8,0,4,7,2,12,3] [] [] t189533 = true := by
  decide +kernel
def t189532 : CertTree := (.conflictDup 1 4 4 7)
theorem t189532_ok : checkTreeNode 11 72 13 [1,5,10,8,12,4,7,2,0,3] [] [] t189532 = true := by
  decide +kernel
def t189531 : CertTree := (.dual 30 [(1,p 0x2a525029271493111ca40c51852882942),(2,p 0x54a4a0524e3c62902946),(2,p 0x1529281a2948),(1,p 0xa4a4294a)] [])
theorem t189531_ok : checkTreeNode 11 72 13 [1,5,10,8,0,4,7,2,0,3] [12] [] t189531 = true := by
  decide +kernel
def t189530 : CertTree := (.branch false t210793 [(2,t210794),(8,t210795)])
theorem t189530_ok : checkTreeNode 11 72 13 [1,5,0,9,7,4,8,2,0,3] [] [] t189530 = true := by
  dsimp only [t189530, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t210793_ok,t210794_ok,t210795_ok]
  decide +kernel
def t189529 : CertTree := (.conflictDup 0 4 6 9)
theorem t189529_ok : checkTreeNode 11 72 13 [1,5,9,7,0,4,12,2,8,3] [] [] t189529 = true := by
  decide +kernel
def t189528 : CertTree := (.conflictDup 2 4 4 6)
theorem t189528_ok : checkTreeNode 11 72 13 [1,5,9,7,12,4,0,2,8,3] [] [] t189528 = true := by
  decide +kernel
def t189527 : CertTree := (.dual 10002 [(1667,p 0x2a41cc3462902946),(1666,p 0x294a)] [])
theorem t189527_ok : checkTreeNode 11 72 13 [1,5,9,7,0,4,0,2,8,3] [12] [] t189527 = true := by
  decide +kernel
def t159439 : CertTree := (.branch false t189551 [(6,t189552),(8,t189553)])
theorem t159439_ok : checkTreeNode 11 72 12 [1,7,10,6,5,4,0,2,0,3] [] [] t159439 = true := by
  dsimp only [t159439, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t189551_ok,t189552_ok,t189553_ok]
  decide +kernel
def t159438 : CertTree := (.conflictDup 0 3 8 10)
theorem t159438_ok : checkTreeNode 11 72 12 [1,7,6,10,5,4,0,2,11,3] [] [] t159438 = true := by
  decide +kernel
def t159437 : CertTree := (.conflictDup 1 3 6 8)
theorem t159437_ok : checkTreeNode 11 72 12 [1,7,6,10,5,4,11,2,0,3] [] [] t159437 = true := by
  decide +kernel
def t159436 : CertTree := (.dual 30 [(1,p 0x54a4a0a94730839439c8),(2,p 0x2a525054839839ca),(2,p 0x1529281e39cc),(1,p 0xa4a439ce)] [])
theorem t159436_ok : checkTreeNode 11 72 12 [1,7,6,10,5,4,0,2,0,3] [11] [] t159436 = true := by
  decide +kernel
def t159435 : CertTree := (.branch false t189547 [(2,t189548),(3,t189549),(6,t189550)])
theorem t159435_ok : checkTreeNode 11 72 12 [1,6,0,0,5,4,0,2,8,3] [] [] t159435 = true := by
  dsimp only [t159435, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t189547_ok,t189548_ok,t189549_ok,t189550_ok]
  decide +kernel
def t159434 : CertTree := (.advance 2 4 t189546)
theorem t159434_ok : checkTreeNode 11 72 12 [1,0,7,5,10,4,0,2,6,3] [] [] t159434 = true := by
  dsimp only [t159434, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t189546_ok]
  decide +kernel
def t159433 : CertTree := (.branch false t189543 [(4,t189544),(6,t189545)])
theorem t159433_ok : checkTreeNode 11 72 12 [1,6,9,5,0,4,0,2,8,3] [] [] t159433 = true := by
  dsimp only [t159433, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t189543_ok,t189544_ok,t189545_ok]
  decide +kernel
def t159432 : CertTree := (.advance 2 4 t189542)
theorem t159432_ok : checkTreeNode 11 72 12 [1,0,5,7,10,4,0,2,6,3] [] [] t159432 = true := by
  dsimp only [t159432, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t189542_ok]
  decide +kernel
def t159431 : CertTree := (.advance 7 10 t189541)
theorem t159431_ok : checkTreeNode 11 72 12 [1,5,0,8,0,4,11,2,7,3] [] [] t159431 = true := by
  dsimp only [t159431, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t189541_ok]
  decide +kernel
def t159430 : CertTree := (.advance 7 10 t189540)
theorem t159430_ok : checkTreeNode 11 72 12 [1,5,0,8,11,4,0,2,7,3] [] [] t159430 = true := by
  dsimp only [t159430, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t189540_ok]
  decide +kernel
def t159429 : CertTree := (.advance 7 10 t189539)
theorem t159429_ok : checkTreeNode 11 72 12 [1,5,11,8,0,4,0,2,7,3] [] [] t159429 = true := by
  dsimp only [t159429, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t189539_ok]
  decide +kernel
def t159428 : CertTree := (.dual 8 [(1,p 0x1320e61a314824318818c2),(1,p 0x111ce61a314824318818c2)] [])
theorem t159428_ok : checkTreeNode 11 72 12 [1,5,0,8,0,4,0,2,7,3] [11] [] t159428 = true := by
  decide +kernel
def t159427 : CertTree := (.advance 4 6 t189538)
theorem t159427_ok : checkTreeNode 11 72 12 [1,5,0,10,8,4,7,2,0,3] [] [] t159427 = true := by
  dsimp only [t159427, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t189538_ok]
  decide +kernel
def t159426 : CertTree := (.advance 4 6 t189537)
theorem t159426_ok : checkTreeNode 11 72 12 [1,5,10,0,8,4,7,2,0,3] [] [] t159426 = true := by
  dsimp only [t159426, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t189537_ok]
  decide +kernel
def t159425 : CertTree := (.branch false t189534 [(2,t189535),(8,t189536)])
theorem t159425_ok : checkTreeNode 11 72 12 [1,5,0,8,10,4,7,2,0,3] [] [] t159425 = true := by
  dsimp only [t159425, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t189534_ok,t189535_ok,t189536_ok]
  decide +kernel
def t159424 : CertTree := (.branch false t189531 [(4,t189532),(8,t189533)])
theorem t159424_ok : checkTreeNode 11 72 12 [1,5,10,8,0,4,7,2,0,3] [] [] t159424 = true := by
  dsimp only [t159424, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t189531_ok,t189532_ok,t189533_ok]
  decide +kernel
def t159423 : CertTree := (.advance 5 7 t189530)
theorem t159423_ok : checkTreeNode 11 72 12 [1,5,0,9,7,4,8,2,0,3] [] [] t159423 = true := by
  dsimp only [t159423, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t189530_ok]
  decide +kernel
def t159422 : CertTree := (.branch false t189527 [(4,t189528),(6,t189529)])
theorem t159422_ok : checkTreeNode 11 72 12 [1,5,9,7,0,4,0,2,8,3] [] [] t159422 = true := by
  dsimp only [t159422, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t189527_ok,t189528_ok,t189529_ok]
  decide +kernel
def t159421 : CertTree := (.conflictDup 5 8 8 10)
theorem t159421_ok : checkTreeNode 11 72 12 [1,5,0,7,9,4,8,2,11,3] [] [] t159421 = true := by
  decide +kernel
def t159420 : CertTree := (.conflictDup 1 4 4 8)
theorem t159420_ok : checkTreeNode 11 72 12 [1,5,11,7,9,4,8,2,0,3] [] [] t159420 = true := by
  decide +kernel
def t159419 : CertTree := (.dual 30 [(1,p 0xa94940a49c524c34518828c2),(2,p 0x54a4a0524e2c418820c2),(2,p 0x2a52501c318818c2),(1,p 0x5252)] [])
theorem t159419_ok : checkTreeNode 11 72 12 [1,5,0,7,9,4,8,2,0,3] [11] [] t159419 = true := by
  decide +kernel
def t123037 : CertTree := (.conflictDup 3 6 7 10)
theorem t123037_ok : checkTreeNode 11 72 11 [1,7,0,6,5,4,0,2,10,3] [] [] t123037 = true := by
  decide +kernel
def t123036 : CertTree := (.dual 10 [(1,p 0x15292814938a498524a34518828c2)] [])
theorem t123036_ok : checkTreeNode 11 72 11 [1,7,0,6,5,4,10,2,0,3] [] [] t123036 = true := by
  decide +kernel
def t123035 : CertTree := (.advance 3 5 t159439)
theorem t123035_ok : checkTreeNode 11 72 11 [1,7,10,6,5,4,0,2,0,3] [] [] t123035 = true := by
  dsimp only [t123035, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t159439_ok]
  decide +kernel
def t123034 : CertTree := (.dual 13 [(1,p 0x54a4a0a94730839439c834518828c2),(1,p 0x1529281e39cc1c318818c2)] [])
theorem t123034_ok : checkTreeNode 11 72 11 [1,7,0,6,5,4,0,2,0,3] [10] [] t123034 = true := by
  decide +kernel
def t123033 : CertTree := (.conflictDup 1 3 8 10)
theorem t123033_ok : checkTreeNode 11 72 11 [1,7,6,0,5,4,0,2,10,3] [] [] t123033 = true := by
  decide +kernel
def t123032 : CertTree := (.conflictDup 0 3 5 7)
theorem t123032_ok : checkTreeNode 11 72 11 [1,7,6,0,5,4,10,2,0,3] [] [] t123032 = true := by
  decide +kernel
def t123031 : CertTree := (.branch false t159436 [(6,t159437),(8,t159438)])
theorem t123031_ok : checkTreeNode 11 72 11 [1,7,6,10,5,4,0,2,0,3] [] [] t123031 = true := by
  dsimp only [t123031, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t159436_ok,t159437_ok,t159438_ok]
  decide +kernel
def t123030 : CertTree := (.dual 8 [(1,p 0x1529282241cc1ce51a2106),(1,p 0xa9494111ce61a2106)] [])
theorem t123030_ok : checkTreeNode 11 72 11 [1,7,6,0,5,4,0,2,0,3] [10] [] t123030 = true := by
  decide +kernel
def t123029 : CertTree := (.advance 8 10 t159435)
theorem t123029_ok : checkTreeNode 11 72 11 [1,6,0,0,5,4,0,2,8,3] [] [] t123029 = true := by
  dsimp only [t123029, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t159435_ok]
  decide +kernel
def t123028 : CertTree := (.conflictDup 3 5 8 10)
theorem t123028_ok : checkTreeNode 11 72 11 [1,6,0,8,5,4,0,2,10,3] [] [] t123028 = true := by
  decide +kernel
def t123027 : CertTree := (.dual 10 [(1,p 0x15292814938a498524a34518828c2)] [])
theorem t123027_ok : checkTreeNode 11 72 11 [1,6,0,8,5,4,10,2,0,3] [] [] t123027 = true := by
  decide +kernel
def t123026 : CertTree := (.conflictDup 0 3 3 6)
theorem t123026_ok : checkTreeNode 11 72 11 [1,6,10,8,5,4,0,2,0,3] [] [] t123026 = true := by
  decide +kernel
def t123025 : CertTree := (.dual 13 [(1,p 0x54a4a0a94730839439c834518828c2),(1,p 0x1529281e39cc1c318818c2)] [])
theorem t123025_ok : checkTreeNode 11 72 11 [1,6,0,8,5,4,0,2,0,3] [10] [] t123025 = true := by
  decide +kernel
def t123024 : CertTree := (.conflictDup 0 3 7 10)
theorem t123024_ok : checkTreeNode 11 72 11 [1,6,8,0,5,4,0,2,10,3] [] [] t123024 = true := by
  decide +kernel
def t123023 : CertTree := (.conflictDup 1 3 5 7)
theorem t123023_ok : checkTreeNode 11 72 11 [1,6,8,0,5,4,10,2,0,3] [] [] t123023 = true := by
  decide +kernel
def t123022 : CertTree := (.conflictDup 0 3 3 5)
theorem t123022_ok : checkTreeNode 11 72 11 [1,6,8,10,5,4,0,2,0,3] [] [] t123022 = true := by
  decide +kernel
def t123021 : CertTree := (.dual 8 [(1,p 0x1529282241cc1ce51a2106),(1,p 0xa9494111ce61a2106)] [])
theorem t123021_ok : checkTreeNode 11 72 11 [1,6,8,0,5,4,0,2,0,3] [10] [] t123021 = true := by
  decide +kernel
def t123020 : CertTree := (.conflictDup 2 4 6 8)
theorem t123020_ok : checkTreeNode 11 72 11 [1,0,7,5,0,4,10,2,6,3] [] [] t123020 = true := by
  decide +kernel
def t123019 : CertTree := (.advance 7 10 t159434)
theorem t123019_ok : checkTreeNode 11 72 11 [1,0,7,5,10,4,0,2,6,3] [] [] t123019 = true := by
  dsimp only [t123019, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t159434_ok]
  decide +kernel
def t123018 : CertTree := (.conflictDup 0 2 7 10)
theorem t123018_ok : checkTreeNode 11 72 11 [1,10,7,5,0,4,0,2,6,3] [] [] t123018 = true := by
  decide +kernel
def t123017 : CertTree := (.dual 30 [(1,p 0x1528e622394818a3162882),(2,p 0x1520e61e314814a3122082),(2,p 0x78e730d14a40e1882),(1,p 0x39ce14a50a1082)] [])
theorem t123017_ok : checkTreeNode 11 72 11 [1,0,7,5,0,4,0,2,6,3] [10] [] t123017 = true := by
  decide +kernel
def t123016 : CertTree := (.advance 8 10 t159433)
theorem t123016_ok : checkTreeNode 11 72 11 [1,6,9,5,0,4,0,2,8,3] [] [] t123016 = true := by
  dsimp only [t123016, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t159433_ok]
  decide +kernel
def t123015 : CertTree := (.conflictDup 2 4 6 8)
theorem t123015_ok : checkTreeNode 11 72 11 [1,0,5,7,0,4,10,2,6,3] [] [] t123015 = true := by
  decide +kernel
def t123014 : CertTree := (.advance 7 10 t159432)
theorem t123014_ok : checkTreeNode 11 72 11 [1,0,5,7,10,4,0,2,6,3] [] [] t123014 = true := by
  dsimp only [t123014, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t159432_ok]
  decide +kernel
def t123013 : CertTree := (.conflictDup 0 2 7 10)
theorem t123013_ok : checkTreeNode 11 72 11 [1,10,5,7,0,4,0,2,6,3] [] [] t123013 = true := by
  decide +kernel
def t123012 : CertTree := (.dual 30 [(1,p 0x1528e622394818a3162882),(2,p 0x1520e61e314814a3122082),(2,p 0x78e730d14a40e1882),(1,p 0x39ce14a50a1082)] [])
theorem t123012_ok : checkTreeNode 11 72 11 [1,0,5,7,0,4,0,2,6,3] [10] [] t123012 = true := by
  decide +kernel
def t123011 : CertTree := (.branch false t159428 [(2,t159429),(4,t159430),(6,t159431)])
theorem t123011_ok : checkTreeNode 11 72 11 [1,5,0,8,0,4,0,2,7,3] [] [] t123011 = true := by
  dsimp only [t123011, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t159428_ok,t159429_ok,t159430_ok,t159431_ok]
  decide +kernel
def t123010 : CertTree := (.conflictDup 5 8 8 10)
theorem t123010_ok : checkTreeNode 11 72 11 [1,5,0,0,8,4,7,2,10,3] [] [] t123010 = true := by
  decide +kernel
def t123009 : CertTree := (.advance 5 7 t159427)
theorem t123009_ok : checkTreeNode 11 72 11 [1,5,0,10,8,4,7,2,0,3] [] [] t123009 = true := by
  dsimp only [t123009, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t159427_ok]
  decide +kernel
def t123008 : CertTree := (.advance 5 7 t159426)
theorem t123008_ok : checkTreeNode 11 72 11 [1,5,10,0,8,4,7,2,0,3] [] [] t123008 = true := by
  dsimp only [t123008, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t159426_ok]
  decide +kernel
def t123007 : CertTree := (.dual 30 [(1,p 0x2a5250292714930f34518828c2),(2,p 0x15292814938d2c418820c2),(2,p 0xa94940b1c318818c2),(1,p 0xa4a42108)] [])
theorem t123007_ok : checkTreeNode 11 72 11 [1,5,0,0,8,4,7,2,0,3] [10] [] t123007 = true := by
  decide +kernel
def t123006 : CertTree := (.conflictDup 5 8 8 10)
theorem t123006_ok : checkTreeNode 11 72 11 [1,5,0,8,0,4,7,2,10,3] [] [] t123006 = true := by
  decide +kernel
def t123005 : CertTree := (.advance 5 7 t159425)
theorem t123005_ok : checkTreeNode 11 72 11 [1,5,0,8,10,4,7,2,0,3] [] [] t123005 = true := by
  dsimp only [t123005, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t159425_ok]
  decide +kernel
def t123004 : CertTree := (.advance 5 7 t159424)
theorem t123004_ok : checkTreeNode 11 72 11 [1,5,10,8,0,4,7,2,0,3] [] [] t123004 = true := by
  dsimp only [t123004, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t159424_ok]
  decide +kernel
def t123003 : CertTree := (.dual 30 [(1,p 0x54a4a0524e292622394834518828c2),(2,p 0x2a525029271e31482c418820c2),(2,p 0x1529281a29481c318818c2),(1,p 0xa4a4294a)] [])
theorem t123003_ok : checkTreeNode 11 72 11 [1,5,0,8,0,4,7,2,0,3] [10] [] t123003 = true := by
  decide +kernel
def t123002 : CertTree := (.advance 4 6 t159423)
theorem t123002_ok : checkTreeNode 11 72 11 [1,5,0,9,7,4,8,2,0,3] [] [] t123002 = true := by
  dsimp only [t123002, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t159423_ok]
  decide +kernel
def t123001 : CertTree := (.conflictDup 1 3 8 10)
theorem t123001_ok : checkTreeNode 11 72 11 [1,5,8,9,7,4,0,2,10,3] [] [] t123001 = true := by
  decide +kernel
def t123000 : CertTree := (.conflictDup 3 5 5 8)
theorem t123000_ok : checkTreeNode 11 72 11 [1,5,8,9,7,4,10,2,0,3] [] [] t123000 = true := by
  decide +kernel
def t122999 : CertTree := (.dual 30 [(1,p 0x54a4a0a94730839439c8),(2,p 0x2a525054839839ca),(2,p 0x1529281e39cc),(1,p 0xa4a439ce)] [])
theorem t122999_ok : checkTreeNode 11 72 11 [1,5,8,9,7,4,0,2,0,3] [10] [] t122999 = true := by
  decide +kernel
def t122998 : CertTree := (.advance 8 10 t159422)
theorem t122998_ok : checkTreeNode 11 72 11 [1,5,9,7,0,4,0,2,8,3] [] [] t122998 = true := by
  dsimp only [t122998, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t159422_ok]
  decide +kernel
def t122997 : CertTree := (.branch false t159419 [(2,t159420),(8,t159421)])
theorem t122997_ok : checkTreeNode 11 72 11 [1,5,0,7,9,4,8,2,0,3] [] [] t122997 = true := by
  dsimp only [t122997, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t159419_ok,t159420_ok,t159421_ok]
  decide +kernel
def t84427 : CertTree := (.branch false t123034 [(2,t123035),(6,t123036),(8,t123037)])
theorem t84427_ok : checkTreeNode 11 72 10 [1,7,0,6,5,4,0,2,0,3] [] [] t84427 = true := by
  dsimp only [t84427, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t123034_ok,t123035_ok,t123036_ok,t123037_ok]
  decide +kernel
def t84426 : CertTree := (.branch false t123030 [(3,t123031),(6,t123032),(8,t123033)])
theorem t84426_ok : checkTreeNode 11 72 10 [1,7,6,0,5,4,0,2,0,3] [] [] t84426 = true := by
  dsimp only [t84426, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t123030_ok,t123031_ok,t123032_ok,t123033_ok]
  decide +kernel
def t84425 : CertTree := (.advance 7 9 t123029)
theorem t84425_ok : checkTreeNode 11 72 10 [1,6,0,0,5,4,0,2,8,3] [] [] t84425 = true := by
  dsimp only [t84425, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t123029_ok]
  decide +kernel
def t84424 : CertTree := (.branch false t123025 [(2,t123026),(6,t123027),(8,t123028)])
theorem t84424_ok : checkTreeNode 11 72 10 [1,6,0,8,5,4,0,2,0,3] [] [] t84424 = true := by
  dsimp only [t84424, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t123025_ok,t123026_ok,t123027_ok,t123028_ok]
  decide +kernel
def t84423 : CertTree := (.branch false t123021 [(3,t123022),(6,t123023),(8,t123024)])
theorem t84423_ok : checkTreeNode 11 72 10 [1,6,8,0,5,4,0,2,0,3] [] [] t84423 = true := by
  dsimp only [t84423, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t123021_ok,t123022_ok,t123023_ok,t123024_ok]
  decide +kernel
def t84422 : CertTree := (.branch false t123017 [(1,t123018),(4,t123019),(6,t123020)])
theorem t84422_ok : checkTreeNode 11 72 10 [1,0,7,5,0,4,0,2,6,3] [] [] t84422 = true := by
  dsimp only [t84422, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t123017_ok,t123018_ok,t123019_ok,t123020_ok]
  decide +kernel
def t84421 : CertTree := (.conflictDup 3 5 7 9)
theorem t84421_ok : checkTreeNode 11 72 10 [1,7,0,5,6,4,0,2,9,3] [] [] t84421 = true := by
  decide +kernel
def t84420 : CertTree := (.conflictDup 3 5 6 8)
theorem t84420_ok : checkTreeNode 11 72 10 [1,7,0,5,6,4,9,2,0,3] [] [] t84420 = true := by
  decide +kernel
def t84419 : CertTree := (.dual 4 [(1,p 0x1529282241cc)] [])
theorem t84419_ok : checkTreeNode 11 72 10 [1,7,9,5,6,4,0,2,0,3] [] [] t84419 = true := by
  decide +kernel
def t84418 : CertTree := (.dual 4 [(1,p 0x1529282241cc24318818c2)] [])
theorem t84418_ok : checkTreeNode 11 72 10 [1,7,0,5,6,4,0,2,0,3] [9] [] t84418 = true := by
  decide +kernel
def t84417 : CertTree := (.conflictDup 6 8 8 10)
theorem t84417_ok : checkTreeNode 11 72 10 [1,6,0,5,0,4,9,2,8,3] [] [] t84417 = true := by
  decide +kernel
def t84416 : CertTree := (.conflictDup 4 6 7 10)
theorem t84416_ok : checkTreeNode 11 72 10 [1,6,0,5,9,4,0,2,8,3] [] [] t84416 = true := by
  decide +kernel
def t84415 : CertTree := (.advance 7 9 t123016)
theorem t84415_ok : checkTreeNode 11 72 10 [1,6,9,5,0,4,0,2,8,3] [] [] t84415 = true := by
  dsimp only [t84415, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t123016_ok]
  decide +kernel
def t84414 : CertTree := (.dual 4 [(1,p 0x1120e61a314824318818c2)] [])
theorem t84414_ok : checkTreeNode 11 72 10 [1,6,0,5,0,4,0,2,8,3] [9] [] t84414 = true := by
  decide +kernel
def t84413 : CertTree := (.conflictDup 5 7 8 10)
theorem t84413_ok : checkTreeNode 11 72 10 [1,6,0,5,0,4,8,2,9,3] [] [] t84413 = true := by
  decide +kernel
def t84412 : CertTree := (.conflictDup 3 5 5 8)
theorem t84412_ok : checkTreeNode 11 72 10 [1,6,0,5,9,4,8,2,0,3] [] [] t84412 = true := by
  decide +kernel
def t84411 : CertTree := (.conflictDup 2 4 5 8)
theorem t84411_ok : checkTreeNode 11 72 10 [1,6,9,5,0,4,8,2,0,3] [] [] t84411 = true := by
  decide +kernel
def t84410 : CertTree := (.dual 30 [(1,p 0x54a4a0524e292622394834518828c2),(2,p 0x2a525029271e31482c418820c2),(2,p 0x1529281a29481c318818c2),(1,p 0xa4a4294a)] [])
theorem t84410_ok : checkTreeNode 11 72 10 [1,6,0,5,0,4,8,2,0,3] [9] [] t84410 = true := by
  decide +kernel
def t84409 : CertTree := (.conflictDup 4 6 8 10)
theorem t84409_ok : checkTreeNode 11 72 10 [1,6,0,5,8,4,0,2,9,3] [] [] t84409 = true := by
  decide +kernel
def t84408 : CertTree := (.conflictDup 3 5 5 7)
theorem t84408_ok : checkTreeNode 11 72 10 [1,6,0,5,8,4,9,2,0,3] [] [] t84408 = true := by
  decide +kernel
def t84407 : CertTree := (.dual 4 [(1,p 0x1529282241cc)] [])
theorem t84407_ok : checkTreeNode 11 72 10 [1,6,9,5,8,4,0,2,0,3] [] [] t84407 = true := by
  decide +kernel
def t84406 : CertTree := (.dual 4 [(1,p 0x1529282241cc24318818c2)] [])
theorem t84406_ok : checkTreeNode 11 72 10 [1,6,0,5,8,4,0,2,0,3] [9] [] t84406 = true := by
  decide +kernel
def t84405 : CertTree := (.conflictDup 1 3 7 10)
theorem t84405_ok : checkTreeNode 11 72 10 [1,6,8,5,0,4,0,2,9,3] [] [] t84405 = true := by
  decide +kernel
def t84404 : CertTree := (.conflictDup 0 3 5 8)
theorem t84404_ok : checkTreeNode 11 72 10 [1,6,8,5,0,4,9,2,0,3] [] [] t84404 = true := by
  decide +kernel
def t84403 : CertTree := (.conflictDup 2 4 4 6)
theorem t84403_ok : checkTreeNode 11 72 10 [1,6,8,5,9,4,0,2,0,3] [] [] t84403 = true := by
  decide +kernel
def t84402 : CertTree := (.dual 30 [(1,p 0x54a4a0a9473111ca40c51852882942),(2,p 0x1529282a41cc3c62902946),(2,p 0xa94940f1ce61a2948),(1,p 0x14948739c294a)] [])
theorem t84402_ok : checkTreeNode 11 72 10 [1,6,8,5,0,4,0,2,0,3] [9] [] t84402 = true := by
  decide +kernel
def t84401 : CertTree := (.branch false t123012 [(1,t123013),(4,t123014),(6,t123015)])
theorem t84401_ok : checkTreeNode 11 72 10 [1,0,5,7,0,4,0,2,6,3] [] [] t84401 = true := by
  dsimp only [t84401, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t123012_ok,t123013_ok,t123014_ok,t123015_ok]
  decide +kernel
def t84400 : CertTree := (.conflictDup 1 3 8 10)
theorem t84400_ok : checkTreeNode 11 72 10 [1,7,5,0,6,4,0,2,9,3] [] [] t84400 = true := by
  decide +kernel
def t84399 : CertTree := (.conflictDup 0 3 5 7)
theorem t84399_ok : checkTreeNode 11 72 10 [1,7,5,0,6,4,9,2,0,3] [] [] t84399 = true := by
  decide +kernel
def t84398 : CertTree := (.dual 4 [(1,p 0x1529282241cc)] [])
theorem t84398_ok : checkTreeNode 11 72 10 [1,7,5,9,6,4,0,2,0,3] [] [] t84398 = true := by
  decide +kernel
def t84397 : CertTree := (.dual 10001 [(1667,p 0x1529282241cc1ce51a2906),(833,p 0xa94940839c2908)] [])
theorem t84397_ok : checkTreeNode 11 72 10 [1,7,5,0,6,4,0,2,0,3] [9] [] t84397 = true := by
  decide +kernel
def t84396 : CertTree := (.conflictDup 0 3 8 10)
theorem t84396_ok : checkTreeNode 11 72 10 [1,6,5,8,0,4,0,2,9,3] [] [] t84396 = true := by
  decide +kernel
def t84395 : CertTree := (.conflictDup 1 3 6 8)
theorem t84395_ok : checkTreeNode 11 72 10 [1,6,5,8,0,4,9,2,0,3] [] [] t84395 = true := by
  decide +kernel
def t84394 : CertTree := (.conflictDup 2 4 4 6)
theorem t84394_ok : checkTreeNode 11 72 10 [1,6,5,8,9,4,0,2,0,3] [] [] t84394 = true := by
  decide +kernel
def t84393 : CertTree := (.dual 30 [(1,p 0x54a4a0a9473111ca40c51852882942),(2,p 0x1529282a41cc3c62902946),(2,p 0xa94940f1ce61a2948),(1,p 0x14948739c294a)] [])
theorem t84393_ok : checkTreeNode 11 72 10 [1,6,5,8,0,4,0,2,0,3] [9] [] t84393 = true := by
  decide +kernel
def t84392 : CertTree := (.advance 8 10 t123011)
theorem t84392_ok : checkTreeNode 11 72 10 [1,5,0,8,0,4,0,2,7,3] [] [] t84392 = true := by
  dsimp only [t84392, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t123011_ok]
  decide +kernel
def t84391 : CertTree := (.branch false t123007 [(2,t123008),(3,t123009),(8,t123010)])
theorem t84391_ok : checkTreeNode 11 72 10 [1,5,0,0,8,4,7,2,0,3] [] [] t84391 = true := by
  dsimp only [t84391, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t123007_ok,t123008_ok,t123009_ok,t123010_ok]
  decide +kernel
def t84390 : CertTree := (.branch false t123003 [(2,t123004),(4,t123005),(8,t123006)])
theorem t84390_ok : checkTreeNode 11 72 10 [1,5,0,8,0,4,7,2,0,3] [] [] t84390 = true := by
  dsimp only [t84390, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t123003_ok,t123004_ok,t123005_ok,t123006_ok]
  decide +kernel
def t84389 : CertTree := (.conflictDup 5 7 8 10)
theorem t84389_ok : checkTreeNode 11 72 10 [1,5,0,0,7,4,8,2,9,3] [] [] t84389 = true := by
  decide +kernel
def t84388 : CertTree := (.advance 6 8 t123002)
theorem t84388_ok : checkTreeNode 11 72 10 [1,5,0,9,7,4,8,2,0,3] [] [] t84388 = true := by
  dsimp only [t84388, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t123002_ok]
  decide +kernel
def t84387 : CertTree := (.conflictDup 1 3 5 8)
theorem t84387_ok : checkTreeNode 11 72 10 [1,5,9,0,7,4,8,2,0,3] [] [] t84387 = true := by
  decide +kernel
def t84386 : CertTree := (.dual 30 [(1,p 0x2a5250292714930f34518828c2),(2,p 0x15292814938d2c418820c2),(2,p 0xa94940b1c318818c2),(1,p 0xa4a42108)] [])
theorem t84386_ok : checkTreeNode 11 72 10 [1,5,0,0,7,4,8,2,0,3] [9] [] t84386 = true := by
  decide +kernel
def t84385 : CertTree := (.conflictDup 4 6 7 9)
theorem t84385_ok : checkTreeNode 11 72 10 [1,5,0,8,7,4,0,2,9,3] [] [] t84385 = true := by
  decide +kernel
def t84384 : CertTree := (.conflictDup 4 6 6 8)
theorem t84384_ok : checkTreeNode 11 72 10 [1,5,0,8,7,4,9,2,0,3] [] [] t84384 = true := by
  decide +kernel
def t84383 : CertTree := (.conflictDup 0 3 3 5)
theorem t84383_ok : checkTreeNode 11 72 10 [1,5,9,8,7,4,0,2,0,3] [] [] t84383 = true := by
  decide +kernel
def t84382 : CertTree := (.dual 4 [(1,p 0x1529282241cc24318818c2)] [])
theorem t84382_ok : checkTreeNode 11 72 10 [1,5,0,8,7,4,0,2,0,3] [9] [] t84382 = true := by
  decide +kernel
def t84381 : CertTree := (.conflictDup 0 3 7 10)
theorem t84381_ok : checkTreeNode 11 72 10 [1,5,8,0,7,4,0,2,9,3] [] [] t84381 = true := by
  decide +kernel
def t84380 : CertTree := (.conflictDup 4 6 6 8)
theorem t84380_ok : checkTreeNode 11 72 10 [1,5,8,0,7,4,9,2,0,3] [] [] t84380 = true := by
  decide +kernel
def t84379 : CertTree := (.branch false t122999 [(6,t123000),(8,t123001)])
theorem t84379_ok : checkTreeNode 11 72 10 [1,5,8,9,7,4,0,2,0,3] [] [] t84379 = true := by
  dsimp only [t84379, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t122999_ok,t123000_ok,t123001_ok]
  decide +kernel
def t84378 : CertTree := (.dual 10001 [(1667,p 0x1529282241cc1ce51a2906),(833,p 0xa94940839c2908)] [])
theorem t84378_ok : checkTreeNode 11 72 10 [1,5,8,0,7,4,0,2,0,3] [9] [] t84378 = true := by
  decide +kernel
def t84377 : CertTree := (.conflictDup 6 8 8 10)
theorem t84377_ok : checkTreeNode 11 72 10 [1,5,0,7,0,4,9,2,8,3] [] [] t84377 = true := by
  decide +kernel
def t84376 : CertTree := (.conflictDup 4 6 7 10)
theorem t84376_ok : checkTreeNode 11 72 10 [1,5,0,7,9,4,0,2,8,3] [] [] t84376 = true := by
  decide +kernel
def t84375 : CertTree := (.advance 7 9 t122998)
theorem t84375_ok : checkTreeNode 11 72 10 [1,5,9,7,0,4,0,2,8,3] [] [] t84375 = true := by
  dsimp only [t84375, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t122998_ok]
  decide +kernel
def t84374 : CertTree := (.dual 4 [(1,p 0x1120e61a314824318818c2)] [])
theorem t84374_ok : checkTreeNode 11 72 10 [1,5,0,7,0,4,0,2,8,3] [9] [] t84374 = true := by
  decide +kernel
def t84373 : CertTree := (.conflictDup 5 7 8 10)
theorem t84373_ok : checkTreeNode 11 72 10 [1,5,0,7,0,4,8,2,9,3] [] [] t84373 = true := by
  decide +kernel
def t84372 : CertTree := (.advance 6 8 t122997)
theorem t84372_ok : checkTreeNode 11 72 10 [1,5,0,7,9,4,8,2,0,3] [] [] t84372 = true := by
  dsimp only [t84372, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t122997_ok]
  decide +kernel
def t84371 : CertTree := (.conflictDup 1 3 5 8)
theorem t84371_ok : checkTreeNode 11 72 10 [1,5,9,7,0,4,8,2,0,3] [] [] t84371 = true := by
  decide +kernel
def t84370 : CertTree := (.dual 30 [(1,p 0x54a4a0524e292622394834518828c2),(2,p 0x2a525029271e31482c418820c2),(2,p 0x1529281a29481c318818c2),(1,p 0xa4a4294a)] [])
theorem t84370_ok : checkTreeNode 11 72 10 [1,5,0,7,0,4,8,2,0,3] [9] [] t84370 = true := by
  decide +kernel
def t84369 : CertTree := (.conflictDup 4 6 8 10)
theorem t84369_ok : checkTreeNode 11 72 10 [1,5,0,7,8,4,0,2,9,3] [] [] t84369 = true := by
  decide +kernel
def t84368 : CertTree := (.conflictDup 3 5 5 8)
theorem t84368_ok : checkTreeNode 11 72 10 [1,5,0,7,8,4,9,2,0,3] [] [] t84368 = true := by
  decide +kernel
def t84367 : CertTree := (.conflictDup 0 3 3 5)
theorem t84367_ok : checkTreeNode 11 72 10 [1,5,9,7,8,4,0,2,0,3] [] [] t84367 = true := by
  decide +kernel
def t84366 : CertTree := (.dual 4 [(1,p 0x1529282241cc24318818c2)] [])
theorem t84366_ok : checkTreeNode 11 72 10 [1,5,0,7,8,4,0,2,0,3] [9] [] t84366 = true := by
  decide +kernel
def t84365 : CertTree := (.conflictDup 0 3 7 10)
theorem t84365_ok : checkTreeNode 11 72 10 [1,5,8,7,0,4,0,2,9,3] [] [] t84365 = true := by
  decide +kernel
def t84364 : CertTree := (.conflictDup 2 4 5 8)
theorem t84364_ok : checkTreeNode 11 72 10 [1,5,8,7,0,4,9,2,0,3] [] [] t84364 = true := by
  decide +kernel
def t84363 : CertTree := (.conflictDup 1 3 4 6)
theorem t84363_ok : checkTreeNode 11 72 10 [1,5,8,7,9,4,0,2,0,3] [] [] t84363 = true := by
  decide +kernel
def t84362 : CertTree := (.dual 30 [(1,p 0x54a4a0a9473111ca40c51852882942),(2,p 0x1529282a41cc3c62902946),(2,p 0xa94940f1ce61a2948),(1,p 0x14948739c294a)] [])
theorem t84362_ok : checkTreeNode 11 72 10 [1,5,8,7,0,4,0,2,0,3] [9] [] t84362 = true := by
  decide +kernel
def t84361 : CertTree := (.conflictDup 1 3 8 10)
theorem t84361_ok : checkTreeNode 11 72 10 [1,5,7,8,0,4,0,2,9,3] [] [] t84361 = true := by
  decide +kernel
def t84360 : CertTree := (.conflictDup 2 4 5 8)
theorem t84360_ok : checkTreeNode 11 72 10 [1,5,7,8,0,4,9,2,0,3] [] [] t84360 = true := by
  decide +kernel
def t84359 : CertTree := (.conflictDup 0 3 4 6)
theorem t84359_ok : checkTreeNode 11 72 10 [1,5,7,8,9,4,0,2,0,3] [] [] t84359 = true := by
  decide +kernel
def t84358 : CertTree := (.dual 30 [(1,p 0x54a4a0a9473111ca40c51852882942),(2,p 0x1529282a41cc3c62902946),(2,p 0xa94940f1ce61a2948),(1,p 0x14948739c294a)] [])
theorem t84358_ok : checkTreeNode 11 72 10 [1,5,7,8,0,4,0,2,0,3] [9] [] t84358 = true := by
  decide +kernel
def t50407 : CertTree := (.conflictDup 3 5 8 10)
theorem t50407_ok : checkTreeNode 11 72 9 [1,0,7,6,5,4,0,2,8,3] [] [] t50407 = true := by
  decide +kernel
def t50406 : CertTree := (.dual 30 [(1,p 0x54a4a0524e2926162882),(2,p 0x2a52502927122082),(2,p 0x1529280e1882),(1,p 0x29290a1082)] [])
theorem t50406_ok : checkTreeNode 11 72 9 [1,0,7,6,5,4,8,2,0,3] [] [] t50406 = true := by
  decide +kernel
def t50405 : CertTree := (.conflictDup 0 2 4 6)
theorem t50405_ok : checkTreeNode 11 72 9 [1,8,7,6,5,4,0,2,0,3] [] [] t50405 = true := by
  decide +kernel
def t50404 : CertTree := (.dual 30 [(1,p 0x2a525054a39841ca1ce4162882),(2,p 0x1529282a41cc1ce5122082),(2,p 0xa94940f1ce60e1882),(1,p 0x52521ce70a1082)] [])
theorem t50404_ok : checkTreeNode 11 72 9 [1,0,7,6,5,4,0,2,0,3] [8] [] t50404 = true := by
  decide +kernel
def t50403 : CertTree := (.advance 4 6 t84427)
theorem t50403_ok : checkTreeNode 11 72 9 [1,7,0,6,5,4,0,2,0,3] [] [] t50403 = true := by
  dsimp only [t50403, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t84427_ok]
  decide +kernel
def t50402 : CertTree := (.conflictDup 2 4 7 10)
theorem t50402_ok : checkTreeNode 11 72 9 [1,0,6,7,5,4,0,2,8,3] [] [] t50402 = true := by
  decide +kernel
def t50401 : CertTree := (.conflictDup 3 5 5 7)
theorem t50401_ok : checkTreeNode 11 72 9 [1,0,6,7,5,4,8,2,0,3] [] [] t50401 = true := by
  decide +kernel
def t50400 : CertTree := (.conflictDup 0 2 4 6)
theorem t50400_ok : checkTreeNode 11 72 9 [1,8,6,7,5,4,0,2,0,3] [] [] t50400 = true := by
  decide +kernel
def t50399 : CertTree := (.dual 30 [(1,p 0x2a525054a39841ca1ce4162882),(2,p 0x1529282a41cc1ce5122082),(2,p 0xa94940f1ce60e1882),(1,p 0x52521ce70a1082)] [])
theorem t50399_ok : checkTreeNode 11 72 9 [1,0,6,7,5,4,0,2,0,3] [8] [] t50399 = true := by
  decide +kernel
def t50398 : CertTree := (.advance 4 6 t84426)
theorem t50398_ok : checkTreeNode 11 72 9 [1,7,6,0,5,4,0,2,0,3] [] [] t50398 = true := by
  dsimp only [t50398, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t84426_ok]
  decide +kernel
def t50397 : CertTree := (.advance 4 6 t84425)
theorem t50397_ok : checkTreeNode 11 72 9 [1,6,0,0,5,4,0,2,8,3] [] [] t50397 = true := by
  dsimp only [t50397, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t84425_ok]
  decide +kernel
def t50396 : CertTree := (.dual 4 [(1,p 0xa94940d24318818c2)] [])
theorem t50396_ok : checkTreeNode 11 72 9 [1,6,0,0,5,4,8,2,0,3] [] [] t50396 = true := by
  decide +kernel
def t50395 : CertTree := (.advance 4 6 t84424)
theorem t50395_ok : checkTreeNode 11 72 9 [1,6,0,8,5,4,0,2,0,3] [] [] t50395 = true := by
  dsimp only [t50395, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t84424_ok]
  decide +kernel
def t50394 : CertTree := (.advance 4 6 t84423)
theorem t50394_ok : checkTreeNode 11 72 9 [1,6,8,0,5,4,0,2,0,3] [] [] t50394 = true := by
  dsimp only [t50394, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t84423_ok]
  decide +kernel
def t50393 : CertTree := (.dual 10002 [(656,p 0xa94941528e610728f34518828c2),(164,p 0x54a4a0990730d1c318818c2),(983,p 0x15292810738b1c318818c2)] [])
theorem t50393_ok : checkTreeNode 11 72 9 [1,6,0,0,5,4,0,2,0,3] [8] [] t50393 = true := by
  decide +kernel
def t50392 : CertTree := (.advance 8 10 t84422)
theorem t50392_ok : checkTreeNode 11 72 9 [1,0,7,5,0,4,0,2,6,3] [] [] t50392 = true := by
  dsimp only [t50392, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t84422_ok]
  decide +kernel
def t50391 : CertTree := (.conflictDup 3 5 8 10)
theorem t50391_ok : checkTreeNode 11 72 9 [1,0,7,5,6,4,0,2,8,3] [] [] t50391 = true := by
  decide +kernel
def t50390 : CertTree := (.conflictDup 4 6 6 8)
theorem t50390_ok : checkTreeNode 11 72 9 [1,0,7,5,6,4,8,2,0,3] [] [] t50390 = true := by
  decide +kernel
def t50389 : CertTree := (.conflictDup 1 3 3 6)
theorem t50389_ok : checkTreeNode 11 72 9 [1,8,7,5,6,4,0,2,0,3] [] [] t50389 = true := by
  decide +kernel
def t50388 : CertTree := (.dual 30 [(1,p 0x2a525054a39841ca1ce4162882),(2,p 0x1529282a41cc1ce5122082),(2,p 0xa94940f1ce60e1882),(1,p 0x52521ce70a1082)] [])
theorem t50388_ok : checkTreeNode 11 72 9 [1,0,7,5,6,4,0,2,0,3] [8] [] t50388 = true := by
  decide +kernel
def t50387 : CertTree := (.branch false t84418 [(2,t84419),(6,t84420),(8,t84421)])
theorem t50387_ok : checkTreeNode 11 72 9 [1,7,0,5,6,4,0,2,0,3] [] [] t50387 = true := by
  dsimp only [t50387, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t84418_ok,t84419_ok,t84420_ok,t84421_ok]
  decide +kernel
def t50386 : CertTree := (.conflictDup 6 8 8 10)
theorem t50386_ok : checkTreeNode 11 72 9 [1,0,6,5,0,4,8,2,7,3] [] [] t50386 = true := by
  decide +kernel
def t50385 : CertTree := (.conflictDup 4 6 7 10)
theorem t50385_ok : checkTreeNode 11 72 9 [1,0,6,5,8,4,0,2,7,3] [] [] t50385 = true := by
  decide +kernel
def t50384 : CertTree := (.conflictDup 0 2 7 9)
theorem t50384_ok : checkTreeNode 11 72 9 [1,8,6,5,0,4,0,2,7,3] [] [] t50384 = true := by
  decide +kernel
def t50383 : CertTree := (.dual 30 [(1,p 0x1528e622394818a3162882),(2,p 0x1520e61e314814a3122082),(2,p 0x78e730d14a40e1882),(1,p 0x39ce14a50a1082)] [])
theorem t50383_ok : checkTreeNode 11 72 9 [1,0,6,5,0,4,0,2,7,3] [8] [] t50383 = true := by
  decide +kernel
def t50382 : CertTree := (.branch false t84414 [(2,t84415),(4,t84416),(6,t84417)])
theorem t50382_ok : checkTreeNode 11 72 9 [1,6,0,5,0,4,0,2,8,3] [] [] t50382 = true := by
  dsimp only [t50382, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t84414_ok,t84415_ok,t84416_ok,t84417_ok]
  decide +kernel
def t50381 : CertTree := (.branch false t84410 [(2,t84411),(4,t84412),(8,t84413)])
theorem t50381_ok : checkTreeNode 11 72 9 [1,6,0,5,0,4,8,2,0,3] [] [] t50381 = true := by
  dsimp only [t50381, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t84410_ok,t84411_ok,t84412_ok,t84413_ok]
  decide +kernel
def t50380 : CertTree := (.branch false t84406 [(2,t84407),(6,t84408),(8,t84409)])
theorem t50380_ok : checkTreeNode 11 72 9 [1,6,0,5,8,4,0,2,0,3] [] [] t50380 = true := by
  dsimp only [t50380, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t84406_ok,t84407_ok,t84408_ok,t84409_ok]
  decide +kernel
def t50379 : CertTree := (.branch false t84402 [(4,t84403),(6,t84404),(8,t84405)])
theorem t50379_ok : checkTreeNode 11 72 9 [1,6,8,5,0,4,0,2,0,3] [] [] t50379 = true := by
  dsimp only [t50379, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t84402_ok,t84403_ok,t84404_ok,t84405_ok]
  decide +kernel
def t50378 : CertTree := (.dual 10 [(1,p 0xa94941320e61e314824418820c2),(1,p 0xa94941120e61a314824318818c2)] [])
theorem t50378_ok : checkTreeNode 11 72 9 [1,6,0,5,0,4,0,2,0,3] [8] [] t50378 = true := by
  decide +kernel
def t50377 : CertTree := (.advance 8 10 t84401)
theorem t50377_ok : checkTreeNode 11 72 9 [1,0,5,7,0,4,0,2,6,3] [] [] t50377 = true := by
  dsimp only [t50377, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t84401_ok]
  decide +kernel
def t50376 : CertTree := (.conflictDup 3 5 7 10)
theorem t50376_ok : checkTreeNode 11 72 9 [1,0,5,7,6,4,0,2,8,3] [] [] t50376 = true := by
  decide +kernel
def t50375 : CertTree := (.conflictDup 4 6 6 8)
theorem t50375_ok : checkTreeNode 11 72 9 [1,0,5,7,6,4,8,2,0,3] [] [] t50375 = true := by
  decide +kernel
def t50374 : CertTree := (.conflictDup 1 3 3 5)
theorem t50374_ok : checkTreeNode 11 72 9 [1,8,5,7,6,4,0,2,0,3] [] [] t50374 = true := by
  decide +kernel
def t50373 : CertTree := (.dual 30 [(1,p 0x2a525054a39841ca1ce4162882),(2,p 0x1529282a41cc1ce5122082),(2,p 0xa94940f1ce60e1882),(1,p 0x52521ce70a1082)] [])
theorem t50373_ok : checkTreeNode 11 72 9 [1,0,5,7,6,4,0,2,0,3] [8] [] t50373 = true := by
  decide +kernel
def t50372 : CertTree := (.branch false t84397 [(3,t84398),(6,t84399),(8,t84400)])
theorem t50372_ok : checkTreeNode 11 72 9 [1,7,5,0,6,4,0,2,0,3] [] [] t50372 = true := by
  dsimp only [t50372, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t84397_ok,t84398_ok,t84399_ok,t84400_ok]
  decide +kernel
def t50371 : CertTree := (.conflictDup 6 8 8 10)
theorem t50371_ok : checkTreeNode 11 72 9 [1,0,5,6,0,4,8,2,7,3] [] [] t50371 = true := by
  decide +kernel
def t50370 : CertTree := (.conflictDup 4 6 7 10)
theorem t50370_ok : checkTreeNode 11 72 9 [1,0,5,6,8,4,0,2,7,3] [] [] t50370 = true := by
  decide +kernel
def t50369 : CertTree := (.conflictDup 0 2 7 9)
theorem t50369_ok : checkTreeNode 11 72 9 [1,8,5,6,0,4,0,2,7,3] [] [] t50369 = true := by
  decide +kernel
def t50368 : CertTree := (.dual 30 [(1,p 0x1528e622394818a3162882),(2,p 0x1520e61e314814a3122082),(2,p 0x78e730d14a40e1882),(1,p 0x39ce14a50a1082)] [])
theorem t50368_ok : checkTreeNode 11 72 9 [1,0,5,6,0,4,0,2,7,3] [8] [] t50368 = true := by
  decide +kernel
def t50367 : CertTree := (.conflictDup 1 3 8 10)
theorem t50367_ok : checkTreeNode 11 72 9 [1,6,5,0,0,4,0,2,8,3] [] [] t50367 = true := by
  decide +kernel
def t50366 : CertTree := (.conflictDup 0 3 5 7)
theorem t50366_ok : checkTreeNode 11 72 9 [1,6,5,0,0,4,8,2,0,3] [] [] t50366 = true := by
  decide +kernel
def t50365 : CertTree := (.conflictDup 0 3 4 6)
theorem t50365_ok : checkTreeNode 11 72 9 [1,6,5,0,8,4,0,2,0,3] [] [] t50365 = true := by
  decide +kernel
def t50364 : CertTree := (.branch false t84393 [(4,t84394),(6,t84395),(8,t84396)])
theorem t50364_ok : checkTreeNode 11 72 9 [1,6,5,8,0,4,0,2,0,3] [] [] t50364 = true := by
  dsimp only [t50364, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t84393_ok,t84394_ok,t84395_ok,t84396_ok]
  decide +kernel
def t50363 : CertTree := (.dual 30 [(1,p 0xa94941528e62278c41852082902),(2,p 0xa94941520e61e68a41842082102),(2,p 0xa94940f1ce61a2908),(1,p 0x52521ce7162108)] [])
theorem t50363_ok : checkTreeNode 11 72 9 [1,6,5,0,0,4,0,2,0,3] [8] [] t50363 = true := by
  decide +kernel
def t50362 : CertTree := (.conflictDup 6 8 8 10)
theorem t50362_ok : checkTreeNode 11 72 9 [1,5,0,0,0,4,8,2,7,3] [] [] t50362 = true := by
  decide +kernel
def t50361 : CertTree := (.conflictDup 4 6 7 10)
theorem t50361_ok : checkTreeNode 11 72 9 [1,5,0,0,8,4,0,2,7,3] [] [] t50361 = true := by
  decide +kernel
def t50360 : CertTree := (.advance 7 9 t84392)
theorem t50360_ok : checkTreeNode 11 72 9 [1,5,0,8,0,4,0,2,7,3] [] [] t50360 = true := by
  dsimp only [t50360, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t84392_ok]
  decide +kernel
def t50359 : CertTree := (.dual 1 [(1,p 0x1ce7162108)] [])
theorem t50359_ok : checkTreeNode 11 72 9 [1,5,8,0,0,4,0,2,7,3] [] [] t50359 = true := by
  decide +kernel
def t50358 : CertTree := (.dual 10002 [(286,p 0x2a51cc3cd24418820c2),(1143,p 0x1e39cc34b1c318818c2),(1142,p 0x1e39cc3491c318818c2),(1429,p 0x3c739869218c6)] [])
theorem t50358_ok : checkTreeNode 11 72 9 [1,5,0,0,0,4,0,2,7,3] [8] [] t50358 = true := by
  decide +kernel
def t50357 : CertTree := (.conflictDup 5 7 8 10)
theorem t50357_ok : checkTreeNode 11 72 9 [1,5,0,0,0,4,7,2,8,3] [] [] t50357 = true := by
  decide +kernel
def t50356 : CertTree := (.advance 6 8 t84391)
theorem t50356_ok : checkTreeNode 11 72 9 [1,5,0,0,8,4,7,2,0,3] [] [] t50356 = true := by
  dsimp only [t50356, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t84391_ok]
  decide +kernel
def t50355 : CertTree := (.advance 6 8 t84390)
theorem t50355_ok : checkTreeNode 11 72 9 [1,5,0,8,0,4,7,2,0,3] [] [] t50355 = true := by
  dsimp only [t50355, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t84390_ok]
  decide +kernel
def t50354 : CertTree := (.conflictDup 1 3 5 8)
theorem t50354_ok : checkTreeNode 11 72 9 [1,5,8,0,0,4,7,2,0,3] [] [] t50354 = true := by
  decide +kernel
def t50353 : CertTree := (.dual 30 [(1,p 0xa94940a49c524c44f34518828c2),(2,p 0x54a4a0524e3cd2c418820c2),(2,p 0x2a525034b1c318818c2),(1,p 0x2929162108)] [])
theorem t50353_ok : checkTreeNode 11 72 9 [1,5,0,0,0,4,7,2,0,3] [8] [] t50353 = true := by
  decide +kernel
def t50352 : CertTree := (.conflictDup 4 6 8 10)
theorem t50352_ok : checkTreeNode 11 72 9 [1,5,0,0,7,4,0,2,8,3] [] [] t50352 = true := by
  decide +kernel
def t50351 : CertTree := (.branch false t84386 [(2,t84387),(3,t84388),(8,t84389)])
theorem t50351_ok : checkTreeNode 11 72 9 [1,5,0,0,7,4,8,2,0,3] [] [] t50351 = true := by
  dsimp only [t50351, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t84386_ok,t84387_ok,t84388_ok,t84389_ok]
  decide +kernel
def t50350 : CertTree := (.branch false t84382 [(2,t84383),(6,t84384),(8,t84385)])
theorem t50350_ok : checkTreeNode 11 72 9 [1,5,0,8,7,4,0,2,0,3] [] [] t50350 = true := by
  dsimp only [t50350, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t84382_ok,t84383_ok,t84384_ok,t84385_ok]
  decide +kernel
def t50349 : CertTree := (.branch false t84378 [(3,t84379),(6,t84380),(8,t84381)])
theorem t50349_ok : checkTreeNode 11 72 9 [1,5,8,0,7,4,0,2,0,3] [] [] t50349 = true := by
  dsimp only [t50349, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t84378_ok,t84379_ok,t84380_ok,t84381_ok]
  decide +kernel
def t50348 : CertTree := (.dual 10002 [(656,p 0xa94941528e610728f34518828c2),(164,p 0x54a4a0990730d1c318818c2),(983,p 0x15292810738b1c318818c2)] [])
theorem t50348_ok : checkTreeNode 11 72 9 [1,5,0,0,7,4,0,2,0,3] [8] [] t50348 = true := by
  decide +kernel
def t50347 : CertTree := (.branch false t84374 [(2,t84375),(4,t84376),(6,t84377)])
theorem t50347_ok : checkTreeNode 11 72 9 [1,5,0,7,0,4,0,2,8,3] [] [] t50347 = true := by
  dsimp only [t50347, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t84374_ok,t84375_ok,t84376_ok,t84377_ok]
  decide +kernel
def t50346 : CertTree := (.branch false t84370 [(2,t84371),(4,t84372),(8,t84373)])
theorem t50346_ok : checkTreeNode 11 72 9 [1,5,0,7,0,4,8,2,0,3] [] [] t50346 = true := by
  dsimp only [t50346, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t84370_ok,t84371_ok,t84372_ok,t84373_ok]
  decide +kernel
def t50345 : CertTree := (.branch false t84366 [(2,t84367),(6,t84368),(8,t84369)])
theorem t50345_ok : checkTreeNode 11 72 9 [1,5,0,7,8,4,0,2,0,3] [] [] t50345 = true := by
  dsimp only [t50345, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t84366_ok,t84367_ok,t84368_ok,t84369_ok]
  decide +kernel
def t50344 : CertTree := (.branch false t84362 [(4,t84363),(6,t84364),(8,t84365)])
theorem t50344_ok : checkTreeNode 11 72 9 [1,5,8,7,0,4,0,2,0,3] [] [] t50344 = true := by
  dsimp only [t50344, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t84362_ok,t84363_ok,t84364_ok,t84365_ok]
  decide +kernel
def t50343 : CertTree := (.dual 10 [(1,p 0xa94941320e61e314824418820c2),(1,p 0xa94941120e61a314824318818c2)] [])
theorem t50343_ok : checkTreeNode 11 72 9 [1,5,0,7,0,4,0,2,0,3] [8] [] t50343 = true := by
  decide +kernel
def t50342 : CertTree := (.conflictDup 0 3 7 10)
theorem t50342_ok : checkTreeNode 11 72 9 [1,5,7,0,0,4,0,2,8,3] [] [] t50342 = true := by
  decide +kernel
def t50341 : CertTree := (.conflictDup 1 3 5 7)
theorem t50341_ok : checkTreeNode 11 72 9 [1,5,7,0,0,4,8,2,0,3] [] [] t50341 = true := by
  decide +kernel
def t50340 : CertTree := (.conflictDup 1 3 4 6)
theorem t50340_ok : checkTreeNode 11 72 9 [1,5,7,0,8,4,0,2,0,3] [] [] t50340 = true := by
  decide +kernel
def t50339 : CertTree := (.branch false t84358 [(4,t84359),(6,t84360),(8,t84361)])
theorem t50339_ok : checkTreeNode 11 72 9 [1,5,7,8,0,4,0,2,0,3] [] [] t50339 = true := by
  dsimp only [t50339, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t84358_ok,t84359_ok,t84360_ok,t84361_ok]
  decide +kernel
def t50338 : CertTree := (.dual 10001 [(909,p 0xa94941120e61e68841842082102),(1364,p 0x2a52504483986962106),(454,p 0x29291a2108)] [])
theorem t50338_ok : checkTreeNode 11 72 9 [1,5,7,0,0,4,0,2,0,3] [8] [] t50338 = true := by
  decide +kernel
def t25844 : CertTree := (.conflictDup 4 6 7 9)
theorem t25844_ok : checkTreeNode 11 72 8 [1,0,0,6,5,4,0,2,7,3] [] [] t25844 = true := by
  decide +kernel
def t25843 : CertTree := (.conflictDup 4 6 6 8)
theorem t25843_ok : checkTreeNode 11 72 8 [1,0,0,6,5,4,7,2,0,3] [] [] t25843 = true := by
  decide +kernel
def t25842 : CertTree := (.branch false t50404 [(1,t50405),(6,t50406),(8,t50407)])
theorem t25842_ok : checkTreeNode 11 72 8 [1,0,7,6,5,4,0,2,0,3] [] [] t25842 = true := by
  dsimp only [t25842, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t50404_ok,t50405_ok,t50406_ok,t50407_ok]
  decide +kernel
def t25841 : CertTree := (.advance 0 2 t50403)
theorem t25841_ok : checkTreeNode 11 72 8 [1,7,0,6,5,4,0,2,0,3] [] [] t25841 = true := by
  dsimp only [t25841, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t50403_ok]
  decide +kernel
def t25840 : CertTree := (.dual 30 [(1,p 0xa94941528e61072873906962882),(2,p 0x54a4a0a9073073945922082),(2,p 0x2a52503c739838e1882),(1,p 0x52521ce70a1082)] [])
theorem t25840_ok : checkTreeNode 11 72 8 [1,0,0,6,5,4,0,2,0,3] [7] [] t25840 = true := by
  decide +kernel
def t25839 : CertTree := (.conflictDup 4 6 7 9)
theorem t25839_ok : checkTreeNode 11 72 8 [1,0,6,0,5,4,0,2,7,3] [] [] t25839 = true := by
  decide +kernel
def t25838 : CertTree := (.conflictDup 4 6 6 8)
theorem t25838_ok : checkTreeNode 11 72 8 [1,0,6,0,5,4,7,2,0,3] [] [] t25838 = true := by
  decide +kernel
def t25837 : CertTree := (.branch false t50399 [(1,t50400),(6,t50401),(8,t50402)])
theorem t25837_ok : checkTreeNode 11 72 8 [1,0,6,7,5,4,0,2,0,3] [] [] t25837 = true := by
  dsimp only [t25837, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t50399_ok,t50400_ok,t50401_ok,t50402_ok]
  decide +kernel
def t25836 : CertTree := (.advance 0 2 t50398)
theorem t25836_ok : checkTreeNode 11 72 8 [1,7,6,0,5,4,0,2,0,3] [] [] t25836 = true := by
  dsimp only [t25836, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t50398_ok]
  decide +kernel
def t25835 : CertTree := (.dual 30 [(1,p 0xa94941528e610728f1883162882),(2,p 0xa94941520e60e728d1483122082),(2,p 0x1529281e39cc14840e1882),(1,p 0xa4a439ce10840a1082)] [])
theorem t25835_ok : checkTreeNode 11 72 8 [1,0,6,0,5,4,0,2,0,3] [7] [] t25835 = true := by
  decide +kernel
def t25834 : CertTree := (.branch false t50393 [(2,t50394),(3,t50395),(6,t50396),(8,t50397)])
theorem t25834_ok : checkTreeNode 11 72 8 [1,6,0,0,5,4,0,2,0,3] [] [] t25834 = true := by
  dsimp only [t25834, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t50393_ok,t50394_ok,t50395_ok,t50396_ok,t50397_ok]
  decide +kernel
def t25833 : CertTree := (.conflictDup 6 8 8 10)
theorem t25833_ok : checkTreeNode 11 72 8 [1,0,0,5,0,4,7,2,6,3] [] [] t25833 = true := by
  decide +kernel
def t25832 : CertTree := (.conflictDup 4 6 7 10)
theorem t25832_ok : checkTreeNode 11 72 8 [1,0,0,5,7,4,0,2,6,3] [] [] t25832 = true := by
  decide +kernel
def t25831 : CertTree := (.advance 7 9 t50392)
theorem t25831_ok : checkTreeNode 11 72 8 [1,0,7,5,0,4,0,2,6,3] [] [] t25831 = true := by
  dsimp only [t25831, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t50392_ok]
  decide +kernel
def t25830 : CertTree := (.conflictDup 0 2 7 9)
theorem t25830_ok : checkTreeNode 11 72 8 [1,7,0,5,0,4,0,2,6,3] [] [] t25830 = true := by
  decide +kernel
def t25829 : CertTree := (.dual 30 [(1,p 0x2a51cc4472906962882),(2,p 0x2a41cc3c62905922082),(2,p 0x1e39cc34529038e1882),(1,p 0x39ce14a50a1082)] [])
theorem t25829_ok : checkTreeNode 11 72 8 [1,0,0,5,0,4,0,2,6,3] [7] [] t25829 = true := by
  decide +kernel
def t25828 : CertTree := (.conflictDup 4 6 8 10)
theorem t25828_ok : checkTreeNode 11 72 8 [1,0,0,5,6,4,0,2,7,3] [] [] t25828 = true := by
  decide +kernel
def t25827 : CertTree := (.conflictDup 3 5 5 7)
theorem t25827_ok : checkTreeNode 11 72 8 [1,0,0,5,6,4,7,2,0,3] [] [] t25827 = true := by
  decide +kernel
def t25826 : CertTree := (.branch false t50388 [(1,t50389),(6,t50390),(8,t50391)])
theorem t25826_ok : checkTreeNode 11 72 8 [1,0,7,5,6,4,0,2,0,3] [] [] t25826 = true := by
  dsimp only [t25826, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t50388_ok,t50389_ok,t50390_ok,t50391_ok]
  decide +kernel
def t25825 : CertTree := (.advance 0 2 t50387)
theorem t25825_ok : checkTreeNode 11 72 8 [1,7,0,5,6,4,0,2,0,3] [] [] t25825 = true := by
  dsimp only [t25825, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t50387_ok]
  decide +kernel
def t25824 : CertTree := (.dual 30 [(1,p 0xa94941528e61072873906962882),(2,p 0x54a4a0a9073073945922082),(2,p 0x2a52503c739838e1882),(1,p 0x52521ce70a1082)] [])
theorem t25824_ok : checkTreeNode 11 72 8 [1,0,0,5,6,4,0,2,0,3] [7] [] t25824 = true := by
  decide +kernel
def t25823 : CertTree := (.branch false t50383 [(1,t50384),(4,t50385),(6,t50386)])
theorem t25823_ok : checkTreeNode 11 72 8 [1,0,6,5,0,4,0,2,7,3] [] [] t25823 = true := by
  dsimp only [t25823, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t50383_ok,t50384_ok,t50385_ok,t50386_ok]
  decide +kernel
def t25822 : CertTree := (.conflictDup 2 4 5 7)
theorem t25822_ok : checkTreeNode 11 72 8 [1,0,6,5,0,4,7,2,0,3] [] [] t25822 = true := by
  decide +kernel
def t25821 : CertTree := (.conflictDup 2 4 4 6)
theorem t25821_ok : checkTreeNode 11 72 8 [1,0,6,5,7,4,0,2,0,3] [] [] t25821 = true := by
  decide +kernel
def t25820 : CertTree := (.dual 4 [(1,p 0xa94941120e61a3148)] [])
theorem t25820_ok : checkTreeNode 11 72 8 [1,7,6,5,0,4,0,2,0,3] [] [] t25820 = true := by
  decide +kernel
def t25819 : CertTree := (.dual 30 [(1,p 0xa94941528e622394818a3162882),(2,p 0xa94941520e61e314814a3122082),(2,p 0x54a4a078e730d14a40e1882),(1,p 0xa4a439ce14a50a1082)] [])
theorem t25819_ok : checkTreeNode 11 72 8 [1,0,6,5,0,4,0,2,0,3] [7] [] t25819 = true := by
  decide +kernel
def t25818 : CertTree := (.branch false t50378 [(2,t50379),(4,t50380),(6,t50381),(8,t50382)])
theorem t25818_ok : checkTreeNode 11 72 8 [1,6,0,5,0,4,0,2,0,3] [] [] t25818 = true := by
  dsimp only [t25818, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t50378_ok,t50379_ok,t50380_ok,t50381_ok,t50382_ok]
  decide +kernel
def t25817 : CertTree := (.conflictDup 6 8 8 10)
theorem t25817_ok : checkTreeNode 11 72 8 [1,0,5,0,0,4,7,2,6,3] [] [] t25817 = true := by
  decide +kernel
def t25816 : CertTree := (.conflictDup 4 6 7 10)
theorem t25816_ok : checkTreeNode 11 72 8 [1,0,5,0,7,4,0,2,6,3] [] [] t25816 = true := by
  decide +kernel
def t25815 : CertTree := (.advance 7 9 t50377)
theorem t25815_ok : checkTreeNode 11 72 8 [1,0,5,7,0,4,0,2,6,3] [] [] t25815 = true := by
  dsimp only [t25815, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t50377_ok]
  decide +kernel
def t25814 : CertTree := (.conflictDup 0 2 7 9)
theorem t25814_ok : checkTreeNode 11 72 8 [1,7,5,0,0,4,0,2,6,3] [] [] t25814 = true := by
  decide +kernel
def t25813 : CertTree := (.dual 30 [(1,p 0x2a51cc44f1883162882),(2,p 0x2a41cc3cd1483122082),(2,p 0x78e730d14840e1882),(1,p 0xe738b10840a1082)] [])
theorem t25813_ok : checkTreeNode 11 72 8 [1,0,5,0,0,4,0,2,6,3] [7] [] t25813 = true := by
  decide +kernel
def t25812 : CertTree := (.conflictDup 5 7 8 10)
theorem t25812_ok : checkTreeNode 11 72 8 [1,0,5,0,0,4,6,2,7,3] [] [] t25812 = true := by
  decide +kernel
def t25811 : CertTree := (.dual 20 [(2,p 0x2a5250292714930f1483122082),(2,p 0x14948910830e1882)] [])
theorem t25811_ok : checkTreeNode 11 72 8 [1,0,5,0,7,4,6,2,0,3] [] [] t25811 = true := by
  decide +kernel
def t25810 : CertTree := (.conflictDup 2 4 5 8)
theorem t25810_ok : checkTreeNode 11 72 8 [1,0,5,7,0,4,6,2,0,3] [] [] t25810 = true := by
  decide +kernel
def t25809 : CertTree := (.conflictDup 0 2 6 8)
theorem t25809_ok : checkTreeNode 11 72 8 [1,7,5,0,0,4,6,2,0,3] [] [] t25809 = true := by
  decide +kernel
def t25808 : CertTree := (.dual 30 [(1,p 0xa94940a49c524c44f1883162882),(2,p 0x54a4a0524e3cd1483122082),(2,p 0xa94940d14840e1882),(1,p 0x14948b10840a1082)] [])
theorem t25808_ok : checkTreeNode 11 72 8 [1,0,5,0,0,4,6,2,0,3] [7] [] t25808 = true := by
  decide +kernel
def t25807 : CertTree := (.conflictDup 4 6 8 10)
theorem t25807_ok : checkTreeNode 11 72 8 [1,0,5,0,6,4,0,2,7,3] [] [] t25807 = true := by
  decide +kernel
def t25806 : CertTree := (.dual 4 [(1,p 0xa94940b14830e1882)] [])
theorem t25806_ok : checkTreeNode 11 72 8 [1,0,5,0,6,4,7,2,0,3] [] [] t25806 = true := by
  decide +kernel
def t25805 : CertTree := (.branch false t50373 [(1,t50374),(6,t50375),(8,t50376)])
theorem t25805_ok : checkTreeNode 11 72 8 [1,0,5,7,6,4,0,2,0,3] [] [] t25805 = true := by
  dsimp only [t25805, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t50373_ok,t50374_ok,t50375_ok,t50376_ok]
  decide +kernel
def t25804 : CertTree := (.advance 0 2 t50372)
theorem t25804_ok : checkTreeNode 11 72 8 [1,7,5,0,6,4,0,2,0,3] [] [] t25804 = true := by
  dsimp only [t25804, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t50372_ok]
  decide +kernel
def t25803 : CertTree := (.dual 30 [(1,p 0xa94941528e610728f1883162882),(2,p 0xa94941520e60e728d1483122082),(2,p 0x1529281e39cc14840e1882),(1,p 0xa4a439ce10840a1082)] [])
theorem t25803_ok : checkTreeNode 11 72 8 [1,0,5,0,6,4,0,2,0,3] [7] [] t25803 = true := by
  decide +kernel
def t25802 : CertTree := (.branch false t50368 [(1,t50369),(4,t50370),(6,t50371)])
theorem t25802_ok : checkTreeNode 11 72 8 [1,0,5,6,0,4,0,2,7,3] [] [] t25802 = true := by
  dsimp only [t25802, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t50368_ok,t50369_ok,t50370_ok,t50371_ok]
  decide +kernel
def t25801 : CertTree := (.conflictDup 2 4 5 7)
theorem t25801_ok : checkTreeNode 11 72 8 [1,0,5,6,0,4,7,2,0,3] [] [] t25801 = true := by
  decide +kernel
def t25800 : CertTree := (.conflictDup 2 4 4 6)
theorem t25800_ok : checkTreeNode 11 72 8 [1,0,5,6,7,4,0,2,0,3] [] [] t25800 = true := by
  decide +kernel
def t25799 : CertTree := (.dual 4 [(1,p 0xa94941120e61a3148)] [])
theorem t25799_ok : checkTreeNode 11 72 8 [1,7,5,6,0,4,0,2,0,3] [] [] t25799 = true := by
  decide +kernel
def t25798 : CertTree := (.dual 30 [(1,p 0xa94941528e622394818a3162882),(2,p 0xa94941520e61e314814a3122082),(2,p 0x54a4a078e730d14a40e1882),(1,p 0xa4a439ce14a50a1082)] [])
theorem t25798_ok : checkTreeNode 11 72 8 [1,0,5,6,0,4,0,2,0,3] [7] [] t25798 = true := by
  decide +kernel
def t25797 : CertTree := (.branch false t50363 [(3,t50364),(4,t50365),(6,t50366),(8,t50367)])
theorem t25797_ok : checkTreeNode 11 72 8 [1,6,5,0,0,4,0,2,0,3] [] [] t25797 = true := by
  dsimp only [t25797, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t50363_ok,t50364_ok,t50365_ok,t50366_ok,t50367_ok]
  decide +kernel
def t25796 : CertTree := (.branch false t50358 [(2,t50359),(3,t50360),(4,t50361),(6,t50362)])
theorem t25796_ok : checkTreeNode 11 72 8 [1,5,0,0,0,4,0,2,7,3] [] [] t25796 = true := by
  dsimp only [t25796, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t50358_ok,t50359_ok,t50360_ok,t50361_ok,t50362_ok]
  decide +kernel
def t25795 : CertTree := (.branch false t50353 [(2,t50354),(3,t50355),(4,t50356),(8,t50357)])
theorem t25795_ok : checkTreeNode 11 72 8 [1,5,0,0,0,4,7,2,0,3] [] [] t25795 = true := by
  dsimp only [t25795, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t50353_ok,t50354_ok,t50355_ok,t50356_ok,t50357_ok]
  decide +kernel
def t25794 : CertTree := (.branch false t50348 [(2,t50349),(3,t50350),(6,t50351),(8,t50352)])
theorem t25794_ok : checkTreeNode 11 72 8 [1,5,0,0,7,4,0,2,0,3] [] [] t25794 = true := by
  dsimp only [t25794, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t50348_ok,t50349_ok,t50350_ok,t50351_ok,t50352_ok]
  decide +kernel
def t25793 : CertTree := (.branch false t50343 [(2,t50344),(4,t50345),(6,t50346),(8,t50347)])
theorem t25793_ok : checkTreeNode 11 72 8 [1,5,0,7,0,4,0,2,0,3] [] [] t25793 = true := by
  dsimp only [t25793, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t50343_ok,t50344_ok,t50345_ok,t50346_ok,t50347_ok]
  decide +kernel
def t25792 : CertTree := (.branch false t50338 [(3,t50339),(4,t50340),(6,t50341),(8,t50342)])
theorem t25792_ok : checkTreeNode 11 72 8 [1,5,7,0,0,4,0,2,0,3] [] [] t25792 = true := by
  dsimp only [t25792, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t50338_ok,t50339_ok,t50340_ok,t50341_ok,t50342_ok]
  decide +kernel
def t25791 : CertTree := (.dual 20 [(2,p 0x1529282a41cc3cd2c418820c2),(1,p 0x1529282241cc34d1c318818c2),(1,p 0x1529281e39cc34b1c318818c2)] [])
theorem t25791_ok : checkTreeNode 11 72 8 [1,5,0,0,0,4,0,2,0,3] [7] [] t25791 = true := by
  decide +kernel
def t10491 : CertTree := (.conflictDup 4 6 8 10)
theorem t10491_ok : checkTreeNode 11 72 7 [1,0,0,0,5,4,0,2,6,3] [] [] t10491 = true := by
  decide +kernel
def t10490 : CertTree := (.dual 9996 [(581,p 0xa94940a49c524c29252279a3082),(407,p 0x1529281a38e1882),(59,p 0x29291238a1082),(1162,p 0xa4a438a1082),(58,p 0x29290a1082)] [])
theorem t10490_ok : checkTreeNode 11 72 7 [1,0,0,0,5,4,6,2,0,3] [] [] t10490 = true := by
  decide +kernel
def t10489 : CertTree := (.branch false t25840 [(1,t25841),(2,t25842),(6,t25843),(8,t25844)])
theorem t10489_ok : checkTreeNode 11 72 7 [1,0,0,6,5,4,0,2,0,3] [] [] t10489 = true := by
  dsimp only [t10489, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t25840_ok,t25841_ok,t25842_ok,t25843_ok,t25844_ok]
  decide +kernel
def t10488 : CertTree := (.branch false t25835 [(1,t25836),(3,t25837),(6,t25838),(8,t25839)])
theorem t10488_ok : checkTreeNode 11 72 7 [1,0,6,0,5,4,0,2,0,3] [] [] t10488 = true := by
  dsimp only [t10488, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t25835_ok,t25836_ok,t25837_ok,t25838_ok,t25839_ok]
  decide +kernel
def t10487 : CertTree := (.advance 0 2 t25834)
theorem t10487_ok : checkTreeNode 11 72 7 [1,6,0,0,5,4,0,2,0,3] [] [] t10487 = true := by
  dsimp only [t10487, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t25834_ok]
  decide +kernel
def t10486 : CertTree := (.dual 30 [(1,p 0x1529282a51cc20e51e6962882),(2,p 0x1529282a41cc1ce51a5922082),(2,p 0xa94940f1ce61638e1882),(1,p 0xa4a439ce10840a1082)] [])
theorem t10486_ok : checkTreeNode 11 72 7 [1,0,0,0,5,4,0,2,0,3] [6] [] t10486 = true := by
  decide +kernel
def t10485 : CertTree := (.branch false t25829 [(1,t25830),(2,t25831),(4,t25832),(6,t25833)])
theorem t10485_ok : checkTreeNode 11 72 7 [1,0,0,5,0,4,0,2,6,3] [] [] t10485 = true := by
  dsimp only [t10485, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t25829_ok,t25830_ok,t25831_ok,t25832_ok,t25833_ok]
  decide +kernel
def t10484 : CertTree := (.dual 8 [(1,p 0xa94940a49c524c4472905922082),(1,p 0x38a1082)] [])
theorem t10484_ok : checkTreeNode 11 72 7 [1,0,0,5,0,4,6,2,0,3] [] [] t10484 = true := by
  decide +kernel
def t10483 : CertTree := (.branch false t25824 [(1,t25825),(2,t25826),(6,t25827),(8,t25828)])
theorem t10483_ok : checkTreeNode 11 72 7 [1,0,0,5,6,4,0,2,0,3] [] [] t10483 = true := by
  dsimp only [t10483, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t25824_ok,t25825_ok,t25826_ok,t25827_ok,t25828_ok]
  decide +kernel
def t10482 : CertTree := (.branch false t25819 [(1,t25820),(4,t25821),(6,t25822),(8,t25823)])
theorem t10482_ok : checkTreeNode 11 72 7 [1,0,6,5,0,4,0,2,0,3] [] [] t10482 = true := by
  dsimp only [t10482, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t25819_ok,t25820_ok,t25821_ok,t25822_ok,t25823_ok]
  decide +kernel
def t10481 : CertTree := (.advance 0 2 t25818)
theorem t10481_ok : checkTreeNode 11 72 7 [1,6,0,5,0,4,0,2,0,3] [] [] t10481 = true := by
  dsimp only [t10481, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t25818_ok]
  decide +kernel
def t10480 : CertTree := (.dual 50 [(2,p 0x1529282a51cc4472906962882),(4,p 0x1529282a41cc3c62905922082),(1,p 0x2a525034629048a1082)] [])
theorem t10480_ok : checkTreeNode 11 72 7 [1,0,0,5,0,4,0,2,0,3] [6] [] t10480 = true := by
  decide +kernel
def t10479 : CertTree := (.branch false t25813 [(1,t25814),(3,t25815),(4,t25816),(6,t25817)])
theorem t10479_ok : checkTreeNode 11 72 7 [1,0,5,0,0,4,0,2,6,3] [] [] t10479 = true := by
  dsimp only [t10479, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t25813_ok,t25814_ok,t25815_ok,t25816_ok,t25817_ok]
  decide +kernel
def t10478 : CertTree := (.branch false t25808 [(1,t25809),(3,t25810),(4,t25811),(8,t25812)])
theorem t10478_ok : checkTreeNode 11 72 7 [1,0,5,0,0,4,6,2,0,3] [] [] t10478 = true := by
  dsimp only [t10478, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t25808_ok,t25809_ok,t25810_ok,t25811_ok,t25812_ok]
  decide +kernel
def t10477 : CertTree := (.branch false t25803 [(1,t25804),(3,t25805),(6,t25806),(8,t25807)])
theorem t10477_ok : checkTreeNode 11 72 7 [1,0,5,0,6,4,0,2,0,3] [] [] t10477 = true := by
  dsimp only [t10477, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t25803_ok,t25804_ok,t25805_ok,t25806_ok,t25807_ok]
  decide +kernel
def t10476 : CertTree := (.branch false t25798 [(1,t25799),(4,t25800),(6,t25801),(8,t25802)])
theorem t10476_ok : checkTreeNode 11 72 7 [1,0,5,6,0,4,0,2,0,3] [] [] t10476 = true := by
  dsimp only [t10476, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t25798_ok,t25799_ok,t25800_ok,t25801_ok,t25802_ok]
  decide +kernel
def t10475 : CertTree := (.advance 0 2 t25797)
theorem t10475_ok : checkTreeNode 11 72 7 [1,6,5,0,0,4,0,2,0,3] [] [] t10475 = true := by
  dsimp only [t10475, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t25797_ok]
  decide +kernel
def t10474 : CertTree := (.dual 30 [(1,p 0x1529282a51cc44f1883162882),(2,p 0x1529282a41cc3cd1483122082),(2,p 0x54a4a078e730d14840e1882),(1,p 0x29290e738b10840a1082)] [])
theorem t10474_ok : checkTreeNode 11 72 7 [1,0,5,0,0,4,0,2,0,3] [6] [] t10474 = true := by
  decide +kernel
def t10473 : CertTree := (.branch false t25791 [(2,t25792),(3,t25793),(4,t25794),(6,t25795),(8,t25796)])
theorem t10473_ok : checkTreeNode 11 72 7 [1,5,0,0,0,4,0,2,0,3] [] [] t10473 = true := by
  dsimp only [t10473, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t25791_ok,t25792_ok,t25793_ok,t25794_ok,t25795_ok,t25796_ok]
  decide +kernel
def t3288 : CertTree := (.dual 10001 [(435,p 0x15292814938a4988a26922082),(652,p 0x15292814938a49889a4922082),(435,p 0x5494a069248e1882),(869,p 0x59238a1082)] [])
theorem t3288_ok : checkTreeNode 11 72 6 [1,0,0,0,0,4,5,2,0,3] [] [] t3288 = true := by
  decide +kernel
def t3287 : CertTree := (.branch false t10486 [(1,t10487),(2,t10488),(3,t10489),(6,t10490),(8,t10491)])
theorem t3287_ok : checkTreeNode 11 72 6 [1,0,0,0,5,4,0,2,0,3] [] [] t3287 = true := by
  dsimp only [t3287, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t10486_ok,t10487_ok,t10488_ok,t10489_ok,t10490_ok,t10491_ok]
  decide +kernel
def t3286 : CertTree := (.branch false t10480 [(1,t10481),(2,t10482),(4,t10483),(6,t10484),(8,t10485)])
theorem t3286_ok : checkTreeNode 11 72 6 [1,0,0,5,0,4,0,2,0,3] [] [] t3286 = true := by
  dsimp only [t3286, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t10480_ok,t10481_ok,t10482_ok,t10483_ok,t10484_ok,t10485_ok]
  decide +kernel
def t3285 : CertTree := (.branch false t10474 [(1,t10475),(3,t10476),(4,t10477),(6,t10478),(8,t10479)])
theorem t3285_ok : checkTreeNode 11 72 6 [1,0,5,0,0,4,0,2,0,3] [] [] t3285 = true := by
  dsimp only [t3285, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t10474_ok,t10475_ok,t10476_ok,t10477_ok,t10478_ok,t10479_ok]
  decide +kernel
def t3284 : CertTree := (.advance 0 2 t10473)
theorem t3284_ok : checkTreeNode 11 72 6 [1,5,0,0,0,4,0,2,0,3] [] [] t3284 = true := by
  dsimp only [t3284, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t10473_ok]
  decide +kernel
end Pure11L72
