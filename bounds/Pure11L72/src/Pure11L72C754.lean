import Pure11L72C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000

namespace Pure11L72
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge
open LeapsInBounds.Golomb
def t226869 : CertTree := (.conflictDup 2 4 6 10)
theorem t226869_ok : checkTreeNode 11 72 16 [1,3,15,10,9,8,12,6,5,2] [14] [] t226869 = true := by
  decide +kernel
def t226868 : CertTree := (.dual 30 [(1,p 0x34518828c2),(2,p 0x2c418820c2),(2,p 0x1c318818c2)] [])
theorem t226868_ok : checkTreeNode 11 72 16 [1,3,0,10,9,8,12,6,5,2] [15,14] [] t226868 = true := by
  decide +kernel
def t226867 : CertTree := (.conflictDup 1 5 5 10)
theorem t226867_ok : checkTreeNode 11 72 16 [1,3,15,9,8,12,10,6,5,2] [14] [] t226867 = true := by
  decide +kernel
def t226866 : CertTree := (.dual 30 [(1,p 0x34518828c2),(2,p 0x2c418820c2),(2,p 0x1c318818c2)] [])
theorem t226866_ok : checkTreeNode 11 72 16 [1,3,0,9,8,12,10,6,5,2] [15,14] [] t226866 = true := by
  decide +kernel
def t226865 : CertTree := (.conflictDup 2 4 6 9)
theorem t226865_ok : checkTreeNode 11 72 16 [1,3,15,8,9,10,12,6,5,2] [14] [] t226865 = true := by
  decide +kernel
def t226864 : CertTree := (.dual 30 [(1,p 0x34518828c2),(2,p 0x2c418820c2),(2,p 0x1c318818c2)] [])
theorem t226864_ok : checkTreeNode 11 72 16 [1,3,0,8,9,10,12,6,5,2] [15,14] [] t226864 = true := by
  decide +kernel
def t222656 : CertTree := (.conflictDup 0 3 6 8)
theorem t222656_ok : checkTreeNode 11 72 15 [1,3,14,10,9,8,12,6,5,2] [] [] t222656 = true := by
  decide +kernel
def t222655 : CertTree := (.branch false t226868 [(2,t226869)])
theorem t222655_ok : checkTreeNode 11 72 15 [1,3,0,10,9,8,12,6,5,2] [14] [] t222655 = true := by
  dsimp only [t222655, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t226868_ok,t226869_ok]
  decide +kernel
def t222654 : CertTree := (.conflictDup 3 6 6 10)
theorem t222654_ok : checkTreeNode 11 72 15 [1,3,12,10,9,8,14,6,5,2] [] [] t222654 = true := by
  decide +kernel
def t222653 : CertTree := (.dual 2 [(2,p 0x39ce)] [])
theorem t222653_ok : checkTreeNode 11 72 15 [1,3,12,10,9,8,0,6,5,2] [14] [] t222653 = true := by
  decide +kernel
def t222652 : CertTree := (.conflictDup 3 6 6 10)
theorem t222652_ok : checkTreeNode 11 72 15 [1,3,12,9,10,8,14,6,5,2] [] [] t222652 = true := by
  decide +kernel
def t222651 : CertTree := (.dual 2 [(2,p 0x39ce)] [])
theorem t222651_ok : checkTreeNode 11 72 15 [1,3,12,9,10,8,0,6,5,2] [14] [] t222651 = true := by
  decide +kernel
def t222650 : CertTree := (.conflictDup 0 4 5 9)
theorem t222650_ok : checkTreeNode 11 72 15 [1,3,14,12,8,9,10,6,5,2] [] [] t222650 = true := by
  decide +kernel
def t222649 : CertTree := (.dual 3 [(1,p 0x1c318818c2)] [])
theorem t222649_ok : checkTreeNode 11 72 15 [1,3,0,12,8,9,10,6,5,2] [14] [] t222649 = true := by
  decide +kernel
def t222648 : CertTree := (.conflictDup 3 6 6 10)
theorem t222648_ok : checkTreeNode 11 72 15 [1,3,12,10,8,9,14,6,5,2] [] [] t222648 = true := by
  decide +kernel
def t222647 : CertTree := (.dual 2 [(2,p 0x39ce)] [])
theorem t222647_ok : checkTreeNode 11 72 15 [1,3,12,10,8,9,0,6,5,2] [14] [] t222647 = true := by
  decide +kernel
def t222646 : CertTree := (.conflictDup 2 4 6 10)
theorem t222646_ok : checkTreeNode 11 72 15 [1,3,14,9,8,12,10,6,5,2] [] [] t222646 = true := by
  decide +kernel
def t222645 : CertTree := (.branch false t226866 [(2,t226867)])
theorem t222645_ok : checkTreeNode 11 72 15 [1,3,0,9,8,12,10,6,5,2] [14] [] t222645 = true := by
  dsimp only [t222645, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t226866_ok,t226867_ok]
  decide +kernel
def t222644 : CertTree := (.conflictDup 3 6 6 10)
theorem t222644_ok : checkTreeNode 11 72 15 [1,3,12,9,8,10,14,6,5,2] [] [] t222644 = true := by
  decide +kernel
def t222643 : CertTree := (.dual 2 [(2,p 0x39ce)] [])
theorem t222643_ok : checkTreeNode 11 72 15 [1,3,12,9,8,10,0,6,5,2] [14] [] t222643 = true := by
  decide +kernel
def t222642 : CertTree := (.conflictDup 3 6 6 10)
theorem t222642_ok : checkTreeNode 11 72 15 [1,3,12,8,10,9,14,6,5,2] [] [] t222642 = true := by
  decide +kernel
def t222641 : CertTree := (.dual 2 [(2,p 0x39ce)] [])
theorem t222641_ok : checkTreeNode 11 72 15 [1,3,12,8,10,9,0,6,5,2] [14] [] t222641 = true := by
  decide +kernel
def t222640 : CertTree := (.conflictDup 1 4 6 10)
theorem t222640_ok : checkTreeNode 11 72 15 [1,3,14,8,9,10,12,6,5,2] [] [] t222640 = true := by
  decide +kernel
def t222639 : CertTree := (.branch false t226864 [(2,t226865)])
theorem t222639_ok : checkTreeNode 11 72 15 [1,3,0,8,9,10,12,6,5,2] [14] [] t222639 = true := by
  dsimp only [t222639, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t226864_ok,t226865_ok]
  decide +kernel
def t222638 : CertTree := (.conflictDup 3 6 6 10)
theorem t222638_ok : checkTreeNode 11 72 15 [1,3,12,8,9,10,14,6,5,2] [] [] t222638 = true := by
  decide +kernel
def t222637 : CertTree := (.dual 2 [(2,p 0x39ce)] [])
theorem t222637_ok : checkTreeNode 11 72 15 [1,3,12,8,9,10,0,6,5,2] [14] [] t222637 = true := by
  decide +kernel
def t212827 : CertTree := (.conflictDup 2 5 7 9)
theorem t212827_ok : checkTreeNode 11 72 14 [1,4,3,13,6,11,9,10,12,2] [] [] t212827 = true := by
  decide +kernel
def t212826 : CertTree := (.dual 30 [(1,p 0x78c41852082902),(2,p 0x68a41842082102),(2,p 0x2908),(1,p 0x2108)] [])
theorem t212826_ok : checkTreeNode 11 72 14 [1,4,3,0,6,11,9,10,12,2] [13] [] t212826 = true := by
  decide +kernel
def t212825 : CertTree := (.conflictDup 2 5 7 9)
theorem t212825_ok : checkTreeNode 11 72 14 [1,4,3,13,6,9,11,10,12,2] [] [] t212825 = true := by
  decide +kernel
def t212824 : CertTree := (.dual 30 [(1,p 0x78c41852082902),(2,p 0x68a41842082102),(2,p 0x2908),(1,p 0x2108)] [])
theorem t212824_ok : checkTreeNode 11 72 14 [1,4,3,0,6,9,11,10,12,2] [13] [] t212824 = true := by
  decide +kernel
def t212823 : CertTree := (.branch false t222655 [(2,t222656)])
theorem t212823_ok : checkTreeNode 11 72 14 [1,3,0,10,9,8,12,6,5,2] [] [] t212823 = true := by
  dsimp only [t212823, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t222655_ok,t222656_ok]
  decide +kernel
def t212822 : CertTree := (.branch false t222653 [(6,t222654)])
theorem t212822_ok : checkTreeNode 11 72 14 [1,3,12,10,9,8,0,6,5,2] [] [] t212822 = true := by
  dsimp only [t212822, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t222653_ok,t222654_ok]
  decide +kernel
def t212821 : CertTree := (.branch false t222651 [(6,t222652)])
theorem t212821_ok : checkTreeNode 11 72 14 [1,3,12,9,10,8,0,6,5,2] [] [] t212821 = true := by
  dsimp only [t212821, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t222651_ok,t222652_ok]
  decide +kernel
def t212820 : CertTree := (.branch false t222649 [(2,t222650)])
theorem t212820_ok : checkTreeNode 11 72 14 [1,3,0,12,8,9,10,6,5,2] [] [] t212820 = true := by
  dsimp only [t212820, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t222649_ok,t222650_ok]
  decide +kernel
def t212819 : CertTree := (.branch false t222647 [(6,t222648)])
theorem t212819_ok : checkTreeNode 11 72 14 [1,3,12,10,8,9,0,6,5,2] [] [] t212819 = true := by
  dsimp only [t212819, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t222647_ok,t222648_ok]
  decide +kernel
def t212818 : CertTree := (.branch false t222645 [(2,t222646)])
theorem t212818_ok : checkTreeNode 11 72 14 [1,3,0,9,8,12,10,6,5,2] [] [] t212818 = true := by
  dsimp only [t212818, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t222645_ok,t222646_ok]
  decide +kernel
def t212817 : CertTree := (.branch false t222643 [(6,t222644)])
theorem t212817_ok : checkTreeNode 11 72 14 [1,3,12,9,8,10,0,6,5,2] [] [] t212817 = true := by
  dsimp only [t212817, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t222643_ok,t222644_ok]
  decide +kernel
def t212816 : CertTree := (.branch false t222641 [(6,t222642)])
theorem t212816_ok : checkTreeNode 11 72 14 [1,3,12,8,10,9,0,6,5,2] [] [] t212816 = true := by
  dsimp only [t212816, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t222641_ok,t222642_ok]
  decide +kernel
def t212815 : CertTree := (.branch false t222639 [(2,t222640)])
theorem t212815_ok : checkTreeNode 11 72 14 [1,3,0,8,9,10,12,6,5,2] [] [] t212815 = true := by
  dsimp only [t212815, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t222639_ok,t222640_ok]
  decide +kernel
def t212814 : CertTree := (.branch false t222637 [(6,t222638)])
theorem t212814_ok : checkTreeNode 11 72 14 [1,3,12,8,9,10,0,6,5,2] [] [] t212814 = true := by
  dsimp only [t212814, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t222637_ok,t222638_ok]
  decide +kernel
def t193571 : CertTree := (.conflictDup 5 7 7 9)
theorem t193571_ok : checkTreeNode 11 72 13 [1,4,3,0,6,11,10,9,12,2] [] [] t193571 = true := by
  decide +kernel
def t193570 : CertTree := (.conflictDup 1 4 6 8)
theorem t193570_ok : checkTreeNode 11 72 13 [1,4,3,12,6,11,10,9,0,2] [] [] t193570 = true := by
  decide +kernel
def t193569 : CertTree := (.dual 10001 [(1667,p 0x54a4a058841842082102),(1666,p 0xa4a42108)] [])
theorem t193569_ok : checkTreeNode 11 72 13 [1,4,3,0,6,11,10,9,0,2] [12] [] t193569 = true := by
  decide +kernel
def t193568 : CertTree := (.conflictDup 5 7 7 9)
theorem t193568_ok : checkTreeNode 11 72 13 [1,4,3,0,6,10,11,9,12,2] [] [] t193568 = true := by
  decide +kernel
def t193567 : CertTree := (.conflictDup 0 4 6 8)
theorem t193567_ok : checkTreeNode 11 72 13 [1,4,3,12,6,10,11,9,0,2] [] [] t193567 = true := by
  decide +kernel
def t193566 : CertTree := (.dual 10001 [(1667,p 0x54a4a058841842082102),(1666,p 0xa4a42108)] [])
theorem t193566_ok : checkTreeNode 11 72 13 [1,4,3,0,6,10,11,9,0,2] [12] [] t193566 = true := by
  decide +kernel
def t193565 : CertTree := (.branch false t212826 [(3,t212827)])
theorem t193565_ok : checkTreeNode 11 72 13 [1,4,3,0,6,11,9,10,12,2] [] [] t193565 = true := by
  dsimp only [t193565, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t212826_ok,t212827_ok]
  decide +kernel
def t193564 : CertTree := (.conflictDup 1 4 6 8)
theorem t193564_ok : checkTreeNode 11 72 13 [1,4,3,12,6,11,9,10,0,2] [] [] t193564 = true := by
  decide +kernel
def t193563 : CertTree := (.dual 10001 [(1667,p 0x54a4a058841842082102),(1666,p 0xa4a42108)] [])
theorem t193563_ok : checkTreeNode 11 72 13 [1,4,3,0,6,11,9,10,0,2] [12] [] t193563 = true := by
  decide +kernel
def t193562 : CertTree := (.conflictDup 4 7 7 10)
theorem t193562_ok : checkTreeNode 11 72 13 [1,4,3,0,6,10,9,11,12,2] [] [] t193562 = true := by
  decide +kernel
def t193561 : CertTree := (.conflictDup 0 4 6 8)
theorem t193561_ok : checkTreeNode 11 72 13 [1,4,3,12,6,10,9,11,0,2] [] [] t193561 = true := by
  decide +kernel
def t193560 : CertTree := (.dual 10001 [(1667,p 0x54a4a058841842082102),(1666,p 0xa4a42108)] [])
theorem t193560_ok : checkTreeNode 11 72 13 [1,4,3,0,6,10,9,11,0,2] [12] [] t193560 = true := by
  decide +kernel
def t193559 : CertTree := (.branch false t212824 [(3,t212825)])
theorem t193559_ok : checkTreeNode 11 72 13 [1,4,3,0,6,9,11,10,12,2] [] [] t193559 = true := by
  dsimp only [t193559, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t212824_ok,t212825_ok]
  decide +kernel
def t193558 : CertTree := (.conflictDup 2 5 6 8)
theorem t193558_ok : checkTreeNode 11 72 13 [1,4,3,12,6,9,11,10,0,2] [] [] t193558 = true := by
  decide +kernel
def t193557 : CertTree := (.dual 10001 [(1667,p 0x54a4a058841842082102),(1666,p 0xa4a42108)] [])
theorem t193557_ok : checkTreeNode 11 72 13 [1,4,3,0,6,9,11,10,0,2] [12] [] t193557 = true := by
  decide +kernel
def t193556 : CertTree := (.conflictDup 4 7 7 10)
theorem t193556_ok : checkTreeNode 11 72 13 [1,4,3,0,6,9,10,11,12,2] [] [] t193556 = true := by
  decide +kernel
def t193555 : CertTree := (.conflictDup 2 5 6 8)
theorem t193555_ok : checkTreeNode 11 72 13 [1,4,3,12,6,9,10,11,0,2] [] [] t193555 = true := by
  decide +kernel
def t193554 : CertTree := (.dual 10001 [(1667,p 0x54a4a058841842082102),(1666,p 0xa4a42108)] [])
theorem t193554_ok : checkTreeNode 11 72 13 [1,4,3,0,6,9,10,11,0,2] [12] [] t193554 = true := by
  decide +kernel
def t193553 : CertTree := (.conflictDup 4 6 6 10)
theorem t193553_ok : checkTreeNode 11 72 13 [1,3,0,10,12,9,8,6,5,2] [] [] t193553 = true := by
  decide +kernel
def t193552 : CertTree := (.dual 1 [(1,p 0x294a)] [])
theorem t193552_ok : checkTreeNode 11 72 13 [1,3,12,10,0,9,8,6,5,2] [] [] t193552 = true := by
  decide +kernel
def t193551 : CertTree := (.dual 1 [(1,p 0x18c6)] [])
theorem t193551_ok : checkTreeNode 11 72 13 [1,3,0,10,0,9,8,6,5,2] [12] [] t193551 = true := by
  decide +kernel
def t193550 : CertTree := (.conflictDup 3 5 6 10)
theorem t193550_ok : checkTreeNode 11 72 13 [1,3,0,9,12,10,8,6,5,2] [] [] t193550 = true := by
  decide +kernel
def t193549 : CertTree := (.conflictDup 2 4 6 10)
theorem t193549_ok : checkTreeNode 11 72 13 [1,3,12,9,0,10,8,6,5,2] [] [] t193549 = true := by
  decide +kernel
def t193548 : CertTree := (.dual 1 [(1,p 0x18c6)] [])
theorem t193548_ok : checkTreeNode 11 72 13 [1,3,0,9,0,10,8,6,5,2] [12] [] t193548 = true := by
  decide +kernel
def t193547 : CertTree := (.conflictDup 3 5 6 10)
theorem t193547_ok : checkTreeNode 11 72 13 [1,3,0,12,10,8,9,6,5,2] [] [] t193547 = true := by
  decide +kernel
def t193546 : CertTree := (.conflictDup 1 3 6 8)
theorem t193546_ok : checkTreeNode 11 72 13 [1,3,12,0,10,8,9,6,5,2] [] [] t193546 = true := by
  decide +kernel
def t193545 : CertTree := (.dual 1 [(1,p 0x1218c6)] [])
theorem t193545_ok : checkTreeNode 11 72 13 [1,3,0,0,10,8,9,6,5,2] [12] [] t193545 = true := by
  decide +kernel
def t193544 : CertTree := (.conflictDup 3 5 6 10)
theorem t193544_ok : checkTreeNode 11 72 13 [1,3,0,10,12,8,9,6,5,2] [] [] t193544 = true := by
  decide +kernel
def t193543 : CertTree := (.conflictDup 2 4 6 10)
theorem t193543_ok : checkTreeNode 11 72 13 [1,3,12,10,0,8,9,6,5,2] [] [] t193543 = true := by
  decide +kernel
def t193542 : CertTree := (.dual 4 [(1,p 0x1a314824318818c2)] [])
theorem t193542_ok : checkTreeNode 11 72 13 [1,3,0,10,0,8,9,6,5,2] [12] [] t193542 = true := by
  decide +kernel
def t193541 : CertTree := (.conflictDup 3 5 6 9)
theorem t193541_ok : checkTreeNode 11 72 13 [1,3,0,12,9,8,10,6,5,2] [] [] t193541 = true := by
  decide +kernel
def t193540 : CertTree := (.conflictDup 0 3 6 8)
theorem t193540_ok : checkTreeNode 11 72 13 [1,3,12,0,9,8,10,6,5,2] [] [] t193540 = true := by
  decide +kernel
def t193539 : CertTree := (.dual 1 [(1,p 0x1218c6)] [])
theorem t193539_ok : checkTreeNode 11 72 13 [1,3,0,0,9,8,10,6,5,2] [12] [] t193539 = true := by
  decide +kernel
def t193538 : CertTree := (.advance 7 10 t212823)
theorem t193538_ok : checkTreeNode 11 72 13 [1,3,0,10,9,8,12,6,5,2] [] [] t193538 = true := by
  dsimp only [t193538, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t212823_ok]
  decide +kernel
def t193537 : CertTree := (.advance 7 10 t212822)
theorem t193537_ok : checkTreeNode 11 72 13 [1,3,12,10,9,8,0,6,5,2] [] [] t193537 = true := by
  dsimp only [t193537, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t212822_ok]
  decide +kernel
def t193536 : CertTree := (.dual 1 [(1,p 0x739c18c6)] [])
theorem t193536_ok : checkTreeNode 11 72 13 [1,3,0,10,9,8,0,6,5,2] [12] [] t193536 = true := by
  decide +kernel
def t193535 : CertTree := (.conflictDup 3 5 6 9)
theorem t193535_ok : checkTreeNode 11 72 13 [1,3,0,9,12,8,10,6,5,2] [] [] t193535 = true := by
  decide +kernel
def t193534 : CertTree := (.conflictDup 2 4 6 9)
theorem t193534_ok : checkTreeNode 11 72 13 [1,3,12,9,0,8,10,6,5,2] [] [] t193534 = true := by
  decide +kernel
def t193533 : CertTree := (.dual 3 [(1,p 0x1a29481c318818c2)] [])
theorem t193533_ok : checkTreeNode 11 72 13 [1,3,0,9,0,8,10,6,5,2] [12] [] t193533 = true := by
  decide +kernel
def t193532 : CertTree := (.conflictDup 4 6 6 8)
theorem t193532_ok : checkTreeNode 11 72 13 [1,3,0,9,10,8,12,6,5,2] [] [] t193532 = true := by
  decide +kernel
def t193531 : CertTree := (.advance 7 10 t212821)
theorem t193531_ok : checkTreeNode 11 72 13 [1,3,12,9,10,8,0,6,5,2] [] [] t193531 = true := by
  dsimp only [t193531, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t212821_ok]
  decide +kernel
def t193530 : CertTree := (.dual 1 [(1,p 0x739c18c6)] [])
theorem t193530_ok : checkTreeNode 11 72 13 [1,3,0,9,10,8,0,6,5,2] [12] [] t193530 = true := by
  decide +kernel
def t193529 : CertTree := (.conflictDup 3 5 6 9)
theorem t193529_ok : checkTreeNode 11 72 13 [1,3,0,12,8,10,9,6,5,2] [] [] t193529 = true := by
  decide +kernel
def t193528 : CertTree := (.conflictDup 1 3 6 8)
theorem t193528_ok : checkTreeNode 11 72 13 [1,3,12,0,8,10,9,6,5,2] [] [] t193528 = true := by
  decide +kernel
def t193527 : CertTree := (.dual 1 [(1,p 0x1218c6)] [])
theorem t193527_ok : checkTreeNode 11 72 13 [1,3,0,0,8,10,9,6,5,2] [12] [] t193527 = true := by
  decide +kernel
def t193526 : CertTree := (.conflictDup 4 6 6 9)
theorem t193526_ok : checkTreeNode 11 72 13 [1,3,0,10,8,12,9,6,5,2] [] [] t193526 = true := by
  decide +kernel
def t193525 : CertTree := (.conflictDup 2 4 6 10)
theorem t193525_ok : checkTreeNode 11 72 13 [1,3,12,10,8,0,9,6,5,2] [] [] t193525 = true := by
  decide +kernel
def t193524 : CertTree := (.dual 3 [(1,p 0x1e318a1c318818c2)] [])
theorem t193524_ok : checkTreeNode 11 72 13 [1,3,0,10,8,0,9,6,5,2] [12] [] t193524 = true := by
  decide +kernel
def t193523 : CertTree := (.advance 7 10 t212820)
theorem t193523_ok : checkTreeNode 11 72 13 [1,3,0,12,8,9,10,6,5,2] [] [] t193523 = true := by
  dsimp only [t193523, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t212820_ok]
  decide +kernel
def t193522 : CertTree := (.conflictDup 0 3 6 8)
theorem t193522_ok : checkTreeNode 11 72 13 [1,3,12,0,8,9,10,6,5,2] [] [] t193522 = true := by
  decide +kernel
def t193521 : CertTree := (.dual 1 [(1,p 0x1218c6)] [])
theorem t193521_ok : checkTreeNode 11 72 13 [1,3,0,0,8,9,10,6,5,2] [12] [] t193521 = true := by
  decide +kernel
def t193520 : CertTree := (.conflictDup 3 5 6 8)
theorem t193520_ok : checkTreeNode 11 72 13 [1,3,0,10,8,9,12,6,5,2] [] [] t193520 = true := by
  decide +kernel
def t193519 : CertTree := (.advance 7 10 t212819)
theorem t193519_ok : checkTreeNode 11 72 13 [1,3,12,10,8,9,0,6,5,2] [] [] t193519 = true := by
  dsimp only [t193519, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t212819_ok]
  decide +kernel
def t193518 : CertTree := (.dual 1 [(1,p 0x739c18c6)] [])
theorem t193518_ok : checkTreeNode 11 72 13 [1,3,0,10,8,9,0,6,5,2] [12] [] t193518 = true := by
  decide +kernel
def t193517 : CertTree := (.advance 7 10 t212818)
theorem t193517_ok : checkTreeNode 11 72 13 [1,3,0,9,8,12,10,6,5,2] [] [] t193517 = true := by
  dsimp only [t193517, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t212818_ok]
  decide +kernel
def t193516 : CertTree := (.conflictDup 2 4 6 9)
theorem t193516_ok : checkTreeNode 11 72 13 [1,3,12,9,8,0,10,6,5,2] [] [] t193516 = true := by
  decide +kernel
def t193515 : CertTree := (.dual 3 [(1,p 0x1e318a1c318818c2)] [])
theorem t193515_ok : checkTreeNode 11 72 13 [1,3,0,9,8,0,10,6,5,2] [12] [] t193515 = true := by
  decide +kernel
def t193514 : CertTree := (.conflictDup 4 6 6 8)
theorem t193514_ok : checkTreeNode 11 72 13 [1,3,0,9,8,10,12,6,5,2] [] [] t193514 = true := by
  decide +kernel
def t193513 : CertTree := (.advance 7 10 t212817)
theorem t193513_ok : checkTreeNode 11 72 13 [1,3,12,9,8,10,0,6,5,2] [] [] t193513 = true := by
  dsimp only [t193513, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t212817_ok]
  decide +kernel
def t193512 : CertTree := (.dual 1 [(1,p 0x739c18c6)] [])
theorem t193512_ok : checkTreeNode 11 72 13 [1,3,0,9,8,10,0,6,5,2] [12] [] t193512 = true := by
  decide +kernel
def t193511 : CertTree := (.conflictDup 4 6 6 10)
theorem t193511_ok : checkTreeNode 11 72 13 [1,3,0,8,12,10,9,6,5,2] [] [] t193511 = true := by
  decide +kernel
def t193510 : CertTree := (.conflictDup 2 4 6 9)
theorem t193510_ok : checkTreeNode 11 72 13 [1,3,12,8,0,10,9,6,5,2] [] [] t193510 = true := by
  decide +kernel
def t193509 : CertTree := (.dual 10000 [(682,p 0x1a314824418820c2),(454,p 0x1a314824418818c2),(1591,p 0xd14a40e18c4),(228,p 0x18a50e18c4),(227,p 0x294a)] [])
theorem t193509_ok : checkTreeNode 11 72 13 [1,3,0,8,0,10,9,6,5,2] [12] [] t193509 = true := by
  decide +kernel
def t193508 : CertTree := (.conflictDup 4 6 6 10)
theorem t193508_ok : checkTreeNode 11 72 13 [1,3,0,8,10,12,9,6,5,2] [] [] t193508 = true := by
  decide +kernel
def t193507 : CertTree := (.conflictDup 2 4 6 9)
theorem t193507_ok : checkTreeNode 11 72 13 [1,3,12,8,10,0,9,6,5,2] [] [] t193507 = true := by
  decide +kernel
def t193506 : CertTree := (.dual 3 [(1,p 0x1e318a1c318818c2)] [])
theorem t193506_ok : checkTreeNode 11 72 13 [1,3,0,8,10,0,9,6,5,2] [12] [] t193506 = true := by
  decide +kernel
def t193505 : CertTree := (.conflictDup 4 6 6 9)
theorem t193505_ok : checkTreeNode 11 72 13 [1,3,0,8,12,9,10,6,5,2] [] [] t193505 = true := by
  decide +kernel
def t193504 : CertTree := (.conflictDup 1 4 6 10)
theorem t193504_ok : checkTreeNode 11 72 13 [1,3,12,8,0,9,10,6,5,2] [] [] t193504 = true := by
  decide +kernel
def t193503 : CertTree := (.dual 3 [(1,p 0x1a29481c318818c2)] [])
theorem t193503_ok : checkTreeNode 11 72 13 [1,3,0,8,0,9,10,6,5,2] [12] [] t193503 = true := by
  decide +kernel
def t193502 : CertTree := (.conflictDup 3 5 6 8)
theorem t193502_ok : checkTreeNode 11 72 13 [1,3,0,8,10,9,12,6,5,2] [] [] t193502 = true := by
  decide +kernel
def t193501 : CertTree := (.advance 7 10 t212816)
theorem t193501_ok : checkTreeNode 11 72 13 [1,3,12,8,10,9,0,6,5,2] [] [] t193501 = true := by
  dsimp only [t193501, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t212816_ok]
  decide +kernel
def t193500 : CertTree := (.dual 1 [(1,p 0x739c18c6)] [])
theorem t193500_ok : checkTreeNode 11 72 13 [1,3,0,8,10,9,0,6,5,2] [12] [] t193500 = true := by
  decide +kernel
def t193499 : CertTree := (.conflictDup 4 6 6 9)
theorem t193499_ok : checkTreeNode 11 72 13 [1,3,0,8,9,12,10,6,5,2] [] [] t193499 = true := by
  decide +kernel
def t193498 : CertTree := (.conflictDup 1 4 6 10)
theorem t193498_ok : checkTreeNode 11 72 13 [1,3,12,8,9,0,10,6,5,2] [] [] t193498 = true := by
  decide +kernel
def t193497 : CertTree := (.dual 3 [(1,p 0x1e318a1c318818c2)] [])
theorem t193497_ok : checkTreeNode 11 72 13 [1,3,0,8,9,0,10,6,5,2] [12] [] t193497 = true := by
  decide +kernel
def t193496 : CertTree := (.advance 7 10 t212815)
theorem t193496_ok : checkTreeNode 11 72 13 [1,3,0,8,9,10,12,6,5,2] [] [] t193496 = true := by
  dsimp only [t193496, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t212815_ok]
  decide +kernel
def t193495 : CertTree := (.advance 7 10 t212814)
theorem t193495_ok : checkTreeNode 11 72 13 [1,3,12,8,9,10,0,6,5,2] [] [] t193495 = true := by
  dsimp only [t193495, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t212814_ok]
  decide +kernel
def t193494 : CertTree := (.dual 1 [(1,p 0x739c18c6)] [])
theorem t193494_ok : checkTreeNode 11 72 13 [1,3,0,8,9,10,0,6,5,2] [12] [] t193494 = true := by
  decide +kernel
def t164549 : CertTree := (.dual 1 [(1,p 0x63182108)] [])
theorem t164549_ok : checkTreeNode 11 72 12 [1,4,3,0,6,0,10,9,11,2] [] [] t164549 = true := by
  decide +kernel
def t164548 : CertTree := (.branch false t193569 [(3,t193570),(8,t193571)])
theorem t164548_ok : checkTreeNode 11 72 12 [1,4,3,0,6,11,10,9,0,2] [] [] t164548 = true := by
  dsimp only [t164548, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t193569_ok,t193570_ok,t193571_ok]
  decide +kernel
def t164547 : CertTree := (.conflictDup 0 4 6 8)
theorem t164547_ok : checkTreeNode 11 72 12 [1,4,3,11,6,0,10,9,0,2] [] [] t164547 = true := by
  decide +kernel
def t164546 : CertTree := (.dual 2 [(1,p 0xa4a42108)] [])
theorem t164546_ok : checkTreeNode 11 72 12 [1,4,3,0,6,0,10,9,0,2] [11] [] t164546 = true := by
  decide +kernel
def t164545 : CertTree := (.dual 1 [(1,p 0x739c2108)] [])
theorem t164545_ok : checkTreeNode 11 72 12 [1,4,3,0,6,10,0,9,11,2] [] [] t164545 = true := by
  decide +kernel
def t164544 : CertTree := (.branch false t193566 [(3,t193567),(8,t193568)])
theorem t164544_ok : checkTreeNode 11 72 12 [1,4,3,0,6,10,11,9,0,2] [] [] t164544 = true := by
  dsimp only [t164544, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t193566_ok,t193567_ok,t193568_ok]
  decide +kernel
def t164543 : CertTree := (.dual 10000 [(1667,p 0x1529282239cc),(1666,p 0xa4a439ce)] [])
theorem t164543_ok : checkTreeNode 11 72 12 [1,4,3,11,6,10,0,9,0,2] [] [] t164543 = true := by
  decide +kernel
def t164542 : CertTree := (.dual 10001 [(1667,p 0x2a525044739858841842082102),(1666,p 0x14948739c2108)] [])
theorem t164542_ok : checkTreeNode 11 72 12 [1,4,3,0,6,10,0,9,0,2] [11] [] t164542 = true := by
  decide +kernel
def t164541 : CertTree := (.dual 1 [(1,p 0x63182108)] [])
theorem t164541_ok : checkTreeNode 11 72 12 [1,4,3,0,6,0,9,10,11,2] [] [] t164541 = true := by
  decide +kernel
def t164540 : CertTree := (.branch false t193563 [(3,t193564),(8,t193565)])
theorem t164540_ok : checkTreeNode 11 72 12 [1,4,3,0,6,11,9,10,0,2] [] [] t164540 = true := by
  dsimp only [t164540, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t193563_ok,t193564_ok,t193565_ok]
  decide +kernel
def t164539 : CertTree := (.conflictDup 0 4 6 8)
theorem t164539_ok : checkTreeNode 11 72 12 [1,4,3,11,6,0,9,10,0,2] [] [] t164539 = true := by
  decide +kernel
def t164538 : CertTree := (.dual 2 [(1,p 0xa4a42108)] [])
theorem t164538_ok : checkTreeNode 11 72 12 [1,4,3,0,6,0,9,10,0,2] [11] [] t164538 = true := by
  decide +kernel
def t164537 : CertTree := (.dual 1 [(1,p 0x84202108)] [])
theorem t164537_ok : checkTreeNode 11 72 12 [1,4,3,0,6,10,9,0,11,2] [] [] t164537 = true := by
  decide +kernel
def t164536 : CertTree := (.branch false t193560 [(3,t193561),(8,t193562)])
theorem t164536_ok : checkTreeNode 11 72 12 [1,4,3,0,6,10,9,11,0,2] [] [] t164536 = true := by
  dsimp only [t164536, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t193560_ok,t193561_ok,t193562_ok]
  decide +kernel
def t164535 : CertTree := (.conflictDup 0 4 5 7)
theorem t164535_ok : checkTreeNode 11 72 12 [1,4,3,11,6,10,9,0,0,2] [] [] t164535 = true := by
  decide +kernel
def t164534 : CertTree := (.dual 2 [(1,p 0xa4a42108)] [])
theorem t164534_ok : checkTreeNode 11 72 12 [1,4,3,0,6,10,9,0,0,2] [11] [] t164534 = true := by
  decide +kernel
def t164533 : CertTree := (.dual 1 [(1,p 0x739c2108)] [])
theorem t164533_ok : checkTreeNode 11 72 12 [1,4,3,0,6,9,0,10,11,2] [] [] t164533 = true := by
  decide +kernel
def t164532 : CertTree := (.branch false t193557 [(3,t193558),(8,t193559)])
theorem t164532_ok : checkTreeNode 11 72 12 [1,4,3,0,6,9,11,10,0,2] [] [] t164532 = true := by
  dsimp only [t164532, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t193557_ok,t193558_ok,t193559_ok]
  decide +kernel
def t164531 : CertTree := (.dual 10000 [(1667,p 0x1529282239cc),(1666,p 0xa4a439ce)] [])
theorem t164531_ok : checkTreeNode 11 72 12 [1,4,3,11,6,9,0,10,0,2] [] [] t164531 = true := by
  decide +kernel
def t164530 : CertTree := (.dual 10001 [(1667,p 0x2a525044739858841842082102),(1666,p 0x14948739c2108)] [])
theorem t164530_ok : checkTreeNode 11 72 12 [1,4,3,0,6,9,0,10,0,2] [11] [] t164530 = true := by
  decide +kernel
def t164529 : CertTree := (.dual 2 [(1,p 0x2108122106)] [])
theorem t164529_ok : checkTreeNode 11 72 12 [1,4,3,0,6,9,10,0,11,2] [] [] t164529 = true := by
  decide +kernel
def t164528 : CertTree := (.branch false t193554 [(3,t193555),(8,t193556)])
theorem t164528_ok : checkTreeNode 11 72 12 [1,4,3,0,6,9,10,11,0,2] [] [] t164528 = true := by
  dsimp only [t164528, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t193554_ok,t193555_ok,t193556_ok]
  decide +kernel
def t164527 : CertTree := (.conflictDup 0 4 5 7)
theorem t164527_ok : checkTreeNode 11 72 12 [1,4,3,11,6,9,10,0,0,2] [] [] t164527 = true := by
  decide +kernel
def t164526 : CertTree := (.dual 2 [(1,p 0xa4a42108)] [])
theorem t164526_ok : checkTreeNode 11 72 12 [1,4,3,0,6,9,10,0,0,2] [11] [] t164526 = true := by
  decide +kernel
def t164525 : CertTree := (.branch false t193551 [(2,t193552),(4,t193553)])
theorem t164525_ok : checkTreeNode 11 72 12 [1,3,0,10,0,9,8,6,5,2] [] [] t164525 = true := by
  dsimp only [t164525, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t193551_ok,t193552_ok,t193553_ok]
  decide +kernel
def t164524 : CertTree := (.branch false t193548 [(2,t193549),(4,t193550)])
theorem t164524_ok : checkTreeNode 11 72 12 [1,3,0,9,0,10,8,6,5,2] [] [] t164524 = true := by
  dsimp only [t164524, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t193548_ok,t193549_ok,t193550_ok]
  decide +kernel
def t164523 : CertTree := (.branch false t193545 [(2,t193546),(3,t193547)])
theorem t164523_ok : checkTreeNode 11 72 12 [1,3,0,0,10,8,9,6,5,2] [] [] t164523 = true := by
  dsimp only [t164523, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t193545_ok,t193546_ok,t193547_ok]
  decide +kernel
def t164522 : CertTree := (.branch false t193542 [(2,t193543),(4,t193544)])
theorem t164522_ok : checkTreeNode 11 72 12 [1,3,0,10,0,8,9,6,5,2] [] [] t164522 = true := by
  dsimp only [t164522, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t193542_ok,t193543_ok,t193544_ok]
  decide +kernel
def t164521 : CertTree := (.branch false t193539 [(2,t193540),(3,t193541)])
theorem t164521_ok : checkTreeNode 11 72 12 [1,3,0,0,9,8,10,6,5,2] [] [] t164521 = true := by
  dsimp only [t164521, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t193539_ok,t193540_ok,t193541_ok]
  decide +kernel
def t164520 : CertTree := (.branch false t193536 [(2,t193537),(6,t193538)])
theorem t164520_ok : checkTreeNode 11 72 12 [1,3,0,10,9,8,0,6,5,2] [] [] t164520 = true := by
  dsimp only [t164520, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t193536_ok,t193537_ok,t193538_ok]
  decide +kernel
def t164519 : CertTree := (.branch false t193533 [(2,t193534),(4,t193535)])
theorem t164519_ok : checkTreeNode 11 72 12 [1,3,0,9,0,8,10,6,5,2] [] [] t164519 = true := by
  dsimp only [t164519, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t193533_ok,t193534_ok,t193535_ok]
  decide +kernel
def t164518 : CertTree := (.branch false t193530 [(2,t193531),(6,t193532)])
theorem t164518_ok : checkTreeNode 11 72 12 [1,3,0,9,10,8,0,6,5,2] [] [] t164518 = true := by
  dsimp only [t164518, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t193530_ok,t193531_ok,t193532_ok]
  decide +kernel
def t164517 : CertTree := (.branch false t193527 [(2,t193528),(3,t193529)])
theorem t164517_ok : checkTreeNode 11 72 12 [1,3,0,0,8,10,9,6,5,2] [] [] t164517 = true := by
  dsimp only [t164517, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t193527_ok,t193528_ok,t193529_ok]
  decide +kernel
def t164516 : CertTree := (.branch false t193524 [(2,t193525),(5,t193526)])
theorem t164516_ok : checkTreeNode 11 72 12 [1,3,0,10,8,0,9,6,5,2] [] [] t164516 = true := by
  dsimp only [t164516, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t193524_ok,t193525_ok,t193526_ok]
  decide +kernel
def t164515 : CertTree := (.branch false t193521 [(2,t193522),(3,t193523)])
theorem t164515_ok : checkTreeNode 11 72 12 [1,3,0,0,8,9,10,6,5,2] [] [] t164515 = true := by
  dsimp only [t164515, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t193521_ok,t193522_ok,t193523_ok]
  decide +kernel
def t164514 : CertTree := (.branch false t193518 [(2,t193519),(6,t193520)])
theorem t164514_ok : checkTreeNode 11 72 12 [1,3,0,10,8,9,0,6,5,2] [] [] t164514 = true := by
  dsimp only [t164514, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t193518_ok,t193519_ok,t193520_ok]
  decide +kernel
def t164513 : CertTree := (.branch false t193515 [(2,t193516),(5,t193517)])
theorem t164513_ok : checkTreeNode 11 72 12 [1,3,0,9,8,0,10,6,5,2] [] [] t164513 = true := by
  dsimp only [t164513, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t193515_ok,t193516_ok,t193517_ok]
  decide +kernel
def t164512 : CertTree := (.branch false t193512 [(2,t193513),(6,t193514)])
theorem t164512_ok : checkTreeNode 11 72 12 [1,3,0,9,8,10,0,6,5,2] [] [] t164512 = true := by
  dsimp only [t164512, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t193512_ok,t193513_ok,t193514_ok]
  decide +kernel
def t164511 : CertTree := (.branch false t193509 [(2,t193510),(4,t193511)])
theorem t164511_ok : checkTreeNode 11 72 12 [1,3,0,8,0,10,9,6,5,2] [] [] t164511 = true := by
  dsimp only [t164511, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t193509_ok,t193510_ok,t193511_ok]
  decide +kernel
def t164510 : CertTree := (.branch false t193506 [(2,t193507),(5,t193508)])
theorem t164510_ok : checkTreeNode 11 72 12 [1,3,0,8,10,0,9,6,5,2] [] [] t164510 = true := by
  dsimp only [t164510, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t193506_ok,t193507_ok,t193508_ok]
  decide +kernel
def t164509 : CertTree := (.branch false t193503 [(2,t193504),(4,t193505)])
theorem t164509_ok : checkTreeNode 11 72 12 [1,3,0,8,0,9,10,6,5,2] [] [] t164509 = true := by
  dsimp only [t164509, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t193503_ok,t193504_ok,t193505_ok]
  decide +kernel
def t164508 : CertTree := (.branch false t193500 [(2,t193501),(6,t193502)])
theorem t164508_ok : checkTreeNode 11 72 12 [1,3,0,8,10,9,0,6,5,2] [] [] t164508 = true := by
  dsimp only [t164508, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t193500_ok,t193501_ok,t193502_ok]
  decide +kernel
def t164507 : CertTree := (.branch false t193497 [(2,t193498),(5,t193499)])
theorem t164507_ok : checkTreeNode 11 72 12 [1,3,0,8,9,0,10,6,5,2] [] [] t164507 = true := by
  dsimp only [t164507, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t193497_ok,t193498_ok,t193499_ok]
  decide +kernel
def t164506 : CertTree := (.branch false t193494 [(2,t193495),(6,t193496)])
theorem t164506_ok : checkTreeNode 11 72 12 [1,3,0,8,9,10,0,6,5,2] [] [] t164506 = true := by
  dsimp only [t164506, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t193494_ok,t193495_ok,t193496_ok]
  decide +kernel
def t127983 : CertTree := (.dual 1 [(1,p 0x3c63182108)] [])
theorem t127983_ok : checkTreeNode 11 72 11 [1,4,3,0,6,0,0,9,10,2] [] [] t127983 = true := by
  decide +kernel
def t127982 : CertTree := (.branch false t164546 [(3,t164547),(5,t164548),(8,t164549)])
theorem t127982_ok : checkTreeNode 11 72 11 [1,4,3,0,6,0,10,9,0,2] [] [] t127982 = true := by
  dsimp only [t127982, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t164546_ok,t164547_ok,t164548_ok,t164549_ok]
  decide +kernel
def t127981 : CertTree := (.branch false t164542 [(3,t164543),(6,t164544),(8,t164545)])
theorem t127981_ok : checkTreeNode 11 72 11 [1,4,3,0,6,10,0,9,0,2] [] [] t127981 = true := by
  dsimp only [t127981, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t164542_ok,t164543_ok,t164544_ok,t164545_ok]
  decide +kernel
def t127980 : CertTree := (.dual 4 [(1,p 0x54a4a089e318a)] [])
theorem t127980_ok : checkTreeNode 11 72 11 [1,4,3,10,6,0,0,9,0,2] [] [] t127980 = true := by
  decide +kernel
def t127979 : CertTree := (.dual 10001 [(667,p 0xa94941544831468a41852082902),(666,p 0x54a4a099e398a2c520c2904),(1334,p 0xa4a479a318a)] [])
theorem t127979_ok : checkTreeNode 11 72 11 [1,4,3,0,6,0,0,9,0,2] [10] [] t127979 = true := by
  decide +kernel
def t127978 : CertTree := (.dual 1 [(1,p 0x1084063182108)] [])
theorem t127978_ok : checkTreeNode 11 72 11 [1,4,3,0,6,0,9,0,10,2] [] [] t127978 = true := by
  decide +kernel
def t127977 : CertTree := (.branch false t164538 [(3,t164539),(5,t164540),(8,t164541)])
theorem t127977_ok : checkTreeNode 11 72 11 [1,4,3,0,6,0,9,10,0,2] [] [] t127977 = true := by
  dsimp only [t127977, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t164538_ok,t164539_ok,t164540_ok,t164541_ok]
  decide +kernel
def t127976 : CertTree := (.branch false t164534 [(3,t164535),(7,t164536),(8,t164537)])
theorem t127976_ok : checkTreeNode 11 72 11 [1,4,3,0,6,10,9,0,0,2] [] [] t127976 = true := by
  dsimp only [t127976, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t164534_ok,t164535_ok,t164536_ok,t164537_ok]
  decide +kernel
def t127975 : CertTree := (.dual 10001 [(345,p 0x2aa94839120c50c620630c3184),(1034,p 0x55525071e398a),(1380,p 0x1521081a318a)] [])
theorem t127975_ok : checkTreeNode 11 72 11 [1,4,3,10,6,0,9,0,0,2] [] [] t127975 = true := by
  decide +kernel
def t127974 : CertTree := (.dual 10001 [(667,p 0xaaa520e44831468a41852082902),(666,p 0x55525071e398a2c520c2904),(1334,p 0x1521081a318a)] [])
theorem t127974_ok : checkTreeNode 11 72 11 [1,4,3,0,6,0,9,0,0,2] [10] [] t127974 = true := by
  decide +kernel
def t127973 : CertTree := (.dual 2 [(1,p 0x111ce7122106)] [])
theorem t127973_ok : checkTreeNode 11 72 11 [1,4,3,0,6,9,0,0,10,2] [] [] t127973 = true := by
  decide +kernel
def t127972 : CertTree := (.branch false t164530 [(3,t164531),(6,t164532),(8,t164533)])
theorem t127972_ok : checkTreeNode 11 72 11 [1,4,3,0,6,9,0,10,0,2] [] [] t127972 = true := by
  dsimp only [t127972, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t164530_ok,t164531_ok,t164532_ok,t164533_ok]
  decide +kernel
def t127971 : CertTree := (.branch false t164526 [(3,t164527),(7,t164528),(8,t164529)])
theorem t127971_ok : checkTreeNode 11 72 11 [1,4,3,0,6,9,10,0,0,2] [] [] t127971 = true := by
  dsimp only [t127971, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t164526_ok,t164527_ok,t164528_ok,t164529_ok]
  decide +kernel
def t127970 : CertTree := (.dual 2 [(1,p 0x2a89e39cc)] [])
theorem t127970_ok : checkTreeNode 11 72 11 [1,4,3,10,6,9,0,0,0,2] [] [] t127970 = true := by
  decide +kernel
def t127969 : CertTree := (.dual 10000 [(667,p 0xaaaa90730839468a41852082902),(666,p 0x5554c739839ca2c520c2904),(1334,p 0xaa239ce)] [])
theorem t127969_ok : checkTreeNode 11 72 11 [1,4,3,0,6,9,0,0,0,2] [10] [] t127969 = true := by
  decide +kernel
def t127968 : CertTree := (.conflictDup 4 6 6 9)
theorem t127968_ok : checkTreeNode 11 72 11 [1,3,0,0,10,9,8,6,5,2] [] [] t127968 = true := by
  decide +kernel
def t127967 : CertTree := (.advance 7 9 t164525)
theorem t127967_ok : checkTreeNode 11 72 11 [1,3,0,10,0,9,8,6,5,2] [] [] t127967 = true := by
  dsimp only [t127967, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t164525_ok]
  decide +kernel
def t127966 : CertTree := (.conflictDup 1 3 7 10)
theorem t127966_ok : checkTreeNode 11 72 11 [1,3,10,0,0,9,8,6,5,2] [] [] t127966 = true := by
  decide +kernel
def t127965 : CertTree := (.dual 30 [(1,p 0x44f34518828c2),(2,p 0x3cd2c418820c2),(2,p 0x34b1c318818c2),(1,p 0x162108)] [])
theorem t127965_ok : checkTreeNode 11 72 11 [1,3,0,0,0,9,8,6,5,2] [10] [] t127965 = true := by
  decide +kernel
def t127964 : CertTree := (.conflictDup 4 6 6 9)
theorem t127964_ok : checkTreeNode 11 72 11 [1,3,0,0,9,10,8,6,5,2] [] [] t127964 = true := by
  decide +kernel
def t127963 : CertTree := (.conflictDup 3 5 6 9)
theorem t127963_ok : checkTreeNode 11 72 11 [1,3,0,10,9,0,8,6,5,2] [] [] t127963 = true := by
  decide +kernel
def t127962 : CertTree := (.conflictDup 1 3 7 10)
theorem t127962_ok : checkTreeNode 11 72 11 [1,3,10,0,9,0,8,6,5,2] [] [] t127962 = true := by
  decide +kernel
def t127961 : CertTree := (.dual 1 [(1,p 0x631818c6)] [])
theorem t127961_ok : checkTreeNode 11 72 11 [1,3,0,0,9,0,8,6,5,2] [10] [] t127961 = true := by
  decide +kernel
def t127960 : CertTree := (.advance 7 9 t164524)
theorem t127960_ok : checkTreeNode 11 72 11 [1,3,0,9,0,10,8,6,5,2] [] [] t127960 = true := by
  dsimp only [t127960, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t164524_ok]
  decide +kernel
def t127959 : CertTree := (.conflictDup 3 5 6 9)
theorem t127959_ok : checkTreeNode 11 72 11 [1,3,0,9,10,0,8,6,5,2] [] [] t127959 = true := by
  decide +kernel
def t127958 : CertTree := (.conflictDup 1 3 7 10)
theorem t127958_ok : checkTreeNode 11 72 11 [1,3,10,9,0,0,8,6,5,2] [] [] t127958 = true := by
  decide +kernel
def t127957 : CertTree := (.dual 10002 [(1667,p 0x89a314824418820c2),(1666,p 0x1a294a)] [])
theorem t127957_ok : checkTreeNode 11 72 11 [1,3,0,9,0,0,8,6,5,2] [10] [] t127957 = true := by
  decide +kernel
def t127956 : CertTree := (.advance 7 9 t164523)
theorem t127956_ok : checkTreeNode 11 72 11 [1,3,0,0,10,8,9,6,5,2] [] [] t127956 = true := by
  dsimp only [t127956, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t164523_ok]
  decide +kernel
def t127955 : CertTree := (.advance 7 9 t164522)
theorem t127955_ok : checkTreeNode 11 72 11 [1,3,0,10,0,8,9,6,5,2] [] [] t127955 = true := by
  dsimp only [t127955, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t164522_ok]
  decide +kernel
def t127954 : CertTree := (.conflictDup 1 3 7 10)
theorem t127954_ok : checkTreeNode 11 72 11 [1,3,10,0,0,8,9,6,5,2] [] [] t127954 = true := by
  decide +kernel
def t127953 : CertTree := (.dual 4 [(1,p 0x3cb24318818c2)] [])
theorem t127953_ok : checkTreeNode 11 72 11 [1,3,0,0,0,8,9,6,5,2] [10] [] t127953 = true := by
  decide +kernel
def t127952 : CertTree := (.advance 7 9 t164521)
theorem t127952_ok : checkTreeNode 11 72 11 [1,3,0,0,9,8,10,6,5,2] [] [] t127952 = true := by
  dsimp only [t127952, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t164521_ok]
  decide +kernel
def t127951 : CertTree := (.advance 7 9 t164520)
theorem t127951_ok : checkTreeNode 11 72 11 [1,3,0,10,9,8,0,6,5,2] [] [] t127951 = true := by
  dsimp only [t127951, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t164520_ok]
  decide +kernel
def t127950 : CertTree := (.conflictDup 1 3 7 10)
theorem t127950_ok : checkTreeNode 11 72 11 [1,3,10,0,9,8,0,6,5,2] [] [] t127950 = true := by
  decide +kernel
def t127949 : CertTree := (.dual 10000 [(3333,p 0x111ce61218c6),(6667,p 0x1218c6)] [])
theorem t127949_ok : checkTreeNode 11 72 11 [1,3,0,0,9,8,0,6,5,2] [10] [] t127949 = true := by
  decide +kernel
def t127948 : CertTree := (.advance 7 9 t164519)
theorem t127948_ok : checkTreeNode 11 72 11 [1,3,0,9,0,8,10,6,5,2] [] [] t127948 = true := by
  dsimp only [t127948, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t164519_ok]
  decide +kernel
def t127947 : CertTree := (.advance 7 9 t164518)
theorem t127947_ok : checkTreeNode 11 72 11 [1,3,0,9,10,8,0,6,5,2] [] [] t127947 = true := by
  dsimp only [t127947, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t164518_ok]
  decide +kernel
def t127946 : CertTree := (.conflictDup 1 3 7 10)
theorem t127946_ok : checkTreeNode 11 72 11 [1,3,10,9,0,8,0,6,5,2] [] [] t127946 = true := by
  decide +kernel
def t127945 : CertTree := (.dual 3 [(1,p 0x111ce61a29481c318818c2)] [])
theorem t127945_ok : checkTreeNode 11 72 11 [1,3,0,9,0,8,0,6,5,2] [10] [] t127945 = true := by
  decide +kernel
def t127944 : CertTree := (.advance 7 9 t164517)
theorem t127944_ok : checkTreeNode 11 72 11 [1,3,0,0,8,10,9,6,5,2] [] [] t127944 = true := by
  dsimp only [t127944, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t164517_ok]
  decide +kernel
def t127943 : CertTree := (.advance 7 9 t164516)
theorem t127943_ok : checkTreeNode 11 72 11 [1,3,0,10,8,0,9,6,5,2] [] [] t127943 = true := by
  dsimp only [t127943, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t164516_ok]
  decide +kernel
def t127942 : CertTree := (.conflictDup 1 3 7 10)
theorem t127942_ok : checkTreeNode 11 72 11 [1,3,10,0,8,0,9,6,5,2] [] [] t127942 = true := by
  decide +kernel
def t127941 : CertTree := (.dual 10000 [(3333,p 0x68c628b1c318818c2),(3334,p 0x63182108)] [])
theorem t127941_ok : checkTreeNode 11 72 11 [1,3,0,0,8,0,9,6,5,2] [10] [] t127941 = true := by
  decide +kernel
def t127940 : CertTree := (.advance 7 9 t164515)
theorem t127940_ok : checkTreeNode 11 72 11 [1,3,0,0,8,9,10,6,5,2] [] [] t127940 = true := by
  dsimp only [t127940, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t164515_ok]
  decide +kernel
def t127939 : CertTree := (.advance 7 9 t164514)
theorem t127939_ok : checkTreeNode 11 72 11 [1,3,0,10,8,9,0,6,5,2] [] [] t127939 = true := by
  dsimp only [t127939, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t164514_ok]
  decide +kernel
def t127938 : CertTree := (.conflictDup 1 3 7 10)
theorem t127938_ok : checkTreeNode 11 72 11 [1,3,10,0,8,9,0,6,5,2] [] [] t127938 = true := by
  decide +kernel
def t127937 : CertTree := (.dual 10000 [(3333,p 0x111ce61218c6),(6667,p 0x1218c6)] [])
theorem t127937_ok : checkTreeNode 11 72 11 [1,3,0,0,8,9,0,6,5,2] [10] [] t127937 = true := by
  decide +kernel
def t127936 : CertTree := (.advance 7 9 t164513)
theorem t127936_ok : checkTreeNode 11 72 11 [1,3,0,9,8,0,10,6,5,2] [] [] t127936 = true := by
  dsimp only [t127936, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t164513_ok]
  decide +kernel
def t127935 : CertTree := (.advance 7 9 t164512)
theorem t127935_ok : checkTreeNode 11 72 11 [1,3,0,9,8,10,0,6,5,2] [] [] t127935 = true := by
  dsimp only [t127935, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t164512_ok]
  decide +kernel
def t127934 : CertTree := (.conflictDup 1 3 7 10)
theorem t127934_ok : checkTreeNode 11 72 11 [1,3,10,9,8,0,0,6,5,2] [] [] t127934 = true := by
  decide +kernel
def t127933 : CertTree := (.dual 10000 [(3333,p 0x79a318a1c318818c2),(3334,p 0x1e318c)] [])
theorem t127933_ok : checkTreeNode 11 72 11 [1,3,0,9,8,0,0,6,5,2] [10] [] t127933 = true := by
  decide +kernel
def t127932 : CertTree := (.advance 7 9 t164511)
theorem t127932_ok : checkTreeNode 11 72 11 [1,3,0,8,0,10,9,6,5,2] [] [] t127932 = true := by
  dsimp only [t127932, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t164511_ok]
  decide +kernel
def t127931 : CertTree := (.advance 7 9 t164510)
theorem t127931_ok : checkTreeNode 11 72 11 [1,3,0,8,10,0,9,6,5,2] [] [] t127931 = true := by
  dsimp only [t127931, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t164510_ok]
  decide +kernel
def t127930 : CertTree := (.conflictDup 1 3 7 10)
theorem t127930_ok : checkTreeNode 11 72 11 [1,3,10,8,0,0,9,6,5,2] [] [] t127930 = true := by
  decide +kernel
def t127929 : CertTree := (.dual 10002 [(1667,p 0x89a314824418820c2),(1666,p 0x1a294a)] [])
theorem t127929_ok : checkTreeNode 11 72 11 [1,3,0,8,0,0,9,6,5,2] [10] [] t127929 = true := by
  decide +kernel
def t127928 : CertTree := (.advance 7 9 t164509)
theorem t127928_ok : checkTreeNode 11 72 11 [1,3,0,8,0,9,10,6,5,2] [] [] t127928 = true := by
  dsimp only [t127928, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t164509_ok]
  decide +kernel
def t127927 : CertTree := (.advance 7 9 t164508)
theorem t127927_ok : checkTreeNode 11 72 11 [1,3,0,8,10,9,0,6,5,2] [] [] t127927 = true := by
  dsimp only [t127927, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t164508_ok]
  decide +kernel
def t127926 : CertTree := (.conflictDup 1 3 7 10)
theorem t127926_ok : checkTreeNode 11 72 11 [1,3,10,8,0,9,0,6,5,2] [] [] t127926 = true := by
  decide +kernel
def t127925 : CertTree := (.dual 6 [(1,p 0x1520e61a314824418820c2)] [])
theorem t127925_ok : checkTreeNode 11 72 11 [1,3,0,8,0,9,0,6,5,2] [10] [] t127925 = true := by
  decide +kernel
def t127924 : CertTree := (.advance 7 9 t164507)
theorem t127924_ok : checkTreeNode 11 72 11 [1,3,0,8,9,0,10,6,5,2] [] [] t127924 = true := by
  dsimp only [t127924, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t164507_ok]
  decide +kernel
def t127923 : CertTree := (.advance 7 9 t164506)
theorem t127923_ok : checkTreeNode 11 72 11 [1,3,0,8,9,10,0,6,5,2] [] [] t127923 = true := by
  dsimp only [t127923, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t164506_ok]
  decide +kernel
def t127922 : CertTree := (.conflictDup 1 3 7 10)
theorem t127922_ok : checkTreeNode 11 72 11 [1,3,10,8,9,0,0,6,5,2] [] [] t127922 = true := by
  decide +kernel
def t127921 : CertTree := (.dual 10000 [(3333,p 0x79a318a1c318818c2),(3334,p 0x1e318c)] [])
theorem t127921_ok : checkTreeNode 11 72 11 [1,3,0,8,9,0,0,6,5,2] [10] [] t127921 = true := by
  decide +kernel
def t88472 : CertTree := (.dual 2 [(1,p 0x44f18c6122106),(1,p 0x89e318c)] [])
theorem t88472_ok : checkTreeNode 11 72 10 [1,4,3,0,6,0,0,0,9,2] [] [] t88472 = true := by
  decide +kernel
def t88471 : CertTree := (.branch false t127979 [(3,t127980),(5,t127981),(6,t127982),(8,t127983)])
theorem t88471_ok : checkTreeNode 11 72 10 [1,4,3,0,6,0,0,9,0,2] [] [] t88471 = true := by
  dsimp only [t88471, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t127979_ok,t127980_ok,t127981_ok,t127982_ok,t127983_ok]
  decide +kernel
def t88470 : CertTree := (.branch false t127974 [(3,t127975),(5,t127976),(7,t127977),(8,t127978)])
theorem t88470_ok : checkTreeNode 11 72 10 [1,4,3,0,6,0,9,0,0,2] [] [] t88470 = true := by
  dsimp only [t88470, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t127974_ok,t127975_ok,t127976_ok,t127977_ok,t127978_ok]
  decide +kernel
def t88469 : CertTree := (.branch false t127969 [(3,t127970),(6,t127971),(7,t127972),(8,t127973)])
theorem t88469_ok : checkTreeNode 11 72 10 [1,4,3,0,6,9,0,0,0,2] [] [] t88469 = true := by
  dsimp only [t88469, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t127969_ok,t127970_ok,t127971_ok,t127972_ok,t127973_ok]
  decide +kernel
def t88468 : CertTree := (.dual 10001 [(667,p 0x155554483143188),(666,p 0xaaa99e398a),(1334,p 0xaa279a318a)] [])
theorem t88468_ok : checkTreeNode 11 72 10 [1,4,3,9,6,0,0,0,0,2] [] [] t88468 = true := by
  decide +kernel
def t88467 : CertTree := (.dual 10001 [(667,p 0x1555544831468a41852082902),(666,p 0xaaa99e398a2c520c2904),(1334,p 0xaa279a318a)] [])
theorem t88467_ok : checkTreeNode 11 72 10 [1,4,3,0,6,0,0,0,0,2] [9] [] t88467 = true := by
  decide +kernel
def t88466 : CertTree := (.branch false t127965 [(2,t127966),(3,t127967),(4,t127968)])
theorem t88466_ok : checkTreeNode 11 72 10 [1,3,0,0,0,9,8,6,5,2] [] [] t88466 = true := by
  dsimp only [t88466, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t127965_ok,t127966_ok,t127967_ok,t127968_ok]
  decide +kernel
def t88465 : CertTree := (.branch false t127961 [(2,t127962),(3,t127963),(5,t127964)])
theorem t88465_ok : checkTreeNode 11 72 10 [1,3,0,0,9,0,8,6,5,2] [] [] t88465 = true := by
  dsimp only [t88465, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t127961_ok,t127962_ok,t127963_ok,t127964_ok]
  decide +kernel
def t88464 : CertTree := (.branch false t127957 [(2,t127958),(4,t127959),(5,t127960)])
theorem t88464_ok : checkTreeNode 11 72 10 [1,3,0,9,0,0,8,6,5,2] [] [] t88464 = true := by
  dsimp only [t88464, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t127957_ok,t127958_ok,t127959_ok,t127960_ok]
  decide +kernel
def t88463 : CertTree := (.conflictDup 0 3 7 10)
theorem t88463_ok : checkTreeNode 11 72 10 [1,3,9,0,0,0,8,6,5,2] [] [] t88463 = true := by
  decide +kernel
def t88462 : CertTree := (.dual 1 [(1,p 0x6962108)] [])
theorem t88462_ok : checkTreeNode 11 72 10 [1,3,0,0,0,0,8,6,5,2] [9] [] t88462 = true := by
  decide +kernel
def t88461 : CertTree := (.branch false t127953 [(2,t127954),(3,t127955),(4,t127956)])
theorem t88461_ok : checkTreeNode 11 72 10 [1,3,0,0,0,8,9,6,5,2] [] [] t88461 = true := by
  dsimp only [t88461, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t127953_ok,t127954_ok,t127955_ok,t127956_ok]
  decide +kernel
def t88460 : CertTree := (.branch false t127949 [(2,t127950),(3,t127951),(6,t127952)])
theorem t88460_ok : checkTreeNode 11 72 10 [1,3,0,0,9,8,0,6,5,2] [] [] t88460 = true := by
  dsimp only [t88460, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t127949_ok,t127950_ok,t127951_ok,t127952_ok]
  decide +kernel
def t88459 : CertTree := (.branch false t127945 [(2,t127946),(4,t127947),(6,t127948)])
theorem t88459_ok : checkTreeNode 11 72 10 [1,3,0,9,0,8,0,6,5,2] [] [] t88459 = true := by
  dsimp only [t88459, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t127945_ok,t127946_ok,t127947_ok,t127948_ok]
  decide +kernel
def t88458 : CertTree := (.conflictDup 0 3 7 10)
theorem t88458_ok : checkTreeNode 11 72 10 [1,3,9,0,0,8,0,6,5,2] [] [] t88458 = true := by
  decide +kernel
def t88457 : CertTree := (.dual 10000 [(1429,p 0x2239cc34b24318818c2),(1428,p 0x1e39cc3491c318818c2),(2857,p 0x1ce7162108)] [])
theorem t88457_ok : checkTreeNode 11 72 10 [1,3,0,0,0,8,0,6,5,2] [9] [] t88457 = true := by
  decide +kernel
def t88456 : CertTree := (.branch false t127941 [(2,t127942),(3,t127943),(5,t127944)])
theorem t88456_ok : checkTreeNode 11 72 10 [1,3,0,0,8,0,9,6,5,2] [] [] t88456 = true := by
  dsimp only [t88456, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t127941_ok,t127942_ok,t127943_ok,t127944_ok]
  decide +kernel
def t88455 : CertTree := (.branch false t127937 [(2,t127938),(3,t127939),(6,t127940)])
theorem t88455_ok : checkTreeNode 11 72 10 [1,3,0,0,8,9,0,6,5,2] [] [] t88455 = true := by
  dsimp only [t88455, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t127937_ok,t127938_ok,t127939_ok,t127940_ok]
  decide +kernel
def t88454 : CertTree := (.branch false t127933 [(2,t127934),(5,t127935),(6,t127936)])
theorem t88454_ok : checkTreeNode 11 72 10 [1,3,0,9,8,0,0,6,5,2] [] [] t88454 = true := by
  dsimp only [t88454, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t127933_ok,t127934_ok,t127935_ok,t127936_ok]
  decide +kernel
def t88453 : CertTree := (.conflictDup 0 3 7 10)
theorem t88453_ok : checkTreeNode 11 72 10 [1,3,9,0,8,0,0,6,5,2] [] [] t88453 = true := by
  decide +kernel
def t88452 : CertTree := (.dual 10001 [(1429,p 0x2678c628b24318818c2),(1428,p 0x1e68c628b1c318818c2),(2857,p 0x3c63182108)] [])
theorem t88452_ok : checkTreeNode 11 72 10 [1,3,0,0,8,0,0,6,5,2] [9] [] t88452 = true := by
  decide +kernel
def t88451 : CertTree := (.branch false t127929 [(2,t127930),(4,t127931),(5,t127932)])
theorem t88451_ok : checkTreeNode 11 72 10 [1,3,0,8,0,0,9,6,5,2] [] [] t88451 = true := by
  dsimp only [t88451, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t127929_ok,t127930_ok,t127931_ok,t127932_ok]
  decide +kernel
def t88450 : CertTree := (.branch false t127925 [(2,t127926),(4,t127927),(6,t127928)])
theorem t88450_ok : checkTreeNode 11 72 10 [1,3,0,8,0,9,0,6,5,2] [] [] t88450 = true := by
  dsimp only [t88450, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t127925_ok,t127926_ok,t127927_ok,t127928_ok]
  decide +kernel
def t88449 : CertTree := (.branch false t127921 [(2,t127922),(5,t127923),(6,t127924)])
theorem t88449_ok : checkTreeNode 11 72 10 [1,3,0,8,9,0,0,6,5,2] [] [] t88449 = true := by
  dsimp only [t88449, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t127921_ok,t127922_ok,t127923_ok,t127924_ok]
  decide +kernel
def t88448 : CertTree := (.conflictDup 0 3 7 10)
theorem t88448_ok : checkTreeNode 11 72 10 [1,3,9,8,0,0,0,6,5,2] [] [] t88448 = true := by
  decide +kernel
def t88447 : CertTree := (.dual 10002 [(1667,p 0x2679a314824418820c2),(3333,p 0x79a294a)] [])
theorem t88447_ok : checkTreeNode 11 72 10 [1,3,0,8,0,0,0,6,5,2] [9] [] t88447 = true := by
  decide +kernel
def t53015 : CertTree := (.branch false t88467 [(3,t88468),(5,t88469),(6,t88470),(7,t88471),(8,t88472)])
theorem t53015_ok : checkTreeNode 11 72 9 [1,4,3,0,6,0,0,0,0,2] [] [] t53015 = true := by
  dsimp only [t53015, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t88467_ok,t88468_ok,t88469_ok,t88470_ok,t88471_ok,t88472_ok]
  decide +kernel
def t53014 : CertTree := (.branch false t88462 [(2,t88463),(3,t88464),(4,t88465),(5,t88466)])
theorem t53014_ok : checkTreeNode 11 72 9 [1,3,0,0,0,0,8,6,5,2] [] [] t53014 = true := by
  dsimp only [t53014, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t88462_ok,t88463_ok,t88464_ok,t88465_ok,t88466_ok]
  decide +kernel
def t53013 : CertTree := (.branch false t88457 [(2,t88458),(3,t88459),(4,t88460),(6,t88461)])
theorem t53013_ok : checkTreeNode 11 72 9 [1,3,0,0,0,8,0,6,5,2] [] [] t53013 = true := by
  dsimp only [t53013, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t88457_ok,t88458_ok,t88459_ok,t88460_ok,t88461_ok]
  decide +kernel
def t53012 : CertTree := (.branch false t88452 [(2,t88453),(3,t88454),(5,t88455),(6,t88456)])
theorem t53012_ok : checkTreeNode 11 72 9 [1,3,0,0,8,0,0,6,5,2] [] [] t53012 = true := by
  dsimp only [t53012, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t88452_ok,t88453_ok,t88454_ok,t88455_ok,t88456_ok]
  decide +kernel
def t53011 : CertTree := (.branch false t88447 [(2,t88448),(4,t88449),(5,t88450),(6,t88451)])
theorem t53011_ok : checkTreeNode 11 72 9 [1,3,0,8,0,0,0,6,5,2] [] [] t53011 = true := by
  dsimp only [t53011, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t88447_ok,t88448_ok,t88449_ok,t88450_ok,t88451_ok]
  decide +kernel
def t53010 : CertTree := (.conflictDup 1 3 7 9)
theorem t53010_ok : checkTreeNode 11 72 9 [1,3,8,0,0,0,0,6,5,2] [] [] t53010 = true := by
  decide +kernel
def t53009 : CertTree := (.dual 10000 [(455,p 0x55334d24418820c2),(227,p 0x4d134d24418820c2),(454,p 0x4d134d24418818c2),(1591,p 0x2269a58e18c4),(228,p 0x1e69a48e18c4),(227,p 0x6962108)] [])
theorem t53009_ok : checkTreeNode 11 72 9 [1,3,0,0,0,0,0,6,5,2] [8] [] t53009 = true := by
  decide +kernel
def t27066 : CertTree := (.advance 0 3 t53015)
theorem t27066_ok : checkTreeNode 11 72 8 [1,4,3,0,6,0,0,0,0,2] [] [] t27066 = true := by
  dsimp only [t27066, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t53015_ok]
  decide +kernel
def t27065 : CertTree := (.branch false t53009 [(2,t53010),(3,t53011),(4,t53012),(5,t53013),(6,t53014)])
theorem t27065_ok : checkTreeNode 11 72 8 [1,3,0,0,0,0,0,6,5,2] [] [] t27065 = true := by
  dsimp only [t27065, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t53009_ok,t53010_ok,t53011_ok,t53012_ok,t53013_ok,t53014_ok]
  decide +kernel
def t11110 : CertTree := (.advance 1 3 t27066)
theorem t11110_ok : checkTreeNode 11 72 7 [1,4,3,0,6,0,0,0,0,2] [] [] t11110 = true := by
  dsimp only [t11110, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t27066_ok]
  decide +kernel
def t11109 : CertTree := (.dual 10002 [(1429,p 0x5554d13c62902946),(1428,p 0xaa279a294a)] [])
theorem t11109_ok : checkTreeNode 11 72 7 [1,4,3,6,0,0,0,0,0,2] [] [] t11109 = true := by
  decide +kernel
def t11108 : CertTree := (.dual 30 [(1,p 0x2aaaaaa278c41852082902),(2,p 0x2aaaa89e68a41842082102),(2,p 0x2aa9e79a2908),(1,p 0x29291e6962108)] [])
theorem t11108_ok : checkTreeNode 11 72 7 [1,4,3,0,0,0,0,0,0,2] [6] [] t11108 = true := by
  decide +kernel
def t11107 : CertTree := (.advance 8 10 t27065)
theorem t11107_ok : checkTreeNode 11 72 7 [1,3,0,0,0,0,0,6,5,2] [] [] t11107 = true := by
  dsimp only [t11107, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t27065_ok]
  decide +kernel
end Pure11L72
