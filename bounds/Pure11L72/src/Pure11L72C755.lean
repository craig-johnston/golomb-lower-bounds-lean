import Pure11L72C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000

namespace Pure11L72
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge
open LeapsInBounds.Golomb
def t212841 : CertTree := (.conflictDup 1 4 7 10)
theorem t212841_ok : checkTreeNode 11 72 14 [1,4,3,13,11,10,9,6,12,2] [] [] t212841 = true := by
  decide +kernel
def t212840 : CertTree := (.dual 6 [(1,p 0x58a41842082102)] [])
theorem t212840_ok : checkTreeNode 11 72 14 [1,4,3,0,11,10,9,6,12,2] [13] [] t212840 = true := by
  decide +kernel
def t212839 : CertTree := (.conflictDup 1 4 7 10)
theorem t212839_ok : checkTreeNode 11 72 14 [1,4,3,13,9,10,11,6,12,2] [] [] t212839 = true := by
  decide +kernel
def t212838 : CertTree := (.dual 6 [(1,p 0x58a41842082102)] [])
theorem t212838_ok : checkTreeNode 11 72 14 [1,4,3,0,9,10,11,6,12,2] [13] [] t212838 = true := by
  decide +kernel
def t212837 : CertTree := (.conflictDup 3 5 7 9)
theorem t212837_ok : checkTreeNode 11 72 14 [1,4,3,13,9,11,6,10,12,2] [] [] t212837 = true := by
  decide +kernel
def t212836 : CertTree := (.dual 6 [(1,p 0x58a41842082102)] [])
theorem t212836_ok : checkTreeNode 11 72 14 [1,4,3,0,9,11,6,10,12,2] [13] [] t212836 = true := by
  decide +kernel
def t212835 : CertTree := (.conflictDup 0 4 7 9)
theorem t212835_ok : checkTreeNode 11 72 14 [1,4,3,13,11,6,10,9,12,2] [] [] t212835 = true := by
  decide +kernel
def t212834 : CertTree := (.dual 6 [(1,p 0x58a41842082102)] [])
theorem t212834_ok : checkTreeNode 11 72 14 [1,4,3,0,11,6,10,9,12,2] [13] [] t212834 = true := by
  decide +kernel
def t212833 : CertTree := (.conflictDup 3 5 7 10)
theorem t212833_ok : checkTreeNode 11 72 14 [1,4,3,13,10,6,11,9,12,2] [] [] t212833 = true := by
  decide +kernel
def t212832 : CertTree := (.dual 6 [(1,p 0x58a41842082102)] [])
theorem t212832_ok : checkTreeNode 11 72 14 [1,4,3,0,10,6,11,9,12,2] [13] [] t212832 = true := by
  decide +kernel
def t212831 : CertTree := (.conflictDup 3 5 7 10)
theorem t212831_ok : checkTreeNode 11 72 14 [1,4,3,13,11,6,9,10,12,2] [] [] t212831 = true := by
  decide +kernel
def t212830 : CertTree := (.dual 6 [(1,p 0x58a41842082102)] [])
theorem t212830_ok : checkTreeNode 11 72 14 [1,4,3,0,11,6,9,10,12,2] [13] [] t212830 = true := by
  decide +kernel
def t212829 : CertTree := (.conflictDup 3 5 7 9)
theorem t212829_ok : checkTreeNode 11 72 14 [1,4,3,13,9,6,11,10,12,2] [] [] t212829 = true := by
  decide +kernel
def t212828 : CertTree := (.dual 30 [(1,p 0x78c41852082902),(2,p 0x68a41842082102),(2,p 0x2908),(1,p 0x2108)] [])
theorem t212828_ok : checkTreeNode 11 72 14 [1,4,3,0,9,6,11,10,12,2] [13] [] t212828 = true := by
  decide +kernel
def t193619 : CertTree := (.branch false t212840 [(3,t212841)])
theorem t193619_ok : checkTreeNode 11 72 13 [1,4,3,0,11,10,9,6,12,2] [] [] t193619 = true := by
  dsimp only [t193619, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t212840_ok,t212841_ok]
  decide +kernel
def t193618 : CertTree := (.conflictDup 2 4 6 8)
theorem t193618_ok : checkTreeNode 11 72 13 [1,4,3,12,11,10,9,6,0,2] [] [] t193618 = true := by
  decide +kernel
def t193617 : CertTree := (.dual 10001 [(1667,p 0x54a4a058841842082102),(1666,p 0xa4a42108)] [])
theorem t193617_ok : checkTreeNode 11 72 13 [1,4,3,0,11,10,9,6,0,2] [12] [] t193617 = true := by
  decide +kernel
def t193616 : CertTree := (.conflictDup 5 7 7 10)
theorem t193616_ok : checkTreeNode 11 72 13 [1,4,3,0,10,11,9,6,12,2] [] [] t193616 = true := by
  decide +kernel
def t193615 : CertTree := (.conflictDup 2 4 6 8)
theorem t193615_ok : checkTreeNode 11 72 13 [1,4,3,12,10,11,9,6,0,2] [] [] t193615 = true := by
  decide +kernel
def t193614 : CertTree := (.dual 10001 [(1667,p 0x54a4a058841842082102),(1666,p 0xa4a42108)] [])
theorem t193614_ok : checkTreeNode 11 72 13 [1,4,3,0,10,11,9,6,0,2] [12] [] t193614 = true := by
  decide +kernel
def t193613 : CertTree := (.conflictDup 4 6 7 10)
theorem t193613_ok : checkTreeNode 11 72 13 [1,4,3,0,11,9,10,6,12,2] [] [] t193613 = true := by
  decide +kernel
def t193612 : CertTree := (.conflictDup 1 4 5 7)
theorem t193612_ok : checkTreeNode 11 72 13 [1,4,3,12,11,9,10,6,0,2] [] [] t193612 = true := by
  decide +kernel
def t193611 : CertTree := (.dual 10001 [(1667,p 0x54a4a058841842082102),(1666,p 0xa4a42108)] [])
theorem t193611_ok : checkTreeNode 11 72 13 [1,4,3,0,11,9,10,6,0,2] [12] [] t193611 = true := by
  decide +kernel
def t193610 : CertTree := (.conflictDup 5 7 7 10)
theorem t193610_ok : checkTreeNode 11 72 13 [1,4,3,0,10,9,11,6,12,2] [] [] t193610 = true := by
  decide +kernel
def t193609 : CertTree := (.conflictDup 0 4 5 7)
theorem t193609_ok : checkTreeNode 11 72 13 [1,4,3,12,10,9,11,6,0,2] [] [] t193609 = true := by
  decide +kernel
def t193608 : CertTree := (.dual 10001 [(1667,p 0x54a4a058841842082102),(1666,p 0xa4a42108)] [])
theorem t193608_ok : checkTreeNode 11 72 13 [1,4,3,0,10,9,11,6,0,2] [12] [] t193608 = true := by
  decide +kernel
def t193607 : CertTree := (.conflictDup 4 6 7 10)
theorem t193607_ok : checkTreeNode 11 72 13 [1,4,3,0,9,11,10,6,12,2] [] [] t193607 = true := by
  decide +kernel
def t193606 : CertTree := (.conflictDup 3 5 5 7)
theorem t193606_ok : checkTreeNode 11 72 13 [1,4,3,12,9,11,10,6,0,2] [] [] t193606 = true := by
  decide +kernel
def t193605 : CertTree := (.dual 10001 [(1667,p 0x54a4a058841842082102),(1666,p 0xa4a42108)] [])
theorem t193605_ok : checkTreeNode 11 72 13 [1,4,3,0,9,11,10,6,0,2] [12] [] t193605 = true := by
  decide +kernel
def t193604 : CertTree := (.branch false t212838 [(3,t212839)])
theorem t193604_ok : checkTreeNode 11 72 13 [1,4,3,0,9,10,11,6,12,2] [] [] t193604 = true := by
  dsimp only [t193604, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t212838_ok,t212839_ok]
  decide +kernel
def t193603 : CertTree := (.conflictDup 3 5 5 7)
theorem t193603_ok : checkTreeNode 11 72 13 [1,4,3,12,9,10,11,6,0,2] [] [] t193603 = true := by
  decide +kernel
def t193602 : CertTree := (.dual 10001 [(1667,p 0x54a4a058841842082102),(1666,p 0xa4a42108)] [])
theorem t193602_ok : checkTreeNode 11 72 13 [1,4,3,0,9,10,11,6,0,2] [12] [] t193602 = true := by
  decide +kernel
def t193601 : CertTree := (.conflictDup 4 6 7 9)
theorem t193601_ok : checkTreeNode 11 72 13 [1,4,3,0,10,11,6,9,12,2] [] [] t193601 = true := by
  decide +kernel
def t193600 : CertTree := (.conflictDup 2 4 6 8)
theorem t193600_ok : checkTreeNode 11 72 13 [1,4,3,12,10,11,6,9,0,2] [] [] t193600 = true := by
  decide +kernel
def t193599 : CertTree := (.dual 10001 [(1667,p 0x54a4a058841842082102),(1666,p 0xa4a42108)] [])
theorem t193599_ok : checkTreeNode 11 72 13 [1,4,3,0,10,11,6,9,0,2] [12] [] t193599 = true := by
  decide +kernel
def t193598 : CertTree := (.conflictDup 4 7 7 10)
theorem t193598_ok : checkTreeNode 11 72 13 [1,4,3,0,10,9,6,11,12,2] [] [] t193598 = true := by
  decide +kernel
def t193597 : CertTree := (.conflictDup 2 4 5 7)
theorem t193597_ok : checkTreeNode 11 72 13 [1,4,3,12,10,9,6,11,0,2] [] [] t193597 = true := by
  decide +kernel
def t193596 : CertTree := (.dual 10001 [(1667,p 0x54a4a058841842082102),(1666,p 0xa4a42108)] [])
theorem t193596_ok : checkTreeNode 11 72 13 [1,4,3,0,10,9,6,11,0,2] [12] [] t193596 = true := by
  decide +kernel
def t193595 : CertTree := (.branch false t212836 [(3,t212837)])
theorem t193595_ok : checkTreeNode 11 72 13 [1,4,3,0,9,11,6,10,12,2] [] [] t193595 = true := by
  dsimp only [t193595, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t212836_ok,t212837_ok]
  decide +kernel
def t193594 : CertTree := (.conflictDup 0 4 4 6)
theorem t193594_ok : checkTreeNode 11 72 13 [1,4,3,12,9,11,6,10,0,2] [] [] t193594 = true := by
  decide +kernel
def t193593 : CertTree := (.dual 10001 [(1667,p 0x54a4a058841842082102),(1666,p 0xa4a42108)] [])
theorem t193593_ok : checkTreeNode 11 72 13 [1,4,3,0,9,11,6,10,0,2] [12] [] t193593 = true := by
  decide +kernel
def t193592 : CertTree := (.conflictDup 2 4 8 10)
theorem t193592_ok : checkTreeNode 11 72 13 [1,4,3,11,9,0,6,10,12,2] [] [] t193592 = true := by
  decide +kernel
def t193591 : CertTree := (.conflictDup 0 5 5 8)
theorem t193591_ok : checkTreeNode 11 72 13 [1,4,3,11,9,12,6,10,0,2] [] [] t193591 = true := by
  decide +kernel
def t193590 : CertTree := (.dual 30 [(1,p 0xa94940a49ca9062873103186),(2,p 0x54a4a0524e4473143188),(2,p 0x1529281e318a),(1,p 0xa4a4318c)] [])
theorem t193590_ok : checkTreeNode 11 72 13 [1,4,3,11,9,0,6,10,0,2] [12] [] t193590 = true := by
  decide +kernel
def t193589 : CertTree := (.conflictDup 4 7 7 10)
theorem t193589_ok : checkTreeNode 11 72 13 [1,4,3,0,9,10,6,11,12,2] [] [] t193589 = true := by
  decide +kernel
def t193588 : CertTree := (.conflictDup 1 4 4 6)
theorem t193588_ok : checkTreeNode 11 72 13 [1,4,3,12,9,10,6,11,0,2] [] [] t193588 = true := by
  decide +kernel
def t193587 : CertTree := (.dual 10001 [(1667,p 0x54a4a058841842082102),(1666,p 0xa4a42108)] [])
theorem t193587_ok : checkTreeNode 11 72 13 [1,4,3,0,9,10,6,11,0,2] [12] [] t193587 = true := by
  decide +kernel
def t193586 : CertTree := (.branch false t212834 [(3,t212835)])
theorem t193586_ok : checkTreeNode 11 72 13 [1,4,3,0,11,6,10,9,12,2] [] [] t193586 = true := by
  dsimp only [t193586, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t212834_ok,t212835_ok]
  decide +kernel
def t193585 : CertTree := (.conflictDup 1 4 6 8)
theorem t193585_ok : checkTreeNode 11 72 13 [1,4,3,12,11,6,10,9,0,2] [] [] t193585 = true := by
  decide +kernel
def t193584 : CertTree := (.dual 10001 [(1667,p 0x54a4a058841842082102),(1666,p 0xa4a42108)] [])
theorem t193584_ok : checkTreeNode 11 72 13 [1,4,3,0,11,6,10,9,0,2] [12] [] t193584 = true := by
  decide +kernel
def t193583 : CertTree := (.branch false t212832 [(3,t212833)])
theorem t193583_ok : checkTreeNode 11 72 13 [1,4,3,0,10,6,11,9,12,2] [] [] t193583 = true := by
  dsimp only [t193583, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t212832_ok,t212833_ok]
  decide +kernel
def t193582 : CertTree := (.conflictDup 0 4 6 8)
theorem t193582_ok : checkTreeNode 11 72 13 [1,4,3,12,10,6,11,9,0,2] [] [] t193582 = true := by
  decide +kernel
def t193581 : CertTree := (.dual 10001 [(1667,p 0x54a4a058841842082102),(1666,p 0xa4a42108)] [])
theorem t193581_ok : checkTreeNode 11 72 13 [1,4,3,0,10,6,11,9,0,2] [12] [] t193581 = true := by
  decide +kernel
def t193580 : CertTree := (.conflictDup 2 4 8 10)
theorem t193580_ok : checkTreeNode 11 72 13 [1,4,3,11,10,6,0,9,12,2] [] [] t193580 = true := by
  decide +kernel
def t193579 : CertTree := (.conflictDup 3 5 6 8)
theorem t193579_ok : checkTreeNode 11 72 13 [1,4,3,11,10,6,12,9,0,2] [] [] t193579 = true := by
  decide +kernel
def t193578 : CertTree := (.dual 30 [(1,p 0x54a4a0a94730839439c8),(2,p 0x2a525054839839ca),(2,p 0x1529281e39cc),(1,p 0xa4a439ce)] [])
theorem t193578_ok : checkTreeNode 11 72 13 [1,4,3,11,10,6,0,9,0,2] [12] [] t193578 = true := by
  decide +kernel
def t193577 : CertTree := (.branch false t212830 [(3,t212831)])
theorem t193577_ok : checkTreeNode 11 72 13 [1,4,3,0,11,6,9,10,12,2] [] [] t193577 = true := by
  dsimp only [t193577, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t212830_ok,t212831_ok]
  decide +kernel
def t193576 : CertTree := (.conflictDup 1 4 6 8)
theorem t193576_ok : checkTreeNode 11 72 13 [1,4,3,12,11,6,9,10,0,2] [] [] t193576 = true := by
  decide +kernel
def t193575 : CertTree := (.dual 10001 [(1667,p 0x54a4a058841842082102),(1666,p 0xa4a42108)] [])
theorem t193575_ok : checkTreeNode 11 72 13 [1,4,3,0,11,6,9,10,0,2] [12] [] t193575 = true := by
  decide +kernel
def t193574 : CertTree := (.branch false t212828 [(3,t212829)])
theorem t193574_ok : checkTreeNode 11 72 13 [1,4,3,0,9,6,11,10,12,2] [] [] t193574 = true := by
  dsimp only [t193574, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t212828_ok,t212829_ok]
  decide +kernel
def t193573 : CertTree := (.conflictDup 3 5 6 8)
theorem t193573_ok : checkTreeNode 11 72 13 [1,4,3,12,9,6,11,10,0,2] [] [] t193573 = true := by
  decide +kernel
def t193572 : CertTree := (.dual 10001 [(1667,p 0x54a4a058841842082102),(1666,p 0xa4a42108)] [])
theorem t193572_ok : checkTreeNode 11 72 13 [1,4,3,0,9,6,11,10,0,2] [12] [] t193572 = true := by
  decide +kernel
def t164605 : CertTree := (.conflictDup 5 7 7 10)
theorem t164605_ok : checkTreeNode 11 72 12 [1,4,3,0,0,10,9,6,11,2] [] [] t164605 = true := by
  decide +kernel
def t164604 : CertTree := (.branch false t193617 [(3,t193618),(8,t193619)])
theorem t164604_ok : checkTreeNode 11 72 12 [1,4,3,0,11,10,9,6,0,2] [] [] t164604 = true := by
  dsimp only [t164604, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t193617_ok,t193618_ok,t193619_ok]
  decide +kernel
def t164603 : CertTree := (.conflictDup 0 4 5 7)
theorem t164603_ok : checkTreeNode 11 72 12 [1,4,3,11,0,10,9,6,0,2] [] [] t164603 = true := by
  decide +kernel
def t164602 : CertTree := (.dual 2 [(1,p 0xa4a42108)] [])
theorem t164602_ok : checkTreeNode 11 72 12 [1,4,3,0,0,10,9,6,0,2] [11] [] t164602 = true := by
  decide +kernel
def t164601 : CertTree := (.dual 1 [(1,p 0x63182108)] [])
theorem t164601_ok : checkTreeNode 11 72 12 [1,4,3,0,10,0,9,6,11,2] [] [] t164601 = true := by
  decide +kernel
def t164600 : CertTree := (.branch false t193614 [(3,t193615),(8,t193616)])
theorem t164600_ok : checkTreeNode 11 72 12 [1,4,3,0,10,11,9,6,0,2] [] [] t164600 = true := by
  dsimp only [t164600, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t193614_ok,t193615_ok,t193616_ok]
  decide +kernel
def t164599 : CertTree := (.dual 2 [(1,p 0xa4a4318c)] [])
theorem t164599_ok : checkTreeNode 11 72 12 [1,4,3,11,10,0,9,6,0,2] [] [] t164599 = true := by
  decide +kernel
def t164598 : CertTree := (.dual 2 [(1,p 0xa4a4318c)] [])
theorem t164598_ok : checkTreeNode 11 72 12 [1,4,3,0,10,0,9,6,0,2] [11] [] t164598 = true := by
  decide +kernel
def t164597 : CertTree := (.conflictDup 5 7 7 10)
theorem t164597_ok : checkTreeNode 11 72 12 [1,4,3,0,0,9,10,6,11,2] [] [] t164597 = true := by
  decide +kernel
def t164596 : CertTree := (.branch false t193611 [(3,t193612),(8,t193613)])
theorem t164596_ok : checkTreeNode 11 72 12 [1,4,3,0,11,9,10,6,0,2] [] [] t164596 = true := by
  dsimp only [t164596, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t193611_ok,t193612_ok,t193613_ok]
  decide +kernel
def t164595 : CertTree := (.conflictDup 0 4 5 7)
theorem t164595_ok : checkTreeNode 11 72 12 [1,4,3,11,0,9,10,6,0,2] [] [] t164595 = true := by
  decide +kernel
def t164594 : CertTree := (.dual 2 [(1,p 0xa4a42108)] [])
theorem t164594_ok : checkTreeNode 11 72 12 [1,4,3,0,0,9,10,6,0,2] [11] [] t164594 = true := by
  decide +kernel
def t164593 : CertTree := (.conflictDup 4 6 7 10)
theorem t164593_ok : checkTreeNode 11 72 12 [1,4,3,0,10,9,0,6,11,2] [] [] t164593 = true := by
  decide +kernel
def t164592 : CertTree := (.branch false t193608 [(3,t193609),(8,t193610)])
theorem t164592_ok : checkTreeNode 11 72 12 [1,4,3,0,10,9,11,6,0,2] [] [] t164592 = true := by
  dsimp only [t164592, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t193608_ok,t193609_ok,t193610_ok]
  decide +kernel
def t164591 : CertTree := (.conflictDup 0 4 4 6)
theorem t164591_ok : checkTreeNode 11 72 12 [1,4,3,11,10,9,0,6,0,2] [] [] t164591 = true := by
  decide +kernel
def t164590 : CertTree := (.dual 10001 [(1667,p 0x2a525044739858841842082102),(1666,p 0x14948739c2108)] [])
theorem t164590_ok : checkTreeNode 11 72 12 [1,4,3,0,10,9,0,6,0,2] [11] [] t164590 = true := by
  decide +kernel
def t164589 : CertTree := (.dual 1 [(1,p 0x63182108)] [])
theorem t164589_ok : checkTreeNode 11 72 12 [1,4,3,0,9,0,10,6,11,2] [] [] t164589 = true := by
  decide +kernel
def t164588 : CertTree := (.branch false t193605 [(3,t193606),(8,t193607)])
theorem t164588_ok : checkTreeNode 11 72 12 [1,4,3,0,9,11,10,6,0,2] [] [] t164588 = true := by
  dsimp only [t164588, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t193605_ok,t193606_ok,t193607_ok]
  decide +kernel
def t164587 : CertTree := (.dual 4 [(1,p 0x1529281e318a)] [])
theorem t164587_ok : checkTreeNode 11 72 12 [1,4,3,11,9,0,10,6,0,2] [] [] t164587 = true := by
  decide +kernel
def t164586 : CertTree := (.dual 2 [(1,p 0xa4a4318c)] [])
theorem t164586_ok : checkTreeNode 11 72 12 [1,4,3,0,9,0,10,6,0,2] [11] [] t164586 = true := by
  decide +kernel
def t164585 : CertTree := (.conflictDup 4 6 7 10)
theorem t164585_ok : checkTreeNode 11 72 12 [1,4,3,0,9,10,0,6,11,2] [] [] t164585 = true := by
  decide +kernel
def t164584 : CertTree := (.branch false t193602 [(3,t193603),(8,t193604)])
theorem t164584_ok : checkTreeNode 11 72 12 [1,4,3,0,9,10,11,6,0,2] [] [] t164584 = true := by
  dsimp only [t164584, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t193602_ok,t193603_ok,t193604_ok]
  decide +kernel
def t164583 : CertTree := (.conflictDup 0 4 4 6)
theorem t164583_ok : checkTreeNode 11 72 12 [1,4,3,11,9,10,0,6,0,2] [] [] t164583 = true := by
  decide +kernel
def t164582 : CertTree := (.dual 10001 [(1667,p 0x2a525044739858841842082102),(1666,p 0x14948739c2108)] [])
theorem t164582_ok : checkTreeNode 11 72 12 [1,4,3,0,9,10,0,6,0,2] [11] [] t164582 = true := by
  decide +kernel
def t164581 : CertTree := (.dual 1 [(1,p 0x63182108)] [])
theorem t164581_ok : checkTreeNode 11 72 12 [1,4,3,0,10,0,6,9,11,2] [] [] t164581 = true := by
  decide +kernel
def t164580 : CertTree := (.branch false t193599 [(3,t193600),(8,t193601)])
theorem t164580_ok : checkTreeNode 11 72 12 [1,4,3,0,10,11,6,9,0,2] [] [] t164580 = true := by
  dsimp only [t164580, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t193599_ok,t193600_ok,t193601_ok]
  decide +kernel
def t164579 : CertTree := (.dual 2 [(1,p 0xa4a4318c)] [])
theorem t164579_ok : checkTreeNode 11 72 12 [1,4,3,11,10,0,6,9,0,2] [] [] t164579 = true := by
  decide +kernel
def t164578 : CertTree := (.dual 2 [(1,p 0xa4a42108)] [])
theorem t164578_ok : checkTreeNode 11 72 12 [1,4,3,0,10,0,6,9,0,2] [11] [] t164578 = true := by
  decide +kernel
def t164577 : CertTree := (.dual 2 [(1,p 0x2108122106)] [])
theorem t164577_ok : checkTreeNode 11 72 12 [1,4,3,0,10,9,6,0,11,2] [] [] t164577 = true := by
  decide +kernel
def t164576 : CertTree := (.branch false t193596 [(3,t193597),(8,t193598)])
theorem t164576_ok : checkTreeNode 11 72 12 [1,4,3,0,10,9,6,11,0,2] [] [] t164576 = true := by
  dsimp only [t164576, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t193596_ok,t193597_ok,t193598_ok]
  decide +kernel
def t164575 : CertTree := (.conflictDup 0 4 4 6)
theorem t164575_ok : checkTreeNode 11 72 12 [1,4,3,11,10,9,6,0,0,2] [] [] t164575 = true := by
  decide +kernel
def t164574 : CertTree := (.dual 2 [(1,p 0xa4a42108)] [])
theorem t164574_ok : checkTreeNode 11 72 12 [1,4,3,0,10,9,6,0,0,2] [11] [] t164574 = true := by
  decide +kernel
def t164573 : CertTree := (.dual 1 [(1,p 0x63182108)] [])
theorem t164573_ok : checkTreeNode 11 72 12 [1,4,3,0,9,0,6,10,11,2] [] [] t164573 = true := by
  decide +kernel
def t164572 : CertTree := (.branch false t193593 [(3,t193594),(8,t193595)])
theorem t164572_ok : checkTreeNode 11 72 12 [1,4,3,0,9,11,6,10,0,2] [] [] t164572 = true := by
  dsimp only [t164572, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t193593_ok,t193594_ok,t193595_ok]
  decide +kernel
def t164571 : CertTree := (.branch false t193590 [(5,t193591),(8,t193592)])
theorem t164571_ok : checkTreeNode 11 72 12 [1,4,3,11,9,0,6,10,0,2] [] [] t164571 = true := by
  dsimp only [t164571, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t193590_ok,t193591_ok,t193592_ok]
  decide +kernel
def t164570 : CertTree := (.dual 2 [(1,p 0xa4a42108)] [])
theorem t164570_ok : checkTreeNode 11 72 12 [1,4,3,0,9,0,6,10,0,2] [11] [] t164570 = true := by
  decide +kernel
def t164569 : CertTree := (.dual 1 [(1,p 0x84202108)] [])
theorem t164569_ok : checkTreeNode 11 72 12 [1,4,3,0,9,10,6,0,11,2] [] [] t164569 = true := by
  decide +kernel
def t164568 : CertTree := (.branch false t193587 [(3,t193588),(8,t193589)])
theorem t164568_ok : checkTreeNode 11 72 12 [1,4,3,0,9,10,6,11,0,2] [] [] t164568 = true := by
  dsimp only [t164568, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t193587_ok,t193588_ok,t193589_ok]
  decide +kernel
def t164567 : CertTree := (.conflictDup 0 4 4 6)
theorem t164567_ok : checkTreeNode 11 72 12 [1,4,3,11,9,10,6,0,0,2] [] [] t164567 = true := by
  decide +kernel
def t164566 : CertTree := (.dual 2 [(1,p 0xa4a42108)] [])
theorem t164566_ok : checkTreeNode 11 72 12 [1,4,3,0,9,10,6,0,0,2] [11] [] t164566 = true := by
  decide +kernel
def t164565 : CertTree := (.dual 1 [(1,p 0x162108)] [])
theorem t164565_ok : checkTreeNode 11 72 12 [1,4,3,0,0,6,10,9,11,2] [] [] t164565 = true := by
  decide +kernel
def t164564 : CertTree := (.branch false t193584 [(3,t193585),(8,t193586)])
theorem t164564_ok : checkTreeNode 11 72 12 [1,4,3,0,11,6,10,9,0,2] [] [] t164564 = true := by
  dsimp only [t164564, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t193584_ok,t193585_ok,t193586_ok]
  decide +kernel
def t164563 : CertTree := (.conflictDup 0 4 6 8)
theorem t164563_ok : checkTreeNode 11 72 12 [1,4,3,11,0,6,10,9,0,2] [] [] t164563 = true := by
  decide +kernel
def t164562 : CertTree := (.dual 2 [(1,p 0xa4a42108)] [])
theorem t164562_ok : checkTreeNode 11 72 12 [1,4,3,0,0,6,10,9,0,2] [11] [] t164562 = true := by
  decide +kernel
def t164561 : CertTree := (.dual 1 [(1,p 0x739c2108)] [])
theorem t164561_ok : checkTreeNode 11 72 12 [1,4,3,0,10,6,0,9,11,2] [] [] t164561 = true := by
  decide +kernel
def t164560 : CertTree := (.branch false t193581 [(3,t193582),(8,t193583)])
theorem t164560_ok : checkTreeNode 11 72 12 [1,4,3,0,10,6,11,9,0,2] [] [] t164560 = true := by
  dsimp only [t164560, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t193581_ok,t193582_ok,t193583_ok]
  decide +kernel
def t164559 : CertTree := (.branch false t193578 [(6,t193579),(8,t193580)])
theorem t164559_ok : checkTreeNode 11 72 12 [1,4,3,11,10,6,0,9,0,2] [] [] t164559 = true := by
  dsimp only [t164559, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t193578_ok,t193579_ok,t193580_ok]
  decide +kernel
def t164558 : CertTree := (.dual 10001 [(1667,p 0x2a525044739858841842082102),(1666,p 0x14948739c2108)] [])
theorem t164558_ok : checkTreeNode 11 72 12 [1,4,3,0,10,6,0,9,0,2] [11] [] t164558 = true := by
  decide +kernel
def t164557 : CertTree := (.dual 1 [(1,p 0x162108)] [])
theorem t164557_ok : checkTreeNode 11 72 12 [1,4,3,0,0,6,9,10,11,2] [] [] t164557 = true := by
  decide +kernel
def t164556 : CertTree := (.branch false t193575 [(3,t193576),(8,t193577)])
theorem t164556_ok : checkTreeNode 11 72 12 [1,4,3,0,11,6,9,10,0,2] [] [] t164556 = true := by
  dsimp only [t164556, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t193575_ok,t193576_ok,t193577_ok]
  decide +kernel
def t164555 : CertTree := (.conflictDup 0 4 6 8)
theorem t164555_ok : checkTreeNode 11 72 12 [1,4,3,11,0,6,9,10,0,2] [] [] t164555 = true := by
  decide +kernel
def t164554 : CertTree := (.dual 2 [(1,p 0xa4a42108)] [])
theorem t164554_ok : checkTreeNode 11 72 12 [1,4,3,0,0,6,9,10,0,2] [11] [] t164554 = true := by
  decide +kernel
def t164553 : CertTree := (.dual 1 [(1,p 0x739c2108)] [])
theorem t164553_ok : checkTreeNode 11 72 12 [1,4,3,0,9,6,0,10,11,2] [] [] t164553 = true := by
  decide +kernel
def t164552 : CertTree := (.branch false t193572 [(3,t193573),(8,t193574)])
theorem t164552_ok : checkTreeNode 11 72 12 [1,4,3,0,9,6,11,10,0,2] [] [] t164552 = true := by
  dsimp only [t164552, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t193572_ok,t193573_ok,t193574_ok]
  decide +kernel
def t164551 : CertTree := (.dual 2 [(1,p 0xa4a439ce)] [])
theorem t164551_ok : checkTreeNode 11 72 12 [1,4,3,11,9,6,0,10,0,2] [] [] t164551 = true := by
  decide +kernel
def t164550 : CertTree := (.dual 10001 [(1667,p 0x2a525044739858841842082102),(1666,p 0x14948739c2108)] [])
theorem t164550_ok : checkTreeNode 11 72 12 [1,4,3,0,9,6,0,10,0,2] [11] [] t164550 = true := by
  decide +kernel
def t128028 : CertTree := (.dual 1 [(1,p 0x6962108)] [])
theorem t128028_ok : checkTreeNode 11 72 11 [1,4,3,0,0,0,9,6,10,2] [] [] t128028 = true := by
  decide +kernel
def t128027 : CertTree := (.branch false t164602 [(3,t164603),(4,t164604),(8,t164605)])
theorem t128027_ok : checkTreeNode 11 72 11 [1,4,3,0,0,10,9,6,0,2] [] [] t128027 = true := by
  dsimp only [t128027, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t164602_ok,t164603_ok,t164604_ok,t164605_ok]
  decide +kernel
def t128026 : CertTree := (.branch false t164598 [(3,t164599),(5,t164600),(8,t164601)])
theorem t128026_ok : checkTreeNode 11 72 11 [1,4,3,0,10,0,9,6,0,2] [] [] t128026 = true := by
  dsimp only [t128026, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t164598_ok,t164599_ok,t164600_ok,t164601_ok]
  decide +kernel
def t128025 : CertTree := (.dual 8 [(1,p 0xa94940f3452902946),(1,p 0x29291e314a),(2,p 0x25291a294a)] [])
theorem t128025_ok : checkTreeNode 11 72 11 [1,4,3,10,0,0,9,6,0,2] [] [] t128025 = true := by
  decide +kernel
def t128024 : CertTree := (.dual 2 [(1,p 0xa4a45922106)] [])
theorem t128024_ok : checkTreeNode 11 72 11 [1,4,3,0,0,0,9,6,0,2] [10] [] t128024 = true := by
  decide +kernel
def t128023 : CertTree := (.dual 1 [(1,p 0x1ce7162108)] [])
theorem t128023_ok : checkTreeNode 11 72 11 [1,4,3,0,0,9,0,6,10,2] [] [] t128023 = true := by
  decide +kernel
def t128022 : CertTree := (.branch false t164594 [(3,t164595),(4,t164596),(8,t164597)])
theorem t128022_ok : checkTreeNode 11 72 11 [1,4,3,0,0,9,10,6,0,2] [] [] t128022 = true := by
  dsimp only [t128022, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t164594_ok,t164595_ok,t164596_ok,t164597_ok]
  decide +kernel
def t128021 : CertTree := (.branch false t164590 [(3,t164591),(6,t164592),(8,t164593)])
theorem t128021_ok : checkTreeNode 11 72 11 [1,4,3,0,10,9,0,6,0,2] [] [] t128021 = true := by
  dsimp only [t128021, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t164590_ok,t164591_ok,t164592_ok,t164593_ok]
  decide +kernel
def t128020 : CertTree := (.dual 8 [(1,p 0x1529282239cc3452902946),(1,p 0x5252447398314a),(2,p 0x12948739c294a)] [])
theorem t128020_ok : checkTreeNode 11 72 11 [1,4,3,10,0,9,0,6,0,2] [] [] t128020 = true := by
  decide +kernel
def t128019 : CertTree := (.dual 2 [(1,p 0xa4a45922106)] [])
theorem t128019_ok : checkTreeNode 11 72 11 [1,4,3,0,0,9,0,6,0,2] [10] [] t128019 = true := by
  decide +kernel
def t128018 : CertTree := (.dual 1 [(1,p 0x3c63182108)] [])
theorem t128018_ok : checkTreeNode 11 72 11 [1,4,3,0,9,0,0,6,10,2] [] [] t128018 = true := by
  decide +kernel
def t128017 : CertTree := (.branch false t164586 [(3,t164587),(5,t164588),(8,t164589)])
theorem t128017_ok : checkTreeNode 11 72 11 [1,4,3,0,9,0,10,6,0,2] [] [] t128017 = true := by
  dsimp only [t128017, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t164586_ok,t164587_ok,t164588_ok,t164589_ok]
  decide +kernel
def t128016 : CertTree := (.branch false t164582 [(3,t164583),(6,t164584),(8,t164585)])
theorem t128016_ok : checkTreeNode 11 72 11 [1,4,3,0,9,10,0,6,0,2] [] [] t128016 = true := by
  dsimp only [t128016, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t164582_ok,t164583_ok,t164584_ok,t164585_ok]
  decide +kernel
def t128015 : CertTree := (.dual 4 [(1,p 0x54a4a089e318a)] [])
theorem t128015_ok : checkTreeNode 11 72 11 [1,4,3,10,9,0,0,6,0,2] [] [] t128015 = true := by
  decide +kernel
def t128014 : CertTree := (.dual 10002 [(395,p 0xa94941554831468a41852082102),(789,p 0xa94941544631458a41852082102),(132,p 0x54a4a08a2318a24420c2104),(263,p 0x54a4a089a318a24420c2104),(132,p 0xa9494113463142108),(1973,p 0x318c)] [])
theorem t128014_ok : checkTreeNode 11 72 11 [1,4,3,0,9,0,0,6,0,2] [10] [] t128014 = true := by
  decide +kernel
def t128013 : CertTree := (.dual 1 [(1,p 0x6962108)] [])
theorem t128013_ok : checkTreeNode 11 72 11 [1,4,3,0,0,0,6,9,10,2] [] [] t128013 = true := by
  decide +kernel
def t128012 : CertTree := (.dual 2 [(1,p 0xa4a45922106)] [])
theorem t128012_ok : checkTreeNode 11 72 11 [1,4,3,0,0,10,6,9,0,2] [] [] t128012 = true := by
  decide +kernel
def t128011 : CertTree := (.branch false t164578 [(3,t164579),(5,t164580),(8,t164581)])
theorem t128011_ok : checkTreeNode 11 72 11 [1,4,3,0,10,0,6,9,0,2] [] [] t128011 = true := by
  dsimp only [t128011, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t164578_ok,t164579_ok,t164580_ok,t164581_ok]
  decide +kernel
def t128010 : CertTree := (.dual 8 [(1,p 0xa94940f3452902946),(1,p 0x29291e314a),(2,p 0x25291a294a)] [])
theorem t128010_ok : checkTreeNode 11 72 11 [1,4,3,10,0,0,6,9,0,2] [] [] t128010 = true := by
  decide +kernel
def t128009 : CertTree := (.dual 2 [(1,p 0xa4a45922106)] [])
theorem t128009_ok : checkTreeNode 11 72 11 [1,4,3,0,0,0,6,9,0,2] [10] [] t128009 = true := by
  decide +kernel
def t128008 : CertTree := (.dual 2 [(1,p 0x84205922106)] [])
theorem t128008_ok : checkTreeNode 11 72 11 [1,4,3,0,0,9,6,0,10,2] [] [] t128008 = true := by
  decide +kernel
def t128007 : CertTree := (.dual 2 [(1,p 0xa4a45922106)] [])
theorem t128007_ok : checkTreeNode 11 72 11 [1,4,3,0,0,9,6,10,0,2] [] [] t128007 = true := by
  decide +kernel
def t128006 : CertTree := (.branch false t164574 [(3,t164575),(7,t164576),(8,t164577)])
theorem t128006_ok : checkTreeNode 11 72 11 [1,4,3,0,10,9,6,0,0,2] [] [] t128006 = true := by
  dsimp only [t128006, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t164574_ok,t164575_ok,t164576_ok,t164577_ok]
  decide +kernel
def t128005 : CertTree := (.dual 8 [(1,p 0xaaa420e3452902946),(1,p 0x1544841c314a),(2,p 0x4c8420294a)] [])
theorem t128005_ok : checkTreeNode 11 72 11 [1,4,3,10,0,9,6,0,0,2] [] [] t128005 = true := by
  decide +kernel
def t128004 : CertTree := (.dual 2 [(1,p 0x152108122106)] [])
theorem t128004_ok : checkTreeNode 11 72 11 [1,4,3,0,0,9,6,0,0,2] [10] [] t128004 = true := by
  decide +kernel
def t128003 : CertTree := (.dual 1 [(1,p 0x1084063182108)] [])
theorem t128003_ok : checkTreeNode 11 72 11 [1,4,3,0,9,0,6,0,10,2] [] [] t128003 = true := by
  decide +kernel
def t128002 : CertTree := (.branch false t164570 [(3,t164571),(5,t164572),(8,t164573)])
theorem t128002_ok : checkTreeNode 11 72 11 [1,4,3,0,9,0,6,10,0,2] [] [] t128002 = true := by
  dsimp only [t128002, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t164570_ok,t164571_ok,t164572_ok,t164573_ok]
  decide +kernel
def t128001 : CertTree := (.branch false t164566 [(3,t164567),(7,t164568),(8,t164569)])
theorem t128001_ok : checkTreeNode 11 72 11 [1,4,3,0,9,10,6,0,0,2] [] [] t128001 = true := by
  dsimp only [t128001, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t164566_ok,t164567_ok,t164568_ok,t164569_ok]
  decide +kernel
def t128000 : CertTree := (.dual 8 [(1,p 0x55521071e318a),(1,p 0x55121071e318a),(2,p 0x4c8420318c)] [])
theorem t128000_ok : checkTreeNode 11 72 11 [1,4,3,10,9,0,6,0,0,2] [] [] t128000 = true := by
  decide +kernel
def t127999 : CertTree := (.dual 2 [(1,p 0x152108122106)] [])
theorem t127999_ok : checkTreeNode 11 72 11 [1,4,3,0,9,0,6,0,0,2] [10] [] t127999 = true := by
  decide +kernel
def t127998 : CertTree := (.dual 1 [(1,p 0x1ce7162108)] [])
theorem t127998_ok : checkTreeNode 11 72 11 [1,4,3,0,0,6,0,9,10,2] [] [] t127998 = true := by
  decide +kernel
def t127997 : CertTree := (.branch false t164562 [(3,t164563),(4,t164564),(8,t164565)])
theorem t127997_ok : checkTreeNode 11 72 11 [1,4,3,0,0,6,10,9,0,2] [] [] t127997 = true := by
  dsimp only [t127997, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t164562_ok,t164563_ok,t164564_ok,t164565_ok]
  decide +kernel
def t127996 : CertTree := (.branch false t164558 [(3,t164559),(6,t164560),(8,t164561)])
theorem t127996_ok : checkTreeNode 11 72 11 [1,4,3,0,10,6,0,9,0,2] [] [] t127996 = true := by
  dsimp only [t127996, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t164558_ok,t164559_ok,t164560_ok,t164561_ok]
  decide +kernel
def t127995 : CertTree := (.dual 8 [(1,p 0x1529282239cc3452902946),(1,p 0x5252447398314a),(2,p 0x12948739c294a)] [])
theorem t127995_ok : checkTreeNode 11 72 11 [1,4,3,10,0,6,0,9,0,2] [] [] t127995 = true := by
  decide +kernel
def t127994 : CertTree := (.dual 8 [(1,p 0xa94941520e61e68a41842082102),(1,p 0x52521ce71a2108)] [])
theorem t127994_ok : checkTreeNode 11 72 11 [1,4,3,0,0,6,0,9,0,2] [10] [] t127994 = true := by
  decide +kernel
def t127993 : CertTree := (.dual 2 [(1,p 0x84205922106)] [])
theorem t127993_ok : checkTreeNode 11 72 11 [1,4,3,0,0,6,9,0,10,2] [] [] t127993 = true := by
  decide +kernel
def t127992 : CertTree := (.branch false t164554 [(3,t164555),(4,t164556),(8,t164557)])
theorem t127992_ok : checkTreeNode 11 72 11 [1,4,3,0,0,6,9,10,0,2] [] [] t127992 = true := by
  dsimp only [t127992, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t164554_ok,t164555_ok,t164556_ok,t164557_ok]
  decide +kernel
def t127991 : CertTree := (.dual 2 [(1,p 0x152108122106)] [])
theorem t127991_ok : checkTreeNode 11 72 11 [1,4,3,0,10,6,9,0,0,2] [] [] t127991 = true := by
  decide +kernel
def t127990 : CertTree := (.dual 8 [(1,p 0xaaa420e3452902946),(1,p 0x1544841c314a),(2,p 0x4c8420294a)] [])
theorem t127990_ok : checkTreeNode 11 72 11 [1,4,3,10,0,6,9,0,0,2] [] [] t127990 = true := by
  decide +kernel
def t127989 : CertTree := (.dual 2 [(1,p 0x152108122106)] [])
theorem t127989_ok : checkTreeNode 11 72 11 [1,4,3,0,0,6,9,0,0,2] [10] [] t127989 = true := by
  decide +kernel
def t127988 : CertTree := (.dual 2 [(1,p 0x111ce7122106)] [])
theorem t127988_ok : checkTreeNode 11 72 11 [1,4,3,0,9,6,0,0,10,2] [] [] t127988 = true := by
  decide +kernel
def t127987 : CertTree := (.branch false t164550 [(3,t164551),(6,t164552),(8,t164553)])
theorem t127987_ok : checkTreeNode 11 72 11 [1,4,3,0,9,6,0,10,0,2] [] [] t127987 = true := by
  dsimp only [t127987, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t164550_ok,t164551_ok,t164552_ok,t164553_ok]
  decide +kernel
def t127986 : CertTree := (.dual 2 [(1,p 0x152108122106)] [])
theorem t127986_ok : checkTreeNode 11 72 11 [1,4,3,0,9,6,10,0,0,2] [] [] t127986 = true := by
  decide +kernel
def t127985 : CertTree := (.dual 2 [(1,p 0x2a89e39cc)] [])
theorem t127985_ok : checkTreeNode 11 72 11 [1,4,3,10,9,6,0,0,0,2] [] [] t127985 = true := by
  decide +kernel
def t127984 : CertTree := (.dual 8 [(1,p 0xaaaa90730739468a41842082102),(1,p 0x1544739c2108)] [])
theorem t127984_ok : checkTreeNode 11 72 11 [1,4,3,0,9,6,0,0,0,2] [10] [] t127984 = true := by
  decide +kernel
def t88490 : CertTree := (.dual 1 [(1,p 0x1e6962108)] [])
theorem t88490_ok : checkTreeNode 11 72 10 [1,4,3,0,0,0,0,6,9,2] [] [] t88490 = true := by
  decide +kernel
def t88489 : CertTree := (.branch false t128024 [(3,t128025),(4,t128026),(5,t128027),(8,t128028)])
theorem t88489_ok : checkTreeNode 11 72 10 [1,4,3,0,0,0,9,6,0,2] [] [] t88489 = true := by
  dsimp only [t88489, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t128024_ok,t128025_ok,t128026_ok,t128027_ok,t128028_ok]
  decide +kernel
def t88488 : CertTree := (.branch false t128019 [(3,t128020),(4,t128021),(6,t128022),(8,t128023)])
theorem t88488_ok : checkTreeNode 11 72 10 [1,4,3,0,0,9,0,6,0,2] [] [] t88488 = true := by
  dsimp only [t88488, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t128019_ok,t128020_ok,t128021_ok,t128022_ok,t128023_ok]
  decide +kernel
def t88487 : CertTree := (.branch false t128014 [(3,t128015),(5,t128016),(6,t128017),(8,t128018)])
theorem t88487_ok : checkTreeNode 11 72 10 [1,4,3,0,9,0,0,6,0,2] [] [] t88487 = true := by
  dsimp only [t88487, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t128014_ok,t128015_ok,t128016_ok,t128017_ok,t128018_ok]
  decide +kernel
def t88486 : CertTree := (.dual 8 [(1,p 0x2a525044f3452902946),(1,p 0xa4a489e314a),(2,p 0x94a479a294a)] [])
theorem t88486_ok : checkTreeNode 11 72 10 [1,4,3,9,0,0,0,6,0,2] [] [] t88486 = true := by
  decide +kernel
def t88485 : CertTree := (.dual 10002 [(395,p 0x1529282aaa268a41852082102),(789,p 0x1529282a89a58a41852082102),(132,p 0xa94941144d24420c2104),(263,p 0xa94941134d24420c2104),(132,p 0x1529282269a2108),(1842,p 0x1a294a),(131,p 0x318c)] [])
theorem t88485_ok : checkTreeNode 11 72 10 [1,4,3,0,0,0,0,6,0,2] [9] [] t88485 = true := by
  decide +kernel
def t88484 : CertTree := (.dual 2 [(1,p 0x21081a5922106),(1,p 0x21081a294a)] [])
theorem t88484_ok : checkTreeNode 11 72 10 [1,4,3,0,0,0,6,0,9,2] [] [] t88484 = true := by
  decide +kernel
def t88483 : CertTree := (.branch false t128009 [(3,t128010),(4,t128011),(5,t128012),(8,t128013)])
theorem t88483_ok : checkTreeNode 11 72 10 [1,4,3,0,0,0,6,9,0,2] [] [] t88483 = true := by
  dsimp only [t88483, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t128009_ok,t128010_ok,t128011_ok,t128012_ok,t128013_ok]
  decide +kernel
def t88482 : CertTree := (.branch false t128004 [(3,t128005),(4,t128006),(7,t128007),(8,t128008)])
theorem t88482_ok : checkTreeNode 11 72 10 [1,4,3,0,0,9,6,0,0,2] [] [] t88482 = true := by
  dsimp only [t88482, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t128004_ok,t128005_ok,t128006_ok,t128007_ok,t128008_ok]
  decide +kernel
def t88481 : CertTree := (.branch false t127999 [(3,t128000),(5,t128001),(7,t128002),(8,t128003)])
theorem t88481_ok : checkTreeNode 11 72 10 [1,4,3,0,9,0,6,0,0,2] [] [] t88481 = true := by
  dsimp only [t88481, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t127999_ok,t128000_ok,t128001_ok,t128002_ok,t128003_ok]
  decide +kernel
def t88480 : CertTree := (.dual 8 [(1,p 0x2aa90838f3452902946),(1,p 0x55121071e314a),(2,p 0x1321081a294a)] [])
theorem t88480_ok : checkTreeNode 11 72 10 [1,4,3,9,0,0,6,0,0,2] [] [] t88480 = true := by
  decide +kernel
def t88479 : CertTree := (.dual 8 [(1,p 0x1554a41c89e68a41842082102),(1,p 0x54842069a2108)] [])
theorem t88479_ok : checkTreeNode 11 72 10 [1,4,3,0,0,0,6,0,0,2] [9] [] t88479 = true := by
  decide +kernel
def t88478 : CertTree := (.dual 2 [(1,p 0x44739c5922106),(1,p 0x44739c294a)] [])
theorem t88478_ok : checkTreeNode 11 72 10 [1,4,3,0,0,6,0,0,9,2] [] [] t88478 = true := by
  decide +kernel
def t88477 : CertTree := (.branch false t127994 [(3,t127995),(4,t127996),(6,t127997),(8,t127998)])
theorem t88477_ok : checkTreeNode 11 72 10 [1,4,3,0,0,6,0,9,0,2] [] [] t88477 = true := by
  dsimp only [t88477, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t127994_ok,t127995_ok,t127996_ok,t127997_ok,t127998_ok]
  decide +kernel
def t88476 : CertTree := (.branch false t127989 [(3,t127990),(4,t127991),(7,t127992),(8,t127993)])
theorem t88476_ok : checkTreeNode 11 72 10 [1,4,3,0,0,6,9,0,0,2] [] [] t88476 = true := by
  dsimp only [t88476, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t127989_ok,t127990_ok,t127991_ok,t127992_ok,t127993_ok]
  decide +kernel
def t88475 : CertTree := (.branch false t127984 [(3,t127985),(6,t127986),(7,t127987),(8,t127988)])
theorem t88475_ok : checkTreeNode 11 72 10 [1,4,3,0,9,6,0,0,0,2] [] [] t88475 = true := by
  dsimp only [t88475, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t127984_ok,t127985_ok,t127986_ok,t127987_ok,t127988_ok]
  decide +kernel
def t88474 : CertTree := (.dual 8 [(1,p 0x2aaa239cc3452902946),(1,p 0x551447398314a),(2,p 0x1344739c294a)] [])
theorem t88474_ok : checkTreeNode 11 72 10 [1,4,3,9,0,6,0,0,0,2] [] [] t88474 = true := by
  decide +kernel
def t88473 : CertTree := (.dual 8 [(1,p 0x1555520e61e68a41842082102),(1,p 0x5511ce71a2108)] [])
theorem t88473_ok : checkTreeNode 11 72 10 [1,4,3,0,0,6,0,0,0,2] [9] [] t88473 = true := by
  decide +kernel
def t53018 : CertTree := (.branch false t88485 [(3,t88486),(4,t88487),(5,t88488),(6,t88489),(8,t88490)])
theorem t53018_ok : checkTreeNode 11 72 9 [1,4,3,0,0,0,0,6,0,2] [] [] t53018 = true := by
  dsimp only [t53018, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t88485_ok,t88486_ok,t88487_ok,t88488_ok,t88489_ok,t88490_ok]
  decide +kernel
def t53017 : CertTree := (.branch false t88479 [(3,t88480),(4,t88481),(5,t88482),(7,t88483),(8,t88484)])
theorem t53017_ok : checkTreeNode 11 72 9 [1,4,3,0,0,0,6,0,0,2] [] [] t53017 = true := by
  dsimp only [t53017, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t88479_ok,t88480_ok,t88481_ok,t88482_ok,t88483_ok,t88484_ok]
  decide +kernel
def t53016 : CertTree := (.branch false t88473 [(3,t88474),(4,t88475),(6,t88476),(7,t88477),(8,t88478)])
theorem t53016_ok : checkTreeNode 11 72 9 [1,4,3,0,0,6,0,0,0,2] [] [] t53016 = true := by
  dsimp only [t53016, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t88473_ok,t88474_ok,t88475_ok,t88476_ok,t88477_ok,t88478_ok]
  decide +kernel
def t27069 : CertTree := (.advance 0 3 t53018)
theorem t27069_ok : checkTreeNode 11 72 8 [1,4,3,0,0,0,0,6,0,2] [] [] t27069 = true := by
  dsimp only [t27069, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t53018_ok]
  decide +kernel
def t27068 : CertTree := (.advance 0 3 t53017)
theorem t27068_ok : checkTreeNode 11 72 8 [1,4,3,0,0,0,6,0,0,2] [] [] t27068 = true := by
  dsimp only [t27068, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t53017_ok]
  decide +kernel
def t27067 : CertTree := (.advance 0 3 t53016)
theorem t27067_ok : checkTreeNode 11 72 8 [1,4,3,0,0,6,0,0,0,2] [] [] t27067 = true := by
  dsimp only [t27067, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t53016_ok]
  decide +kernel
def t11269 : CertTree := (.dual 8 [(1,p 0x55544f3452902946),(1,p 0xaa289e314a),(2,p 0x9a279a294a)] [])
theorem t11269_ok : checkTreeNode 11 72 7 [1,4,6,3,0,0,0,0,0,2] [] [] t11269 = true := by
  decide +kernel
def t11268 : CertTree := (.dual 10003 [(1429,p 0x2aaa689e31482c418820c2),(1428,p 0xaa279a294a)] [])
theorem t11268_ok : checkTreeNode 11 72 7 [1,4,0,3,0,0,0,0,0,2] [6] [] t11268 = true := by
  decide +kernel
def t11114 : CertTree := (.conflictDup 0 3 8 10)
theorem t11114_ok : checkTreeNode 11 72 7 [1,4,3,0,0,0,0,0,6,2] [] [] t11114 = true := by
  decide +kernel
def t11113 : CertTree := (.advance 1 3 t27069)
theorem t11113_ok : checkTreeNode 11 72 7 [1,4,3,0,0,0,0,6,0,2] [] [] t11113 = true := by
  dsimp only [t11113, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t27069_ok]
  decide +kernel
def t11112 : CertTree := (.advance 1 3 t27068)
theorem t11112_ok : checkTreeNode 11 72 7 [1,4,3,0,0,0,6,0,0,2] [] [] t11112 = true := by
  dsimp only [t11112, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t27068_ok]
  decide +kernel
def t11111 : CertTree := (.advance 1 3 t27067)
theorem t11111_ok : checkTreeNode 11 72 7 [1,4,3,0,0,6,0,0,0,2] [] [] t11111 = true := by
  dsimp only [t11111, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t27067_ok]
  decide +kernel
end Pure11L72
