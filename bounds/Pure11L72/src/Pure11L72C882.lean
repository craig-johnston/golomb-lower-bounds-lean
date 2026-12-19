import Pure11L72C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000

namespace Pure11L72
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge
open LeapsInBounds.Golomb
def t227877 : CertTree := (.conflictDup 3 5 7 10)
theorem t227877_ok : checkTreeNode 11 72 16 [4,1,7,15,6,14,3,10,9,2] [] [] t227877 = true := by
  decide +kernel
def t227876 : CertTree := (.dual 1 [] [])
theorem t227876_ok : checkTreeNode 11 72 16 [4,1,7,0,6,14,3,10,9,2] [15] [] t227876 = true := by
  decide +kernel
def t227875 : CertTree := (.conflictDup 1 4 7 9)
theorem t227875_ok : checkTreeNode 11 72 16 [4,1,7,15,6,10,3,14,9,2] [] [] t227875 = true := by
  decide +kernel
def t227874 : CertTree := (.dual 1 [] [])
theorem t227874_ok : checkTreeNode 11 72 16 [4,1,7,0,6,10,3,14,9,2] [15] [] t227874 = true := by
  decide +kernel
def t227873 : CertTree := (.conflictDup 0 4 7 10)
theorem t227873_ok : checkTreeNode 11 72 16 [4,1,7,14,6,10,3,15,9,2] [] [] t227873 = true := by
  decide +kernel
def t227872 : CertTree := (.dual 1 [] [])
theorem t227872_ok : checkTreeNode 11 72 16 [4,1,7,14,6,10,3,0,9,2] [15] [] t227872 = true := by
  decide +kernel
def t224665 : CertTree := (.conflictDup 2 4 6 10)
theorem t224665_ok : checkTreeNode 11 72 15 [4,1,14,11,7,6,3,12,8,2] [] [] t224665 = true := by
  decide +kernel
def t224664 : CertTree := (.dual 30 [(1,p 0x34518828c2),(2,p 0x2c418820c2),(2,p 0x1c318818c2)] [])
theorem t224664_ok : checkTreeNode 11 72 15 [4,1,0,11,7,6,3,12,8,2] [14] [] t224664 = true := by
  decide +kernel
def t224663 : CertTree := (.branch false t227876 [(3,t227877)])
theorem t224663_ok : checkTreeNode 11 72 15 [4,1,7,0,6,14,3,10,9,2] [] [] t224663 = true := by
  dsimp only [t224663, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t227876_ok,t227877_ok]
  decide +kernel
def t224662 : CertTree := (.conflictDup 2 4 7 10)
theorem t224662_ok : checkTreeNode 11 72 15 [4,1,7,14,6,0,3,10,9,2] [] [] t224662 = true := by
  decide +kernel
def t224661 : CertTree := (.dual 1 [] [])
theorem t224661_ok : checkTreeNode 11 72 15 [4,1,7,0,6,0,3,10,9,2] [14] [] t224661 = true := by
  decide +kernel
def t224660 : CertTree := (.branch false t227874 [(3,t227875)])
theorem t224660_ok : checkTreeNode 11 72 15 [4,1,7,0,6,10,3,14,9,2] [] [] t224660 = true := by
  dsimp only [t224660, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t227874_ok,t227875_ok]
  decide +kernel
def t224659 : CertTree := (.branch false t227872 [(7,t227873)])
theorem t224659_ok : checkTreeNode 11 72 15 [4,1,7,14,6,10,3,0,9,2] [] [] t224659 = true := by
  dsimp only [t224659, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t227872_ok,t227873_ok]
  decide +kernel
def t224658 : CertTree := (.dual 2 [(1,p 0x44841c2108)] [])
theorem t224658_ok : checkTreeNode 11 72 15 [4,1,7,0,6,10,3,0,9,2] [14] [] t224658 = true := by
  decide +kernel
def t217339 : CertTree := (.branch false t224664 [(2,t224665)])
theorem t217339_ok : checkTreeNode 11 72 14 [4,1,0,11,7,6,3,12,8,2] [] [] t217339 = true := by
  dsimp only [t217339, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t224664_ok,t224665_ok]
  decide +kernel
def t217338 : CertTree := (.conflictDup 0 4 7 10)
theorem t217338_ok : checkTreeNode 11 72 14 [4,1,11,7,0,6,3,13,8,2] [] [] t217338 = true := by
  decide +kernel
def t217337 : CertTree := (.conflictDup 1 4 4 6)
theorem t217337_ok : checkTreeNode 11 72 14 [4,1,11,7,13,6,3,0,8,2] [] [] t217337 = true := by
  decide +kernel
def t217336 : CertTree := (.dual 8 [(1,p 0x54a41c4a0c3c72902946)] [])
theorem t217336_ok : checkTreeNode 11 72 14 [4,1,11,7,0,6,3,0,8,2] [13] [] t217336 = true := by
  decide +kernel
def t217335 : CertTree := (.conflictDup 3 5 7 10)
theorem t217335_ok : checkTreeNode 11 72 14 [4,1,0,7,13,6,3,8,10,2] [] [] t217335 = true := by
  decide +kernel
def t217334 : CertTree := (.conflictDup 2 4 7 10)
theorem t217334_ok : checkTreeNode 11 72 14 [4,1,13,7,0,6,3,8,10,2] [] [] t217334 = true := by
  decide +kernel
def t217333 : CertTree := (.dual 30 [(1,p 0x22394834518828c2),(2,p 0x1e31482c418820c2),(2,p 0x1a29481c318818c2),(1,p 0x294a)] [])
theorem t217333_ok : checkTreeNode 11 72 14 [4,1,0,7,0,6,3,8,10,2] [13] [] t217333 = true := by
  decide +kernel
def t217332 : CertTree := (.branch false t224661 [(3,t224662),(5,t224663)])
theorem t217332_ok : checkTreeNode 11 72 14 [4,1,7,0,6,0,3,10,9,2] [] [] t217332 = true := by
  dsimp only [t217332, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t224661_ok,t224662_ok,t224663_ok]
  decide +kernel
def t217331 : CertTree := (.branch false t224658 [(3,t224659),(7,t224660)])
theorem t217331_ok : checkTreeNode 11 72 14 [4,1,7,0,6,10,3,0,9,2] [] [] t217331 = true := by
  dsimp only [t217331, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t224658_ok,t224659_ok,t224660_ok]
  decide +kernel
def t217330 : CertTree := (.conflictDup 1 5 7 10)
theorem t217330_ok : checkTreeNode 11 72 14 [4,1,7,10,6,0,3,13,9,2] [] [] t217330 = true := by
  decide +kernel
def t217329 : CertTree := (.conflictDup 3 5 5 7)
theorem t217329_ok : checkTreeNode 11 72 14 [4,1,7,10,6,13,3,0,9,2] [] [] t217329 = true := by
  decide +kernel
def t217328 : CertTree := (.dual 30 [(1,p 0x54a41ca9062873103186),(2,p 0x2a520e4473143188),(2,p 0x29081e318a),(1,p 0x318c)] [])
theorem t217328_ok : checkTreeNode 11 72 14 [4,1,7,10,6,0,3,0,9,2] [13] [] t217328 = true := by
  decide +kernel
def t202594 : CertTree := (.conflictDup 4 6 8 10)
theorem t202594_ok : checkTreeNode 11 72 13 [4,1,0,11,8,6,3,7,12,2] [] [] t202594 = true := by
  decide +kernel
def t202593 : CertTree := (.conflictDup 1 4 4 8)
theorem t202593_ok : checkTreeNode 11 72 13 [4,1,12,11,8,6,3,7,0,2] [] [] t202593 = true := by
  decide +kernel
def t202592 : CertTree := (.dual 30 [(1,p 0xa94940a49c524c34518828c2),(2,p 0x54a4a0524e2c418820c2),(2,p 0x2a52501c318818c2),(1,p 0x5252)] [])
theorem t202592_ok : checkTreeNode 11 72 13 [4,1,0,11,8,6,3,7,0,2] [12] [] t202592 = true := by
  decide +kernel
def t202591 : CertTree := (.conflictDup 3 5 7 10)
theorem t202591_ok : checkTreeNode 11 72 13 [4,1,0,8,12,6,3,7,11,2] [] [] t202591 = true := by
  decide +kernel
def t202590 : CertTree := (.conflictDup 1 3 8 10)
theorem t202590_ok : checkTreeNode 11 72 13 [4,1,12,8,0,6,3,7,11,2] [] [] t202590 = true := by
  decide +kernel
def t202589 : CertTree := (.dual 30 [(1,p 0x22394834518828c2),(2,p 0x1e31482c418820c2),(2,p 0x1a29481c318818c2),(1,p 0x294a)] [])
theorem t202589_ok : checkTreeNode 11 72 13 [4,1,0,8,0,6,3,7,11,2] [12] [] t202589 = true := by
  decide +kernel
def t202588 : CertTree := (.conflictDup 3 5 7 9)
theorem t202588_ok : checkTreeNode 11 72 13 [4,1,0,8,11,6,3,7,12,2] [] [] t202588 = true := by
  decide +kernel
def t202587 : CertTree := (.conflictDup 2 4 4 7)
theorem t202587_ok : checkTreeNode 11 72 13 [4,1,12,8,11,6,3,7,0,2] [] [] t202587 = true := by
  decide +kernel
def t202586 : CertTree := (.dual 30 [(1,p 0xa94940a49c524c34518828c2),(2,p 0x54a4a0524e2c418820c2),(2,p 0x2a52501c318818c2),(1,p 0x5252)] [])
theorem t202586_ok : checkTreeNode 11 72 13 [4,1,0,8,11,6,3,7,0,2] [12] [] t202586 = true := by
  decide +kernel
def t202585 : CertTree := (.conflictDup 3 5 7 9)
theorem t202585_ok : checkTreeNode 11 72 13 [4,1,0,12,7,6,3,11,8,2] [] [] t202585 = true := by
  decide +kernel
def t202584 : CertTree := (.conflictDup 1 3 4 6)
theorem t202584_ok : checkTreeNode 11 72 13 [4,1,12,0,7,6,3,11,8,2] [] [] t202584 = true := by
  decide +kernel
def t202583 : CertTree := (.dual 30 [(1,p 0xf34518828c2),(2,p 0xd2c418820c2),(2,p 0xb1c318818c2),(1,p 0x2108)] [])
theorem t202583_ok : checkTreeNode 11 72 13 [4,1,0,0,7,6,3,11,8,2] [12] [] t202583 = true := by
  decide +kernel
def t202582 : CertTree := (.advance 4 6 t217339)
theorem t202582_ok : checkTreeNode 11 72 13 [4,1,0,11,7,6,3,12,8,2] [] [] t202582 = true := by
  dsimp only [t202582, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t217339_ok]
  decide +kernel
def t202581 : CertTree := (.conflictDup 1 3 4 6)
theorem t202581_ok : checkTreeNode 11 72 13 [4,1,12,11,7,6,3,0,8,2] [] [] t202581 = true := by
  decide +kernel
def t202580 : CertTree := (.dual 2 [(1,p 0x1121070e18c4)] [])
theorem t202580_ok : checkTreeNode 11 72 13 [4,1,0,11,7,6,3,0,8,2] [12] [] t202580 = true := by
  decide +kernel
def t202579 : CertTree := (.conflictDup 4 7 7 10)
theorem t202579_ok : checkTreeNode 11 72 13 [4,1,0,7,12,6,3,11,8,2] [] [] t202579 = true := by
  decide +kernel
def t202578 : CertTree := (.conflictDup 2 4 7 9)
theorem t202578_ok : checkTreeNode 11 72 13 [4,1,12,7,0,6,3,11,8,2] [] [] t202578 = true := by
  decide +kernel
def t202577 : CertTree := (.dual 30 [(1,p 0x22394834518828c2),(2,p 0x1e31482c418820c2),(2,p 0x1a29481c318818c2),(1,p 0x294a)] [])
theorem t202577_ok : checkTreeNode 11 72 13 [4,1,0,7,0,6,3,11,8,2] [12] [] t202577 = true := by
  decide +kernel
def t202576 : CertTree := (.conflictDup 4 7 7 9)
theorem t202576_ok : checkTreeNode 11 72 13 [4,1,0,7,11,6,3,12,8,2] [] [] t202576 = true := by
  decide +kernel
def t202575 : CertTree := (.conflictDup 1 4 4 7)
theorem t202575_ok : checkTreeNode 11 72 13 [4,1,12,7,11,6,3,0,8,2] [] [] t202575 = true := by
  decide +kernel
def t202574 : CertTree := (.dual 9 [(1,p 0x54a41c520c2c418820c2)] [])
theorem t202574_ok : checkTreeNode 11 72 13 [4,1,0,7,11,6,3,0,8,2] [12] [] t202574 = true := by
  decide +kernel
def t202573 : CertTree := (.branch false t217336 [(4,t217337),(7,t217338)])
theorem t202573_ok : checkTreeNode 11 72 13 [4,1,11,7,0,6,3,0,8,2] [] [] t202573 = true := by
  dsimp only [t202573, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t217336_ok,t217337_ok,t217338_ok]
  decide +kernel
def t202572 : CertTree := (.branch false t217333 [(2,t217334),(4,t217335)])
theorem t202572_ok : checkTreeNode 11 72 13 [4,1,0,7,0,6,3,8,10,2] [] [] t202572 = true := by
  dsimp only [t202572, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t217333_ok,t217334_ok,t217335_ok]
  decide +kernel
def t202571 : CertTree := (.conflictDup 5 7 7 9)
theorem t202571_ok : checkTreeNode 11 72 13 [4,1,0,10,6,12,3,8,7,2] [] [] t202571 = true := by
  decide +kernel
def t202570 : CertTree := (.conflictDup 0 3 7 10)
theorem t202570_ok : checkTreeNode 11 72 13 [4,1,12,10,6,0,3,8,7,2] [] [] t202570 = true := by
  decide +kernel
def t202569 : CertTree := (.dual 30 [(1,p 0x548314398834518828c2),(2,p 0x44731431882c418820c2),(2,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t202569_ok : checkTreeNode 11 72 13 [4,1,0,10,6,0,3,8,7,2] [12] [] t202569 = true := by
  decide +kernel
def t202568 : CertTree := (.conflictDup 3 6 6 10)
theorem t202568_ok : checkTreeNode 11 72 13 [4,1,0,10,6,8,3,12,7,2] [] [] t202568 = true := by
  decide +kernel
def t202567 : CertTree := (.conflictDup 0 3 4 7)
theorem t202567_ok : checkTreeNode 11 72 13 [4,1,12,10,6,8,3,0,7,2] [] [] t202567 = true := by
  decide +kernel
def t202566 : CertTree := (.dual 2 [(1,p 0x1121070e18c4)] [])
theorem t202566_ok : checkTreeNode 11 72 13 [4,1,0,10,6,8,3,0,7,2] [12] [] t202566 = true := by
  decide +kernel
def t202565 : CertTree := (.conflictDup 1 4 7 9)
theorem t202565_ok : checkTreeNode 11 72 13 [4,1,10,8,6,0,3,12,7,2] [] [] t202565 = true := by
  decide +kernel
def t202564 : CertTree := (.conflictDup 0 3 5 7)
theorem t202564_ok : checkTreeNode 11 72 13 [4,1,10,8,6,12,3,0,7,2] [] [] t202564 = true := by
  decide +kernel
def t202563 : CertTree := (.dual 30 [(1,p 0x54a41ca9062873103186),(2,p 0x2a520e4473143188),(2,p 0x29081e318a),(1,p 0x318c)] [])
theorem t202563_ok : checkTreeNode 11 72 13 [4,1,10,8,6,0,3,0,7,2] [12] [] t202563 = true := by
  decide +kernel
def t202562 : CertTree := (.conflictDup 4 6 8 10)
theorem t202562_ok : checkTreeNode 11 72 13 [4,1,0,9,6,8,3,7,12,2] [] [] t202562 = true := by
  decide +kernel
def t202561 : CertTree := (.conflictDup 0 3 4 7)
theorem t202561_ok : checkTreeNode 11 72 13 [4,1,12,9,6,8,3,7,0,2] [] [] t202561 = true := by
  decide +kernel
def t202560 : CertTree := (.dual 30 [(1,p 0xa94940a49c524c34518828c2),(2,p 0x54a4a0524e2c418820c2),(2,p 0x2a52501c318818c2),(1,p 0x5252)] [])
theorem t202560_ok : checkTreeNode 11 72 13 [4,1,0,9,6,8,3,7,0,2] [12] [] t202560 = true := by
  decide +kernel
def t202559 : CertTree := (.conflictDup 4 6 7 10)
theorem t202559_ok : checkTreeNode 11 72 13 [4,1,0,8,6,12,3,7,9,2] [] [] t202559 = true := by
  decide +kernel
def t202558 : CertTree := (.conflictDup 1 4 6 10)
theorem t202558_ok : checkTreeNode 11 72 13 [4,1,12,8,6,0,3,7,9,2] [] [] t202558 = true := by
  decide +kernel
def t202557 : CertTree := (.dual 30 [(1,p 0x548314398834518828c2),(2,p 0x44731431882c418820c2),(2,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t202557_ok : checkTreeNode 11 72 13 [4,1,0,8,6,0,3,7,9,2] [12] [] t202557 = true := by
  decide +kernel
def t202556 : CertTree := (.conflictDup 5 7 8 10)
theorem t202556_ok : checkTreeNode 11 72 13 [4,1,8,0,6,11,3,7,12,2] [] [] t202556 = true := by
  decide +kernel
def t202555 : CertTree := (.conflictDup 1 4 5 8)
theorem t202555_ok : checkTreeNode 11 72 13 [4,1,8,12,6,11,3,7,0,2] [] [] t202555 = true := by
  decide +kernel
def t202554 : CertTree := (.dual 30 [(1,p 0x15292814938a49878c41852082902),(2,p 0xa94940a49c68a41842082102),(2,p 0x54a4a02908),(1,p 0xa4a42108)] [])
theorem t202554_ok : checkTreeNode 11 72 13 [4,1,8,0,6,11,3,7,0,2] [12] [] t202554 = true := by
  decide +kernel
def t202553 : CertTree := (.conflictDup 2 4 7 9)
theorem t202553_ok : checkTreeNode 11 72 13 [4,1,8,11,6,0,3,7,12,2] [] [] t202553 = true := by
  decide +kernel
def t202552 : CertTree := (.dual 6 [(1,p 0x54a4a0524e)] [])
theorem t202552_ok : checkTreeNode 11 72 13 [4,1,8,11,6,12,3,7,0,2] [] [] t202552 = true := by
  decide +kernel
def t202551 : CertTree := (.dual 30 [(1,p 0xa94940a49ca9062873103186),(2,p 0x54a4a0524e4473143188),(2,p 0x1529281e318a),(1,p 0xa4a4318c)] [])
theorem t202551_ok : checkTreeNode 11 72 13 [4,1,8,11,6,0,3,7,0,2] [12] [] t202551 = true := by
  decide +kernel
def t202550 : CertTree := (.conflictDup 3 6 7 10)
theorem t202550_ok : checkTreeNode 11 72 13 [4,1,0,9,6,7,3,8,12,2] [] [] t202550 = true := by
  decide +kernel
def t202549 : CertTree := (.conflictDup 1 3 4 6)
theorem t202549_ok : checkTreeNode 11 72 13 [4,1,12,9,6,7,3,8,0,2] [] [] t202549 = true := by
  decide +kernel
def t202548 : CertTree := (.dual 30 [(1,p 0xa94940a49c524c34518828c2),(2,p 0x54a4a0524e2c418820c2),(2,p 0x2a52501c318818c2),(1,p 0x5252)] [])
theorem t202548_ok : checkTreeNode 11 72 13 [4,1,0,9,6,7,3,8,0,2] [12] [] t202548 = true := by
  decide +kernel
def t202547 : CertTree := (.conflictDup 3 6 7 9)
theorem t202547_ok : checkTreeNode 11 72 13 [4,1,0,8,6,7,3,12,9,2] [] [] t202547 = true := by
  decide +kernel
def t202546 : CertTree := (.conflictDup 1 3 4 6)
theorem t202546_ok : checkTreeNode 11 72 13 [4,1,12,8,6,7,3,0,9,2] [] [] t202546 = true := by
  decide +kernel
def t202545 : CertTree := (.dual 9998 [(833,p 0x54a41c520c24418820c2),(2500,p 0x21080e18c4)] [])
theorem t202545_ok : checkTreeNode 11 72 13 [4,1,0,8,6,7,3,0,9,2] [12] [] t202545 = true := by
  decide +kernel
def t202544 : CertTree := (.advance 6 8 t217332)
theorem t202544_ok : checkTreeNode 11 72 13 [4,1,7,0,6,0,3,10,9,2] [] [] t202544 = true := by
  dsimp only [t202544, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t217332_ok]
  decide +kernel
def t202543 : CertTree := (.advance 5 7 t217331)
theorem t202543_ok : checkTreeNode 11 72 13 [4,1,7,0,6,10,3,0,9,2] [] [] t202543 = true := by
  dsimp only [t202543, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t217331_ok]
  decide +kernel
def t202542 : CertTree := (.branch false t217328 [(5,t217329),(7,t217330)])
theorem t202542_ok : checkTreeNode 11 72 13 [4,1,7,10,6,0,3,0,9,2] [] [] t202542 = true := by
  dsimp only [t202542, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t217328_ok,t217329_ok,t217330_ok]
  decide +kernel
def t176255 : CertTree := (.dual 10002 [(1429,p 0xf24418818c2),(1428,p 0x48e18c4)] [])
theorem t176255_ok : checkTreeNode 11 72 12 [4,1,0,0,8,6,3,7,11,2] [] [] t176255 = true := by
  decide +kernel
def t176254 : CertTree := (.branch false t202592 [(2,t202593),(8,t202594)])
theorem t176254_ok : checkTreeNode 11 72 12 [4,1,0,11,8,6,3,7,0,2] [] [] t176254 = true := by
  dsimp only [t176254, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t202592_ok,t202593_ok,t202594_ok]
  decide +kernel
def t176253 : CertTree := (.conflictDup 0 3 5 8)
theorem t176253_ok : checkTreeNode 11 72 12 [4,1,11,0,8,6,3,7,0,2] [] [] t176253 = true := by
  decide +kernel
def t176252 : CertTree := (.dual 30 [(1,p 0x2a5250292714930f34518828c2),(2,p 0x15292814938d2c418820c2),(2,p 0xa94940b1c318818c2),(1,p 0xa4a42108)] [])
theorem t176252_ok : checkTreeNode 11 72 12 [4,1,0,0,8,6,3,7,0,2] [11] [] t176252 = true := by
  decide +kernel
def t176251 : CertTree := (.branch false t202589 [(2,t202590),(4,t202591)])
theorem t176251_ok : checkTreeNode 11 72 12 [4,1,0,8,0,6,3,7,11,2] [] [] t176251 = true := by
  dsimp only [t176251, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t202589_ok,t202590_ok,t202591_ok]
  decide +kernel
def t176250 : CertTree := (.branch false t202586 [(2,t202587),(8,t202588)])
theorem t176250_ok : checkTreeNode 11 72 12 [4,1,0,8,11,6,3,7,0,2] [] [] t176250 = true := by
  dsimp only [t176250, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t202586_ok,t202587_ok,t202588_ok]
  decide +kernel
def t176249 : CertTree := (.conflictDup 0 3 5 8)
theorem t176249_ok : checkTreeNode 11 72 12 [4,1,11,8,0,6,3,7,0,2] [] [] t176249 = true := by
  decide +kernel
def t176248 : CertTree := (.dual 30 [(1,p 0x54a4a0524e292622394834518828c2),(2,p 0x2a525029271e31482c418820c2),(2,p 0x1529281a29481c318818c2),(1,p 0xa4a4294a)] [])
theorem t176248_ok : checkTreeNode 11 72 12 [4,1,0,8,0,6,3,7,0,2] [11] [] t176248 = true := by
  decide +kernel
def t176247 : CertTree := (.branch false t202583 [(2,t202584),(3,t202585)])
theorem t176247_ok : checkTreeNode 11 72 12 [4,1,0,0,7,6,3,11,8,2] [] [] t176247 = true := by
  dsimp only [t176247, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t202583_ok,t202584_ok,t202585_ok]
  decide +kernel
def t176246 : CertTree := (.branch false t202580 [(2,t202581),(7,t202582)])
theorem t176246_ok : checkTreeNode 11 72 12 [4,1,0,11,7,6,3,0,8,2] [] [] t176246 = true := by
  dsimp only [t176246, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t202580_ok,t202581_ok,t202582_ok]
  decide +kernel
def t176245 : CertTree := (.conflictDup 0 3 4 7)
theorem t176245_ok : checkTreeNode 11 72 12 [4,1,11,0,7,6,3,0,8,2] [] [] t176245 = true := by
  decide +kernel
def t176244 : CertTree := (.dual 10 [(2,p 0xa90838d1c318818c2),(1,p 0x10840b1c318818c2),(1,p 0x21081618c6)] [])
theorem t176244_ok : checkTreeNode 11 72 12 [4,1,0,0,7,6,3,0,8,2] [11] [] t176244 = true := by
  decide +kernel
def t176243 : CertTree := (.conflictDup 3 6 7 9)
theorem t176243_ok : checkTreeNode 11 72 12 [4,1,0,8,7,6,3,11,10,2] [] [] t176243 = true := by
  decide +kernel
def t176242 : CertTree := (.conflictDup 1 3 8 10)
theorem t176242_ok : checkTreeNode 11 72 12 [4,1,11,8,7,6,3,0,10,2] [] [] t176242 = true := by
  decide +kernel
def t176241 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t176241_ok : checkTreeNode 11 72 12 [4,1,0,8,7,6,3,0,10,2] [11] [] t176241 = true := by
  decide +kernel
def t176240 : CertTree := (.branch false t202577 [(2,t202578),(4,t202579)])
theorem t176240_ok : checkTreeNode 11 72 12 [4,1,0,7,0,6,3,11,8,2] [] [] t176240 = true := by
  dsimp only [t176240, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t202577_ok,t202578_ok,t202579_ok]
  decide +kernel
def t176239 : CertTree := (.branch false t202574 [(2,t202575),(7,t202576)])
theorem t176239_ok : checkTreeNode 11 72 12 [4,1,0,7,11,6,3,0,8,2] [] [] t176239 = true := by
  dsimp only [t176239, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t202574_ok,t202575_ok,t202576_ok]
  decide +kernel
def t176238 : CertTree := (.advance 1 3 t202573)
theorem t176238_ok : checkTreeNode 11 72 12 [4,1,11,7,0,6,3,0,8,2] [] [] t176238 = true := by
  dsimp only [t176238, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t202573_ok]
  decide +kernel
def t176237 : CertTree := (.dual 10 [(1,p 0x2a520e25061e394824418820c2),(2,p 0x421018a50e18c4)] [])
theorem t176237_ok : checkTreeNode 11 72 12 [4,1,0,7,0,6,3,0,8,2] [11] [] t176237 = true := by
  decide +kernel
def t176236 : CertTree := (.advance 8 10 t202572)
theorem t176236_ok : checkTreeNode 11 72 12 [4,1,0,7,0,6,3,8,10,2] [] [] t176236 = true := by
  dsimp only [t176236, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t202572_ok]
  decide +kernel
def t176235 : CertTree := (.conflictDup 3 6 7 9)
theorem t176235_ok : checkTreeNode 11 72 12 [4,1,0,7,8,6,3,11,10,2] [] [] t176235 = true := by
  decide +kernel
def t176234 : CertTree := (.conflictDup 1 3 8 10)
theorem t176234_ok : checkTreeNode 11 72 12 [4,1,11,7,8,6,3,0,10,2] [] [] t176234 = true := by
  decide +kernel
def t176233 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t176233_ok : checkTreeNode 11 72 12 [4,1,0,7,8,6,3,0,10,2] [11] [] t176233 = true := by
  decide +kernel
def t176232 : CertTree := (.conflictDup 6 8 8 10)
theorem t176232_ok : checkTreeNode 11 72 12 [4,1,0,7,8,6,3,10,11,2] [] [] t176232 = true := by
  decide +kernel
def t176231 : CertTree := (.conflictDup 1 4 5 8)
theorem t176231_ok : checkTreeNode 11 72 12 [4,1,11,7,8,6,3,10,0,2] [] [] t176231 = true := by
  decide +kernel
def t176230 : CertTree := (.dual 30 [(1,p 0xa94940a49c524c34518828c2),(2,p 0x54a4a0524e2c418820c2),(2,p 0x2a52501c318818c2),(1,p 0x5252)] [])
theorem t176230_ok : checkTreeNode 11 72 12 [4,1,0,7,8,6,3,10,0,2] [11] [] t176230 = true := by
  decide +kernel
def t176229 : CertTree := (.branch false t202569 [(2,t202570),(5,t202571)])
theorem t176229_ok : checkTreeNode 11 72 12 [4,1,0,10,6,0,3,8,7,2] [] [] t176229 = true := by
  dsimp only [t176229, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t202569_ok,t202570_ok,t202571_ok]
  decide +kernel
def t176228 : CertTree := (.branch false t202566 [(2,t202567),(7,t202568)])
theorem t176228_ok : checkTreeNode 11 72 12 [4,1,0,10,6,8,3,0,7,2] [] [] t176228 = true := by
  dsimp only [t176228, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t202566_ok,t202567_ok,t202568_ok]
  decide +kernel
def t176227 : CertTree := (.conflictDup 4 6 7 9)
theorem t176227_ok : checkTreeNode 11 72 12 [4,1,0,8,6,11,3,10,7,2] [] [] t176227 = true := by
  decide +kernel
def t176226 : CertTree := (.conflictDup 2 4 7 10)
theorem t176226_ok : checkTreeNode 11 72 12 [4,1,11,8,6,0,3,10,7,2] [] [] t176226 = true := by
  decide +kernel
def t176225 : CertTree := (.dual 30 [(1,p 0x548314398834518828c2),(2,p 0x44731431882c418820c2),(2,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t176225_ok : checkTreeNode 11 72 12 [4,1,0,8,6,0,3,10,7,2] [11] [] t176225 = true := by
  decide +kernel
def t176224 : CertTree := (.conflictDup 3 5 6 8)
theorem t176224_ok : checkTreeNode 11 72 12 [4,1,0,8,6,10,3,11,7,2] [] [] t176224 = true := by
  decide +kernel
def t176223 : CertTree := (.conflictDup 2 4 4 7)
theorem t176223_ok : checkTreeNode 11 72 12 [4,1,11,8,6,10,3,0,7,2] [] [] t176223 = true := by
  decide +kernel
def t176222 : CertTree := (.dual 8 [(1,p 0xa948388418420a2c518820c2)] [])
theorem t176222_ok : checkTreeNode 11 72 12 [4,1,0,8,6,10,3,0,7,2] [11] [] t176222 = true := by
  decide +kernel
def t176221 : CertTree := (.branch false t202563 [(5,t202564),(7,t202565)])
theorem t176221_ok : checkTreeNode 11 72 12 [4,1,10,8,6,0,3,0,7,2] [] [] t176221 = true := by
  dsimp only [t176221, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t202563_ok,t202564_ok,t202565_ok]
  decide +kernel
def t176220 : CertTree := (.branch false t202560 [(2,t202561),(8,t202562)])
theorem t176220_ok : checkTreeNode 11 72 12 [4,1,0,9,6,8,3,7,0,2] [] [] t176220 = true := by
  dsimp only [t176220, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t202560_ok,t202561_ok,t202562_ok]
  decide +kernel
def t176219 : CertTree := (.branch false t202557 [(2,t202558),(5,t202559)])
theorem t176219_ok : checkTreeNode 11 72 12 [4,1,0,8,6,0,3,7,9,2] [] [] t176219 = true := by
  dsimp only [t176219, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t202557_ok,t202558_ok,t202559_ok]
  decide +kernel
def t176218 : CertTree := (.conflictDup 4 7 7 9)
theorem t176218_ok : checkTreeNode 11 72 12 [4,1,0,8,6,9,3,7,11,2] [] [] t176218 = true := by
  decide +kernel
def t176217 : CertTree := (.conflictDup 2 4 5 8)
theorem t176217_ok : checkTreeNode 11 72 12 [4,1,11,8,6,9,3,7,0,2] [] [] t176217 = true := by
  decide +kernel
def t176216 : CertTree := (.dual 30 [(1,p 0xa94940a49c524c34518828c2),(2,p 0x54a4a0524e2c418820c2),(2,p 0x2a52501c318818c2),(1,p 0x5252)] [])
theorem t176216_ok : checkTreeNode 11 72 12 [4,1,0,8,6,9,3,7,0,2] [11] [] t176216 = true := by
  decide +kernel
def t176215 : CertTree := (.conflictDup 0 3 8 10)
theorem t176215_ok : checkTreeNode 11 72 12 [4,1,8,0,6,0,3,7,11,2] [] [] t176215 = true := by
  decide +kernel
def t176214 : CertTree := (.branch false t202554 [(3,t202555),(8,t202556)])
theorem t176214_ok : checkTreeNode 11 72 12 [4,1,8,0,6,11,3,7,0,2] [] [] t176214 = true := by
  dsimp only [t176214, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t202554_ok,t202555_ok,t202556_ok]
  decide +kernel
def t176213 : CertTree := (.branch false t202551 [(5,t202552),(8,t202553)])
theorem t176213_ok : checkTreeNode 11 72 12 [4,1,8,11,6,0,3,7,0,2] [] [] t176213 = true := by
  dsimp only [t176213, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t202551_ok,t202552_ok,t202553_ok]
  decide +kernel
def t176212 : CertTree := (.dual 30 [(1,p 0x54a4a0524e54831478c41852082902),(2,p 0x54a4a0524e44731468a41842082102),(2,p 0x2a52503c63142908),(1,p 0x1494863182108)] [])
theorem t176212_ok : checkTreeNode 11 72 12 [4,1,8,0,6,0,3,7,0,2] [11] [] t176212 = true := by
  decide +kernel
def t176211 : CertTree := (.branch false t202548 [(2,t202549),(8,t202550)])
theorem t176211_ok : checkTreeNode 11 72 12 [4,1,0,9,6,7,3,8,0,2] [] [] t176211 = true := by
  dsimp only [t176211, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t202548_ok,t202549_ok,t202550_ok]
  decide +kernel
def t176210 : CertTree := (.branch false t202545 [(2,t202546),(7,t202547)])
theorem t176210_ok : checkTreeNode 11 72 12 [4,1,0,8,6,7,3,0,9,2] [] [] t176210 = true := by
  dsimp only [t176210, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t202545_ok,t202546_ok,t202547_ok]
  decide +kernel
def t176209 : CertTree := (.conflictDup 4 6 8 10)
theorem t176209_ok : checkTreeNode 11 72 12 [4,1,0,8,6,7,3,9,11,2] [] [] t176209 = true := by
  decide +kernel
def t176208 : CertTree := (.conflictDup 1 3 6 8)
theorem t176208_ok : checkTreeNode 11 72 12 [4,1,11,8,6,7,3,9,0,2] [] [] t176208 = true := by
  decide +kernel
def t176207 : CertTree := (.dual 30 [(1,p 0xa94940a49c524c34518828c2),(2,p 0x54a4a0524e2c418820c2),(2,p 0x2a52501c318818c2),(1,p 0x5252)] [])
theorem t176207_ok : checkTreeNode 11 72 12 [4,1,0,8,6,7,3,9,0,2] [11] [] t176207 = true := by
  decide +kernel
def t176206 : CertTree := (.conflictDup 4 6 7 9)
theorem t176206_ok : checkTreeNode 11 72 12 [4,1,0,7,6,11,3,9,8,2] [] [] t176206 = true := by
  decide +kernel
def t176205 : CertTree := (.conflictDup 1 4 7 10)
theorem t176205_ok : checkTreeNode 11 72 12 [4,1,11,7,6,0,3,9,8,2] [] [] t176205 = true := by
  decide +kernel
def t176204 : CertTree := (.dual 30 [(1,p 0x548314398834518828c2),(2,p 0x44731431882c418820c2),(2,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t176204_ok : checkTreeNode 11 72 12 [4,1,0,7,6,0,3,9,8,2] [11] [] t176204 = true := by
  decide +kernel
def t176203 : CertTree := (.conflictDup 3 6 6 9)
theorem t176203_ok : checkTreeNode 11 72 12 [4,1,0,7,6,9,3,11,8,2] [] [] t176203 = true := by
  decide +kernel
def t176202 : CertTree := (.conflictDup 1 3 5 7)
theorem t176202_ok : checkTreeNode 11 72 12 [4,1,11,7,6,9,3,0,8,2] [] [] t176202 = true := by
  decide +kernel
def t176201 : CertTree := (.dual 8 [(1,p 0xa948388418420a2c518820c2)] [])
theorem t176201_ok : checkTreeNode 11 72 12 [4,1,0,7,6,9,3,0,8,2] [11] [] t176201 = true := by
  decide +kernel
def t176200 : CertTree := (.advance 0 3 t202544)
theorem t176200_ok : checkTreeNode 11 72 12 [4,1,7,0,6,0,3,10,9,2] [] [] t176200 = true := by
  dsimp only [t176200, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t202544_ok]
  decide +kernel
def t176199 : CertTree := (.advance 0 3 t202543)
theorem t176199_ok : checkTreeNode 11 72 12 [4,1,7,0,6,10,3,0,9,2] [] [] t176199 = true := by
  dsimp only [t176199, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t202543_ok]
  decide +kernel
def t176198 : CertTree := (.advance 0 3 t202542)
theorem t176198_ok : checkTreeNode 11 72 12 [4,1,7,10,6,0,3,0,9,2] [] [] t176198 = true := by
  dsimp only [t176198, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t202542_ok]
  decide +kernel
def t141793 : CertTree := (.branch false t176252 [(2,t176253),(3,t176254),(8,t176255)])
theorem t141793_ok : checkTreeNode 11 72 11 [4,1,0,0,8,6,3,7,0,2] [] [] t141793 = true := by
  dsimp only [t141793, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t176252_ok,t176253_ok,t176254_ok,t176255_ok]
  decide +kernel
def t141792 : CertTree := (.branch false t176248 [(2,t176249),(4,t176250),(8,t176251)])
theorem t141792_ok : checkTreeNode 11 72 11 [4,1,0,8,0,6,3,7,0,2] [] [] t141792 = true := by
  dsimp only [t141792, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t176248_ok,t176249_ok,t176250_ok,t176251_ok]
  decide +kernel
def t141791 : CertTree := (.branch false t176244 [(2,t176245),(3,t176246),(7,t176247)])
theorem t141791_ok : checkTreeNode 11 72 11 [4,1,0,0,7,6,3,0,8,2] [] [] t141791 = true := by
  dsimp only [t141791, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t176244_ok,t176245_ok,t176246_ok,t176247_ok]
  decide +kernel
def t141790 : CertTree := (.dual 5 [(1,p 0xb1c318818c2),(1,p 0x48e18c4)] [])
theorem t141790_ok : checkTreeNode 11 72 11 [4,1,0,0,7,6,3,8,10,2] [] [] t141790 = true := by
  decide +kernel
def t141789 : CertTree := (.conflictDup 3 5 5 8)
theorem t141789_ok : checkTreeNode 11 72 11 [4,1,0,10,7,6,3,8,0,2] [] [] t141789 = true := by
  decide +kernel
def t141788 : CertTree := (.conflictDup 1 3 6 8)
theorem t141788_ok : checkTreeNode 11 72 11 [4,1,10,0,7,6,3,8,0,2] [] [] t141788 = true := by
  decide +kernel
def t141787 : CertTree := (.dual 30 [(1,p 0x2a5250292714930f34518828c2),(2,p 0x15292814938d2c418820c2),(2,p 0xa94940b1c318818c2),(1,p 0xa4a42108)] [])
theorem t141787_ok : checkTreeNode 11 72 11 [4,1,0,0,7,6,3,8,0,2] [10] [] t141787 = true := by
  decide +kernel
def t141786 : CertTree := (.branch false t176241 [(2,t176242),(7,t176243)])
theorem t141786_ok : checkTreeNode 11 72 11 [4,1,0,8,7,6,3,0,10,2] [] [] t141786 = true := by
  dsimp only [t141786, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t176241_ok,t176242_ok,t176243_ok]
  decide +kernel
def t141785 : CertTree := (.conflictDup 4 6 6 8)
theorem t141785_ok : checkTreeNode 11 72 11 [4,1,0,8,7,6,3,10,0,2] [] [] t141785 = true := by
  decide +kernel
def t141784 : CertTree := (.conflictDup 0 3 3 5)
theorem t141784_ok : checkTreeNode 11 72 11 [4,1,10,8,7,6,3,0,0,2] [] [] t141784 = true := by
  decide +kernel
def t141783 : CertTree := (.dual 30 [(1,p 0x2aa94838a418420a34518828c2),(2,p 0x1554a41c420c2c418820c2),(2,p 0x2a52101c318818c2),(1,p 0x5252)] [])
theorem t141783_ok : checkTreeNode 11 72 11 [4,1,0,8,7,6,3,0,0,2] [10] [] t141783 = true := by
  decide +kernel
def t141782 : CertTree := (.branch false t176237 [(2,t176238),(4,t176239),(7,t176240)])
theorem t141782_ok : checkTreeNode 11 72 11 [4,1,0,7,0,6,3,0,8,2] [] [] t141782 = true := by
  dsimp only [t141782, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t176237_ok,t176238_ok,t176239_ok,t176240_ok]
  decide +kernel
def t141781 : CertTree := (.advance 6 8 t176236)
theorem t141781_ok : checkTreeNode 11 72 11 [4,1,0,7,0,6,3,8,10,2] [] [] t141781 = true := by
  dsimp only [t141781, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t176236_ok]
  decide +kernel
def t141780 : CertTree := (.conflictDup 3 5 5 8)
theorem t141780_ok : checkTreeNode 11 72 11 [4,1,0,7,10,6,3,8,0,2] [] [] t141780 = true := by
  decide +kernel
def t141779 : CertTree := (.conflictDup 1 3 6 8)
theorem t141779_ok : checkTreeNode 11 72 11 [4,1,10,7,0,6,3,8,0,2] [] [] t141779 = true := by
  decide +kernel
def t141778 : CertTree := (.dual 30 [(1,p 0x54a4a0524e292622394834518828c2),(2,p 0x2a525029271e31482c418820c2),(2,p 0x1529281a29481c318818c2),(1,p 0xa4a4294a)] [])
theorem t141778_ok : checkTreeNode 11 72 11 [4,1,0,7,0,6,3,8,0,2] [10] [] t141778 = true := by
  decide +kernel
def t141777 : CertTree := (.branch false t176233 [(2,t176234),(7,t176235)])
theorem t141777_ok : checkTreeNode 11 72 11 [4,1,0,7,8,6,3,0,10,2] [] [] t141777 = true := by
  dsimp only [t141777, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t176233_ok,t176234_ok,t176235_ok]
  decide +kernel
def t141776 : CertTree := (.branch false t176230 [(2,t176231),(8,t176232)])
theorem t141776_ok : checkTreeNode 11 72 11 [4,1,0,7,8,6,3,10,0,2] [] [] t141776 = true := by
  dsimp only [t141776, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t176230_ok,t176231_ok,t176232_ok]
  decide +kernel
def t141775 : CertTree := (.conflictDup 2 4 4 7)
theorem t141775_ok : checkTreeNode 11 72 11 [4,1,10,7,8,6,3,0,0,2] [] [] t141775 = true := by
  decide +kernel
def t141774 : CertTree := (.dual 30 [(1,p 0x2aa94838a418420a34518828c2),(2,p 0x1554a41c420c2c418820c2),(2,p 0x2a52101c318818c2),(1,p 0x5252)] [])
theorem t141774_ok : checkTreeNode 11 72 11 [4,1,0,7,8,6,3,0,0,2] [10] [] t141774 = true := by
  decide +kernel
def t141773 : CertTree := (.conflictDup 0 3 8 10)
theorem t141773_ok : checkTreeNode 11 72 11 [4,1,7,0,0,6,3,0,10,2] [] [] t141773 = true := by
  decide +kernel
def t141772 : CertTree := (.dual 4 [(1,p 0x14948d24420c2104),(1,p 0x29291a2108)] [])
theorem t141772_ok : checkTreeNode 11 72 11 [4,1,7,0,0,6,3,10,0,2] [] [] t141772 = true := by
  decide +kernel
def t141771 : CertTree := (.dual 4 [(1,p 0xaa2420e24420c2104),(1,p 0x1544841c2108)] [])
theorem t141771_ok : checkTreeNode 11 72 11 [4,1,7,0,10,6,3,0,0,2] [] [] t141771 = true := by
  decide +kernel
def t141770 : CertTree := (.dual 2 [(1,p 0x1544841c314a)] [])
theorem t141770_ok : checkTreeNode 11 72 11 [4,1,7,10,0,6,3,0,0,2] [] [] t141770 = true := by
  decide +kernel
def t141769 : CertTree := (.dual 30 [(1,p 0xaaa520e29062278c41852082902),(2,p 0xaaa520e21061e68a41842082102),(2,p 0x1529081a2908),(1,p 0x2929162108)] [])
theorem t141769_ok : checkTreeNode 11 72 11 [4,1,7,0,0,6,3,0,0,2] [10] [] t141769 = true := by
  decide +kernel
def t141768 : CertTree := (.dual 5 [(1,p 0xb1c318818c2),(1,p 0x48e18c4)] [])
theorem t141768_ok : checkTreeNode 11 72 11 [4,1,0,0,6,10,3,8,7,2] [] [] t141768 = true := by
  decide +kernel
def t141767 : CertTree := (.advance 6 8 t176229)
theorem t141767_ok : checkTreeNode 11 72 11 [4,1,0,10,6,0,3,8,7,2] [] [] t141767 = true := by
  dsimp only [t141767, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t176229_ok]
  decide +kernel
def t141766 : CertTree := (.conflictDup 0 3 7 9)
theorem t141766_ok : checkTreeNode 11 72 11 [4,1,10,0,6,0,3,8,7,2] [] [] t141766 = true := by
  decide +kernel
def t141765 : CertTree := (.dual 30 [(1,p 0xa90628f34518828c2),(2,p 0x88e628d2c418820c2),(2,p 0x78c628b1c318818c2),(1,p 0x63182108)] [])
theorem t141765_ok : checkTreeNode 11 72 11 [4,1,0,0,6,0,3,8,7,2] [10] [] t141765 = true := by
  decide +kernel
def t141764 : CertTree := (.conflictDup 4 7 7 9)
theorem t141764_ok : checkTreeNode 11 72 11 [4,1,0,0,6,8,3,10,7,2] [] [] t141764 = true := by
  decide +kernel
def t141763 : CertTree := (.advance 5 7 t176228)
theorem t141763_ok : checkTreeNode 11 72 11 [4,1,0,10,6,8,3,0,7,2] [] [] t141763 = true := by
  dsimp only [t141763, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t176228_ok]
  decide +kernel
def t141762 : CertTree := (.conflictDup 1 3 5 7)
theorem t141762_ok : checkTreeNode 11 72 11 [4,1,10,0,6,8,3,0,7,2] [] [] t141762 = true := by
  decide +kernel
def t141761 : CertTree := (.dual 5 [(1,p 0xa90838b1c318818c2),(1,p 0x842048e18c4)] [])
theorem t141761_ok : checkTreeNode 11 72 11 [4,1,0,0,6,8,3,0,7,2] [10] [] t141761 = true := by
  decide +kernel
def t141760 : CertTree := (.branch false t176225 [(2,t176226),(5,t176227)])
theorem t141760_ok : checkTreeNode 11 72 11 [4,1,0,8,6,0,3,10,7,2] [] [] t141760 = true := by
  dsimp only [t141760, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t176225_ok,t176226_ok,t176227_ok]
  decide +kernel
def t141759 : CertTree := (.branch false t176222 [(2,t176223),(7,t176224)])
theorem t141759_ok : checkTreeNode 11 72 11 [4,1,0,8,6,10,3,0,7,2] [] [] t141759 = true := by
  dsimp only [t141759, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t176222_ok,t176223_ok,t176224_ok]
  decide +kernel
def t141758 : CertTree := (.advance 1 3 t176221)
theorem t141758_ok : checkTreeNode 11 72 11 [4,1,10,8,6,0,3,0,7,2] [] [] t141758 = true := by
  dsimp only [t141758, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t176221_ok]
  decide +kernel
def t141757 : CertTree := (.dual 9998 [(667,p 0x2a520e4c731439882c518820c2),(666,p 0x2a520e44731439882c418820c2)] [])
theorem t141757_ok : checkTreeNode 11 72 11 [4,1,0,8,6,0,3,0,7,2] [10] [] t141757 = true := by
  decide +kernel
def t141756 : CertTree := (.advance 5 7 t176220)
theorem t141756_ok : checkTreeNode 11 72 11 [4,1,0,9,6,8,3,7,0,2] [] [] t141756 = true := by
  dsimp only [t141756, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t176220_ok]
  decide +kernel
def t141755 : CertTree := (.advance 8 10 t176219)
theorem t141755_ok : checkTreeNode 11 72 11 [4,1,0,8,6,0,3,7,9,2] [] [] t141755 = true := by
  dsimp only [t141755, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t176219_ok]
  decide +kernel
def t141754 : CertTree := (.branch false t176216 [(2,t176217),(8,t176218)])
theorem t141754_ok : checkTreeNode 11 72 11 [4,1,0,8,6,9,3,7,0,2] [] [] t141754 = true := by
  dsimp only [t141754, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t176216_ok,t176217_ok,t176218_ok]
  decide +kernel
def t141753 : CertTree := (.branch false t176212 [(3,t176213),(5,t176214),(8,t176215)])
theorem t141753_ok : checkTreeNode 11 72 11 [4,1,8,0,6,0,3,7,0,2] [] [] t141753 = true := by
  dsimp only [t141753, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t176212_ok,t176213_ok,t176214_ok,t176215_ok]
  decide +kernel
def t141752 : CertTree := (.advance 6 8 t176211)
theorem t141752_ok : checkTreeNode 11 72 11 [4,1,0,9,6,7,3,8,0,2] [] [] t141752 = true := by
  dsimp only [t141752, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t176211_ok]
  decide +kernel
def t141751 : CertTree := (.advance 8 10 t176210)
theorem t141751_ok : checkTreeNode 11 72 11 [4,1,0,8,6,7,3,0,9,2] [] [] t141751 = true := by
  dsimp only [t141751, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t176210_ok]
  decide +kernel
def t141750 : CertTree := (.branch false t176207 [(2,t176208),(8,t176209)])
theorem t141750_ok : checkTreeNode 11 72 11 [4,1,0,8,6,7,3,9,0,2] [] [] t141750 = true := by
  dsimp only [t141750, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t176207_ok,t176208_ok,t176209_ok]
  decide +kernel
def t141749 : CertTree := (.branch false t176204 [(2,t176205),(5,t176206)])
theorem t141749_ok : checkTreeNode 11 72 11 [4,1,0,7,6,0,3,9,8,2] [] [] t141749 = true := by
  dsimp only [t141749, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t176204_ok,t176205_ok,t176206_ok]
  decide +kernel
def t141748 : CertTree := (.branch false t176201 [(2,t176202),(7,t176203)])
theorem t141748_ok : checkTreeNode 11 72 11 [4,1,0,7,6,9,3,0,8,2] [] [] t141748 = true := by
  dsimp only [t141748, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t176201_ok,t176202_ok,t176203_ok]
  decide +kernel
def t141747 : CertTree := (.conflictDup 5 7 8 10)
theorem t141747_ok : checkTreeNode 11 72 11 [4,1,0,7,6,9,3,8,10,2] [] [] t141747 = true := by
  decide +kernel
def t141746 : CertTree := (.conflictDup 1 3 6 8)
theorem t141746_ok : checkTreeNode 11 72 11 [4,1,10,7,6,9,3,8,0,2] [] [] t141746 = true := by
  decide +kernel
def t141745 : CertTree := (.dual 30 [(1,p 0xa94940a49c524c34518828c2),(2,p 0x54a4a0524e2c418820c2),(2,p 0x2a52501c318818c2),(1,p 0x5252)] [])
theorem t141745_ok : checkTreeNode 11 72 11 [4,1,0,7,6,9,3,8,0,2] [10] [] t141745 = true := by
  decide +kernel
def t141744 : CertTree := (.conflictDup 6 8 8 10)
theorem t141744_ok : checkTreeNode 11 72 11 [4,1,0,7,6,8,3,9,10,2] [] [] t141744 = true := by
  decide +kernel
def t141743 : CertTree := (.conflictDup 1 3 5 7)
theorem t141743_ok : checkTreeNode 11 72 11 [4,1,10,7,6,8,3,9,0,2] [] [] t141743 = true := by
  decide +kernel
def t141742 : CertTree := (.dual 30 [(1,p 0xa94940a49c524c34518828c2),(2,p 0x54a4a0524e2c418820c2),(2,p 0x2a52501c318818c2),(1,p 0x5252)] [])
theorem t141742_ok : checkTreeNode 11 72 11 [4,1,0,7,6,8,3,9,0,2] [10] [] t141742 = true := by
  decide +kernel
def t141741 : CertTree := (.advance 8 10 t176200)
theorem t141741_ok : checkTreeNode 11 72 11 [4,1,7,0,6,0,3,10,9,2] [] [] t141741 = true := by
  dsimp only [t141741, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t176200_ok]
  decide +kernel
def t141740 : CertTree := (.advance 8 10 t176199)
theorem t141740_ok : checkTreeNode 11 72 11 [4,1,7,0,6,10,3,0,9,2] [] [] t141740 = true := by
  dsimp only [t141740, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t176199_ok]
  decide +kernel
def t141739 : CertTree := (.advance 8 10 t176198)
theorem t141739_ok : checkTreeNode 11 72 11 [4,1,7,10,6,0,3,0,9,2] [] [] t141739 = true := by
  dsimp only [t141739, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t176198_ok]
  decide +kernel
def t141738 : CertTree := (.dual 10001 [(667,p 0x2a520e44831468a41852082902),(666,p 0x1525071e398a2c520c2904),(1334,p 0x21081a318a)] [])
theorem t141738_ok : checkTreeNode 11 72 11 [4,1,7,0,6,0,3,0,9,2] [10] [] t141738 = true := by
  decide +kernel
def t141737 : CertTree := (.conflictDup 0 3 8 10)
theorem t141737_ok : checkTreeNode 11 72 11 [4,1,7,9,6,0,3,0,10,2] [] [] t141737 = true := by
  decide +kernel
def t141736 : CertTree := (.dual 10003 [(556,p 0x54a4a0524e4483143988),(1111,p 0x2a5250292722398a)] [])
theorem t141736_ok : checkTreeNode 11 72 11 [4,1,7,9,6,0,3,10,0,2] [] [] t141736 = true := by
  decide +kernel
def t141735 : CertTree := (.conflictDup 2 4 4 6)
theorem t141735_ok : checkTreeNode 11 72 11 [4,1,7,9,6,10,3,0,0,2] [] [] t141735 = true := by
  decide +kernel
def t141734 : CertTree := (.dual 30 [(1,p 0x1554a41ca9062873103186),(2,p 0xaaa520e4473143188),(2,p 0x1529081e318a),(1,p 0xa4a4318c)] [])
theorem t141734_ok : checkTreeNode 11 72 11 [4,1,7,9,6,0,3,0,0,2] [10] [] t141734 = true := by
  decide +kernel
def t102374 : CertTree := (.advance 6 8 t141793)
theorem t102374_ok : checkTreeNode 11 72 10 [4,1,0,0,8,6,3,7,0,2] [] [] t102374 = true := by
  dsimp only [t102374, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t141793_ok]
  decide +kernel
def t102373 : CertTree := (.advance 6 8 t141792)
theorem t102373_ok : checkTreeNode 11 72 10 [4,1,0,8,0,6,3,7,0,2] [] [] t102373 = true := by
  dsimp only [t102373, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t141792_ok]
  decide +kernel
def t102372 : CertTree := (.advance 8 10 t141791)
theorem t102372_ok : checkTreeNode 11 72 10 [4,1,0,0,7,6,3,0,8,2] [] [] t102372 = true := by
  dsimp only [t102372, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t141791_ok]
  decide +kernel
def t102371 : CertTree := (.branch false t141787 [(2,t141788),(3,t141789),(8,t141790)])
theorem t102371_ok : checkTreeNode 11 72 10 [4,1,0,0,7,6,3,8,0,2] [] [] t102371 = true := by
  dsimp only [t102371, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t141787_ok,t141788_ok,t141789_ok,t141790_ok]
  decide +kernel
def t102370 : CertTree := (.branch false t141783 [(2,t141784),(7,t141785),(8,t141786)])
theorem t102370_ok : checkTreeNode 11 72 10 [4,1,0,8,7,6,3,0,0,2] [] [] t102370 = true := by
  dsimp only [t102370, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t141783_ok,t141784_ok,t141785_ok,t141786_ok]
  decide +kernel
def t102369 : CertTree := (.advance 8 10 t141782)
theorem t102369_ok : checkTreeNode 11 72 10 [4,1,0,7,0,6,3,0,8,2] [] [] t102369 = true := by
  dsimp only [t102369, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t141782_ok]
  decide +kernel
def t102368 : CertTree := (.branch false t141778 [(2,t141779),(4,t141780),(8,t141781)])
theorem t102368_ok : checkTreeNode 11 72 10 [4,1,0,7,0,6,3,8,0,2] [] [] t102368 = true := by
  dsimp only [t102368, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t141778_ok,t141779_ok,t141780_ok,t141781_ok]
  decide +kernel
def t102367 : CertTree := (.branch false t141774 [(2,t141775),(7,t141776),(8,t141777)])
theorem t102367_ok : checkTreeNode 11 72 10 [4,1,0,7,8,6,3,0,0,2] [] [] t102367 = true := by
  dsimp only [t102367, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t141774_ok,t141775_ok,t141776_ok,t141777_ok]
  decide +kernel
def t102366 : CertTree := (.branch false t141769 [(3,t141770),(4,t141771),(7,t141772),(8,t141773)])
theorem t102366_ok : checkTreeNode 11 72 10 [4,1,7,0,0,6,3,0,0,2] [] [] t102366 = true := by
  dsimp only [t102366, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t141769_ok,t141770_ok,t141771_ok,t141772_ok,t141773_ok]
  decide +kernel
def t102365 : CertTree := (.branch false t141765 [(2,t141766),(3,t141767),(5,t141768)])
theorem t102365_ok : checkTreeNode 11 72 10 [4,1,0,0,6,0,3,8,7,2] [] [] t102365 = true := by
  dsimp only [t102365, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t141765_ok,t141766_ok,t141767_ok,t141768_ok]
  decide +kernel
def t102364 : CertTree := (.branch false t141761 [(2,t141762),(3,t141763),(7,t141764)])
theorem t102364_ok : checkTreeNode 11 72 10 [4,1,0,0,6,8,3,0,7,2] [] [] t102364 = true := by
  dsimp only [t102364, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t141761_ok,t141762_ok,t141763_ok,t141764_ok]
  decide +kernel
def t102363 : CertTree := (.branch false t141757 [(2,t141758),(5,t141759),(7,t141760)])
theorem t102363_ok : checkTreeNode 11 72 10 [4,1,0,8,6,0,3,0,7,2] [] [] t102363 = true := by
  dsimp only [t102363, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t141757_ok,t141758_ok,t141759_ok,t141760_ok]
  decide +kernel
def t102362 : CertTree := (.conflictDup 5 7 8 10)
theorem t102362_ok : checkTreeNode 11 72 10 [4,1,0,0,6,8,3,7,9,2] [] [] t102362 = true := by
  decide +kernel
def t102361 : CertTree := (.advance 6 8 t141756)
theorem t102361_ok : checkTreeNode 11 72 10 [4,1,0,9,6,8,3,7,0,2] [] [] t102361 = true := by
  dsimp only [t102361, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t141756_ok]
  decide +kernel
def t102360 : CertTree := (.conflictDup 1 3 6 8)
theorem t102360_ok : checkTreeNode 11 72 10 [4,1,9,0,6,8,3,7,0,2] [] [] t102360 = true := by
  decide +kernel
def t102359 : CertTree := (.dual 30 [(1,p 0x2a5250292714930f34518828c2),(2,p 0x15292814938d2c418820c2),(2,p 0xa94940b1c318818c2),(1,p 0xa4a42108)] [])
theorem t102359_ok : checkTreeNode 11 72 10 [4,1,0,0,6,8,3,7,0,2] [9] [] t102359 = true := by
  decide +kernel
def t102358 : CertTree := (.advance 6 8 t141755)
theorem t102358_ok : checkTreeNode 11 72 10 [4,1,0,8,6,0,3,7,9,2] [] [] t102358 = true := by
  dsimp only [t102358, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t141755_ok]
  decide +kernel
def t102357 : CertTree := (.advance 6 8 t141754)
theorem t102357_ok : checkTreeNode 11 72 10 [4,1,0,8,6,9,3,7,0,2] [] [] t102357 = true := by
  dsimp only [t102357, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t141754_ok]
  decide +kernel
def t102356 : CertTree := (.conflictDup 1 3 6 8)
theorem t102356_ok : checkTreeNode 11 72 10 [4,1,9,8,6,0,3,7,0,2] [] [] t102356 = true := by
  decide +kernel
def t102355 : CertTree := (.dual 30 [(1,p 0x54a4a0524e548314398834518828c2),(2,p 0x54a4a0524e44731431882c418820c2),(2,p 0x1529281e318a1c318818c2),(1,p 0xa4a4318c)] [])
theorem t102355_ok : checkTreeNode 11 72 10 [4,1,0,8,6,0,3,7,0,2] [9] [] t102355 = true := by
  decide +kernel
def t102354 : CertTree := (.advance 6 8 t141753)
theorem t102354_ok : checkTreeNode 11 72 10 [4,1,8,0,6,0,3,7,0,2] [] [] t102354 = true := by
  dsimp only [t102354, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t141753_ok]
  decide +kernel
def t102353 : CertTree := (.conflictDup 6 8 8 10)
theorem t102353_ok : checkTreeNode 11 72 10 [4,1,0,0,6,7,3,8,9,2] [] [] t102353 = true := by
  decide +kernel
def t102352 : CertTree := (.advance 5 7 t141752)
theorem t102352_ok : checkTreeNode 11 72 10 [4,1,0,9,6,7,3,8,0,2] [] [] t102352 = true := by
  dsimp only [t102352, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t141752_ok]
  decide +kernel
def t102351 : CertTree := (.conflictDup 1 3 5 7)
theorem t102351_ok : checkTreeNode 11 72 10 [4,1,9,0,6,7,3,8,0,2] [] [] t102351 = true := by
  decide +kernel
def t102350 : CertTree := (.dual 30 [(1,p 0x2a5250292714930f34518828c2),(2,p 0x15292814938d2c418820c2),(2,p 0xa94940b1c318818c2),(1,p 0xa4a42108)] [])
theorem t102350_ok : checkTreeNode 11 72 10 [4,1,0,0,6,7,3,8,0,2] [9] [] t102350 = true := by
  decide +kernel
def t102349 : CertTree := (.advance 5 7 t141751)
theorem t102349_ok : checkTreeNode 11 72 10 [4,1,0,8,6,7,3,0,9,2] [] [] t102349 = true := by
  dsimp only [t102349, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t141751_ok]
  decide +kernel
def t102348 : CertTree := (.advance 5 7 t141750)
theorem t102348_ok : checkTreeNode 11 72 10 [4,1,0,8,6,7,3,9,0,2] [] [] t102348 = true := by
  dsimp only [t102348, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t141750_ok]
  decide +kernel
def t102347 : CertTree := (.conflictDup 1 3 5 7)
theorem t102347_ok : checkTreeNode 11 72 10 [4,1,9,8,6,7,3,0,0,2] [] [] t102347 = true := by
  decide +kernel
def t102346 : CertTree := (.dual 30 [(1,p 0x2aa94838a418420a34518828c2),(2,p 0x1554a41c420c2c418820c2),(2,p 0x2a52101c318818c2),(1,p 0x5252)] [])
theorem t102346_ok : checkTreeNode 11 72 10 [4,1,0,8,6,7,3,0,0,2] [9] [] t102346 = true := by
  decide +kernel
def t102345 : CertTree := (.advance 8 10 t141749)
theorem t102345_ok : checkTreeNode 11 72 10 [4,1,0,7,6,0,3,9,8,2] [] [] t102345 = true := by
  dsimp only [t102345, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t141749_ok]
  decide +kernel
def t102344 : CertTree := (.advance 8 10 t141748)
theorem t102344_ok : checkTreeNode 11 72 10 [4,1,0,7,6,9,3,0,8,2] [] [] t102344 = true := by
  dsimp only [t102344, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t141748_ok]
  decide +kernel
def t102343 : CertTree := (.conflictDup 1 3 8 10)
theorem t102343_ok : checkTreeNode 11 72 10 [4,1,9,7,6,0,3,0,8,2] [] [] t102343 = true := by
  decide +kernel
def t102342 : CertTree := (.dual 9998 [(667,p 0x2a520e4c731439882c518820c2),(666,p 0x2a520e44731439882c418820c2)] [])
theorem t102342_ok : checkTreeNode 11 72 10 [4,1,0,7,6,0,3,0,8,2] [9] [] t102342 = true := by
  decide +kernel
def t102341 : CertTree := (.conflictDup 6 8 8 10)
theorem t102341_ok : checkTreeNode 11 72 10 [4,1,0,7,6,0,3,8,9,2] [] [] t102341 = true := by
  decide +kernel
def t102340 : CertTree := (.branch false t141745 [(2,t141746),(8,t141747)])
theorem t102340_ok : checkTreeNode 11 72 10 [4,1,0,7,6,9,3,8,0,2] [] [] t102340 = true := by
  dsimp only [t102340, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t141745_ok,t141746_ok,t141747_ok]
  decide +kernel
def t102339 : CertTree := (.dual 10002 [(333,p 0x54a4a0524e4483143188),(1000,p 0x54a4a0524e4473143188),(334,p 0x2a5250292722398a)] [])
theorem t102339_ok : checkTreeNode 11 72 10 [4,1,9,7,6,0,3,8,0,2] [] [] t102339 = true := by
  decide +kernel
def t102338 : CertTree := (.dual 30 [(1,p 0x54a4a0524e548314398834518828c2),(2,p 0x54a4a0524e44731431882c418820c2),(2,p 0x1529281e318a1c318818c2),(1,p 0xa4a4318c)] [])
theorem t102338_ok : checkTreeNode 11 72 10 [4,1,0,7,6,0,3,8,0,2] [9] [] t102338 = true := by
  decide +kernel
def t102337 : CertTree := (.conflictDup 5 7 8 10)
theorem t102337_ok : checkTreeNode 11 72 10 [4,1,0,7,6,8,3,0,9,2] [] [] t102337 = true := by
  decide +kernel
def t102336 : CertTree := (.branch false t141742 [(2,t141743),(8,t141744)])
theorem t102336_ok : checkTreeNode 11 72 10 [4,1,0,7,6,8,3,9,0,2] [] [] t102336 = true := by
  dsimp only [t102336, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t141742_ok,t141743_ok,t141744_ok]
  decide +kernel
def t102335 : CertTree := (.conflictDup 1 4 4 7)
theorem t102335_ok : checkTreeNode 11 72 10 [4,1,9,7,6,8,3,0,0,2] [] [] t102335 = true := by
  decide +kernel
def t102334 : CertTree := (.dual 30 [(1,p 0x2aa94838a418420a34518828c2),(2,p 0x1554a41c420c2c418820c2),(2,p 0x2a52101c318818c2),(1,p 0x5252)] [])
theorem t102334_ok : checkTreeNode 11 72 10 [4,1,0,7,6,8,3,0,0,2] [9] [] t102334 = true := by
  decide +kernel
def t102333 : CertTree := (.branch false t141738 [(3,t141739),(5,t141740),(7,t141741)])
theorem t102333_ok : checkTreeNode 11 72 10 [4,1,7,0,6,0,3,0,9,2] [] [] t102333 = true := by
  dsimp only [t102333, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t141738_ok,t141739_ok,t141740_ok,t141741_ok]
  decide +kernel
def t102332 : CertTree := (.conflictDup 0 3 6 8)
theorem t102332_ok : checkTreeNode 11 72 10 [4,1,7,0,6,0,3,9,0,2] [] [] t102332 = true := by
  decide +kernel
def t102331 : CertTree := (.conflictDup 0 3 5 7)
theorem t102331_ok : checkTreeNode 11 72 10 [4,1,7,0,6,9,3,0,0,2] [] [] t102331 = true := by
  decide +kernel
def t102330 : CertTree := (.branch false t141734 [(5,t141735),(7,t141736),(8,t141737)])
theorem t102330_ok : checkTreeNode 11 72 10 [4,1,7,9,6,0,3,0,0,2] [] [] t102330 = true := by
  dsimp only [t102330, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t141734_ok,t141735_ok,t141736_ok,t141737_ok]
  decide +kernel
def t102329 : CertTree := (.dual 30 [(1,p 0xaaa520e54831478c41852082902),(2,p 0xaaa520e44731468a41842082102),(2,p 0x2a52103c63142908),(1,p 0x1494863182108)] [])
theorem t102329_ok : checkTreeNode 11 72 10 [4,1,7,0,6,0,3,0,0,2] [9] [] t102329 = true := by
  decide +kernel
def t63256 : CertTree := (.conflictDup 6 8 8 10)
theorem t63256_ok : checkTreeNode 11 72 9 [4,1,0,0,0,6,3,7,8,2] [] [] t63256 = true := by
  decide +kernel
def t63255 : CertTree := (.advance 5 7 t102374)
theorem t63255_ok : checkTreeNode 11 72 9 [4,1,0,0,8,6,3,7,0,2] [] [] t63255 = true := by
  dsimp only [t63255, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t102374_ok]
  decide +kernel
def t63254 : CertTree := (.advance 5 7 t102373)
theorem t63254_ok : checkTreeNode 11 72 9 [4,1,0,8,0,6,3,7,0,2] [] [] t63254 = true := by
  dsimp only [t63254, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t102373_ok]
  decide +kernel
def t63253 : CertTree := (.conflictDup 1 3 5 7)
theorem t63253_ok : checkTreeNode 11 72 9 [4,1,8,0,0,6,3,7,0,2] [] [] t63253 = true := by
  decide +kernel
def t63252 : CertTree := (.dual 30 [(1,p 0xa94940a49c524c44f34518828c2),(2,p 0x54a4a0524e3cd2c418820c2),(2,p 0x2a525034b1c318818c2),(1,p 0x2929162108)] [])
theorem t63252_ok : checkTreeNode 11 72 9 [4,1,0,0,0,6,3,7,0,2] [8] [] t63252 = true := by
  decide +kernel
def t63251 : CertTree := (.advance 5 7 t102372)
theorem t63251_ok : checkTreeNode 11 72 9 [4,1,0,0,7,6,3,0,8,2] [] [] t63251 = true := by
  dsimp only [t63251, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t102372_ok]
  decide +kernel
def t63250 : CertTree := (.advance 5 7 t102371)
theorem t63250_ok : checkTreeNode 11 72 9 [4,1,0,0,7,6,3,8,0,2] [] [] t63250 = true := by
  dsimp only [t63250, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t102371_ok]
  decide +kernel
def t63249 : CertTree := (.advance 5 7 t102370)
theorem t63249_ok : checkTreeNode 11 72 9 [4,1,0,8,7,6,3,0,0,2] [] [] t63249 = true := by
  dsimp only [t63249, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t102370_ok]
  decide +kernel
def t63248 : CertTree := (.conflictDup 1 3 5 7)
theorem t63248_ok : checkTreeNode 11 72 9 [4,1,8,0,7,6,3,0,0,2] [] [] t63248 = true := by
  decide +kernel
def t63247 : CertTree := (.dual 30 [(1,p 0xaaa520e290610828f34518828c2),(2,p 0x555290710830d2c418820c2),(2,p 0xa94840b1c318818c2),(1,p 0xa4a42108)] [])
theorem t63247_ok : checkTreeNode 11 72 9 [4,1,0,0,7,6,3,0,0,2] [8] [] t63247 = true := by
  decide +kernel
def t63246 : CertTree := (.advance 5 7 t102369)
theorem t63246_ok : checkTreeNode 11 72 9 [4,1,0,7,0,6,3,0,8,2] [] [] t63246 = true := by
  dsimp only [t63246, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t102369_ok]
  decide +kernel
def t63245 : CertTree := (.advance 5 7 t102368)
theorem t63245_ok : checkTreeNode 11 72 9 [4,1,0,7,0,6,3,8,0,2] [] [] t63245 = true := by
  dsimp only [t63245, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t102368_ok]
  decide +kernel
def t63244 : CertTree := (.advance 5 7 t102367)
theorem t63244_ok : checkTreeNode 11 72 9 [4,1,0,7,8,6,3,0,0,2] [] [] t63244 = true := by
  dsimp only [t63244, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t102367_ok]
  decide +kernel
def t63243 : CertTree := (.conflictDup 1 3 5 7)
theorem t63243_ok : checkTreeNode 11 72 9 [4,1,8,7,0,6,3,0,0,2] [] [] t63243 = true := by
  decide +kernel
def t63242 : CertTree := (.dual 10001 [(263,p 0xaaa520e29062239483c718828c2),(1053,p 0xaaa4a0e25061e394824418820c2),(131,p 0x25290e18c4)] [])
theorem t63242_ok : checkTreeNode 11 72 9 [4,1,0,7,0,6,3,0,0,2] [8] [] t63242 = true := by
  decide +kernel
def t63241 : CertTree := (.advance 5 7 t102366)
theorem t63241_ok : checkTreeNode 11 72 9 [4,1,7,0,0,6,3,0,0,2] [] [] t63241 = true := by
  dsimp only [t63241, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t102366_ok]
  decide +kernel
def t63240 : CertTree := (.advance 8 10 t102365)
theorem t63240_ok : checkTreeNode 11 72 9 [4,1,0,0,6,0,3,8,7,2] [] [] t63240 = true := by
  dsimp only [t63240, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t102365_ok]
  decide +kernel
def t63239 : CertTree := (.advance 8 10 t102364)
theorem t63239_ok : checkTreeNode 11 72 9 [4,1,0,0,6,8,3,0,7,2] [] [] t63239 = true := by
  dsimp only [t63239, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t102364_ok]
  decide +kernel
def t63238 : CertTree := (.advance 8 10 t102363)
theorem t63238_ok : checkTreeNode 11 72 9 [4,1,0,8,6,0,3,0,7,2] [] [] t63238 = true := by
  dsimp only [t63238, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t102363_ok]
  decide +kernel
def t63237 : CertTree := (.conflictDup 1 3 8 10)
theorem t63237_ok : checkTreeNode 11 72 9 [4,1,8,0,6,0,3,0,7,2] [] [] t63237 = true := by
  decide +kernel
def t63236 : CertTree := (.dual 50 [(3,p 0x54a41c990628f2c518828c2),(2,p 0x54a41c88e628d2c418820c2),(2,p 0x54841c78e628b1c318818c2),(1,p 0x842078c628b1c318818c2)] [])
theorem t63236_ok : checkTreeNode 11 72 9 [4,1,0,0,6,0,3,0,7,2] [8] [] t63236 = true := by
  decide +kernel
def t63235 : CertTree := (.conflictDup 6 8 8 10)
theorem t63235_ok : checkTreeNode 11 72 9 [4,1,0,0,6,0,3,7,8,2] [] [] t63235 = true := by
  decide +kernel
def t63234 : CertTree := (.branch false t102359 [(2,t102360),(3,t102361),(8,t102362)])
theorem t63234_ok : checkTreeNode 11 72 9 [4,1,0,0,6,8,3,7,0,2] [] [] t63234 = true := by
  dsimp only [t63234, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t102359_ok,t102360_ok,t102361_ok,t102362_ok]
  decide +kernel
def t63233 : CertTree := (.branch false t102355 [(2,t102356),(5,t102357),(8,t102358)])
theorem t63233_ok : checkTreeNode 11 72 9 [4,1,0,8,6,0,3,7,0,2] [] [] t63233 = true := by
  dsimp only [t63233, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t102355_ok,t102356_ok,t102357_ok,t102358_ok]
  decide +kernel
def t63232 : CertTree := (.advance 1 3 t102354)
theorem t63232_ok : checkTreeNode 11 72 9 [4,1,8,0,6,0,3,7,0,2] [] [] t63232 = true := by
  dsimp only [t63232, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t102354_ok]
  decide +kernel
def t63231 : CertTree := (.dual 30 [(1,p 0xa94940a49ca90628f34518828c2),(2,p 0xa94940a49c88e628d2c418820c2),(2,p 0x54a4a078c628b1c318818c2),(1,p 0x1494863182108)] [])
theorem t63231_ok : checkTreeNode 11 72 9 [4,1,0,0,6,0,3,7,0,2] [8] [] t63231 = true := by
  decide +kernel
def t63230 : CertTree := (.conflictDup 5 7 8 10)
theorem t63230_ok : checkTreeNode 11 72 9 [4,1,0,0,6,7,3,0,8,2] [] [] t63230 = true := by
  decide +kernel
def t63229 : CertTree := (.branch false t102350 [(2,t102351),(3,t102352),(8,t102353)])
theorem t63229_ok : checkTreeNode 11 72 9 [4,1,0,0,6,7,3,8,0,2] [] [] t63229 = true := by
  dsimp only [t63229, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t102350_ok,t102351_ok,t102352_ok,t102353_ok]
  decide +kernel
def t63228 : CertTree := (.branch false t102346 [(2,t102347),(7,t102348),(8,t102349)])
theorem t63228_ok : checkTreeNode 11 72 9 [4,1,0,8,6,7,3,0,0,2] [] [] t63228 = true := by
  dsimp only [t63228, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t102346_ok,t102347_ok,t102348_ok,t102349_ok]
  decide +kernel
def t63227 : CertTree := (.conflictDup 0 3 4 6)
theorem t63227_ok : checkTreeNode 11 72 9 [4,1,8,0,6,7,3,0,0,2] [] [] t63227 = true := by
  decide +kernel
def t63226 : CertTree := (.dual 30 [(1,p 0xaaa520e290610828f34518828c2),(2,p 0x555290710830d2c418820c2),(2,p 0xa94840b1c318818c2),(1,p 0xa4a42108)] [])
theorem t63226_ok : checkTreeNode 11 72 9 [4,1,0,0,6,7,3,0,0,2] [8] [] t63226 = true := by
  decide +kernel
def t63225 : CertTree := (.branch false t102342 [(2,t102343),(5,t102344),(7,t102345)])
theorem t63225_ok : checkTreeNode 11 72 9 [4,1,0,7,6,0,3,0,8,2] [] [] t63225 = true := by
  dsimp only [t63225, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t102342_ok,t102343_ok,t102344_ok,t102345_ok]
  decide +kernel
def t63224 : CertTree := (.branch false t102338 [(2,t102339),(5,t102340),(8,t102341)])
theorem t63224_ok : checkTreeNode 11 72 9 [4,1,0,7,6,0,3,8,0,2] [] [] t63224 = true := by
  dsimp only [t63224, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t102338_ok,t102339_ok,t102340_ok,t102341_ok]
  decide +kernel
def t63223 : CertTree := (.branch false t102334 [(2,t102335),(7,t102336),(8,t102337)])
theorem t63223_ok : checkTreeNode 11 72 9 [4,1,0,7,6,8,3,0,0,2] [] [] t63223 = true := by
  dsimp only [t63223, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t102334_ok,t102335_ok,t102336_ok,t102337_ok]
  decide +kernel
def t63222 : CertTree := (.conflictDup 0 3 3 5)
theorem t63222_ok : checkTreeNode 11 72 9 [4,1,8,7,6,0,3,0,0,2] [] [] t63222 = true := by
  decide +kernel
def t63221 : CertTree := (.dual 9999 [(667,p 0xaaa520e4c731439882c518820c2),(666,p 0xaaa520e44731439882c418820c2),(1334,p 0x4a52)] [])
theorem t63221_ok : checkTreeNode 11 72 9 [4,1,0,7,6,0,3,0,0,2] [8] [] t63221 = true := by
  decide +kernel
def t63220 : CertTree := (.branch false t102329 [(3,t102330),(5,t102331),(7,t102332),(8,t102333)])
theorem t63220_ok : checkTreeNode 11 72 9 [4,1,7,0,6,0,3,0,0,2] [] [] t63220 = true := by
  dsimp only [t63220, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t102329_ok,t102330_ok,t102331_ok,t102332_ok,t102333_ok]
  decide +kernel
def t32278 : CertTree := (.conflictDup 5 7 8 10)
theorem t32278_ok : checkTreeNode 11 72 8 [4,1,0,0,0,6,3,0,7,2] [] [] t32278 = true := by
  decide +kernel
def t32277 : CertTree := (.branch false t63252 [(2,t63253),(3,t63254),(4,t63255),(8,t63256)])
theorem t32277_ok : checkTreeNode 11 72 8 [4,1,0,0,0,6,3,7,0,2] [] [] t32277 = true := by
  dsimp only [t32277, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t63252_ok,t63253_ok,t63254_ok,t63255_ok,t63256_ok]
  decide +kernel
def t32276 : CertTree := (.branch false t63247 [(2,t63248),(3,t63249),(7,t63250),(8,t63251)])
theorem t32276_ok : checkTreeNode 11 72 8 [4,1,0,0,7,6,3,0,0,2] [] [] t32276 = true := by
  dsimp only [t32276, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t63247_ok,t63248_ok,t63249_ok,t63250_ok,t63251_ok]
  decide +kernel
def t32275 : CertTree := (.branch false t63242 [(2,t63243),(4,t63244),(7,t63245),(8,t63246)])
theorem t32275_ok : checkTreeNode 11 72 8 [4,1,0,7,0,6,3,0,0,2] [] [] t32275 = true := by
  dsimp only [t32275, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t63242_ok,t63243_ok,t63244_ok,t63245_ok,t63246_ok]
  decide +kernel
def t32274 : CertTree := (.advance 1 3 t63241)
theorem t32274_ok : checkTreeNode 11 72 8 [4,1,7,0,0,6,3,0,0,2] [] [] t32274 = true := by
  dsimp only [t32274, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t63241_ok]
  decide +kernel
def t32273 : CertTree := (.dual 30 [(1,p 0x1554a41c520c44f34518828c2),(2,p 0x1554a41c420c3cd2c418820c2),(2,p 0x2a521034b1c318818c2),(1,p 0x2929162108)] [])
theorem t32273_ok : checkTreeNode 11 72 8 [4,1,0,0,0,6,3,0,0,2] [7] [] t32273 = true := by
  decide +kernel
def t32272 : CertTree := (.branch false t63236 [(2,t63237),(3,t63238),(5,t63239),(7,t63240)])
theorem t32272_ok : checkTreeNode 11 72 8 [4,1,0,0,6,0,3,0,7,2] [] [] t32272 = true := by
  dsimp only [t32272, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t63236_ok,t63237_ok,t63238_ok,t63239_ok,t63240_ok]
  decide +kernel
def t32271 : CertTree := (.branch false t63231 [(2,t63232),(3,t63233),(5,t63234),(8,t63235)])
theorem t32271_ok : checkTreeNode 11 72 8 [4,1,0,0,6,0,3,7,0,2] [] [] t32271 = true := by
  dsimp only [t32271, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t63231_ok,t63232_ok,t63233_ok,t63234_ok,t63235_ok]
  decide +kernel
def t32270 : CertTree := (.branch false t63226 [(2,t63227),(3,t63228),(7,t63229),(8,t63230)])
theorem t32270_ok : checkTreeNode 11 72 8 [4,1,0,0,6,7,3,0,0,2] [] [] t32270 = true := by
  dsimp only [t32270, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t63226_ok,t63227_ok,t63228_ok,t63229_ok,t63230_ok]
  decide +kernel
def t32269 : CertTree := (.branch false t63221 [(2,t63222),(5,t63223),(7,t63224),(8,t63225)])
theorem t32269_ok : checkTreeNode 11 72 8 [4,1,0,7,6,0,3,0,0,2] [] [] t32269 = true := by
  dsimp only [t32269, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t63221_ok,t63222_ok,t63223_ok,t63224_ok,t63225_ok]
  decide +kernel
def t32268 : CertTree := (.advance 1 3 t63220)
theorem t32268_ok : checkTreeNode 11 72 8 [4,1,7,0,6,0,3,0,0,2] [] [] t32268 = true := by
  dsimp only [t32268, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t63220_ok]
  decide +kernel
def t32267 : CertTree := (.dual 30 [(1,p 0x1554a41ca90628f34518828c2),(2,p 0x1554a41c88e628d2c418820c2),(2,p 0x54a42078c628b1c318818c2),(1,p 0x1494863182108)] [])
theorem t32267_ok : checkTreeNode 11 72 8 [4,1,0,0,6,0,3,0,0,2] [7] [] t32267 = true := by
  decide +kernel
def t13626 : CertTree := (.branch false t32273 [(2,t32274),(3,t32275),(4,t32276),(7,t32277),(8,t32278)])
theorem t13626_ok : checkTreeNode 11 72 7 [4,1,0,0,0,6,3,0,0,2] [] [] t13626 = true := by
  dsimp only [t13626, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t32273_ok,t32274_ok,t32275_ok,t32276_ok,t32277_ok,t32278_ok]
  decide +kernel
def t13625 : CertTree := (.branch false t32267 [(2,t32268),(3,t32269),(5,t32270),(7,t32271),(8,t32272)])
theorem t13625_ok : checkTreeNode 11 72 7 [4,1,0,0,6,0,3,0,0,2] [] [] t13625 = true := by
  dsimp only [t13625, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t32267_ok,t32268_ok,t32269_ok,t32270_ok,t32271_ok,t32272_ok]
  decide +kernel
end Pure11L72
