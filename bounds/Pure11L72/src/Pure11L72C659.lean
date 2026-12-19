import Pure11L72C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000

namespace Pure11L72
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge
open LeapsInBounds.Golomb
def t228599 : CertTree := (.conflictDup 3 5 7 9)
theorem t228599_ok : checkTreeNode 11 72 17 [1,3,10,16,2,6,9,11,7,5] [] [] t228599 = true := by
  decide +kernel
def t228598 : CertTree := (.dual 4 [(2,p 0x2908)] [])
theorem t228598_ok : checkTreeNode 11 72 17 [1,3,10,0,2,6,9,11,7,5] [16] [] t228598 = true := by
  decide +kernel
def t226058 : CertTree := (.conflictDup 2 5 6 9)
theorem t226058_ok : checkTreeNode 11 72 16 [1,3,10,15,2,6,11,9,7,5] [] [] t226058 = true := by
  decide +kernel
def t226057 : CertTree := (.dual 4 [(2,p 0x2908)] [])
theorem t226057_ok : checkTreeNode 11 72 16 [1,3,10,0,2,6,11,9,7,5] [15] [] t226057 = true := by
  decide +kernel
def t226056 : CertTree := (.branch false t228598 [(3,t228599)])
theorem t226056_ok : checkTreeNode 11 72 16 [1,3,10,0,2,6,9,11,7,5] [] [] t226056 = true := by
  dsimp only [t226056, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t228598_ok,t228599_ok]
  decide +kernel
def t220801 : CertTree := (.branch false t226057 [(3,t226058)])
theorem t220801_ok : checkTreeNode 11 72 15 [1,3,10,0,2,6,11,9,7,5] [] [] t220801 = true := by
  dsimp only [t220801, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t226057_ok,t226058_ok]
  decide +kernel
def t220800 : CertTree := (.advance 5 7 t226056)
theorem t220800_ok : checkTreeNode 11 72 15 [1,3,10,0,2,6,9,11,7,5] [] [] t220800 = true := by
  dsimp only [t220800, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t226056_ok]
  decide +kernel
def t220799 : CertTree := (.conflictDup 2 5 7 10)
theorem t220799_ok : checkTreeNode 11 72 15 [1,3,14,9,2,6,10,13,7,5] [] [] t220799 = true := by
  decide +kernel
def t220798 : CertTree := (.dual 30 [(1,p 0x34518828c2),(2,p 0x2c418820c2),(2,p 0x1c318818c2)] [])
theorem t220798_ok : checkTreeNode 11 72 15 [1,3,0,9,2,6,10,13,7,5] [14] [] t220798 = true := by
  decide +kernel
def t220797 : CertTree := (.conflictDup 1 5 7 10)
theorem t220797_ok : checkTreeNode 11 72 15 [1,3,14,6,2,9,10,13,7,5] [] [] t220797 = true := by
  decide +kernel
def t220796 : CertTree := (.dual 30 [(1,p 0x34518828c2),(2,p 0x2c418820c2),(2,p 0x1c318818c2)] [])
theorem t220796_ok : checkTreeNode 11 72 15 [1,3,0,6,2,9,10,13,7,5] [14] [] t220796 = true := by
  decide +kernel
def t208824 : CertTree := (.advance 0 3 t220801)
theorem t208824_ok : checkTreeNode 11 72 14 [1,3,10,0,2,6,11,9,7,5] [] [] t208824 = true := by
  dsimp only [t208824, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t220801_ok]
  decide +kernel
def t208823 : CertTree := (.advance 0 3 t220800)
theorem t208823_ok : checkTreeNode 11 72 14 [1,3,10,0,2,6,9,11,7,5] [] [] t208823 = true := by
  dsimp only [t208823, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t220800_ok]
  decide +kernel
def t208822 : CertTree := (.branch false t220798 [(2,t220799)])
theorem t208822_ok : checkTreeNode 11 72 14 [1,3,0,9,2,6,10,13,7,5] [] [] t208822 = true := by
  dsimp only [t208822, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t220798_ok,t220799_ok]
  decide +kernel
def t208821 : CertTree := (.conflictDup 1 3 5 7)
theorem t208821_ok : checkTreeNode 11 72 14 [1,3,13,9,2,6,10,0,7,5] [] [] t208821 = true := by
  decide +kernel
def t208820 : CertTree := (.dual 11 [(1,p 0xa94838a418420a34618828c2),(1,p 0x4210)] [])
theorem t208820_ok : checkTreeNode 11 72 14 [1,3,0,9,2,6,10,0,7,5] [13] [] t208820 = true := by
  decide +kernel
def t208819 : CertTree := (.branch false t220796 [(2,t220797)])
theorem t208819_ok : checkTreeNode 11 72 14 [1,3,0,6,2,9,10,13,7,5] [] [] t208819 = true := by
  dsimp only [t208819, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t220796_ok,t220797_ok]
  decide +kernel
def t208818 : CertTree := (.conflictDup 2 4 5 7)
theorem t208818_ok : checkTreeNode 11 72 14 [1,3,13,6,2,9,10,0,7,5] [] [] t208818 = true := by
  decide +kernel
def t208817 : CertTree := (.dual 11 [(1,p 0xa94838a418420a34618828c2),(1,p 0x4210)] [])
theorem t208817_ok : checkTreeNode 11 72 14 [1,3,0,6,2,9,10,0,7,5] [13] [] t208817 = true := by
  decide +kernel
def t208816 : CertTree := (.conflictDup 1 4 7 9)
theorem t208816_ok : checkTreeNode 11 72 14 [1,3,13,6,2,9,7,12,10,5] [] [] t208816 = true := by
  decide +kernel
def t208815 : CertTree := (.dual 30 [(1,p 0x34518828c2),(2,p 0x2c418820c2),(2,p 0x1c318818c2)] [])
theorem t208815_ok : checkTreeNode 11 72 14 [1,3,0,6,2,9,7,12,10,5] [13] [] t208815 = true := by
  decide +kernel
def t186041 : CertTree := (.advance 1 3 t208824)
theorem t186041_ok : checkTreeNode 11 72 13 [1,3,10,0,2,6,11,9,7,5] [] [] t186041 = true := by
  dsimp only [t186041, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t208824_ok]
  decide +kernel
def t186040 : CertTree := (.advance 1 3 t208823)
theorem t186040_ok : checkTreeNode 11 72 13 [1,3,10,0,2,6,9,11,7,5] [] [] t186040 = true := by
  dsimp only [t186040, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t208823_ok]
  decide +kernel
def t186039 : CertTree := (.branch false t208820 [(2,t208821),(7,t208822)])
theorem t186039_ok : checkTreeNode 11 72 13 [1,3,0,9,2,6,10,0,7,5] [] [] t186039 = true := by
  dsimp only [t186039, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t208820_ok,t208821_ok,t208822_ok]
  decide +kernel
def t186038 : CertTree := (.branch false t208817 [(2,t208818),(7,t208819)])
theorem t186038_ok : checkTreeNode 11 72 13 [1,3,0,6,2,9,10,0,7,5] [] [] t186038 = true := by
  dsimp only [t186038, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t208817_ok,t208818_ok,t208819_ok]
  decide +kernel
def t186037 : CertTree := (.branch false t208815 [(2,t208816)])
theorem t186037_ok : checkTreeNode 11 72 13 [1,3,0,6,2,9,7,12,10,5] [] [] t186037 = true := by
  dsimp only [t186037, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t208815_ok,t208816_ok]
  decide +kernel
def t186036 : CertTree := (.conflictDup 1 3 8 10)
theorem t186036_ok : checkTreeNode 11 72 13 [1,3,12,6,2,9,7,0,10,5] [] [] t186036 = true := by
  decide +kernel
def t186035 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t186035_ok : checkTreeNode 11 72 13 [1,3,0,6,2,9,7,0,10,5] [12] [] t186035 = true := by
  decide +kernel
def t154635 : CertTree := (.advance 8 10 t186041)
theorem t154635_ok : checkTreeNode 11 72 12 [1,3,10,0,2,6,11,9,7,5] [] [] t154635 = true := by
  dsimp only [t154635, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t186041_ok]
  decide +kernel
def t154634 : CertTree := (.conflictDup 2 4 7 10)
theorem t154634_ok : checkTreeNode 11 72 12 [1,3,10,11,2,6,0,9,7,5] [] [] t154634 = true := by
  decide +kernel
def t154633 : CertTree := (.dual 2 [(1,p 0x739c2908),(1,p 0x39ce)] [])
theorem t154633_ok : checkTreeNode 11 72 12 [1,3,10,0,2,6,0,9,7,5] [11] [] t154633 = true := by
  decide +kernel
def t154632 : CertTree := (.advance 8 10 t186040)
theorem t154632_ok : checkTreeNode 11 72 12 [1,3,10,0,2,6,9,11,7,5] [] [] t154632 = true := by
  dsimp only [t154632, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t186040_ok]
  decide +kernel
def t154631 : CertTree := (.conflictDup 1 3 3 5)
theorem t154631_ok : checkTreeNode 11 72 12 [1,3,10,11,2,6,9,0,7,5] [] [] t154631 = true := by
  decide +kernel
def t154630 : CertTree := (.dual 10000 [(909,p 0x54841c68c41862082902),(6364,p 0x4210)] [])
theorem t154630_ok : checkTreeNode 11 72 12 [1,3,10,0,2,6,9,0,7,5] [11] [] t154630 = true := by
  decide +kernel
def t154629 : CertTree := (.advance 8 10 t186039)
theorem t154629_ok : checkTreeNode 11 72 12 [1,3,0,9,2,6,10,0,7,5] [] [] t154629 = true := by
  dsimp only [t154629, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t186039_ok]
  decide +kernel
def t154628 : CertTree := (.conflictDup 3 6 6 8)
theorem t154628_ok : checkTreeNode 11 72 12 [1,3,0,10,2,6,11,7,9,5] [] [] t154628 = true := by
  decide +kernel
def t154627 : CertTree := (.conflictDup 1 3 8 10)
theorem t154627_ok : checkTreeNode 11 72 12 [1,3,11,10,2,6,0,7,9,5] [] [] t154627 = true := by
  decide +kernel
def t154626 : CertTree := (.dual 10005 [(667,p 0xa94730a39441c83c618830c2),(1333,p 0x18c6)] [])
theorem t154626_ok : checkTreeNode 11 72 12 [1,3,0,10,2,6,0,7,9,5] [11] [] t154626 = true := by
  decide +kernel
def t154625 : CertTree := (.conflictDup 6 8 8 10)
theorem t154625_ok : checkTreeNode 11 72 12 [1,3,0,10,2,6,9,7,11,5] [] [] t154625 = true := by
  decide +kernel
def t154624 : CertTree := (.conflictDup 0 3 5 7)
theorem t154624_ok : checkTreeNode 11 72 12 [1,3,11,10,2,6,9,7,0,5] [] [] t154624 = true := by
  decide +kernel
def t154623 : CertTree := (.dual 30 [(1,p 0xa94940a49c524c34518828c2),(2,p 0x54a4a0524e2c418820c2),(2,p 0x2a52501c318818c2),(1,p 0x5252)] [])
theorem t154623_ok : checkTreeNode 11 72 12 [1,3,0,10,2,6,9,7,0,5] [11] [] t154623 = true := by
  decide +kernel
def t154622 : CertTree := (.conflictDup 6 8 8 10)
theorem t154622_ok : checkTreeNode 11 72 12 [1,3,10,0,2,6,9,7,11,5] [] [] t154622 = true := by
  decide +kernel
def t154621 : CertTree := (.conflictDup 1 4 4 8)
theorem t154621_ok : checkTreeNode 11 72 12 [1,3,10,11,2,6,9,7,0,5] [] [] t154621 = true := by
  decide +kernel
def t154620 : CertTree := (.dual 30 [(1,p 0x15292814938a49878c41852082902),(2,p 0xa94940a49c68a41842082102),(2,p 0x54a4a02908),(1,p 0xa4a42108)] [])
theorem t154620_ok : checkTreeNode 11 72 12 [1,3,10,0,2,6,9,7,0,5] [11] [] t154620 = true := by
  decide +kernel
def t154619 : CertTree := (.conflictDup 5 7 7 9)
theorem t154619_ok : checkTreeNode 11 72 12 [1,3,9,0,2,6,11,7,10,5] [] [] t154619 = true := by
  decide +kernel
def t154618 : CertTree := (.conflictDup 2 5 7 10)
theorem t154618_ok : checkTreeNode 11 72 12 [1,3,9,11,2,6,0,7,10,5] [] [] t154618 = true := by
  decide +kernel
def t154617 : CertTree := (.dual 30 [(1,p 0xa94730839478c41852082902),(2,p 0xa90730739468a41842082102),(2,p 0x3c73982908),(1,p 0x739c2108)] [])
theorem t154617_ok : checkTreeNode 11 72 12 [1,3,9,0,2,6,0,7,10,5] [11] [] t154617 = true := by
  decide +kernel
def t154616 : CertTree := (.conflictDup 5 7 8 10)
theorem t154616_ok : checkTreeNode 11 72 12 [1,3,9,0,2,6,10,7,11,5] [] [] t154616 = true := by
  decide +kernel
def t154615 : CertTree := (.conflictDup 1 4 5 8)
theorem t154615_ok : checkTreeNode 11 72 12 [1,3,9,11,2,6,10,7,0,5] [] [] t154615 = true := by
  decide +kernel
def t154614 : CertTree := (.dual 30 [(1,p 0x15292814938a49878c41852082902),(2,p 0xa94940a49c68a41842082102),(2,p 0x54a4a02908),(1,p 0xa4a42108)] [])
theorem t154614_ok : checkTreeNode 11 72 12 [1,3,9,0,2,6,10,7,0,5] [11] [] t154614 = true := by
  decide +kernel
def t154613 : CertTree := (.conflictDup 3 6 7 9)
theorem t154613_ok : checkTreeNode 11 72 12 [1,3,0,11,2,6,7,10,9,5] [] [] t154613 = true := by
  decide +kernel
def t154612 : CertTree := (.conflictDup 1 3 8 10)
theorem t154612_ok : checkTreeNode 11 72 12 [1,3,11,0,2,6,7,10,9,5] [] [] t154612 = true := by
  decide +kernel
def t154611 : CertTree := (.dual 30 [(1,p 0xf34518828c2),(2,p 0xd2c418820c2),(2,p 0xb1c318818c2),(1,p 0x2108)] [])
theorem t154611_ok : checkTreeNode 11 72 12 [1,3,0,0,2,6,7,10,9,5] [11] [] t154611 = true := by
  decide +kernel
def t154610 : CertTree := (.conflictDup 3 7 7 10)
theorem t154610_ok : checkTreeNode 11 72 12 [1,3,0,10,2,6,7,11,9,5] [] [] t154610 = true := by
  decide +kernel
def t154609 : CertTree := (.conflictDup 1 3 8 10)
theorem t154609_ok : checkTreeNode 11 72 12 [1,3,11,10,2,6,7,0,9,5] [] [] t154609 = true := by
  decide +kernel
def t154608 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t154608_ok : checkTreeNode 11 72 12 [1,3,0,10,2,6,7,0,9,5] [11] [] t154608 = true := by
  decide +kernel
def t154607 : CertTree := (.conflictDup 6 8 8 10)
theorem t154607_ok : checkTreeNode 11 72 12 [1,3,0,10,2,6,7,9,11,5] [] [] t154607 = true := by
  decide +kernel
def t154606 : CertTree := (.conflictDup 1 4 4 8)
theorem t154606_ok : checkTreeNode 11 72 12 [1,3,11,10,2,6,7,9,0,5] [] [] t154606 = true := by
  decide +kernel
def t154605 : CertTree := (.dual 30 [(1,p 0xa94940a49c524c34518828c2),(2,p 0x54a4a0524e2c418820c2),(2,p 0x2a52501c318818c2),(1,p 0x5252)] [])
theorem t154605_ok : checkTreeNode 11 72 12 [1,3,0,10,2,6,7,9,0,5] [11] [] t154605 = true := by
  decide +kernel
def t154604 : CertTree := (.conflictDup 5 7 7 10)
theorem t154604_ok : checkTreeNode 11 72 12 [1,3,0,6,2,11,10,9,7,5] [] [] t154604 = true := by
  decide +kernel
def t154603 : CertTree := (.conflictDup 0 4 7 10)
theorem t154603_ok : checkTreeNode 11 72 12 [1,3,11,6,2,0,10,9,7,5] [] [] t154603 = true := by
  decide +kernel
def t154602 : CertTree := (.dual 10003 [(1429,p 0x44731431882c418820c2),(1428,p 0x318c)] [])
theorem t154602_ok : checkTreeNode 11 72 12 [1,3,0,6,2,0,10,9,7,5] [11] [] t154602 = true := by
  decide +kernel
def t154601 : CertTree := (.conflictDup 4 7 7 10)
theorem t154601_ok : checkTreeNode 11 72 12 [1,3,0,6,2,11,9,10,7,5] [] [] t154601 = true := by
  decide +kernel
def t154600 : CertTree := (.conflictDup 1 5 7 10)
theorem t154600_ok : checkTreeNode 11 72 12 [1,3,11,6,2,0,9,10,7,5] [] [] t154600 = true := by
  decide +kernel
def t154599 : CertTree := (.dual 10003 [(1429,p 0x44731431882c418820c2),(1428,p 0x318c)] [])
theorem t154599_ok : checkTreeNode 11 72 12 [1,3,0,6,2,0,9,10,7,5] [11] [] t154599 = true := by
  decide +kernel
def t154598 : CertTree := (.advance 8 10 t186038)
theorem t154598_ok : checkTreeNode 11 72 12 [1,3,0,6,2,9,10,0,7,5] [] [] t154598 = true := by
  dsimp only [t154598, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t186038_ok]
  decide +kernel
def t154597 : CertTree := (.conflictDup 5 7 7 10)
theorem t154597_ok : checkTreeNode 11 72 12 [1,3,0,6,2,11,10,7,9,5] [] [] t154597 = true := by
  decide +kernel
def t154596 : CertTree := (.conflictDup 1 3 8 10)
theorem t154596_ok : checkTreeNode 11 72 12 [1,3,11,6,2,0,10,7,9,5] [] [] t154596 = true := by
  decide +kernel
def t154595 : CertTree := (.dual 10003 [(1429,p 0x44731431882c418820c2),(1428,p 0x318c)] [])
theorem t154595_ok : checkTreeNode 11 72 12 [1,3,0,6,2,0,10,7,9,5] [11] [] t154595 = true := by
  decide +kernel
def t154594 : CertTree := (.conflictDup 5 7 7 10)
theorem t154594_ok : checkTreeNode 11 72 12 [1,3,0,6,2,10,11,7,9,5] [] [] t154594 = true := by
  decide +kernel
def t154593 : CertTree := (.conflictDup 1 3 8 10)
theorem t154593_ok : checkTreeNode 11 72 12 [1,3,11,6,2,10,0,7,9,5] [] [] t154593 = true := by
  decide +kernel
def t154592 : CertTree := (.dual 10003 [(1429,p 0x2239cc2c418820c2),(4285,p 0x39ce)] [])
theorem t154592_ok : checkTreeNode 11 72 12 [1,3,0,6,2,10,0,7,9,5] [11] [] t154592 = true := by
  decide +kernel
def t154591 : CertTree := (.conflictDup 4 7 7 10)
theorem t154591_ok : checkTreeNode 11 72 12 [1,3,0,6,2,11,9,7,10,5] [] [] t154591 = true := by
  decide +kernel
def t154590 : CertTree := (.conflictDup 0 3 8 10)
theorem t154590_ok : checkTreeNode 11 72 12 [1,3,11,6,2,0,9,7,10,5] [] [] t154590 = true := by
  decide +kernel
def t154589 : CertTree := (.dual 30 [(1,p 0x548314398834518828c2),(2,p 0x44731431882c418820c2),(2,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t154589_ok : checkTreeNode 11 72 12 [1,3,0,6,2,0,9,7,10,5] [11] [] t154589 = true := by
  decide +kernel
def t154588 : CertTree := (.conflictDup 6 8 8 10)
theorem t154588_ok : checkTreeNode 11 72 12 [1,3,0,6,2,10,9,7,11,5] [] [] t154588 = true := by
  decide +kernel
def t154587 : CertTree := (.conflictDup 2 5 5 7)
theorem t154587_ok : checkTreeNode 11 72 12 [1,3,11,6,2,10,9,7,0,5] [] [] t154587 = true := by
  decide +kernel
def t154586 : CertTree := (.dual 30 [(1,p 0xa94940a49c524c34518828c2),(2,p 0x54a4a0524e2c418820c2),(2,p 0x2a52501c318818c2),(1,p 0x5252)] [])
theorem t154586_ok : checkTreeNode 11 72 12 [1,3,0,6,2,10,9,7,0,5] [11] [] t154586 = true := by
  decide +kernel
def t154585 : CertTree := (.conflictDup 3 6 7 9)
theorem t154585_ok : checkTreeNode 11 72 12 [1,3,0,6,2,11,7,10,9,5] [] [] t154585 = true := by
  decide +kernel
def t154584 : CertTree := (.conflictDup 1 3 8 10)
theorem t154584_ok : checkTreeNode 11 72 12 [1,3,11,6,2,0,7,10,9,5] [] [] t154584 = true := by
  decide +kernel
def t154583 : CertTree := (.dual 30 [(1,p 0x548314398834518828c2),(2,p 0x44731431882c418820c2),(2,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t154583_ok : checkTreeNode 11 72 12 [1,3,0,6,2,0,7,10,9,5] [11] [] t154583 = true := by
  decide +kernel
def t154582 : CertTree := (.conflictDup 3 7 7 10)
theorem t154582_ok : checkTreeNode 11 72 12 [1,3,0,6,2,10,7,11,9,5] [] [] t154582 = true := by
  decide +kernel
def t154581 : CertTree := (.conflictDup 1 3 8 10)
theorem t154581_ok : checkTreeNode 11 72 12 [1,3,11,6,2,10,7,0,9,5] [] [] t154581 = true := by
  decide +kernel
def t154580 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t154580_ok : checkTreeNode 11 72 12 [1,3,0,6,2,10,7,0,9,5] [11] [] t154580 = true := by
  decide +kernel
def t154579 : CertTree := (.conflictDup 3 6 7 9)
theorem t154579_ok : checkTreeNode 11 72 12 [1,3,0,6,2,11,7,9,10,5] [] [] t154579 = true := by
  decide +kernel
def t154578 : CertTree := (.conflictDup 0 3 8 10)
theorem t154578_ok : checkTreeNode 11 72 12 [1,3,11,6,2,0,7,9,10,5] [] [] t154578 = true := by
  decide +kernel
def t154577 : CertTree := (.dual 30 [(1,p 0x548314398834518828c2),(2,p 0x44731431882c418820c2),(2,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t154577_ok : checkTreeNode 11 72 12 [1,3,0,6,2,0,7,9,10,5] [11] [] t154577 = true := by
  decide +kernel
def t154576 : CertTree := (.conflictDup 6 8 8 10)
theorem t154576_ok : checkTreeNode 11 72 12 [1,3,0,6,2,10,7,9,11,5] [] [] t154576 = true := by
  decide +kernel
def t154575 : CertTree := (.conflictDup 2 4 5 7)
theorem t154575_ok : checkTreeNode 11 72 12 [1,3,11,6,2,10,7,9,0,5] [] [] t154575 = true := by
  decide +kernel
def t154574 : CertTree := (.dual 30 [(1,p 0xa94940a49c524c34518828c2),(2,p 0x54a4a0524e2c418820c2),(2,p 0x2a52501c318818c2),(1,p 0x5252)] [])
theorem t154574_ok : checkTreeNode 11 72 12 [1,3,0,6,2,10,7,9,0,5] [11] [] t154574 = true := by
  decide +kernel
def t154573 : CertTree := (.branch false t186035 [(2,t186036),(7,t186037)])
theorem t154573_ok : checkTreeNode 11 72 12 [1,3,0,6,2,9,7,0,10,5] [] [] t154573 = true := by
  dsimp only [t154573, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t186035_ok,t186036_ok,t186037_ok]
  decide +kernel
def t117009 : CertTree := (.conflictDup 5 7 7 9)
theorem t117009_ok : checkTreeNode 11 72 11 [1,3,0,0,2,6,10,9,7,5] [] [] t117009 = true := by
  decide +kernel
def t117008 : CertTree := (.conflictDup 3 5 8 10)
theorem t117008_ok : checkTreeNode 11 72 11 [1,3,0,10,2,6,0,9,7,5] [] [] t117008 = true := by
  decide +kernel
def t117007 : CertTree := (.branch false t154633 [(3,t154634),(6,t154635)])
theorem t117007_ok : checkTreeNode 11 72 11 [1,3,10,0,2,6,0,9,7,5] [] [] t117007 = true := by
  dsimp only [t117007, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t154633_ok,t154634_ok,t154635_ok]
  decide +kernel
def t117006 : CertTree := (.dual 13 [(1,p 0x1528e614728f34618830c2),(1,p 0x18c6)] [])
theorem t117006_ok : checkTreeNode 11 72 11 [1,3,0,0,2,6,0,9,7,5] [10] [] t117006 = true := by
  decide +kernel
def t117005 : CertTree := (.conflictDup 4 7 7 9)
theorem t117005_ok : checkTreeNode 11 72 11 [1,3,0,0,2,6,9,10,7,5] [] [] t117005 = true := by
  decide +kernel
def t117004 : CertTree := (.conflictDup 3 5 8 10)
theorem t117004_ok : checkTreeNode 11 72 11 [1,3,0,10,2,6,9,0,7,5] [] [] t117004 = true := by
  decide +kernel
def t117003 : CertTree := (.branch false t154630 [(3,t154631),(7,t154632)])
theorem t117003_ok : checkTreeNode 11 72 11 [1,3,10,0,2,6,9,0,7,5] [] [] t117003 = true := by
  dsimp only [t117003, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t154630_ok,t154631_ok,t154632_ok]
  decide +kernel
def t117002 : CertTree := (.dual 10000 [(1667,p 0xa90838b1c318818c2),(1666,p 0x12840b1c318818c2)] [])
theorem t117002_ok : checkTreeNode 11 72 11 [1,3,0,0,2,6,9,0,7,5] [10] [] t117002 = true := by
  decide +kernel
def t117001 : CertTree := (.conflictDup 3 6 7 9)
theorem t117001_ok : checkTreeNode 11 72 11 [1,3,0,9,2,6,0,10,7,5] [] [] t117001 = true := by
  decide +kernel
def t117000 : CertTree := (.advance 3 5 t154629)
theorem t117000_ok : checkTreeNode 11 72 11 [1,3,0,9,2,6,10,0,7,5] [] [] t117000 = true := by
  dsimp only [t117000, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t154629_ok]
  decide +kernel
def t116999 : CertTree := (.dual 9 [(1,p 0x2a990730739439c8),(1,p 0xa9e39cc)] [])
theorem t116999_ok : checkTreeNode 11 72 11 [1,3,10,9,2,6,0,0,7,5] [] [] t116999 = true := by
  decide +kernel
def t116998 : CertTree := (.dual 10002 [(1667,p 0xaa239cc24418820c2),(3333,p 0x2239ce)] [])
theorem t116998_ok : checkTreeNode 11 72 11 [1,3,0,9,2,6,0,0,7,5] [10] [] t116998 = true := by
  decide +kernel
def t116997 : CertTree := (.conflictDup 5 7 7 9)
theorem t116997_ok : checkTreeNode 11 72 11 [1,3,0,0,2,6,10,7,9,5] [] [] t116997 = true := by
  decide +kernel
def t116996 : CertTree := (.branch false t154626 [(2,t154627),(6,t154628)])
theorem t116996_ok : checkTreeNode 11 72 11 [1,3,0,10,2,6,0,7,9,5] [] [] t116996 = true := by
  dsimp only [t116996, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t154626_ok,t154627_ok,t154628_ok]
  decide +kernel
def t116995 : CertTree := (.conflictDup 0 3 8 10)
theorem t116995_ok : checkTreeNode 11 72 11 [1,3,10,0,2,6,0,7,9,5] [] [] t116995 = true := by
  decide +kernel
def t116994 : CertTree := (.dual 10003 [(741,p 0x1528e614728f34618828c2),(370,p 0x739c68e18c4)] [])
theorem t116994_ok : checkTreeNode 11 72 11 [1,3,0,0,2,6,0,7,9,5] [10] [] t116994 = true := by
  decide +kernel
def t116993 : CertTree := (.conflictDup 5 7 8 10)
theorem t116993_ok : checkTreeNode 11 72 11 [1,3,0,0,2,6,9,7,10,5] [] [] t116993 = true := by
  decide +kernel
def t116992 : CertTree := (.branch false t154623 [(2,t154624),(8,t154625)])
theorem t116992_ok : checkTreeNode 11 72 11 [1,3,0,10,2,6,9,7,0,5] [] [] t116992 = true := by
  dsimp only [t116992, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t154623_ok,t154624_ok,t154625_ok]
  decide +kernel
def t116991 : CertTree := (.branch false t154620 [(3,t154621),(8,t154622)])
theorem t116991_ok : checkTreeNode 11 72 11 [1,3,10,0,2,6,9,7,0,5] [] [] t116991 = true := by
  dsimp only [t116991, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t154620_ok,t154621_ok,t154622_ok]
  decide +kernel
def t116990 : CertTree := (.dual 30 [(1,p 0x2a5250292714930f34518828c2),(2,p 0x15292814938d2c418820c2),(2,p 0xa94940b1c318818c2),(1,p 0xa4a42108)] [])
theorem t116990_ok : checkTreeNode 11 72 11 [1,3,0,0,2,6,9,7,0,5] [10] [] t116990 = true := by
  decide +kernel
def t116989 : CertTree := (.conflictDup 3 6 7 9)
theorem t116989_ok : checkTreeNode 11 72 11 [1,3,0,9,2,6,0,7,10,5] [] [] t116989 = true := by
  decide +kernel
def t116988 : CertTree := (.conflictDup 3 6 6 8)
theorem t116988_ok : checkTreeNode 11 72 11 [1,3,0,9,2,6,10,7,0,5] [] [] t116988 = true := by
  decide +kernel
def t116987 : CertTree := (.dual 9 [(1,p 0x2a52504c839839ca),(3,p 0x94a439ce)] [])
theorem t116987_ok : checkTreeNode 11 72 11 [1,3,10,9,2,6,0,7,0,5] [] [] t116987 = true := by
  decide +kernel
def t116986 : CertTree := (.dual 30 [(1,p 0x54a4a0a94730839439c834518828c2),(2,p 0x2a525054839839ca2c418820c2),(2,p 0x1529281e39cc1c318818c2),(1,p 0xa4a439ce)] [])
theorem t116986_ok : checkTreeNode 11 72 11 [1,3,0,9,2,6,0,7,0,5] [10] [] t116986 = true := by
  decide +kernel
def t116985 : CertTree := (.branch false t154617 [(3,t154618),(6,t154619)])
theorem t116985_ok : checkTreeNode 11 72 11 [1,3,9,0,2,6,0,7,10,5] [] [] t116985 = true := by
  dsimp only [t116985, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t154617_ok,t154618_ok,t154619_ok]
  decide +kernel
def t116984 : CertTree := (.branch false t154614 [(3,t154615),(8,t154616)])
theorem t116984_ok : checkTreeNode 11 72 11 [1,3,9,0,2,6,10,7,0,5] [] [] t116984 = true := by
  dsimp only [t116984, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t154614_ok,t154615_ok,t154616_ok]
  decide +kernel
def t116983 : CertTree := (.conflictDup 1 3 3 5)
theorem t116983_ok : checkTreeNode 11 72 11 [1,3,9,10,2,6,0,7,0,5] [] [] t116983 = true := by
  decide +kernel
def t116982 : CertTree := (.dual 30 [(1,p 0x54a4a0a94730839478c41852082902),(2,p 0x54a4a0a90730739468a41842082102),(2,p 0x2a52503c73982908),(1,p 0x14948739c2108)] [])
theorem t116982_ok : checkTreeNode 11 72 11 [1,3,9,0,2,6,0,7,0,5] [10] [] t116982 = true := by
  decide +kernel
def t116981 : CertTree := (.branch false t154611 [(2,t154612),(3,t154613)])
theorem t116981_ok : checkTreeNode 11 72 11 [1,3,0,0,2,6,7,10,9,5] [] [] t116981 = true := by
  dsimp only [t116981, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t154611_ok,t154612_ok,t154613_ok]
  decide +kernel
def t116980 : CertTree := (.branch false t154608 [(2,t154609),(7,t154610)])
theorem t116980_ok : checkTreeNode 11 72 11 [1,3,0,10,2,6,7,0,9,5] [] [] t116980 = true := by
  dsimp only [t116980, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t154608_ok,t154609_ok,t154610_ok]
  decide +kernel
def t116979 : CertTree := (.conflictDup 0 3 8 10)
theorem t116979_ok : checkTreeNode 11 72 11 [1,3,10,0,2,6,7,0,9,5] [] [] t116979 = true := by
  decide +kernel
def t116978 : CertTree := (.dual 30 [(1,p 0x2a520e290610828f34518828c2),(2,p 0x15290710830d2c418820c2),(2,p 0x14840b1c318818c2),(1,p 0x2108)] [])
theorem t116978_ok : checkTreeNode 11 72 11 [1,3,0,0,2,6,7,0,9,5] [10] [] t116978 = true := by
  decide +kernel
def t116977 : CertTree := (.conflictDup 4 7 8 10)
theorem t116977_ok : checkTreeNode 11 72 11 [1,3,0,0,2,6,7,9,10,5] [] [] t116977 = true := by
  decide +kernel
def t116976 : CertTree := (.branch false t154605 [(2,t154606),(8,t154607)])
theorem t116976_ok : checkTreeNode 11 72 11 [1,3,0,10,2,6,7,9,0,5] [] [] t116976 = true := by
  dsimp only [t116976, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t154605_ok,t154606_ok,t154607_ok]
  decide +kernel
def t116975 : CertTree := (.conflictDup 1 3 5 7)
theorem t116975_ok : checkTreeNode 11 72 11 [1,3,10,0,2,6,7,9,0,5] [] [] t116975 = true := by
  decide +kernel
def t116974 : CertTree := (.dual 30 [(1,p 0x2a5250292714930f34518828c2),(2,p 0x15292814938d2c418820c2),(2,p 0xa94940b1c318818c2),(1,p 0xa4a42108)] [])
theorem t116974_ok : checkTreeNode 11 72 11 [1,3,0,0,2,6,7,9,0,5] [10] [] t116974 = true := by
  decide +kernel
def t116973 : CertTree := (.conflictDup 4 7 8 10)
theorem t116973_ok : checkTreeNode 11 72 11 [1,3,0,9,2,6,7,0,10,5] [] [] t116973 = true := by
  decide +kernel
def t116972 : CertTree := (.conflictDup 3 6 6 8)
theorem t116972_ok : checkTreeNode 11 72 11 [1,3,0,9,2,6,7,10,0,5] [] [] t116972 = true := by
  decide +kernel
def t116971 : CertTree := (.conflictDup 1 3 5 7)
theorem t116971_ok : checkTreeNode 11 72 11 [1,3,10,9,2,6,7,0,0,5] [] [] t116971 = true := by
  decide +kernel
def t116970 : CertTree := (.dual 30 [(1,p 0x2aa94838a418420a34518828c2),(2,p 0x1554a41c420c2c418820c2),(2,p 0x2a52101c318818c2),(1,p 0x5252)] [])
theorem t116970_ok : checkTreeNode 11 72 11 [1,3,0,9,2,6,7,0,0,5] [10] [] t116970 = true := by
  decide +kernel
def t116969 : CertTree := (.branch false t154602 [(2,t154603),(5,t154604)])
theorem t116969_ok : checkTreeNode 11 72 11 [1,3,0,6,2,0,10,9,7,5] [] [] t116969 = true := by
  dsimp only [t116969, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t154602_ok,t154603_ok,t154604_ok]
  decide +kernel
def t116968 : CertTree := (.conflictDup 4 6 8 10)
theorem t116968_ok : checkTreeNode 11 72 11 [1,3,0,6,2,10,0,9,7,5] [] [] t116968 = true := by
  decide +kernel
def t116967 : CertTree := (.conflictDup 1 5 7 10)
theorem t116967_ok : checkTreeNode 11 72 11 [1,3,10,6,2,0,0,9,7,5] [] [] t116967 = true := by
  decide +kernel
def t116966 : CertTree := (.dual 16 [(1,p 0x1544631431882c518828c2),(1,p 0x113c631431882c418820c2),(7,p 0x1e318c)] [])
theorem t116966_ok : checkTreeNode 11 72 11 [1,3,0,6,2,0,0,9,7,5] [10] [] t116966 = true := by
  decide +kernel
def t116965 : CertTree := (.branch false t154599 [(2,t154600),(5,t154601)])
theorem t116965_ok : checkTreeNode 11 72 11 [1,3,0,6,2,0,9,10,7,5] [] [] t116965 = true := by
  dsimp only [t116965, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t154599_ok,t154600_ok,t154601_ok]
  decide +kernel
def t116964 : CertTree := (.conflictDup 4 6 8 10)
theorem t116964_ok : checkTreeNode 11 72 11 [1,3,0,6,2,10,9,0,7,5] [] [] t116964 = true := by
  decide +kernel
def t116963 : CertTree := (.dual 8 [(1,p 0x54a41c78e62873103186),(1,p 0x8420318c)] [])
theorem t116963_ok : checkTreeNode 11 72 11 [1,3,10,6,2,0,9,0,7,5] [] [] t116963 = true := by
  decide +kernel
def t116962 : CertTree := (.dual 9 [(1,p 0x2a520e3c731439882c518828c2),(3,p 0x8420318c)] [])
theorem t116962_ok : checkTreeNode 11 72 11 [1,3,0,6,2,0,9,0,7,5] [10] [] t116962 = true := by
  decide +kernel
def t116961 : CertTree := (.conflictDup 3 6 7 9)
theorem t116961_ok : checkTreeNode 11 72 11 [1,3,0,6,2,9,0,10,7,5] [] [] t116961 = true := by
  decide +kernel
def t116960 : CertTree := (.advance 4 6 t154598)
theorem t116960_ok : checkTreeNode 11 72 11 [1,3,0,6,2,9,10,0,7,5] [] [] t116960 = true := by
  dsimp only [t116960, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t154598_ok]
  decide +kernel
def t116959 : CertTree := (.dual 30 [(1,p 0x2aa94730839439c8),(2,p 0x1554839839ca),(2,p 0xa9e39cc),(1,p 0x39ce)] [])
theorem t116959_ok : checkTreeNode 11 72 11 [1,3,10,6,2,9,0,0,7,5] [] [] t116959 = true := by
  decide +kernel
def t116958 : CertTree := (.dual 10002 [(1667,p 0xaa239cc24418820c2),(3333,p 0x2239ce)] [])
theorem t116958_ok : checkTreeNode 11 72 11 [1,3,0,6,2,9,0,0,7,5] [10] [] t116958 = true := by
  decide +kernel
def t116957 : CertTree := (.branch false t154595 [(2,t154596),(5,t154597)])
theorem t116957_ok : checkTreeNode 11 72 11 [1,3,0,6,2,0,10,7,9,5] [] [] t116957 = true := by
  dsimp only [t116957, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t154595_ok,t154596_ok,t154597_ok]
  decide +kernel
def t116956 : CertTree := (.branch false t154592 [(2,t154593),(6,t154594)])
theorem t116956_ok : checkTreeNode 11 72 11 [1,3,0,6,2,10,0,7,9,5] [] [] t116956 = true := by
  dsimp only [t116956, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t154592_ok,t154593_ok,t154594_ok]
  decide +kernel
def t116955 : CertTree := (.conflictDup 0 3 8 10)
theorem t116955_ok : checkTreeNode 11 72 11 [1,3,10,6,2,0,0,7,9,5] [] [] t116955 = true := by
  decide +kernel
def t116954 : CertTree := (.dual 16 [(1,p 0x1544631431882c518828c2),(1,p 0x113c631431882c418820c2),(7,p 0x1e318c)] [])
theorem t116954_ok : checkTreeNode 11 72 11 [1,3,0,6,2,0,0,7,9,5] [10] [] t116954 = true := by
  decide +kernel
def t116953 : CertTree := (.branch false t154589 [(2,t154590),(5,t154591)])
theorem t116953_ok : checkTreeNode 11 72 11 [1,3,0,6,2,0,9,7,10,5] [] [] t116953 = true := by
  dsimp only [t116953, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t154589_ok,t154590_ok,t154591_ok]
  decide +kernel
def t116952 : CertTree := (.branch false t154586 [(2,t154587),(8,t154588)])
theorem t116952_ok : checkTreeNode 11 72 11 [1,3,0,6,2,10,9,7,0,5] [] [] t116952 = true := by
  dsimp only [t116952, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t154586_ok,t154587_ok,t154588_ok]
  decide +kernel
def t116951 : CertTree := (.conflictDup 2 4 6 8)
theorem t116951_ok : checkTreeNode 11 72 11 [1,3,10,6,2,0,9,7,0,5] [] [] t116951 = true := by
  decide +kernel
def t116950 : CertTree := (.dual 30 [(1,p 0x54a4a0524e548314398834518828c2),(2,p 0x54a4a0524e44731431882c418820c2),(2,p 0x1529281e318a1c318818c2),(1,p 0xa4a4318c)] [])
theorem t116950_ok : checkTreeNode 11 72 11 [1,3,0,6,2,0,9,7,0,5] [10] [] t116950 = true := by
  decide +kernel
def t116949 : CertTree := (.conflictDup 3 6 7 9)
theorem t116949_ok : checkTreeNode 11 72 11 [1,3,0,6,2,9,0,7,10,5] [] [] t116949 = true := by
  decide +kernel
def t116948 : CertTree := (.conflictDup 3 6 6 8)
theorem t116948_ok : checkTreeNode 11 72 11 [1,3,0,6,2,9,10,7,0,5] [] [] t116948 = true := by
  decide +kernel
def t116947 : CertTree := (.dual 30 [(1,p 0x54a4a0a94730839439c8),(2,p 0x2a525054839839ca),(2,p 0x1529281e39cc),(1,p 0xa4a439ce)] [])
theorem t116947_ok : checkTreeNode 11 72 11 [1,3,10,6,2,9,0,7,0,5] [] [] t116947 = true := by
  decide +kernel
def t116946 : CertTree := (.dual 30 [(1,p 0x54a4a0a94730839439c834518828c2),(2,p 0x2a525054839839ca2c418820c2),(2,p 0x1529281e39cc1c318818c2),(1,p 0xa4a439ce)] [])
theorem t116946_ok : checkTreeNode 11 72 11 [1,3,0,6,2,9,0,7,0,5] [10] [] t116946 = true := by
  decide +kernel
def t116945 : CertTree := (.branch false t154583 [(2,t154584),(5,t154585)])
theorem t116945_ok : checkTreeNode 11 72 11 [1,3,0,6,2,0,7,10,9,5] [] [] t116945 = true := by
  dsimp only [t116945, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t154583_ok,t154584_ok,t154585_ok]
  decide +kernel
def t116944 : CertTree := (.branch false t154580 [(2,t154581),(7,t154582)])
theorem t116944_ok : checkTreeNode 11 72 11 [1,3,0,6,2,10,7,0,9,5] [] [] t116944 = true := by
  dsimp only [t116944, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t154580_ok,t154581_ok,t154582_ok]
  decide +kernel
def t116943 : CertTree := (.conflictDup 0 3 8 10)
theorem t116943_ok : checkTreeNode 11 72 11 [1,3,10,6,2,0,7,0,9,5] [] [] t116943 = true := by
  decide +kernel
def t116942 : CertTree := (.dual 9 [(1,p 0x2a520e3c731439882c518828c2),(3,p 0x8420318c)] [])
theorem t116942_ok : checkTreeNode 11 72 11 [1,3,0,6,2,0,7,0,9,5] [10] [] t116942 = true := by
  decide +kernel
def t116941 : CertTree := (.branch false t154577 [(2,t154578),(5,t154579)])
theorem t116941_ok : checkTreeNode 11 72 11 [1,3,0,6,2,0,7,9,10,5] [] [] t116941 = true := by
  dsimp only [t116941, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t154577_ok,t154578_ok,t154579_ok]
  decide +kernel
def t116940 : CertTree := (.branch false t154574 [(2,t154575),(8,t154576)])
theorem t116940_ok : checkTreeNode 11 72 11 [1,3,0,6,2,10,7,9,0,5] [] [] t116940 = true := by
  dsimp only [t116940, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t154574_ok,t154575_ok,t154576_ok]
  decide +kernel
def t116939 : CertTree := (.conflictDup 2 4 6 8)
theorem t116939_ok : checkTreeNode 11 72 11 [1,3,10,6,2,0,7,9,0,5] [] [] t116939 = true := by
  decide +kernel
def t116938 : CertTree := (.dual 30 [(1,p 0x54a4a0524e548314398834518828c2),(2,p 0x54a4a0524e44731431882c418820c2),(2,p 0x1529281e318a1c318818c2),(1,p 0xa4a4318c)] [])
theorem t116938_ok : checkTreeNode 11 72 11 [1,3,0,6,2,0,7,9,0,5] [10] [] t116938 = true := by
  decide +kernel
def t116937 : CertTree := (.advance 4 6 t154573)
theorem t116937_ok : checkTreeNode 11 72 11 [1,3,0,6,2,9,7,0,10,5] [] [] t116937 = true := by
  dsimp only [t116937, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t154573_ok]
  decide +kernel
def t116936 : CertTree := (.conflictDup 3 6 6 8)
theorem t116936_ok : checkTreeNode 11 72 11 [1,3,0,6,2,9,7,10,0,5] [] [] t116936 = true := by
  decide +kernel
def t116935 : CertTree := (.conflictDup 2 4 5 7)
theorem t116935_ok : checkTreeNode 11 72 11 [1,3,10,6,2,9,7,0,0,5] [] [] t116935 = true := by
  decide +kernel
def t116934 : CertTree := (.dual 30 [(1,p 0x2aa94838a418420a34518828c2),(2,p 0x1554a41c420c2c418820c2),(2,p 0x2a52101c318818c2),(1,p 0x5252)] [])
theorem t116934_ok : checkTreeNode 11 72 11 [1,3,0,6,2,9,7,0,0,5] [10] [] t116934 = true := by
  decide +kernel
def t78465 : CertTree := (.branch false t117006 [(2,t117007),(3,t117008),(6,t117009)])
theorem t78465_ok : checkTreeNode 11 72 10 [1,3,0,0,2,6,0,9,7,5] [] [] t78465 = true := by
  dsimp only [t78465, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t117006_ok,t117007_ok,t117008_ok,t117009_ok]
  decide +kernel
def t78464 : CertTree := (.branch false t117002 [(2,t117003),(3,t117004),(7,t117005)])
theorem t78464_ok : checkTreeNode 11 72 10 [1,3,0,0,2,6,9,0,7,5] [] [] t78464 = true := by
  dsimp only [t78464, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t117002_ok,t117003_ok,t117004_ok,t117005_ok]
  decide +kernel
def t78463 : CertTree := (.branch false t116998 [(2,t116999),(6,t117000),(7,t117001)])
theorem t78463_ok : checkTreeNode 11 72 10 [1,3,0,9,2,6,0,0,7,5] [] [] t78463 = true := by
  dsimp only [t78463, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t116998_ok,t116999_ok,t117000_ok,t117001_ok]
  decide +kernel
def t78462 : CertTree := (.conflictDup 1 3 8 10)
theorem t78462_ok : checkTreeNode 11 72 10 [1,3,9,0,2,6,0,0,7,5] [] [] t78462 = true := by
  decide +kernel
def t78461 : CertTree := (.dual 9997 [(571,p 0x55528e614728f34618830c2),(858,p 0x54f1ce60e728d1c318818c2),(285,p 0x21080e18c4),(286,p 0x4210)] [])
theorem t78461_ok : checkTreeNode 11 72 10 [1,3,0,0,2,6,0,0,7,5] [9] [] t78461 = true := by
  decide +kernel
def t78460 : CertTree := (.branch false t116994 [(2,t116995),(3,t116996),(6,t116997)])
theorem t78460_ok : checkTreeNode 11 72 10 [1,3,0,0,2,6,0,7,9,5] [] [] t78460 = true := by
  dsimp only [t78460, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t116994_ok,t116995_ok,t116996_ok,t116997_ok]
  decide +kernel
def t78459 : CertTree := (.branch false t116990 [(2,t116991),(3,t116992),(8,t116993)])
theorem t78459_ok : checkTreeNode 11 72 10 [1,3,0,0,2,6,9,7,0,5] [] [] t78459 = true := by
  dsimp only [t78459, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t116990_ok,t116991_ok,t116992_ok,t116993_ok]
  decide +kernel
def t78458 : CertTree := (.branch false t116986 [(2,t116987),(6,t116988),(8,t116989)])
theorem t78458_ok : checkTreeNode 11 72 10 [1,3,0,9,2,6,0,7,0,5] [] [] t78458 = true := by
  dsimp only [t78458, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t116986_ok,t116987_ok,t116988_ok,t116989_ok]
  decide +kernel
def t78457 : CertTree := (.branch false t116982 [(3,t116983),(6,t116984),(8,t116985)])
theorem t78457_ok : checkTreeNode 11 72 10 [1,3,9,0,2,6,0,7,0,5] [] [] t78457 = true := by
  dsimp only [t78457, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t116982_ok,t116983_ok,t116984_ok,t116985_ok]
  decide +kernel
def t78456 : CertTree := (.dual 9998 [(571,p 0xa94941528e614728f34618830c2),(858,p 0xa94940f1ce60e728d1c318818c2),(285,p 0x29290e18c4),(286,p 0x4a52)] [])
theorem t78456_ok : checkTreeNode 11 72 10 [1,3,0,0,2,6,0,7,0,5] [9] [] t78456 = true := by
  decide +kernel
def t78455 : CertTree := (.branch false t116978 [(2,t116979),(3,t116980),(7,t116981)])
theorem t78455_ok : checkTreeNode 11 72 10 [1,3,0,0,2,6,7,0,9,5] [] [] t78455 = true := by
  dsimp only [t78455, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t116978_ok,t116979_ok,t116980_ok,t116981_ok]
  decide +kernel
def t78454 : CertTree := (.branch false t116974 [(2,t116975),(3,t116976),(8,t116977)])
theorem t78454_ok : checkTreeNode 11 72 10 [1,3,0,0,2,6,7,9,0,5] [] [] t78454 = true := by
  dsimp only [t78454, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t116974_ok,t116975_ok,t116976_ok,t116977_ok]
  decide +kernel
def t78453 : CertTree := (.branch false t116970 [(2,t116971),(7,t116972),(8,t116973)])
theorem t78453_ok : checkTreeNode 11 72 10 [1,3,0,9,2,6,7,0,0,5] [] [] t78453 = true := by
  dsimp only [t78453, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t116970_ok,t116971_ok,t116972_ok,t116973_ok]
  decide +kernel
def t78452 : CertTree := (.conflictDup 0 3 5 7)
theorem t78452_ok : checkTreeNode 11 72 10 [1,3,9,0,2,6,7,0,0,5] [] [] t78452 = true := by
  decide +kernel
def t78451 : CertTree := (.dual 30 [(1,p 0xaaa520e290610828f34518828c2),(2,p 0x555290710830d2c418820c2),(2,p 0xa94840b1c318818c2),(1,p 0xa4a42108)] [])
theorem t78451_ok : checkTreeNode 11 72 10 [1,3,0,0,2,6,7,0,0,5] [9] [] t78451 = true := by
  decide +kernel
def t78450 : CertTree := (.branch false t116966 [(2,t116967),(5,t116968),(6,t116969)])
theorem t78450_ok : checkTreeNode 11 72 10 [1,3,0,6,2,0,0,9,7,5] [] [] t78450 = true := by
  dsimp only [t78450, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t116966_ok,t116967_ok,t116968_ok,t116969_ok]
  decide +kernel
def t78449 : CertTree := (.branch false t116962 [(2,t116963),(5,t116964),(7,t116965)])
theorem t78449_ok : checkTreeNode 11 72 10 [1,3,0,6,2,0,9,0,7,5] [] [] t78449 = true := by
  dsimp only [t78449, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t116962_ok,t116963_ok,t116964_ok,t116965_ok]
  decide +kernel
def t78448 : CertTree := (.branch false t116958 [(2,t116959),(6,t116960),(7,t116961)])
theorem t78448_ok : checkTreeNode 11 72 10 [1,3,0,6,2,9,0,0,7,5] [] [] t78448 = true := by
  dsimp only [t78448, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t116958_ok,t116959_ok,t116960_ok,t116961_ok]
  decide +kernel
def t78447 : CertTree := (.conflictDup 1 3 8 10)
theorem t78447_ok : checkTreeNode 11 72 10 [1,3,9,6,2,0,0,0,7,5] [] [] t78447 = true := by
  decide +kernel
def t78446 : CertTree := (.dual 10002 [(370,p 0x5554c8314418834618830c2),(618,p 0x55544731439882c518828c2),(61,p 0x4cf3463143188),(247,p 0x99e318c),(432,p 0x89e318c),(247,p 0x2239ce),(679,p 0x4210)] [])
theorem t78446_ok : checkTreeNode 11 72 10 [1,3,0,6,2,0,0,0,7,5] [9] [] t78446 = true := by
  decide +kernel
def t78445 : CertTree := (.branch false t116954 [(2,t116955),(5,t116956),(6,t116957)])
theorem t78445_ok : checkTreeNode 11 72 10 [1,3,0,6,2,0,0,7,9,5] [] [] t78445 = true := by
  dsimp only [t78445, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t116954_ok,t116955_ok,t116956_ok,t116957_ok]
  decide +kernel
def t78444 : CertTree := (.branch false t116950 [(2,t116951),(5,t116952),(8,t116953)])
theorem t78444_ok : checkTreeNode 11 72 10 [1,3,0,6,2,0,9,7,0,5] [] [] t78444 = true := by
  dsimp only [t78444, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t116950_ok,t116951_ok,t116952_ok,t116953_ok]
  decide +kernel
def t78443 : CertTree := (.branch false t116946 [(2,t116947),(6,t116948),(8,t116949)])
theorem t78443_ok : checkTreeNode 11 72 10 [1,3,0,6,2,9,0,7,0,5] [] [] t78443 = true := by
  dsimp only [t78443, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t116946_ok,t116947_ok,t116948_ok,t116949_ok]
  decide +kernel
def t78442 : CertTree := (.dual 30 [(1,p 0x1529282aa9062873103186),(2,p 0xa9494154473143188),(2,p 0x54a4a079e318a),(1,p 0x29291e318c)] [])
theorem t78442_ok : checkTreeNode 11 72 10 [1,3,9,6,2,0,0,7,0,5] [] [] t78442 = true := by
  decide +kernel
def t78441 : CertTree := (.dual 10002 [(370,p 0xa9494154c8314418834618830c2),(618,p 0xa94941544731439882c518828c2),(61,p 0xa92940f3463143188),(247,p 0x1525281e318c),(432,p 0x29291e318c),(247,p 0xa4a439ce),(62,p 0x5252),(1296,p 0x4a52)] [])
theorem t78441_ok : checkTreeNode 11 72 10 [1,3,0,6,2,0,0,7,0,5] [9] [] t78441 = true := by
  decide +kernel
def t78440 : CertTree := (.branch false t116942 [(2,t116943),(5,t116944),(7,t116945)])
theorem t78440_ok : checkTreeNode 11 72 10 [1,3,0,6,2,0,7,0,9,5] [] [] t78440 = true := by
  dsimp only [t78440, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t116942_ok,t116943_ok,t116944_ok,t116945_ok]
  decide +kernel
def t78439 : CertTree := (.branch false t116938 [(2,t116939),(5,t116940),(8,t116941)])
theorem t78439_ok : checkTreeNode 11 72 10 [1,3,0,6,2,0,7,9,0,5] [] [] t78439 = true := by
  dsimp only [t78439, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t116938_ok,t116939_ok,t116940_ok,t116941_ok]
  decide +kernel
def t78438 : CertTree := (.branch false t116934 [(2,t116935),(7,t116936),(8,t116937)])
theorem t78438_ok : checkTreeNode 11 72 10 [1,3,0,6,2,9,7,0,0,5] [] [] t78438 = true := by
  dsimp only [t78438, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t116934_ok,t116935_ok,t116936_ok,t116937_ok]
  decide +kernel
def t78437 : CertTree := (.dual 10001 [(667,p 0xaaa520e4483143188),(666,p 0x55525071e398a),(1334,p 0x1521081a318a)] [])
theorem t78437_ok : checkTreeNode 11 72 10 [1,3,9,6,2,0,7,0,0,5] [] [] t78437 = true := by
  decide +kernel
def t78436 : CertTree := (.dual 9999 [(667,p 0xaaa520e4c731439882c518820c2),(666,p 0xaaa520e44731439882c418820c2),(1334,p 0x4a52)] [])
theorem t78436_ok : checkTreeNode 11 72 10 [1,3,0,6,2,0,7,0,0,5] [9] [] t78436 = true := by
  decide +kernel
def t45059 : CertTree := (.branch false t78461 [(2,t78462),(3,t78463),(6,t78464),(7,t78465)])
theorem t45059_ok : checkTreeNode 11 72 9 [1,3,0,0,2,6,0,0,7,5] [] [] t45059 = true := by
  dsimp only [t45059, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t78461_ok,t78462_ok,t78463_ok,t78464_ok,t78465_ok]
  decide +kernel
def t45058 : CertTree := (.branch false t78456 [(2,t78457),(3,t78458),(6,t78459),(8,t78460)])
theorem t45058_ok : checkTreeNode 11 72 9 [1,3,0,0,2,6,0,7,0,5] [] [] t45058 = true := by
  dsimp only [t45058, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t78456_ok,t78457_ok,t78458_ok,t78459_ok,t78460_ok]
  decide +kernel
def t45057 : CertTree := (.branch false t78451 [(2,t78452),(3,t78453),(7,t78454),(8,t78455)])
theorem t45057_ok : checkTreeNode 11 72 9 [1,3,0,0,2,6,7,0,0,5] [] [] t45057 = true := by
  dsimp only [t45057, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t78451_ok,t78452_ok,t78453_ok,t78454_ok,t78455_ok]
  decide +kernel
def t45056 : CertTree := (.branch false t78446 [(2,t78447),(5,t78448),(6,t78449),(7,t78450)])
theorem t45056_ok : checkTreeNode 11 72 9 [1,3,0,6,2,0,0,0,7,5] [] [] t45056 = true := by
  dsimp only [t45056, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t78446_ok,t78447_ok,t78448_ok,t78449_ok,t78450_ok]
  decide +kernel
def t45055 : CertTree := (.branch false t78441 [(2,t78442),(5,t78443),(6,t78444),(8,t78445)])
theorem t45055_ok : checkTreeNode 11 72 9 [1,3,0,6,2,0,0,7,0,5] [] [] t45055 = true := by
  dsimp only [t45055, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t78441_ok,t78442_ok,t78443_ok,t78444_ok,t78445_ok]
  decide +kernel
def t45054 : CertTree := (.branch false t78436 [(2,t78437),(5,t78438),(7,t78439),(8,t78440)])
theorem t45054_ok : checkTreeNode 11 72 9 [1,3,0,6,2,0,7,0,0,5] [] [] t45054 = true := by
  dsimp only [t45054, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t78436_ok,t78437_ok,t78438_ok,t78439_ok,t78440_ok]
  decide +kernel
def t22119 : CertTree := (.advance 4 6 t45059)
theorem t22119_ok : checkTreeNode 11 72 8 [1,3,0,0,2,6,0,0,7,5] [] [] t22119 = true := by
  dsimp only [t22119, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t45059_ok]
  decide +kernel
def t22118 : CertTree := (.advance 4 6 t45058)
theorem t22118_ok : checkTreeNode 11 72 8 [1,3,0,0,2,6,0,7,0,5] [] [] t22118 = true := by
  dsimp only [t22118, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t45058_ok]
  decide +kernel
def t22117 : CertTree := (.advance 4 6 t45057)
theorem t22117_ok : checkTreeNode 11 72 8 [1,3,0,0,2,6,7,0,0,5] [] [] t22117 = true := by
  dsimp only [t22117, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t45057_ok]
  decide +kernel
def t22116 : CertTree := (.dual 9998 [(833,p 0xaaaa90730839439c834618830c2),(2500,p 0x9a239ce),(834,p 0x264210),(1666,p 0x4a52)] [])
theorem t22116_ok : checkTreeNode 11 72 8 [1,3,0,7,2,6,0,0,0,5] [] [] t22116 = true := by
  decide +kernel
def t22115 : CertTree := (.dual 1 [(1,p 0x1344739c2108)] [])
theorem t22115_ok : checkTreeNode 11 72 8 [1,3,7,0,2,6,0,0,0,5] [] [] t22115 = true := by
  decide +kernel
def t22114 : CertTree := (.dual 30 [(1,p 0x1555528e610728f34518828c2),(2,p 0x1555520e60e728d2c418820c2),(2,p 0xaaa78e730b1c318818c2),(1,p 0x14948739c2108)] [])
theorem t22114_ok : checkTreeNode 11 72 8 [1,3,0,0,2,6,0,0,0,5] [7] [] t22114 = true := by
  decide +kernel
def t22113 : CertTree := (.advance 3 5 t45056)
theorem t22113_ok : checkTreeNode 11 72 8 [1,3,0,6,2,0,0,0,7,5] [] [] t22113 = true := by
  dsimp only [t22113, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t45056_ok]
  decide +kernel
def t22112 : CertTree := (.advance 3 5 t45055)
theorem t22112_ok : checkTreeNode 11 72 8 [1,3,0,6,2,0,0,7,0,5] [] [] t22112 = true := by
  dsimp only [t22112, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t45055_ok]
  decide +kernel
def t22111 : CertTree := (.advance 3 5 t45054)
theorem t22111_ok : checkTreeNode 11 72 8 [1,3,0,6,2,0,7,0,0,5] [] [] t22111 = true := by
  dsimp only [t22111, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t45054_ok]
  decide +kernel
def t22110 : CertTree := (.dual 9998 [(833,p 0xaaaa90730839439c834618830c2),(2500,p 0x9a239ce),(834,p 0x264210),(1666,p 0x4a52)] [])
theorem t22110_ok : checkTreeNode 11 72 8 [1,3,0,6,2,7,0,0,0,5] [] [] t22110 = true := by
  decide +kernel
def t22109 : CertTree := (.dual 30 [(1,p 0x2aaaaa9062873103186),(2,p 0x155554473143188),(2,p 0xaaa79e318a),(1,p 0x29291e318c)] [])
theorem t22109_ok : checkTreeNode 11 72 8 [1,3,7,6,2,0,0,0,0,5] [] [] t22109 = true := by
  decide +kernel
def t22108 : CertTree := (.dual 30 [(1,p 0x15555548314398834518828c2),(2,p 0x1555544731431882c418820c2),(2,p 0xaaa79e318a1c318818c2),(1,p 0x29291e318c)] [])
theorem t22108_ok : checkTreeNode 11 72 8 [1,3,0,6,2,0,0,0,0,5] [7] [] t22108 = true := by
  decide +kernel
def t8396 : CertTree := (.branch false t22114 [(2,t22115),(3,t22116),(6,t22117),(7,t22118),(8,t22119)])
theorem t8396_ok : checkTreeNode 11 72 7 [1,3,0,0,2,6,0,0,0,5] [] [] t8396 = true := by
  dsimp only [t8396, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t22114_ok,t22115_ok,t22116_ok,t22117_ok,t22118_ok,t22119_ok]
  decide +kernel
def t8395 : CertTree := (.branch false t22108 [(2,t22109),(5,t22110),(6,t22111),(7,t22112),(8,t22113)])
theorem t8395_ok : checkTreeNode 11 72 7 [1,3,0,6,2,0,0,0,0,5] [] [] t8395 = true := by
  dsimp only [t8395, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t22108_ok,t22109_ok,t22110_ok,t22111_ok,t22112_ok,t22113_ok]
  decide +kernel
end Pure11L72
