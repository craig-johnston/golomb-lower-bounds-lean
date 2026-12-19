import Pure12L85C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000

namespace Pure12L85
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge
open LeapsInBounds.Golomb
def t204795 : CertTree := (.dual 2 [(1,p 0x122106)] [])
theorem t204795_ok : checkTreeNode 12 85 15 [1,6,3,0,8,5,12,11,4,14,2] [] [] t204795 = true := by
  decide +kernel
def t204794 : CertTree := (.conflictDup 3 6 6 9)
theorem t204794_ok : checkTreeNode 12 85 15 [1,6,3,14,8,5,12,11,4,0,2] [] [] t204794 = true := by
  decide +kernel
def t204793 : CertTree := (.dual 48 [(2,p 0x172d4916a40b51c78c41852082902),(1,p 0xb96a48b52068a41842082102),(2,p 0xb96a48b52068841842082102),(3,p 0x5cb5242908),(1,p 0xb5282108)] [])
theorem t204793_ok : checkTreeNode 12 85 15 [1,6,3,0,8,5,12,11,4,0,2] [14] [] t204793 = true := by
  decide +kernel
def t204792 : CertTree := (.conflictDup 5 7 8 11)
theorem t204792_ok : checkTreeNode 12 85 15 [1,6,3,0,5,8,12,11,4,14,2] [] [] t204792 = true := by
  decide +kernel
def t204791 : CertTree := (.conflictDup 3 6 6 9)
theorem t204791_ok : checkTreeNode 12 85 15 [1,6,3,14,5,8,12,11,4,0,2] [] [] t204791 = true := by
  decide +kernel
def t204790 : CertTree := (.dual 48 [(2,p 0x172d4916a40b51c78c41852082902),(1,p 0xb96a48b52068a41842082102),(2,p 0xb96a48b52068841842082102),(3,p 0x5cb5242908),(1,p 0xb5282108)] [])
theorem t204790_ok : checkTreeNode 12 85 15 [1,6,3,0,5,8,12,11,4,0,2] [14] [] t204790 = true := by
  decide +kernel
def t204789 : CertTree := (.conflictDup 7 9 9 11)
theorem t204789_ok : checkTreeNode 12 85 15 [1,6,3,0,5,8,11,12,4,14,2] [] [] t204789 = true := by
  decide +kernel
def t204788 : CertTree := (.conflictDup 3 6 6 9)
theorem t204788_ok : checkTreeNode 12 85 15 [1,6,3,14,5,8,11,12,4,0,2] [] [] t204788 = true := by
  decide +kernel
def t204787 : CertTree := (.dual 48 [(2,p 0x172d4916a40b51c78c41852082902),(1,p 0xb96a48b52068a41842082102),(2,p 0xb96a48b52068841842082102),(3,p 0x5cb5242908),(1,p 0xb5282108)] [])
theorem t204787_ok : checkTreeNode 12 85 15 [1,6,3,0,5,8,11,12,4,0,2] [14] [] t204787 = true := by
  decide +kernel
def t204786 : CertTree := (.conflictDup 2 4 8 10)
theorem t204786_ok : checkTreeNode 12 85 15 [1,5,3,14,7,11,10,12,4,13,2] [] [] t204786 = true := by
  decide +kernel
def t204785 : CertTree := (.dual 48 [(2,p 0x78c41852082902),(1,p 0x68a41842082102),(2,p 0x68841842082102),(3,p 0x2908),(1,p 0x2108)] [])
theorem t204785_ok : checkTreeNode 12 85 15 [1,5,3,0,7,11,10,12,4,13,2] [14] [] t204785 = true := by
  decide +kernel
def t193716 : CertTree := (.branch false t204793 [(3,t204794),(9,t204795)])
theorem t193716_ok : checkTreeNode 12 85 14 [1,6,3,0,8,5,12,11,4,0,2] [] [] t193716 = true := by
  dsimp only [t193716, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t204793_ok,t204794_ok,t204795_ok]
  decide +kernel
def t193715 : CertTree := (.conflictDup 4 6 8 11)
theorem t193715_ok : checkTreeNode 12 85 14 [1,6,3,0,5,13,8,11,4,12,2] [] [] t193715 = true := by
  decide +kernel
def t193714 : CertTree := (.conflictDup 3 5 8 11)
theorem t193714_ok : checkTreeNode 12 85 14 [1,6,3,13,5,0,8,11,4,12,2] [] [] t193714 = true := by
  decide +kernel
def t193713 : CertTree := (.dual 48 [(2,p 0x4c831478c41852082902),(1,p 0x44731468a41842082102),(2,p 0x44731468841842082102),(3,p 0x3c63142908),(1,p 0x63182108)] [])
theorem t193713_ok : checkTreeNode 12 85 14 [1,6,3,0,5,0,8,11,4,12,2] [13] [] t193713 = true := by
  decide +kernel
def t193712 : CertTree := (.conflictDup 7 9 9 11)
theorem t193712_ok : checkTreeNode 12 85 14 [1,6,3,0,5,12,8,11,4,13,2] [] [] t193712 = true := by
  decide +kernel
def t193711 : CertTree := (.conflictDup 0 4 6 9)
theorem t193711_ok : checkTreeNode 12 85 14 [1,6,3,13,5,12,8,11,4,0,2] [] [] t193711 = true := by
  decide +kernel
def t193710 : CertTree := (.dual 48 [(2,p 0x172d4916a40b51c78c41852082902),(1,p 0xb96a48b52068a41842082102),(2,p 0xb96a48b52068841842082102),(3,p 0x5cb5242908),(1,p 0xb5282108)] [])
theorem t193710_ok : checkTreeNode 12 85 14 [1,6,3,0,5,12,8,11,4,0,2] [13] [] t193710 = true := by
  decide +kernel
def t193709 : CertTree := (.branch false t204790 [(3,t204791),(9,t204792)])
theorem t193709_ok : checkTreeNode 12 85 14 [1,6,3,0,5,8,12,11,4,0,2] [] [] t193709 = true := by
  dsimp only [t193709, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t204790_ok,t204791_ok,t204792_ok]
  decide +kernel
def t193708 : CertTree := (.branch false t204787 [(3,t204788),(9,t204789)])
theorem t193708_ok : checkTreeNode 12 85 14 [1,6,3,0,5,8,11,12,4,0,2] [] [] t193708 = true := by
  dsimp only [t193708, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t204787_ok,t204788_ok,t204789_ok]
  decide +kernel
def t193707 : CertTree := (.branch false t204785 [(3,t204786)])
theorem t193707_ok : checkTreeNode 12 85 14 [1,5,3,0,7,11,10,12,4,13,2] [] [] t193707 = true := by
  dsimp only [t193707, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t204785_ok,t204786_ok]
  decide +kernel
def t193706 : CertTree := (.conflictDup 2 4 7 9)
theorem t193706_ok : checkTreeNode 12 85 14 [1,5,3,13,7,11,10,12,4,0,2] [] [] t193706 = true := by
  decide +kernel
def t193705 : CertTree := (.dual 48 [(2,p 0x172d4916a40b51c78c41852082902),(1,p 0xb96a48b52068a41842082102),(2,p 0xb96a48b52068841842082102),(3,p 0x5cb5242908),(1,p 0xb5282108)] [])
theorem t193705_ok : checkTreeNode 12 85 14 [1,5,3,0,7,11,10,12,4,0,2] [13] [] t193705 = true := by
  decide +kernel
def t193704 : CertTree := (.conflictDup 4 6 8 10)
theorem t193704_ok : checkTreeNode 12 85 14 [1,5,3,0,7,10,11,12,4,13,2] [] [] t193704 = true := by
  decide +kernel
def t193703 : CertTree := (.conflictDup 2 4 7 9)
theorem t193703_ok : checkTreeNode 12 85 14 [1,5,3,13,7,10,11,12,4,0,2] [] [] t193703 = true := by
  decide +kernel
def t193702 : CertTree := (.dual 48 [(2,p 0x172d4916a40b51c78c41852082902),(1,p 0xb96a48b52068a41842082102),(2,p 0xb96a48b52068841842082102),(3,p 0x5cb5242908),(1,p 0xb5282108)] [])
theorem t193702_ok : checkTreeNode 12 85 14 [1,5,3,0,7,10,11,12,4,0,2] [13] [] t193702 = true := by
  decide +kernel
def t171624 : CertTree := (.conflictDup 4 6 8 10)
theorem t171624_ok : checkTreeNode 12 85 13 [1,6,3,0,11,5,8,0,4,12,2] [] [] t171624 = true := by
  decide +kernel
def t171623 : CertTree := (.conflictDup 4 6 7 9)
theorem t171623_ok : checkTreeNode 12 85 13 [1,6,3,0,11,5,8,12,4,0,2] [] [] t171623 = true := by
  decide +kernel
def t171622 : CertTree := (.dual 10001 [(1667,p 0x2e5a924c941c420c),(1666,p 0xb5284210)] [])
theorem t171622_ok : checkTreeNode 12 85 13 [1,6,3,12,11,5,8,0,4,0,2] [] [] t171622 = true := by
  decide +kernel
def t171621 : CertTree := (.dual 48 [(2,p 0xb96a4972d0712830841478c41852082902),(1,p 0x5cb524b92838841868a41842082102),(2,p 0x5cb524b90838841868841842082102),(3,p 0x2e5a9244841c2908),(1,p 0x16a5084202108)] [])
theorem t171621_ok : checkTreeNode 12 85 13 [1,6,3,0,11,5,8,0,4,0,2] [12] [] t171621 = true := by
  decide +kernel
def t171620 : CertTree := (.dual 9998 [(588,p 0x992730839478c41862083102),(2353,p 0x3c73982108)] [])
theorem t171620_ok : checkTreeNode 12 85 13 [1,6,3,0,8,5,0,11,4,12,2] [] [] t171620 = true := by
  decide +kernel
def t171619 : CertTree := (.advance 4 6 t193716)
theorem t171619_ok : checkTreeNode 12 85 13 [1,6,3,0,8,5,12,11,4,0,2] [] [] t171619 = true := by
  dsimp only [t171619, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t193716_ok]
  decide +kernel
def t171618 : CertTree := (.conflictDup 2 4 7 9)
theorem t171618_ok : checkTreeNode 12 85 13 [1,6,3,12,8,5,0,11,4,0,2] [] [] t171618 = true := by
  decide +kernel
def t171617 : CertTree := (.dual 48 [(2,p 0xb96a48b520b92730839478c41852082902),(1,p 0xb96a48b520990730739468a41842082102),(2,p 0xb96a48b520890730739468841842082102),(3,p 0x2e5a924473982908),(1,p 0x16a50739c2108)] [])
theorem t171617_ok : checkTreeNode 12 85 13 [1,6,3,0,8,5,0,11,4,0,2] [12] [] t171617 = true := by
  decide +kernel
def t171616 : CertTree := (.conflictDup 5 7 8 10)
theorem t171616_ok : checkTreeNode 12 85 13 [1,6,3,0,8,5,11,0,4,12,2] [] [] t171616 = true := by
  decide +kernel
def t171615 : CertTree := (.conflictDup 5 7 7 9)
theorem t171615_ok : checkTreeNode 12 85 13 [1,6,3,0,8,5,11,12,4,0,2] [] [] t171615 = true := by
  decide +kernel
def t171614 : CertTree := (.dual 48 [(2,p 0x5cb524b968389418420a),(1,p 0x2e5a925c941c420c),(2,p 0x2e5a925c841c420c),(3,p 0x172d4922420e),(1,p 0xb5284210)] [])
theorem t171614_ok : checkTreeNode 12 85 13 [1,6,3,12,8,5,11,0,4,0,2] [] [] t171614 = true := by
  decide +kernel
def t171613 : CertTree := (.dual 48 [(2,p 0xb96a4972d0712830841478c41852082902),(1,p 0x5cb524b92838841868a41842082102),(2,p 0x5cb524b90838841868841842082102),(3,p 0x2e5a9244841c2908),(1,p 0x16a5084202108)] [])
theorem t171613_ok : checkTreeNode 12 85 13 [1,6,3,0,8,5,11,0,4,0,2] [12] [] t171613 = true := by
  decide +kernel
def t171612 : CertTree := (.conflictDup 4 6 9 11)
theorem t171612_ok : checkTreeNode 12 85 13 [1,7,3,0,5,9,6,0,4,12,2] [] [] t171612 = true := by
  decide +kernel
def t171611 : CertTree := (.dual 10002 [(654,p 0x172d4916a40b51c78c41852082902),(94,p 0x172d4916a40b51c78a41852082902),(934,p 0x5cb5242908),(94,p 0x2e5292)] [])
theorem t171611_ok : checkTreeNode 12 85 13 [1,7,3,0,5,9,6,12,4,0,2] [] [] t171611 = true := by
  decide +kernel
def t171610 : CertTree := (.conflictDup 2 4 5 7)
theorem t171610_ok : checkTreeNode 12 85 13 [1,7,3,12,5,9,6,0,4,0,2] [] [] t171610 = true := by
  decide +kernel
def t171609 : CertTree := (.dual 48 [(2,p 0xb96a4972d0712830841478c41852082902),(1,p 0x5cb524b92838841868a41842082102),(2,p 0x5cb524b90838841868841842082102),(3,p 0x2e5a9244841c2908),(1,p 0x16a5084202108)] [])
theorem t171609_ok : checkTreeNode 12 85 13 [1,7,3,0,5,9,6,0,4,0,2] [12] [] t171609 = true := by
  decide +kernel
def t171608 : CertTree := (.dual 10002 [(1667,p 0x3c731458a41842082102),(3333,p 0x318c)] [])
theorem t171608_ok : checkTreeNode 12 85 13 [1,6,3,0,5,0,8,12,4,11,2] [] [] t171608 = true := by
  decide +kernel
def t171607 : CertTree := (.conflictDup 4 6 8 11)
theorem t171607_ok : checkTreeNode 12 85 13 [1,6,3,0,5,12,8,0,4,11,2] [] [] t171607 = true := by
  decide +kernel
def t171606 : CertTree := (.conflictDup 3 5 8 11)
theorem t171606_ok : checkTreeNode 12 85 13 [1,6,3,12,5,0,8,0,4,11,2] [] [] t171606 = true := by
  decide +kernel
def t171605 : CertTree := (.dual 48 [(2,p 0x2e5a0e4c831478c41852082902),(1,p 0x2e4a0e44731468a41842082102),(2,p 0x2e420e44731468841842082102),(3,p 0x22420e3c63142908),(1,p 0x1084063182108)] [])
theorem t171605_ok : checkTreeNode 12 85 13 [1,6,3,0,5,0,8,0,4,11,2] [12] [] t171605 = true := by
  decide +kernel
def t171604 : CertTree := (.branch false t193713 [(3,t193714),(5,t193715)])
theorem t171604_ok : checkTreeNode 12 85 13 [1,6,3,0,5,0,8,11,4,12,2] [] [] t171604 = true := by
  dsimp only [t171604, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t193713_ok,t193714_ok,t193715_ok]
  decide +kernel
def t171603 : CertTree := (.branch false t193710 [(3,t193711),(9,t193712)])
theorem t171603_ok : checkTreeNode 12 85 13 [1,6,3,0,5,12,8,11,4,0,2] [] [] t171603 = true := by
  dsimp only [t171603, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t193710_ok,t193711_ok,t193712_ok]
  decide +kernel
def t171602 : CertTree := (.conflictDup 2 4 7 9)
theorem t171602_ok : checkTreeNode 12 85 13 [1,6,3,12,5,0,8,11,4,0,2] [] [] t171602 = true := by
  decide +kernel
def t171601 : CertTree := (.dual 48 [(2,p 0xb96a48b5205a8e4c831478c41852082902),(1,p 0x5cb5245a9044731468a41842082102),(2,p 0x5cb5245a9044731468841842082102),(3,p 0x2e5a923c63142908),(1,p 0x16a5063182108)] [])
theorem t171601_ok : checkTreeNode 12 85 13 [1,6,3,0,5,0,8,11,4,0,2] [12] [] t171601 = true := by
  decide +kernel
def t171600 : CertTree := (.conflictDup 4 6 8 10)
theorem t171600_ok : checkTreeNode 12 85 13 [1,6,3,0,5,11,8,0,4,12,2] [] [] t171600 = true := by
  decide +kernel
def t171599 : CertTree := (.conflictDup 4 6 7 9)
theorem t171599_ok : checkTreeNode 12 85 13 [1,6,3,0,5,11,8,12,4,0,2] [] [] t171599 = true := by
  decide +kernel
def t171598 : CertTree := (.dual 48 [(2,p 0x5cb524b968389418420a),(1,p 0x2e5a925c941c420c),(2,p 0x2e5a925c841c420c),(3,p 0x172d4922420e),(1,p 0xb5284210)] [])
theorem t171598_ok : checkTreeNode 12 85 13 [1,6,3,12,5,11,8,0,4,0,2] [] [] t171598 = true := by
  decide +kernel
def t171597 : CertTree := (.dual 48 [(2,p 0xb96a4972d0712830841478c41852082902),(1,p 0x5cb524b92838841868a41842082102),(2,p 0x5cb524b90838841868841842082102),(3,p 0x2e5a9244841c2908),(1,p 0x16a5084202108)] [])
theorem t171597_ok : checkTreeNode 12 85 13 [1,6,3,0,5,11,8,0,4,0,2] [12] [] t171597 = true := by
  decide +kernel
def t171596 : CertTree := (.dual 4 [(1,p 0x20e7162906),(2,p 0x39ce)] [])
theorem t171596_ok : checkTreeNode 12 85 13 [1,6,3,0,5,8,0,11,4,12,2] [] [] t171596 = true := by
  decide +kernel
def t171595 : CertTree := (.advance 4 6 t193709)
theorem t171595_ok : checkTreeNode 12 85 13 [1,6,3,0,5,8,12,11,4,0,2] [] [] t171595 = true := by
  dsimp only [t171595, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t193709_ok]
  decide +kernel
def t171594 : CertTree := (.conflictDup 2 4 7 9)
theorem t171594_ok : checkTreeNode 12 85 13 [1,6,3,12,5,8,0,11,4,0,2] [] [] t171594 = true := by
  decide +kernel
def t171593 : CertTree := (.dual 48 [(2,p 0xb96a48b520b92730839478c41852082902),(1,p 0xb96a48b520990730739468a41842082102),(2,p 0xb96a48b520890730739468841842082102),(3,p 0x2e5a924473982908),(1,p 0x16a50739c2108)] [])
theorem t171593_ok : checkTreeNode 12 85 13 [1,6,3,0,5,8,0,11,4,0,2] [12] [] t171593 = true := by
  decide +kernel
def t171592 : CertTree := (.dual 2 [(1,p 0x2508122106)] [])
theorem t171592_ok : checkTreeNode 12 85 13 [1,6,3,0,5,8,11,0,4,12,2] [] [] t171592 = true := by
  decide +kernel
def t171591 : CertTree := (.advance 4 6 t193708)
theorem t171591_ok : checkTreeNode 12 85 13 [1,6,3,0,5,8,11,12,4,0,2] [] [] t171591 = true := by
  dsimp only [t171591, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t193708_ok]
  decide +kernel
def t171590 : CertTree := (.dual 48 [(2,p 0x5cb524b968389418420a),(1,p 0x2e5a925c941c420c),(2,p 0x2e5a925c841c420c),(3,p 0x172d4922420e),(1,p 0xb5284210)] [])
theorem t171590_ok : checkTreeNode 12 85 13 [1,6,3,12,5,8,11,0,4,0,2] [] [] t171590 = true := by
  decide +kernel
def t171589 : CertTree := (.dual 48 [(2,p 0xb96a4972d0712830841478c41852082902),(1,p 0x5cb524b92838841868a41842082102),(2,p 0x5cb524b90838841868841842082102),(3,p 0x2e5a9244841c2908),(1,p 0x16a5084202108)] [])
theorem t171589_ok : checkTreeNode 12 85 13 [1,6,3,0,5,8,11,0,4,0,2] [12] [] t171589 = true := by
  decide +kernel
def t171588 : CertTree := (.conflictDup 4 6 8 11)
theorem t171588_ok : checkTreeNode 12 85 13 [1,5,3,0,7,11,10,0,4,12,2] [] [] t171588 = true := by
  decide +kernel
def t171587 : CertTree := (.branch false t193705 [(3,t193706),(9,t193707)])
theorem t171587_ok : checkTreeNode 12 85 13 [1,5,3,0,7,11,10,12,4,0,2] [] [] t171587 = true := by
  dsimp only [t171587, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t193705_ok,t193706_ok,t193707_ok]
  decide +kernel
def t171586 : CertTree := (.conflictDup 0 4 5 7)
theorem t171586_ok : checkTreeNode 12 85 13 [1,5,3,12,7,11,10,0,4,0,2] [] [] t171586 = true := by
  decide +kernel
def t171585 : CertTree := (.dual 48 [(2,p 0xb96a4972d0712830841478c41852082902),(1,p 0x5cb524b92838841868a41842082102),(2,p 0x5cb524b90838841868841842082102),(3,p 0x2e5a9244841c2908),(1,p 0x16a5084202108)] [])
theorem t171585_ok : checkTreeNode 12 85 13 [1,5,3,0,7,11,10,0,4,0,2] [12] [] t171585 = true := by
  decide +kernel
def t171584 : CertTree := (.dual 2 [(1,p 0x2508122106)] [])
theorem t171584_ok : checkTreeNode 12 85 13 [1,5,3,0,7,10,11,0,4,12,2] [] [] t171584 = true := by
  decide +kernel
def t171583 : CertTree := (.branch false t193702 [(3,t193703),(9,t193704)])
theorem t171583_ok : checkTreeNode 12 85 13 [1,5,3,0,7,10,11,12,4,0,2] [] [] t171583 = true := by
  dsimp only [t171583, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t193702_ok,t193703_ok,t193704_ok]
  decide +kernel
def t171582 : CertTree := (.conflictDup 0 4 5 7)
theorem t171582_ok : checkTreeNode 12 85 13 [1,5,3,12,7,10,11,0,4,0,2] [] [] t171582 = true := by
  decide +kernel
def t171581 : CertTree := (.dual 48 [(2,p 0xb96a4972d0712830841478c41852082902),(1,p 0x5cb524b92838841868a41842082102),(2,p 0x5cb524b90838841868841842082102),(3,p 0x2e5a9244841c2908),(1,p 0x16a5084202108)] [])
theorem t171581_ok : checkTreeNode 12 85 13 [1,5,3,0,7,10,11,0,4,0,2] [12] [] t171581 = true := by
  decide +kernel
def t136872 : CertTree := (.conflictDup 5 7 9 11)
theorem t136872_ok : checkTreeNode 12 85 12 [1,6,3,0,0,5,8,0,4,11,2] [] [] t136872 = true := by
  decide +kernel
def t136871 : CertTree := (.dual 5 [(1,p 0x2e5a9229481e58841842082102)] [])
theorem t136871_ok : checkTreeNode 12 85 12 [1,6,3,0,0,5,8,11,4,0,2] [] [] t136871 = true := by
  decide +kernel
def t136870 : CertTree := (.branch false t171621 [(3,t171622),(7,t171623),(9,t171624)])
theorem t136870_ok : checkTreeNode 12 85 12 [1,6,3,0,11,5,8,0,4,0,2] [] [] t136870 = true := by
  dsimp only [t136870, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t171621_ok,t171622_ok,t171623_ok,t171624_ok]
  decide +kernel
def t136869 : CertTree := (.dual 8 [(1,p 0x2e5a924c941c420c3c62902946),(1,p 0x2e5a924c841c314a)] [])
theorem t136869_ok : checkTreeNode 12 85 12 [1,6,3,11,0,5,8,0,4,0,2] [] [] t136869 = true := by
  decide +kernel
def t136868 : CertTree := (.dual 48 [(2,p 0x172d492e5a0e25062278c41852082902),(1,p 0x172d492e4a0e21061e68a41842082102),(2,p 0x172d492e420e21061e68841842082102),(3,p 0xb96a49121071a2908),(1,p 0x5a942108162108)] [])
theorem t136868_ok : checkTreeNode 12 85 12 [1,6,3,0,0,5,8,0,4,0,2] [11] [] t136868 = true := by
  decide +kernel
def t136867 : CertTree := (.conflictDup 4 6 9 11)
theorem t136867_ok : checkTreeNode 12 85 12 [1,6,3,0,8,5,0,0,4,11,2] [] [] t136867 = true := by
  decide +kernel
def t136866 : CertTree := (.branch false t171617 [(3,t171618),(6,t171619),(9,t171620)])
theorem t136866_ok : checkTreeNode 12 85 12 [1,6,3,0,8,5,0,11,4,0,2] [] [] t136866 = true := by
  dsimp only [t136866, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t171617_ok,t171618_ok,t171619_ok,t171620_ok]
  decide +kernel
def t136865 : CertTree := (.branch false t171613 [(3,t171614),(7,t171615),(9,t171616)])
theorem t136865_ok : checkTreeNode 12 85 12 [1,6,3,0,8,5,11,0,4,0,2] [] [] t136865 = true := by
  dsimp only [t136865, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t171613_ok,t171614_ok,t171615_ok,t171616_ok]
  decide +kernel
def t136864 : CertTree := (.dual 48 [(2,p 0x172d492eb92730839439c8),(1,p 0xb96a4974c839839ca),(2,p 0xb96a49744839839ca),(3,p 0x5cb5248a239cc),(1,p 0x2d4a2239ce)] [])
theorem t136864_ok : checkTreeNode 12 85 12 [1,6,3,11,8,5,0,0,4,0,2] [] [] t136864 = true := by
  decide +kernel
def t136863 : CertTree := (.dual 48 [(2,p 0x172d492eb92730839478c41852082902),(1,p 0x172d492e990730739468a41842082102),(2,p 0x172d492e890730739468841842082102),(3,p 0xb96a4914473982908),(1,p 0x5a9444739c2108)] [])
theorem t136863_ok : checkTreeNode 12 85 12 [1,6,3,0,8,5,0,0,4,0,2] [11] [] t136863 = true := by
  decide +kernel
def t136862 : CertTree := (.conflictDup 4 7 7 10)
theorem t136862_ok : checkTreeNode 12 85 12 [1,0,3,0,5,9,7,11,4,6,2] [] [] t136862 = true := by
  decide +kernel
def t136861 : CertTree := (.conflictDup 3 5 5 7)
theorem t136861_ok : checkTreeNode 12 85 12 [1,0,3,11,5,9,7,0,4,6,2] [] [] t136861 = true := by
  decide +kernel
def t136860 : CertTree := (.conflictDup 0 2 8 11)
theorem t136860_ok : checkTreeNode 12 85 12 [1,11,3,0,5,9,7,0,4,6,2] [] [] t136860 = true := by
  decide +kernel
def t136859 : CertTree := (.dual 48 [(2,p 0x2e5a0e250610828f1883162882),(1,p 0x17250710830d1483122082),(2,p 0x17210710830d1083122082),(3,p 0x22420e14840e1882),(1,p 0x421010840a1082)] [])
theorem t136859_ok : checkTreeNode 12 85 12 [1,0,3,0,5,9,7,0,4,6,2] [11] [] t136859 = true := by
  decide +kernel
def t136858 : CertTree := (.branch false t171609 [(3,t171610),(7,t171611),(9,t171612)])
theorem t136858_ok : checkTreeNode 12 85 12 [1,7,3,0,5,9,6,0,4,0,2] [] [] t136858 = true := by
  dsimp only [t136858, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t171609_ok,t171610_ok,t171611_ok,t171612_ok]
  decide +kernel
def t136857 : CertTree := (.branch false t171605 [(3,t171606),(5,t171607),(7,t171608)])
theorem t136857_ok : checkTreeNode 12 85 12 [1,6,3,0,5,0,8,0,4,11,2] [] [] t136857 = true := by
  dsimp only [t136857, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t171605_ok,t171606_ok,t171607_ok,t171608_ok]
  decide +kernel
def t136856 : CertTree := (.branch false t171601 [(3,t171602),(5,t171603),(9,t171604)])
theorem t136856_ok : checkTreeNode 12 85 12 [1,6,3,0,5,0,8,11,4,0,2] [] [] t136856 = true := by
  dsimp only [t136856, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t171601_ok,t171602_ok,t171603_ok,t171604_ok]
  decide +kernel
def t136855 : CertTree := (.branch false t171597 [(3,t171598),(7,t171599),(9,t171600)])
theorem t136855_ok : checkTreeNode 12 85 12 [1,6,3,0,5,11,8,0,4,0,2] [] [] t136855 = true := by
  dsimp only [t136855, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t171597_ok,t171598_ok,t171599_ok,t171600_ok]
  decide +kernel
def t136854 : CertTree := (.dual 48 [(2,p 0x2e5a925cb41c99062873103186),(1,p 0x172d492e4a0e4473143188),(2,p 0x172d492e420e4473143188),(3,p 0xb96a49121071e318a),(1,p 0x16a508420318c)] [])
theorem t136854_ok : checkTreeNode 12 85 12 [1,6,3,11,5,0,8,0,4,0,2] [] [] t136854 = true := by
  decide +kernel
def t136853 : CertTree := (.dual 48 [(2,p 0x172d492e5a0e4c831478c41852082902),(1,p 0x172d492e4a0e44731468a41842082102),(2,p 0x172d492e420e44731468841842082102),(3,p 0x172d4922420e3c63142908),(1,p 0x2d4a1084063182108)] [])
theorem t136853_ok : checkTreeNode 12 85 12 [1,6,3,0,5,0,8,0,4,0,2] [11] [] t136853 = true := by
  decide +kernel
def t136852 : CertTree := (.conflictDup 4 6 9 11)
theorem t136852_ok : checkTreeNode 12 85 12 [1,6,3,0,5,8,0,0,4,11,2] [] [] t136852 = true := by
  decide +kernel
def t136851 : CertTree := (.branch false t171593 [(3,t171594),(6,t171595),(9,t171596)])
theorem t136851_ok : checkTreeNode 12 85 12 [1,6,3,0,5,8,0,11,4,0,2] [] [] t136851 = true := by
  dsimp only [t136851, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t171593_ok,t171594_ok,t171595_ok,t171596_ok]
  decide +kernel
def t136850 : CertTree := (.branch false t171589 [(3,t171590),(7,t171591),(9,t171592)])
theorem t136850_ok : checkTreeNode 12 85 12 [1,6,3,0,5,8,11,0,4,0,2] [] [] t136850 = true := by
  dsimp only [t136850, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t171589_ok,t171590_ok,t171591_ok,t171592_ok]
  decide +kernel
def t136849 : CertTree := (.dual 48 [(2,p 0x172d492eb92730839439c8),(1,p 0xb96a4974c839839ca),(2,p 0xb96a49744839839ca),(3,p 0x5cb5248a239cc),(1,p 0x2d4a2239ce)] [])
theorem t136849_ok : checkTreeNode 12 85 12 [1,6,3,11,5,8,0,0,4,0,2] [] [] t136849 = true := by
  decide +kernel
def t136848 : CertTree := (.dual 48 [(2,p 0x172d492eb92730839478c41852082902),(1,p 0x172d492e990730739468a41842082102),(2,p 0x172d492e890730739468841842082102),(3,p 0xb96a4914473982908),(1,p 0x5a9444739c2108)] [])
theorem t136848_ok : checkTreeNode 12 85 12 [1,6,3,0,5,8,0,0,4,0,2] [11] [] t136848 = true := by
  decide +kernel
def t136847 : CertTree := (.dual 10 [(1,p 0x264a0e3c731458a41842082102),(2,p 0x990838f18c5122106)] [])
theorem t136847_ok : checkTreeNode 12 85 12 [1,5,3,0,7,0,10,0,4,11,2] [] [] t136847 = true := by
  decide +kernel
def t136846 : CertTree := (.dual 10002 [(1667,p 0x5cb52452903c631458a41842082102),(1666,p 0xa528318c)] [])
theorem t136846_ok : checkTreeNode 12 85 12 [1,5,3,0,7,0,10,11,4,0,2] [] [] t136846 = true := by
  decide +kernel
def t136845 : CertTree := (.branch false t171585 [(3,t171586),(7,t171587),(9,t171588)])
theorem t136845_ok : checkTreeNode 12 85 12 [1,5,3,0,7,11,10,0,4,0,2] [] [] t136845 = true := by
  dsimp only [t136845, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t171585_ok,t171586_ok,t171587_ok,t171588_ok]
  decide +kernel
def t136844 : CertTree := (.dual 48 [(2,p 0x2e5a925cb41c99062873103186),(1,p 0x172d492e4a0e4473143188),(2,p 0x172d492e420e4473143188),(3,p 0xb96a49121071e318a),(1,p 0x16a508420318c)] [])
theorem t136844_ok : checkTreeNode 12 85 12 [1,5,3,11,7,0,10,0,4,0,2] [] [] t136844 = true := by
  decide +kernel
def t136843 : CertTree := (.dual 48 [(2,p 0x172d492e5a0e4c831478c41852082902),(1,p 0x172d492e4a0e44731468a41842082102),(2,p 0x172d492e420e44731468841842082102),(3,p 0x172d4922420e3c63142908),(1,p 0x2d4a1084063182108)] [])
theorem t136843_ok : checkTreeNode 12 85 12 [1,5,3,0,7,0,10,0,4,0,2] [11] [] t136843 = true := by
  decide +kernel
def t136842 : CertTree := (.conflictDup 4 6 8 11)
theorem t136842_ok : checkTreeNode 12 85 12 [1,5,3,0,7,10,0,0,4,11,2] [] [] t136842 = true := by
  decide +kernel
def t136841 : CertTree := (.dual 9998 [(833,p 0xb96a48b520990730739468a41852082902),(1250,p 0x2e5a921ce7122106)] [])
theorem t136841_ok : checkTreeNode 12 85 12 [1,5,3,0,7,10,0,11,4,0,2] [] [] t136841 = true := by
  decide +kernel
def t136840 : CertTree := (.branch false t171581 [(3,t171582),(7,t171583),(9,t171584)])
theorem t136840_ok : checkTreeNode 12 85 12 [1,5,3,0,7,10,11,0,4,0,2] [] [] t136840 = true := by
  dsimp only [t136840, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t171581_ok,t171582_ok,t171583_ok,t171584_ok]
  decide +kernel
def t136839 : CertTree := (.dual 48 [(2,p 0x172d492eb92730839439c8),(1,p 0xb96a4974c839839ca),(2,p 0xb96a49744839839ca),(3,p 0x5cb5248a239cc),(1,p 0x2d4a2239ce)] [])
theorem t136839_ok : checkTreeNode 12 85 12 [1,5,3,11,7,10,0,0,4,0,2] [] [] t136839 = true := by
  decide +kernel
def t136838 : CertTree := (.dual 48 [(2,p 0x172d492eb92730839478c41852082902),(1,p 0x172d492e990730739468a41842082102),(2,p 0x172d492e890730739468841842082102),(3,p 0xb96a4914473982908),(1,p 0x5a9444739c2108)] [])
theorem t136838_ok : checkTreeNode 12 85 12 [1,5,3,0,7,10,0,0,4,0,2] [11] [] t136838 = true := by
  decide +kernel
def t98240 : CertTree := (.branch false t136868 [(3,t136869),(4,t136870),(7,t136871),(9,t136872)])
theorem t98240_ok : checkTreeNode 12 85 11 [1,6,3,0,0,5,8,0,4,0,2] [] [] t98240 = true := by
  dsimp only [t98240, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t136868_ok,t136869_ok,t136870_ok,t136871_ok,t136872_ok]
  decide +kernel
def t98239 : CertTree := (.branch false t136863 [(3,t136864),(6,t136865),(7,t136866),(9,t136867)])
theorem t98239_ok : checkTreeNode 12 85 11 [1,6,3,0,8,5,0,0,4,0,2] [] [] t98239 = true := by
  dsimp only [t98239, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t136863_ok,t136864_ok,t136865_ok,t136866_ok,t136867_ok]
  decide +kernel
def t98238 : CertTree := (.branch false t136859 [(1,t136860),(3,t136861),(7,t136862)])
theorem t98238_ok : checkTreeNode 12 85 11 [1,0,3,0,5,9,7,0,4,6,2] [] [] t98238 = true := by
  dsimp only [t98238, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t136859_ok,t136860_ok,t136861_ok,t136862_ok]
  decide +kernel
def t98237 : CertTree := (.advance 0 3 t136858)
theorem t98237_ok : checkTreeNode 12 85 11 [1,7,3,0,5,9,6,0,4,0,2] [] [] t98237 = true := by
  dsimp only [t98237, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t136858_ok]
  decide +kernel
def t98236 : CertTree := (.branch false t136853 [(3,t136854),(5,t136855),(7,t136856),(9,t136857)])
theorem t98236_ok : checkTreeNode 12 85 11 [1,6,3,0,5,0,8,0,4,0,2] [] [] t98236 = true := by
  dsimp only [t98236, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t136853_ok,t136854_ok,t136855_ok,t136856_ok,t136857_ok]
  decide +kernel
def t98235 : CertTree := (.branch false t136848 [(3,t136849),(6,t136850),(7,t136851),(9,t136852)])
theorem t98235_ok : checkTreeNode 12 85 11 [1,6,3,0,5,8,0,0,4,0,2] [] [] t98235 = true := by
  dsimp only [t98235, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t136848_ok,t136849_ok,t136850_ok,t136851_ok,t136852_ok]
  decide +kernel
def t98234 : CertTree := (.dual 1 [(1,p 0x113c63182108)] [])
theorem t98234_ok : checkTreeNode 12 85 11 [1,5,3,0,7,0,0,0,4,10,2] [] [] t98234 = true := by
  decide +kernel
def t98233 : CertTree := (.dual 10002 [(1667,p 0x172d4916a4133c731458a41842082102),(1666,p 0x1e318c)] [])
theorem t98233_ok : checkTreeNode 12 85 11 [1,5,3,0,7,0,0,10,4,0,2] [] [] t98233 = true := by
  decide +kernel
def t98232 : CertTree := (.branch false t136843 [(3,t136844),(5,t136845),(7,t136846),(9,t136847)])
theorem t98232_ok : checkTreeNode 12 85 11 [1,5,3,0,7,0,10,0,4,0,2] [] [] t98232 = true := by
  dsimp only [t98232, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t136843_ok,t136844_ok,t136845_ok,t136846_ok,t136847_ok]
  decide +kernel
def t98231 : CertTree := (.branch false t136838 [(3,t136839),(6,t136840),(7,t136841),(9,t136842)])
theorem t98231_ok : checkTreeNode 12 85 11 [1,5,3,0,7,10,0,0,4,0,2] [] [] t98231 = true := by
  dsimp only [t98231, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t136838_ok,t136839_ok,t136840_ok,t136841_ok,t136842_ok]
  decide +kernel
def t98230 : CertTree := (.dual 48 [(2,p 0x5cb524bae99062873103186),(1,p 0x2e5a925d34473143188),(2,p 0x2e5a925d14473143188),(3,p 0x172d492289e318a),(1,p 0xb52889e318c)] [])
theorem t98230_ok : checkTreeNode 12 85 11 [1,5,3,10,7,0,0,0,4,0,2] [] [] t98230 = true := by
  decide +kernel
def t98229 : CertTree := (.dual 48 [(2,p 0x2e5a925d74c831478c41852082902),(1,p 0x2e5a925d344731468a41842082102),(2,p 0x2e5a925d144731468841842082102),(3,p 0x2e5a924513c63142908),(1,p 0x16a5113c63182108)] [])
theorem t98229_ok : checkTreeNode 12 85 11 [1,5,3,0,7,0,0,0,4,0,2] [10] [] t98229 = true := by
  decide +kernel
def t60414 : CertTree := (.advance 0 3 t98240)
theorem t60414_ok : checkTreeNode 12 85 10 [1,6,3,0,0,5,8,0,4,0,2] [] [] t60414 = true := by
  dsimp only [t60414, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t98240_ok]
  decide +kernel
def t60413 : CertTree := (.advance 0 3 t98239)
theorem t60413_ok : checkTreeNode 12 85 10 [1,6,3,0,8,5,0,0,4,0,2] [] [] t60413 = true := by
  dsimp only [t60413, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t98239_ok]
  decide +kernel
def t60412 : CertTree := (.dual 48 [(2,p 0x990628f1883162882),(1,p 0x88e628d1483122082),(2,p 0x88e628d1083122082),(3,p 0x1e318a14840e1882),(1,p 0x318c10840a1082)] [])
theorem t60412_ok : checkTreeNode 12 85 10 [1,0,3,0,5,0,7,9,4,6,2] [] [] t60412 = true := by
  decide +kernel
def t60411 : CertTree := (.advance 8 10 t98238)
theorem t60411_ok : checkTreeNode 12 85 10 [1,0,3,0,5,9,7,0,4,6,2] [] [] t60411 = true := by
  dsimp only [t60411, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t98238_ok]
  decide +kernel
def t60410 : CertTree := (.conflictDup 2 4 8 11)
theorem t60410_ok : checkTreeNode 12 85 10 [1,0,3,9,5,0,7,0,4,6,2] [] [] t60410 = true := by
  decide +kernel
def t60409 : CertTree := (.conflictDup 1 3 8 11)
theorem t60409_ok : checkTreeNode 12 85 10 [1,9,3,0,5,0,7,0,4,6,2] [] [] t60409 = true := by
  decide +kernel
def t60408 : CertTree := (.dual 48 [(2,p 0x5cb41c990628f1883162882),(1,p 0x5c941c88e628d1483122082),(2,p 0x5c841c88e628d1083122082),(3,p 0x1121071e318a14840e1882),(1,p 0x8420318c10840a1082)] [])
theorem t60408_ok : checkTreeNode 12 85 10 [1,0,3,0,5,0,7,0,4,6,2] [9] [] t60408 = true := by
  decide +kernel
def t60407 : CertTree := (.conflictDup 0 3 9 11)
theorem t60407_ok : checkTreeNode 12 85 10 [1,7,3,0,5,0,6,0,4,9,2] [] [] t60407 = true := by
  decide +kernel
def t60406 : CertTree := (.dual 10000 [(357,p 0xb96a48b5205a8e4c931468a41852082902),(714,p 0xb96a48b5205a8e4c831468a41852082902),(358,p 0x2e5a923c63142108)] [])
theorem t60406_ok : checkTreeNode 12 85 10 [1,7,3,0,5,0,6,9,4,0,2] [] [] t60406 = true := by
  decide +kernel
def t60405 : CertTree := (.advance 1 3 t98237)
theorem t60405_ok : checkTreeNode 12 85 10 [1,7,3,0,5,9,6,0,4,0,2] [] [] t60405 = true := by
  dsimp only [t60405, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t98237_ok]
  decide +kernel
def t60404 : CertTree := (.dual 48 [(2,p 0x2e5a925cb41c99062873103186),(1,p 0x172d492e4a0e4473143188),(2,p 0x172d492e420e4473143188),(3,p 0xb96a49121071e318a),(1,p 0x16a508420318c)] [])
theorem t60404_ok : checkTreeNode 12 85 10 [1,7,3,9,5,0,6,0,4,0,2] [] [] t60404 = true := by
  decide +kernel
def t60403 : CertTree := (.dual 48 [(2,p 0x172d492e5a0e4c831478c41852082902),(1,p 0x172d492e4a0e44731468a41842082102),(2,p 0x172d492e420e44731468841842082102),(3,p 0x172d4922420e3c63142908),(1,p 0x2d4a1084063182108)] [])
theorem t60403_ok : checkTreeNode 12 85 10 [1,7,3,0,5,0,6,0,4,0,2] [9] [] t60403 = true := by
  decide +kernel
def t60402 : CertTree := (.advance 0 3 t98236)
theorem t60402_ok : checkTreeNode 12 85 10 [1,6,3,0,5,0,8,0,4,0,2] [] [] t60402 = true := by
  dsimp only [t60402, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t98236_ok]
  decide +kernel
def t60401 : CertTree := (.advance 0 3 t98235)
theorem t60401_ok : checkTreeNode 12 85 10 [1,6,3,0,5,8,0,0,4,0,2] [] [] t60401 = true := by
  dsimp only [t60401, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t98235_ok]
  decide +kernel
def t60400 : CertTree := (.branch false t98229 [(3,t98230),(5,t98231),(6,t98232),(7,t98233),(9,t98234)])
theorem t60400_ok : checkTreeNode 12 85 10 [1,5,3,0,7,0,0,0,4,0,2] [] [] t60400 = true := by
  dsimp only [t60400, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t98229_ok,t98230_ok,t98231_ok,t98232_ok,t98233_ok,t98234_ok]
  decide +kernel
def t32051 : CertTree := (.conflictDup 0 3 9 11)
theorem t32051_ok : checkTreeNode 12 85 9 [1,6,3,0,0,5,0,0,4,8,2] [] [] t32051 = true := by
  decide +kernel
def t32050 : CertTree := (.dual 16 [(1,p 0x172d4916a41324e61e68a41842082102),(1,p 0x172d4916a41320e61e68a41842082102),(1,p 0x2e5a924473986922106),(2,p 0x294a)] [])
theorem t32050_ok : checkTreeNode 12 85 9 [1,6,3,0,0,5,0,8,4,0,2] [] [] t32050 = true := by
  decide +kernel
def t32049 : CertTree := (.advance 1 3 t60414)
theorem t32049_ok : checkTreeNode 12 85 9 [1,6,3,0,0,5,8,0,4,0,2] [] [] t32049 = true := by
  dsimp only [t32049, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t60414_ok]
  decide +kernel
def t32048 : CertTree := (.advance 1 3 t60413)
theorem t32048_ok : checkTreeNode 12 85 9 [1,6,3,0,8,5,0,0,4,0,2] [] [] t32048 = true := by
  dsimp only [t32048, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t60413_ok]
  decide +kernel
def t32047 : CertTree := (.dual 10000 [(714,p 0x172d492e992730f18a40a51852882942),(1429,p 0x2e5a924d11ce61a2948)] [])
theorem t32047_ok : checkTreeNode 12 85 9 [1,6,3,8,0,5,0,0,4,0,2] [] [] t32047 = true := by
  decide +kernel
def t32046 : CertTree := (.dual 48 [(2,p 0x2e5a925d724e62278c41852082902),(1,p 0x2e5a925d320e61e68a41842082102),(2,p 0x2e5a925d120e61e68841842082102),(3,p 0x2e5a924511ce61a2908),(1,p 0x16a5111ce7162108)] [])
theorem t32046_ok : checkTreeNode 12 85 9 [1,6,3,0,0,5,0,0,4,0,2] [8] [] t32046 = true := by
  decide +kernel
def t32045 : CertTree := (.branch false t60408 [(1,t60409),(3,t60410),(5,t60411),(7,t60412)])
theorem t32045_ok : checkTreeNode 12 85 9 [1,0,3,0,5,0,7,0,4,6,2] [] [] t32045 = true := by
  dsimp only [t32045, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t60408_ok,t60409_ok,t60410_ok,t60411_ok,t60412_ok]
  decide +kernel
def t32044 : CertTree := (.dual 48 [(2,p 0x990628f1883162882),(1,p 0x88e628d1483122082),(2,p 0x88e628d1083122082),(3,p 0x1e318a14840e1882),(1,p 0x318c10840a1082)] [])
theorem t32044_ok : checkTreeNode 12 85 9 [1,0,3,0,5,0,6,8,4,7,2] [] [] t32044 = true := by
  decide +kernel
def t32043 : CertTree := (.conflictDup 4 6 8 11)
theorem t32043_ok : checkTreeNode 12 85 9 [1,0,3,0,5,8,6,0,4,7,2] [] [] t32043 = true := by
  decide +kernel
def t32042 : CertTree := (.conflictDup 3 5 8 11)
theorem t32042_ok : checkTreeNode 12 85 9 [1,0,3,8,5,0,6,0,4,7,2] [] [] t32042 = true := by
  decide +kernel
def t32041 : CertTree := (.conflictDup 0 2 9 11)
theorem t32041_ok : checkTreeNode 12 85 9 [1,8,3,0,5,0,6,0,4,7,2] [] [] t32041 = true := by
  decide +kernel
def t32040 : CertTree := (.dual 48 [(2,p 0x5cb41c990628f1883162882),(1,p 0x5c941c88e628d1483122082),(2,p 0x5c841c88e628d1083122082),(3,p 0x1121071e318a14840e1882),(1,p 0x8420318c10840a1082)] [])
theorem t32040_ok : checkTreeNode 12 85 9 [1,0,3,0,5,0,6,0,4,7,2] [8] [] t32040 = true := by
  decide +kernel
def t32039 : CertTree := (.branch false t60403 [(3,t60404),(5,t60405),(7,t60406),(9,t60407)])
theorem t32039_ok : checkTreeNode 12 85 9 [1,7,3,0,5,0,6,0,4,0,2] [] [] t32039 = true := by
  dsimp only [t32039, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t60403_ok,t60404_ok,t60405_ok,t60406_ok,t60407_ok]
  decide +kernel
def t32038 : CertTree := (.conflictDup 0 3 9 11)
theorem t32038_ok : checkTreeNode 12 85 9 [1,6,3,0,5,0,0,0,4,8,2] [] [] t32038 = true := by
  decide +kernel
def t32037 : CertTree := (.dual 9 [(1,p 0x172d4916a41344731468a41852082902),(3,p 0x294a1e318c)] [])
theorem t32037_ok : checkTreeNode 12 85 9 [1,6,3,0,5,0,0,8,4,0,2] [] [] t32037 = true := by
  decide +kernel
def t32036 : CertTree := (.advance 1 3 t60402)
theorem t32036_ok : checkTreeNode 12 85 9 [1,6,3,0,5,0,8,0,4,0,2] [] [] t32036 = true := by
  dsimp only [t32036, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t60402_ok]
  decide +kernel
def t32035 : CertTree := (.advance 1 3 t60401)
theorem t32035_ok : checkTreeNode 12 85 9 [1,6,3,0,5,8,0,0,4,0,2] [] [] t32035 = true := by
  dsimp only [t32035, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t60401_ok]
  decide +kernel
def t32034 : CertTree := (.dual 48 [(2,p 0x5cb524bae99062873103186),(1,p 0x2e5a925d34473143188),(2,p 0x2e5a925d14473143188),(3,p 0x172d492289e318a),(1,p 0xb52889e318c)] [])
theorem t32034_ok : checkTreeNode 12 85 9 [1,6,3,8,5,0,0,0,4,0,2] [] [] t32034 = true := by
  decide +kernel
def t32033 : CertTree := (.dual 48 [(2,p 0x2e5a925d74c831478c41852082902),(1,p 0x2e5a925d344731468a41842082102),(2,p 0x2e5a925d144731468841842082102),(3,p 0x2e5a924513c63142908),(1,p 0x16a5113c63182108)] [])
theorem t32033_ok : checkTreeNode 12 85 9 [1,6,3,0,5,0,0,0,4,0,2] [8] [] t32033 = true := by
  decide +kernel
def t32032 : CertTree := (.advance 0 3 t60400)
theorem t32032_ok : checkTreeNode 12 85 9 [1,5,3,0,7,0,0,0,4,0,2] [] [] t32032 = true := by
  dsimp only [t32032, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t60400_ok]
  decide +kernel
def t16080 : CertTree := (.dual 10000 [(556,p 0x2641cc3cd1483122082),(555,p 0x2641cc3cd14830e1882),(1111,p 0x2239cc34b10830e1882)] [])
theorem t16080_ok : checkTreeNode 12 85 8 [1,0,3,0,0,5,0,7,4,6,2] [] [] t16080 = true := by
  decide +kernel
def t16079 : CertTree := (.conflictDup 5 7 8 11)
theorem t16079_ok : checkTreeNode 12 85 8 [1,0,3,0,0,5,7,0,4,6,2] [] [] t16079 = true := by
  decide +kernel
def t16078 : CertTree := (.conflictDup 4 6 8 11)
theorem t16078_ok : checkTreeNode 12 85 8 [1,0,3,0,7,5,0,0,4,6,2] [] [] t16078 = true := by
  decide +kernel
def t16077 : CertTree := (.conflictDup 2 4 8 10)
theorem t16077_ok : checkTreeNode 12 85 8 [1,0,3,7,0,5,0,0,4,6,2] [] [] t16077 = true := by
  decide +kernel
def t16076 : CertTree := (.conflictDup 0 2 9 11)
theorem t16076_ok : checkTreeNode 12 85 8 [1,7,3,0,0,5,0,0,4,6,2] [] [] t16076 = true := by
  decide +kernel
def t16075 : CertTree := (.dual 48 [(2,p 0xbae49cc44f1883162882),(1,p 0xba641cc3cd1483122082),(2,p 0xba241cc3cd1083122082),(3,p 0x2288e730d14840e1882),(1,p 0x88e738b10840a1082)] [])
theorem t16075_ok : checkTreeNode 12 85 8 [1,0,3,0,0,5,0,0,4,6,2] [7] [] t16075 = true := by
  decide +kernel
def t16074 : CertTree := (.conflictDup 5 7 8 10)
theorem t16074_ok : checkTreeNode 12 85 8 [1,0,3,0,0,5,6,0,4,7,2] [] [] t16074 = true := by
  decide +kernel
def t16073 : CertTree := (.conflictDup 5 7 7 9)
theorem t16073_ok : checkTreeNode 12 85 8 [1,0,3,0,0,5,6,7,4,0,2] [] [] t16073 = true := by
  decide +kernel
def t16072 : CertTree := (.dual 50 [(1,p 0x172d492e5a0e2d0612828f1c831a3082),(1,p 0x172d492e5a0e250612828f1c83162882),(8,p 0x5cb524990838b10830e1882)] [])
theorem t16072_ok : checkTreeNode 12 85 8 [1,0,3,0,7,5,6,0,4,0,2] [] [] t16072 = true := by
  decide +kernel
def t16071 : CertTree := (.dual 10001 [(1154,p 0x172d492e4a0e25061e394818a3122082),(769,p 0x5cb524421014a50e1882)] [])
theorem t16071_ok : checkTreeNode 12 85 8 [1,0,3,7,0,5,6,0,4,0,2] [] [] t16071 = true := by
  decide +kernel
def t16070 : CertTree := (.conflictDup 0 3 5 7)
theorem t16070_ok : checkTreeNode 12 85 8 [1,7,3,0,0,5,6,0,4,0,2] [] [] t16070 = true := by
  decide +kernel
def t16069 : CertTree := (.dual 48 [(2,p 0x2e5a925cb41c4a0c44f1883162882),(1,p 0x2e5a925c941c420c3cd1483122082),(2,p 0x2e5a925c841c420c3cd1083122082),(3,p 0x5cb524890838d14840e1882),(1,p 0x2d4a10840b10840a1082)] [])
theorem t16069_ok : checkTreeNode 12 85 8 [1,0,3,0,0,5,6,0,4,0,2] [7] [] t16069 = true := by
  decide +kernel
def t16068 : CertTree := (.conflictDup 4 6 8 10)
theorem t16068_ok : checkTreeNode 12 85 8 [1,0,3,0,6,5,0,0,4,7,2] [] [] t16068 = true := by
  decide +kernel
def t16067 : CertTree := (.conflictDup 4 6 7 9)
theorem t16067_ok : checkTreeNode 12 85 8 [1,0,3,0,6,5,0,7,4,0,2] [] [] t16067 = true := by
  decide +kernel
def t16066 : CertTree := (.dual 50 [(1,p 0x172d492e5a0e2d0612828f1c831a3082),(1,p 0x172d492e5a0e250612828f1c83162882),(8,p 0x5cb524990838b10830e1882)] [])
theorem t16066_ok : checkTreeNode 12 85 8 [1,0,3,0,6,5,7,0,4,0,2] [] [] t16066 = true := by
  decide +kernel
def t16065 : CertTree := (.dual 48 [(2,p 0xb96a4975c939841ca1ce4162882),(1,p 0x5cb524ba641cc1ce5122082),(2,p 0x5cb524ba241cc1ce5122082),(3,p 0x2e5a924511ce60e1882),(1,p 0x16a5111ce70a1082)] [])
theorem t16065_ok : checkTreeNode 12 85 8 [1,0,3,7,6,5,0,0,4,0,2] [] [] t16065 = true := by
  decide +kernel
def t16064 : CertTree := (.conflictDup 0 3 4 6)
theorem t16064_ok : checkTreeNode 12 85 8 [1,7,3,0,6,5,0,0,4,0,2] [] [] t16064 = true := by
  decide +kernel
def t16063 : CertTree := (.dual 48 [(2,p 0x2e5a925d724e610728f1883162882),(1,p 0x2e5a925d320e60e728d1483122082),(2,p 0x2e5a925d120e60e728d1083122082),(3,p 0x5cb5248a239cc14840e1882),(1,p 0x2d4a2239ce10840a1082)] [])
theorem t16063_ok : checkTreeNode 12 85 8 [1,0,3,0,6,5,0,0,4,0,2] [7] [] t16063 = true := by
  decide +kernel
def t16062 : CertTree := (.branch false t32046 [(3,t32047),(4,t32048),(6,t32049),(7,t32050),(9,t32051)])
theorem t16062_ok : checkTreeNode 12 85 8 [1,6,3,0,0,5,0,0,4,0,2] [] [] t16062 = true := by
  dsimp only [t16062, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t32046_ok,t32047_ok,t32048_ok,t32049_ok,t32050_ok,t32051_ok]
  decide +kernel
def t16061 : CertTree := (.dual 10000 [(833,p 0x2688e628d14830e1882),(1250,p 0x2278c628b14830e1882),(417,p 0x89e318a14840e1882)] [])
theorem t16061_ok : checkTreeNode 12 85 8 [1,0,3,0,5,0,0,7,4,6,2] [] [] t16061 = true := by
  decide +kernel
def t16060 : CertTree := (.advance 9 11 t32045)
theorem t16060_ok : checkTreeNode 12 85 8 [1,0,3,0,5,0,7,0,4,6,2] [] [] t16060 = true := by
  dsimp only [t16060, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t32045_ok]
  decide +kernel
def t16059 : CertTree := (.conflictDup 4 6 8 11)
theorem t16059_ok : checkTreeNode 12 85 8 [1,0,3,0,5,7,0,0,4,6,2] [] [] t16059 = true := by
  decide +kernel
def t16058 : CertTree := (.conflictDup 3 5 8 11)
theorem t16058_ok : checkTreeNode 12 85 8 [1,0,3,7,5,0,0,0,4,6,2] [] [] t16058 = true := by
  decide +kernel
def t16057 : CertTree := (.conflictDup 0 2 9 11)
theorem t16057_ok : checkTreeNode 12 85 8 [1,7,3,0,5,0,0,0,4,6,2] [] [] t16057 = true := by
  decide +kernel
def t16056 : CertTree := (.dual 48 [(2,p 0xbae990628f1883162882),(1,p 0xba688e628d1483122082),(2,p 0xba288e628d1083122082),(3,p 0x2289e318a14840e1882),(1,p 0x89e318c10840a1082)] [])
theorem t16056_ok : checkTreeNode 12 85 8 [1,0,3,0,5,0,0,0,4,6,2] [7] [] t16056 = true := by
  decide +kernel
def t16055 : CertTree := (.dual 10000 [(833,p 0x2688e628d14830e1882),(1250,p 0x2278c628b14830e1882),(417,p 0x89e318a14840e1882)] [])
theorem t16055_ok : checkTreeNode 12 85 8 [1,0,3,0,5,0,0,6,4,7,2] [] [] t16055 = true := by
  decide +kernel
def t16054 : CertTree := (.dual 10001 [(577,p 0x172d4916a40b51c990628f1883162882),(240,p 0x172d4916a40b51c990628b1483162882),(193,p 0x172d4916a40b51c990628b14830e1882),(240,p 0x172d4916a40b51c88e628b14830e1882)] [])
theorem t16054_ok : checkTreeNode 12 85 8 [1,0,3,0,5,0,7,6,4,0,2] [] [] t16054 = true := by
  decide +kernel
def t16053 : CertTree := (.dual 10001 [(789,p 0x172d4916a41524e612728d1883162882),(395,p 0xb96a48b52098e730b14830e1882),(527,p 0x5cb52439ce10840e1882)] [])
theorem t16053_ok : checkTreeNode 12 85 8 [1,0,3,0,5,7,0,6,4,0,2] [] [] t16053 = true := by
  decide +kernel
def t16052 : CertTree := (.conflictDup 2 4 7 9)
theorem t16052_ok : checkTreeNode 12 85 8 [1,0,3,7,5,0,0,6,4,0,2] [] [] t16052 = true := by
  decide +kernel
def t16051 : CertTree := (.conflictDup 1 3 7 9)
theorem t16051_ok : checkTreeNode 12 85 8 [1,7,3,0,5,0,0,6,4,0,2] [] [] t16051 = true := by
  decide +kernel
def t16050 : CertTree := (.dual 48 [(2,p 0x2e5a922d482e990628f1883162882),(1,p 0x2e5a922d482688e628d1483122082),(2,p 0x2e5a922d482288e628d1083122082),(3,p 0x5cb52489e318a14840e1882),(1,p 0x2d4a1e318c10840a1082)] [])
theorem t16050_ok : checkTreeNode 12 85 8 [1,0,3,0,5,0,0,6,4,0,2] [7] [] t16050 = true := by
  decide +kernel
def t16049 : CertTree := (.branch false t32040 [(1,t32041),(3,t32042),(5,t32043),(7,t32044)])
theorem t16049_ok : checkTreeNode 12 85 8 [1,0,3,0,5,0,6,0,4,7,2] [] [] t16049 = true := by
  dsimp only [t16049, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t32040_ok,t32041_ok,t32042_ok,t32043_ok,t32044_ok]
  decide +kernel
def t16048 : CertTree := (.dual 10001 [(577,p 0x172d4916a40b51c990628f1883162882),(240,p 0x172d4916a40b51c990628b1483162882),(193,p 0x172d4916a40b51c990628b14830e1882),(240,p 0x172d4916a40b51c88e628b14830e1882)] [])
theorem t16048_ok : checkTreeNode 12 85 8 [1,0,3,0,5,0,6,7,4,0,2] [] [] t16048 = true := by
  decide +kernel
def t16047 : CertTree := (.dual 50 [(1,p 0x172d492e5a0e2d0612828f1c831a3082),(1,p 0x172d492e5a0e250612828f1c83162882),(8,p 0x5cb524990838b10830e1882)] [])
theorem t16047_ok : checkTreeNode 12 85 8 [1,0,3,0,5,7,6,0,4,0,2] [] [] t16047 = true := by
  decide +kernel
def t16046 : CertTree := (.dual 10003 [(93,p 0x172d492e5a0e4c9314398818c3162882),(561,p 0x172d492e5a0e4c8314398818c3162882),(94,p 0xb96a4972d0726418a1cc4162882),(327,p 0x172d4912840f1cc50e1882),(514,p 0x172d4912840d18c50e1882),(93,p 0xb96a48d18c50a1082),(94,p 0x1729490a1082),(280,p 0x1084)] [])
theorem t16046_ok : checkTreeNode 12 85 8 [1,0,3,7,5,0,6,0,4,0,2] [] [] t16046 = true := by
  decide +kernel
def t16045 : CertTree := (.advance 0 2 t32039)
theorem t16045_ok : checkTreeNode 12 85 8 [1,7,3,0,5,0,6,0,4,0,2] [] [] t16045 = true := by
  dsimp only [t16045, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t32039_ok]
  decide +kernel
def t16044 : CertTree := (.dual 48 [(2,p 0x2e5a925cb41c990628f1883162882),(1,p 0x2e5a925c941c88e628d1483122082),(2,p 0x2e5a925c841c88e628d1083122082),(3,p 0xb96a49121071e318a14840e1882),(1,p 0x16a508420318c10840a1082)] [])
theorem t16044_ok : checkTreeNode 12 85 8 [1,0,3,0,5,0,6,0,4,0,2] [7] [] t16044 = true := by
  decide +kernel
def t16043 : CertTree := (.conflictDup 4 6 8 10)
theorem t16043_ok : checkTreeNode 12 85 8 [1,0,3,0,5,6,0,0,4,7,2] [] [] t16043 = true := by
  decide +kernel
def t16042 : CertTree := (.conflictDup 4 6 7 9)
theorem t16042_ok : checkTreeNode 12 85 8 [1,0,3,0,5,6,0,7,4,0,2] [] [] t16042 = true := by
  decide +kernel
def t16041 : CertTree := (.dual 10004 [(192,p 0x172d492e5a0e2d0616828f1c831a3082),(193,p 0x172d492e5a0e250612828f1c831a3082),(1538,p 0x5cb524990838b10830e1882)] [])
theorem t16041_ok : checkTreeNode 12 85 8 [1,0,3,0,5,6,7,0,4,0,2] [] [] t16041 = true := by
  decide +kernel
def t16040 : CertTree := (.dual 48 [(2,p 0xb96a4975c939841ca1ce4162882),(1,p 0x5cb524ba641cc1ce5122082),(2,p 0x5cb524ba241cc1ce5122082),(3,p 0x2e5a924511ce60e1882),(1,p 0x16a5111ce70a1082)] [])
theorem t16040_ok : checkTreeNode 12 85 8 [1,0,3,7,5,6,0,0,4,0,2] [] [] t16040 = true := by
  decide +kernel
def t16039 : CertTree := (.conflictDup 0 3 4 6)
theorem t16039_ok : checkTreeNode 12 85 8 [1,7,3,0,5,6,0,0,4,0,2] [] [] t16039 = true := by
  decide +kernel
def t16038 : CertTree := (.dual 48 [(2,p 0x2e5a925d724e610728f1883162882),(1,p 0x2e5a925d320e60e728d1483122082),(2,p 0x2e5a925d120e60e728d1083122082),(3,p 0x5cb5248a239cc14840e1882),(1,p 0x2d4a2239ce10840a1082)] [])
theorem t16038_ok : checkTreeNode 12 85 8 [1,0,3,0,5,6,0,0,4,0,2] [7] [] t16038 = true := by
  decide +kernel
def t16037 : CertTree := (.branch false t32033 [(3,t32034),(5,t32035),(6,t32036),(7,t32037),(9,t32038)])
theorem t16037_ok : checkTreeNode 12 85 8 [1,6,3,0,5,0,0,0,4,0,2] [] [] t16037 = true := by
  dsimp only [t16037, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t32033_ok,t32034_ok,t32035_ok,t32036_ok,t32037_ok,t32038_ok]
  decide +kernel
def t16036 : CertTree := (.conflictDup 0 3 9 11)
theorem t16036_ok : checkTreeNode 12 85 8 [1,5,3,0,0,0,0,0,4,7,2] [] [] t16036 = true := by
  decide +kernel
def t16035 : CertTree := (.dual 2 [(1,p 0x2d4a1e6962108),(1,p 0x1e6962108)] [])
theorem t16035_ok : checkTreeNode 12 85 8 [1,5,3,0,0,0,0,7,4,0,2] [] [] t16035 = true := by
  decide +kernel
def t16034 : CertTree := (.dual 10001 [(1667,p 0x2e5a924c941c79a58841842082102),(833,p 0xb96a49325071e6922106),(2500,p 0x1a294a),(833,p 0x294a)] [])
theorem t16034_ok : checkTreeNode 12 85 8 [1,5,3,0,0,0,7,0,4,0,2] [] [] t16034 = true := by
  decide +kernel
def t16033 : CertTree := (.dual 10001 [(1667,p 0x2e5a924d11ce61a58841842082102),(833,p 0xb96a4933c73986922106),(3333,p 0x44739c294a)] [])
theorem t16033_ok : checkTreeNode 12 85 8 [1,5,3,0,0,7,0,0,4,0,2] [] [] t16033 = true := by
  decide +kernel
def t16032 : CertTree := (.advance 1 3 t32032)
theorem t16032_ok : checkTreeNode 12 85 8 [1,5,3,0,7,0,0,0,4,0,2] [] [] t16032 = true := by
  dsimp only [t16032, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t32032_ok]
  decide +kernel
def t16031 : CertTree := (.dual 10000 [(111,p 0x2e5a925d34cf1ca40c51862883142),(1111,p 0xb96a4974d13c62902946),(667,p 0x5cb5248a279a2948)] [])
theorem t16031_ok : checkTreeNode 12 85 8 [1,5,3,7,0,0,0,0,4,0,2] [] [] t16031 = true := by
  decide +kernel
def t16030 : CertTree := (.dual 48 [(2,p 0x5cb524bae9a278c41852082902),(1,p 0x5cb524ba689e68a41842082102),(2,p 0x5cb524ba289e68841842082102),(3,p 0x5cb5248a279a2908),(1,p 0xb52889e6962108)] [])
theorem t16030_ok : checkTreeNode 12 85 8 [1,5,3,0,0,0,0,0,4,0,2] [7] [] t16030 = true := by
  decide +kernel
def t7418 : CertTree := (.branch false t16075 [(1,t16076),(3,t16077),(4,t16078),(6,t16079),(7,t16080)])
theorem t7418_ok : checkTreeNode 12 85 7 [1,0,3,0,0,5,0,0,4,6,2] [] [] t7418 = true := by
  dsimp only [t7418, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t16075_ok,t16076_ok,t16077_ok,t16078_ok,t16079_ok,t16080_ok]
  decide +kernel
def t7417 : CertTree := (.dual 5001 [(682,p 0x2e5a922d482649cc3cd1483122082),(227,p 0x172d490e738d10840e1882)] [])
theorem t7417_ok : checkTreeNode 12 85 7 [1,0,3,0,0,5,0,6,4,0,2] [] [] t7417 = true := by
  decide +kernel
def t7416 : CertTree := (.branch false t16069 [(1,t16070),(3,t16071),(4,t16072),(7,t16073),(9,t16074)])
theorem t7416_ok : checkTreeNode 12 85 7 [1,0,3,0,0,5,6,0,4,0,2] [] [] t7416 = true := by
  dsimp only [t7416, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t16069_ok,t16070_ok,t16071_ok,t16072_ok,t16073_ok,t16074_ok]
  decide +kernel
def t7415 : CertTree := (.branch false t16063 [(1,t16064),(3,t16065),(6,t16066),(7,t16067),(9,t16068)])
theorem t7415_ok : checkTreeNode 12 85 7 [1,0,3,0,6,5,0,0,4,0,2] [] [] t7415 = true := by
  dsimp only [t7415, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t16063_ok,t16064_ok,t16065_ok,t16066_ok,t16067_ok,t16068_ok]
  decide +kernel
def t7414 : CertTree := (.dual 10002 [(682,p 0x2e5a925d324e61e314818a3122082),(682,p 0x2e5a9255320e61e314818a3122082),(454,p 0x5cb52489e39cc14a50e1882),(227,p 0xb52839ce)] [])
theorem t7414_ok : checkTreeNode 12 85 7 [1,0,3,6,0,5,0,0,4,0,2] [] [] t7414 = true := by
  decide +kernel
def t7413 : CertTree := (.advance 0 2 t16062)
theorem t7413_ok : checkTreeNode 12 85 7 [1,6,3,0,0,5,0,0,4,0,2] [] [] t7413 = true := by
  dsimp only [t7413, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t16062_ok]
  decide +kernel
def t7412 : CertTree := (.dual 48 [(2,p 0x5cb524bae49cc44f1883162882),(1,p 0x5cb524ba641cc3cd1483122082),(2,p 0x5cb524ba241cc3cd1083122082),(3,p 0x172d492288e730d14840e1882),(1,p 0xb52888e738b10840a1082)] [])
theorem t7412_ok : checkTreeNode 12 85 7 [1,0,3,0,0,5,0,0,4,0,2] [6] [] t7412 = true := by
  decide +kernel
def t7411 : CertTree := (.branch false t16056 [(1,t16057),(3,t16058),(5,t16059),(6,t16060),(7,t16061)])
theorem t7411_ok : checkTreeNode 12 85 7 [1,0,3,0,5,0,0,0,4,6,2] [] [] t7411 = true := by
  dsimp only [t7411, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t16056_ok,t16057_ok,t16058_ok,t16059_ok,t16060_ok,t16061_ok]
  decide +kernel
def t7410 : CertTree := (.branch false t16050 [(1,t16051),(3,t16052),(5,t16053),(6,t16054),(9,t16055)])
theorem t7410_ok : checkTreeNode 12 85 7 [1,0,3,0,5,0,0,6,4,0,2] [] [] t7410 = true := by
  dsimp only [t7410, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t16050_ok,t16051_ok,t16052_ok,t16053_ok,t16054_ok,t16055_ok]
  decide +kernel
def t7409 : CertTree := (.branch false t16044 [(1,t16045),(3,t16046),(5,t16047),(7,t16048),(9,t16049)])
theorem t7409_ok : checkTreeNode 12 85 7 [1,0,3,0,5,0,6,0,4,0,2] [] [] t7409 = true := by
  dsimp only [t7409, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t16044_ok,t16045_ok,t16046_ok,t16047_ok,t16048_ok,t16049_ok]
  decide +kernel
def t7408 : CertTree := (.branch false t16038 [(1,t16039),(3,t16040),(6,t16041),(7,t16042),(9,t16043)])
theorem t7408_ok : checkTreeNode 12 85 7 [1,0,3,0,5,6,0,0,4,0,2] [] [] t7408 = true := by
  dsimp only [t7408, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t16038_ok,t16039_ok,t16040_ok,t16041_ok,t16042_ok,t16043_ok]
  decide +kernel
def t7407 : CertTree := (.dual 10002 [(531,p 0x2e5a925d74c8314398818c3162882),(439,p 0x2e5a925d3447314398818c3162882),(151,p 0x172d492a79a318a18c40a1082),(19,p 0x172d492679a318a18c40a1082),(15,p 0x1729492679a318a18c40a1082),(19,p 0x1729492279a318a18c40a1082),(351,p 0x2e529244f18c60a1082),(195,p 0x5a9444f18c60a1082),(20,p 0x16a50f18c60a1082),(317,p 0x5a941ce70a1082),(34,p 0x2d4a0a1082)] [])
theorem t7407_ok : checkTreeNode 12 85 7 [1,0,3,6,5,0,0,0,4,0,2] [] [] t7407 = true := by
  decide +kernel
def t7406 : CertTree := (.advance 0 2 t16037)
theorem t7406_ok : checkTreeNode 12 85 7 [1,6,3,0,5,0,0,0,4,0,2] [] [] t7406 = true := by
  dsimp only [t7406, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t16037_ok]
  decide +kernel
def t7405 : CertTree := (.dual 48 [(2,p 0x5cb524bae990628f1883162882),(1,p 0x5cb524ba688e628d1483122082),(2,p 0x5cb524ba288e628d1083122082),(3,p 0x172d492289e318a14840e1882),(1,p 0xb52889e318c10840a1082)] [])
theorem t7405_ok : checkTreeNode 12 85 7 [1,0,3,0,5,0,0,0,4,0,2] [6] [] t7405 = true := by
  decide +kernel
def t7404 : CertTree := (.branch false t16030 [(3,t16031),(4,t16032),(5,t16033),(6,t16034),(7,t16035),(9,t16036)])
theorem t7404_ok : checkTreeNode 12 85 7 [1,5,3,0,0,0,0,0,4,0,2] [] [] t7404 = true := by
  dsimp only [t7404, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t16030_ok,t16031_ok,t16032_ok,t16033_ok,t16034_ok,t16035_ok,t16036_ok]
  decide +kernel
def t2884 : CertTree := (.branch false t7412 [(1,t7413),(3,t7414),(4,t7415),(6,t7416),(7,t7417),(9,t7418)])
theorem t2884_ok : checkTreeNode 12 85 6 [1,0,3,0,0,5,0,0,4,0,2] [] [] t2884 = true := by
  dsimp only [t2884, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t7412_ok,t7413_ok,t7414_ok,t7415_ok,t7416_ok,t7417_ok,t7418_ok]
  decide +kernel
def t2883 : CertTree := (.branch false t7405 [(1,t7406),(3,t7407),(5,t7408),(6,t7409),(7,t7410),(9,t7411)])
theorem t2883_ok : checkTreeNode 12 85 6 [1,0,3,0,5,0,0,0,4,0,2] [] [] t2883 = true := by
  dsimp only [t2883, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t7405_ok,t7406_ok,t7407_ok,t7408_ok,t7409_ok,t7410_ok,t7411_ok]
  decide +kernel
def t2882 : CertTree := (.dual 10003 [(252,p 0x5cb524bae99e39481ca3162882),(151,p 0x5cb524ba689e394818a3122082),(889,p 0x5cb524ba689e314814a3122082),(101,p 0x5cb52499e79a294814a3122082),(285,p 0x2e5a923cf14a50e1882),(67,p 0x1729491e318c)] [])
theorem t2882_ok : checkTreeNode 12 85 6 [1,0,3,5,0,0,0,0,4,0,2] [] [] t2882 = true := by
  decide +kernel
def t2881 : CertTree := (.advance 0 2 t7404)
theorem t2881_ok : checkTreeNode 12 85 6 [1,5,3,0,0,0,0,0,4,0,2] [] [] t2881 = true := by
  dsimp only [t2881, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t7404_ok]
  decide +kernel
end Pure12L85
