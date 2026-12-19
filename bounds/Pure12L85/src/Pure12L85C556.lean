import Pure12L85C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000

namespace Pure12L85
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge
open LeapsInBounds.Golomb
def t210417 : CertTree := (.conflictDup 0 3 7 9)
theorem t210417_ok : checkTreeNode 12 85 17 [1,8,16,7,11,4,6,13,12,2,3] [] [] t210417 = true := by
  decide +kernel
def t210416 : CertTree := (.dual 48 [(2,p 0x34518828c2),(1,p 0x2c418820c2),(2,p 0x24418820c2),(3,p 0x1c318818c2)] [])
theorem t210416_ok : checkTreeNode 12 85 17 [1,8,0,7,11,4,6,13,12,2,3] [16] [] t210416 = true := by
  decide +kernel
def t208882 : CertTree := (.conflictDup 0 3 8 11)
theorem t208882_ok : checkTreeNode 12 85 16 [1,8,11,14,12,4,6,7,15,2,3] [] [] t208882 = true := by
  decide +kernel
def t208881 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c),(1,p 0x5cb4a04a4e),(2,p 0x2e5a50),(3,p 0x5a52)] [])
theorem t208881_ok : checkTreeNode 12 85 16 [1,8,11,14,12,4,6,7,0,2,3] [15] [] t208881 = true := by
  decide +kernel
def t208880 : CertTree := (.branch false t210416 [(2,t210417)])
theorem t208880_ok : checkTreeNode 12 85 16 [1,8,0,7,11,4,6,13,12,2,3] [] [] t208880 = true := by
  dsimp only [t208880, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t210416_ok,t210417_ok]
  decide +kernel
def t208879 : CertTree := (.conflictDup 1 4 7 10)
theorem t208879_ok : checkTreeNode 12 85 16 [1,7,12,9,14,4,6,15,11,2,3] [] [] t208879 = true := by
  decide +kernel
def t208878 : CertTree := (.dual 48 [(2,p 0xb968389418420a),(1,p 0x5c941c420c),(2,p 0x5c841c420c),(3,p 0x22420e),(1,p 0x4210)] [])
theorem t208878_ok : checkTreeNode 12 85 16 [1,7,12,9,14,4,6,0,11,2,3] [15] [] t208878 = true := by
  decide +kernel
def t203823 : CertTree := (.conflictDup 1 3 8 11)
theorem t203823_ok : checkTreeNode 12 85 15 [1,8,11,0,12,4,6,7,14,2,3] [] [] t203823 = true := by
  decide +kernel
def t203822 : CertTree := (.branch false t208881 [(8,t208882)])
theorem t203822_ok : checkTreeNode 12 85 15 [1,8,11,14,12,4,6,7,0,2,3] [] [] t203822 = true := by
  dsimp only [t203822, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t208881_ok,t208882_ok]
  decide +kernel
def t203821 : CertTree := (.dual 48 [(2,p 0x172d2816938949878c41852082902),(1,p 0xb96940949c68a41842082102),(2,p 0x5cb4a068841842082102),(3,p 0xb4a42908),(1,p 0x2108)] [])
theorem t203821_ok : checkTreeNode 12 85 15 [1,8,11,0,12,4,6,7,0,2,3] [14] [] t203821 = true := by
  decide +kernel
def t203820 : CertTree := (.conflictDup 1 3 8 11)
theorem t203820_ok : checkTreeNode 12 85 15 [1,8,11,12,0,4,6,7,14,2,3] [] [] t203820 = true := by
  decide +kernel
def t203819 : CertTree := (.conflictDup 1 4 4 8)
theorem t203819_ok : checkTreeNode 12 85 15 [1,8,11,12,14,4,6,7,0,2,3] [] [] t203819 = true := by
  decide +kernel
def t203818 : CertTree := (.dual 48 [(2,p 0x2e5a502d271293111ca40c51852882942),(1,p 0x5cb4a04a4e3c62902946),(2,p 0x172d281e3148),(3,p 0x2d291a2948),(1,p 0x294a)] [])
theorem t203818_ok : checkTreeNode 12 85 15 [1,8,11,12,0,4,6,7,0,2,3] [14] [] t203818 = true := by
  decide +kernel
def t203817 : CertTree := (.conflictDup 3 6 7 10)
theorem t203817_ok : checkTreeNode 12 85 15 [1,8,0,7,14,4,6,12,11,2,3] [] [] t203817 = true := by
  decide +kernel
def t203816 : CertTree := (.conflictDup 0 3 7 9)
theorem t203816_ok : checkTreeNode 12 85 15 [1,8,14,7,0,4,6,12,11,2,3] [] [] t203816 = true := by
  decide +kernel
def t203815 : CertTree := (.dual 48 [(2,p 0x22394834518828c2),(1,p 0x1e31482c418820c2),(2,p 0x1e314824418820c2),(3,p 0x1a29481c318818c2),(1,p 0x294a)] [])
theorem t203815_ok : checkTreeNode 12 85 15 [1,8,0,7,0,4,6,12,11,2,3] [14] [] t203815 = true := by
  decide +kernel
def t203814 : CertTree := (.conflictDup 1 4 7 10)
theorem t203814_ok : checkTreeNode 12 85 15 [1,8,12,7,0,4,6,14,11,2,3] [] [] t203814 = true := by
  decide +kernel
def t203813 : CertTree := (.conflictDup 0 3 3 5)
theorem t203813_ok : checkTreeNode 12 85 15 [1,8,12,7,14,4,6,0,11,2,3] [] [] t203813 = true := by
  decide +kernel
def t203812 : CertTree := (.dual 48 [(2,p 0x172d071283111ca40c51852882942),(1,p 0x5c941c420c3c62902946),(2,p 0x2e420e21061e3148),(3,p 0x1121071a2948),(1,p 0x8420294a)] [])
theorem t203812_ok : checkTreeNode 12 85 15 [1,8,12,7,0,4,6,0,11,2,3] [14] [] t203812 = true := by
  decide +kernel
def t203811 : CertTree := (.advance 4 6 t208880)
theorem t203811_ok : checkTreeNode 12 85 15 [1,8,0,7,11,4,6,13,12,2,3] [] [] t203811 = true := by
  dsimp only [t203811, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t208880_ok]
  decide +kernel
def t203810 : CertTree := (.conflictDup 4 7 8 11)
theorem t203810_ok : checkTreeNode 12 85 15 [1,7,0,11,9,4,6,12,14,2,3] [] [] t203810 = true := by
  decide +kernel
def t203809 : CertTree := (.conflictDup 0 3 5 8)
theorem t203809_ok : checkTreeNode 12 85 15 [1,7,14,11,9,4,6,12,0,2,3] [] [] t203809 = true := by
  decide +kernel
def t203808 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t203808_ok : checkTreeNode 12 85 15 [1,7,0,11,9,4,6,12,0,2,3] [14] [] t203808 = true := by
  decide +kernel
def t203807 : CertTree := (.conflictDup 3 5 7 9)
theorem t203807_ok : checkTreeNode 12 85 15 [1,7,0,9,14,4,6,12,11,2,3] [] [] t203807 = true := by
  decide +kernel
def t203806 : CertTree := (.conflictDup 2 4 7 9)
theorem t203806_ok : checkTreeNode 12 85 15 [1,7,14,9,0,4,6,12,11,2,3] [] [] t203806 = true := by
  decide +kernel
def t203805 : CertTree := (.dual 48 [(2,p 0x22394834518828c2),(1,p 0x1e31482c418820c2),(2,p 0x1e314824418820c2),(3,p 0x1a29481c318818c2),(1,p 0x294a)] [])
theorem t203805_ok : checkTreeNode 12 85 15 [1,7,0,9,0,4,6,12,11,2,3] [14] [] t203805 = true := by
  decide +kernel
def t203804 : CertTree := (.conflictDup 0 3 6 8)
theorem t203804_ok : checkTreeNode 12 85 15 [1,7,12,9,0,4,6,14,11,2,3] [] [] t203804 = true := by
  decide +kernel
def t203803 : CertTree := (.branch false t208878 [(7,t208879)])
theorem t203803_ok : checkTreeNode 12 85 15 [1,7,12,9,14,4,6,0,11,2,3] [] [] t203803 = true := by
  dsimp only [t203803, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t208878_ok,t208879_ok]
  decide +kernel
def t203802 : CertTree := (.dual 48 [(2,p 0x172d071283111ca40c51852882942),(1,p 0x5c941c420c3c62902946),(2,p 0x2e420e21061e3148),(3,p 0x1121071a2948),(1,p 0x8420294a)] [])
theorem t203802_ok : checkTreeNode 12 85 15 [1,7,12,9,0,4,6,0,11,2,3] [14] [] t203802 = true := by
  decide +kernel
def t191630 : CertTree := (.branch false t203821 [(3,t203822),(8,t203823)])
theorem t191630_ok : checkTreeNode 12 85 14 [1,8,11,0,12,4,6,7,0,2,3] [] [] t191630 = true := by
  dsimp only [t191630, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t203821_ok,t203822_ok,t203823_ok]
  decide +kernel
def t191629 : CertTree := (.branch false t203818 [(4,t203819),(8,t203820)])
theorem t191629_ok : checkTreeNode 12 85 14 [1,8,11,12,0,4,6,7,0,2,3] [] [] t191629 = true := by
  dsimp only [t191629, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t203818_ok,t203819_ok,t203820_ok]
  decide +kernel
def t191628 : CertTree := (.conflictDup 5 8 8 11)
theorem t191628_ok : checkTreeNode 12 85 14 [1,11,9,7,0,4,6,8,13,2,3] [] [] t191628 = true := by
  decide +kernel
def t191627 : CertTree := (.conflictDup 1 3 3 5)
theorem t191627_ok : checkTreeNode 12 85 14 [1,11,9,7,13,4,6,8,0,2,3] [] [] t191627 = true := by
  decide +kernel
def t191626 : CertTree := (.dual 48 [(2,p 0x2e5a502d271293111ca40c51852882942),(1,p 0x5cb4a04a4e3c62902946),(2,p 0x172d281e3148),(3,p 0x2d291a2948),(1,p 0x294a)] [])
theorem t191626_ok : checkTreeNode 12 85 14 [1,11,9,7,0,4,6,8,0,2,3] [13] [] t191626 = true := by
  decide +kernel
def t191625 : CertTree := (.branch false t203815 [(2,t203816),(4,t203817)])
theorem t191625_ok : checkTreeNode 12 85 14 [1,8,0,7,0,4,6,12,11,2,3] [] [] t191625 = true := by
  dsimp only [t191625, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t203815_ok,t203816_ok,t203817_ok]
  decide +kernel
def t191624 : CertTree := (.branch false t203812 [(4,t203813),(7,t203814)])
theorem t191624_ok : checkTreeNode 12 85 14 [1,8,12,7,0,4,6,0,11,2,3] [] [] t191624 = true := by
  dsimp only [t191624, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t203812_ok,t203813_ok,t203814_ok]
  decide +kernel
def t191623 : CertTree := (.conflictDup 3 7 7 11)
theorem t191623_ok : checkTreeNode 12 85 14 [1,8,0,7,12,4,6,11,13,2,3] [] [] t191623 = true := by
  decide +kernel
def t191622 : CertTree := (.conflictDup 1 3 5 8)
theorem t191622_ok : checkTreeNode 12 85 14 [1,8,13,7,12,4,6,11,0,2,3] [] [] t191622 = true := by
  decide +kernel
def t191621 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t191621_ok : checkTreeNode 12 85 14 [1,8,0,7,12,4,6,11,0,2,3] [13] [] t191621 = true := by
  decide +kernel
def t191620 : CertTree := (.advance 8 10 t203811)
theorem t191620_ok : checkTreeNode 12 85 14 [1,8,0,7,11,4,6,13,12,2,3] [] [] t191620 = true := by
  dsimp only [t191620, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t203811_ok]
  decide +kernel
def t191619 : CertTree := (.conflictDup 1 3 4 7)
theorem t191619_ok : checkTreeNode 12 85 14 [1,8,13,7,11,4,6,0,12,2,3] [] [] t191619 = true := by
  decide +kernel
def t191618 : CertTree := (.dual 48 [(2,p 0xb968389418420a34518828c2),(1,p 0x5c941c420c2c418820c2),(2,p 0x5c841c420c24418820c2),(3,p 0x22420e1c318818c2),(1,p 0x4210)] [])
theorem t191618_ok : checkTreeNode 12 85 14 [1,8,0,7,11,4,6,0,12,2,3] [13] [] t191618 = true := by
  decide +kernel
def t191617 : CertTree := (.conflictDup 0 4 7 10)
theorem t191617_ok : checkTreeNode 12 85 14 [1,8,11,7,0,4,6,13,12,2,3] [] [] t191617 = true := by
  decide +kernel
def t191616 : CertTree := (.conflictDup 4 6 8 11)
theorem t191616_ok : checkTreeNode 12 85 14 [1,8,11,7,13,4,6,0,12,2,3] [] [] t191616 = true := by
  decide +kernel
def t191615 : CertTree := (.dual 48 [(2,p 0x172d071283111ca40c51852882942),(1,p 0x5c941c420c3c62902946),(2,p 0x2e420e21061e3148),(3,p 0x1121071a2948),(1,p 0x8420294a)] [])
theorem t191615_ok : checkTreeNode 12 85 14 [1,8,11,7,0,4,6,0,12,2,3] [13] [] t191615 = true := by
  decide +kernel
def t191614 : CertTree := (.conflictDup 1 3 8 10)
theorem t191614_ok : checkTreeNode 12 85 14 [1,8,7,12,0,4,6,11,13,2,3] [] [] t191614 = true := by
  decide +kernel
def t191613 : CertTree := (.conflictDup 4 6 6 8)
theorem t191613_ok : checkTreeNode 12 85 14 [1,8,7,12,13,4,6,11,0,2,3] [] [] t191613 = true := by
  decide +kernel
def t191612 : CertTree := (.dual 48 [(2,p 0x2e5a502d271293111ca40c51852882942),(1,p 0x5cb4a04a4e3c62902946),(2,p 0x172d281e3148),(3,p 0x2d291a2948),(1,p 0x294a)] [])
theorem t191612_ok : checkTreeNode 12 85 14 [1,8,7,12,0,4,6,11,0,2,3] [13] [] t191612 = true := by
  decide +kernel
def t191611 : CertTree := (.conflictDup 6 8 8 10)
theorem t191611_ok : checkTreeNode 12 85 14 [1,7,0,11,12,4,6,9,13,2,3] [] [] t191611 = true := by
  decide +kernel
def t191610 : CertTree := (.conflictDup 1 4 4 8)
theorem t191610_ok : checkTreeNode 12 85 14 [1,7,13,11,12,4,6,9,0,2,3] [] [] t191610 = true := by
  decide +kernel
def t191609 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t191609_ok : checkTreeNode 12 85 14 [1,7,0,11,12,4,6,9,0,2,3] [13] [] t191609 = true := by
  decide +kernel
def t191608 : CertTree := (.branch false t203808 [(2,t203809),(8,t203810)])
theorem t191608_ok : checkTreeNode 12 85 14 [1,7,0,11,9,4,6,12,0,2,3] [] [] t191608 = true := by
  dsimp only [t191608, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t203808_ok,t203809_ok,t203810_ok]
  decide +kernel
def t191607 : CertTree := (.branch false t203805 [(2,t203806),(4,t203807)])
theorem t191607_ok : checkTreeNode 12 85 14 [1,7,0,9,0,4,6,12,11,2,3] [] [] t191607 = true := by
  dsimp only [t191607, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t203805_ok,t203806_ok,t203807_ok]
  decide +kernel
def t191606 : CertTree := (.branch false t203802 [(4,t203803),(7,t203804)])
theorem t191606_ok : checkTreeNode 12 85 14 [1,7,12,9,0,4,6,0,11,2,3] [] [] t191606 = true := by
  dsimp only [t191606, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t203802_ok,t203803_ok,t203804_ok]
  decide +kernel
def t191605 : CertTree := (.conflictDup 3 7 7 11)
theorem t191605_ok : checkTreeNode 12 85 14 [1,7,0,9,11,4,6,13,12,2,3] [] [] t191605 = true := by
  decide +kernel
def t191604 : CertTree := (.conflictDup 0 3 4 7)
theorem t191604_ok : checkTreeNode 12 85 14 [1,7,13,9,11,4,6,0,12,2,3] [] [] t191604 = true := by
  decide +kernel
def t191603 : CertTree := (.dual 48 [(2,p 0xb968389418420a34518828c2),(1,p 0x5c941c420c2c418820c2),(2,p 0x5c841c420c24418820c2),(3,p 0x22420e1c318818c2),(1,p 0x4210)] [])
theorem t191603_ok : checkTreeNode 12 85 14 [1,7,0,9,11,4,6,0,12,2,3] [13] [] t191603 = true := by
  decide +kernel
def t191602 : CertTree := (.conflictDup 6 8 8 11)
theorem t191602_ok : checkTreeNode 12 85 14 [1,7,0,9,11,4,6,12,13,2,3] [] [] t191602 = true := by
  decide +kernel
def t191601 : CertTree := (.conflictDup 2 4 5 8)
theorem t191601_ok : checkTreeNode 12 85 14 [1,7,13,9,11,4,6,12,0,2,3] [] [] t191601 = true := by
  decide +kernel
def t191600 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t191600_ok : checkTreeNode 12 85 14 [1,7,0,9,11,4,6,12,0,2,3] [13] [] t191600 = true := by
  decide +kernel
def t191599 : CertTree := (.conflictDup 1 4 7 10)
theorem t191599_ok : checkTreeNode 12 85 14 [1,7,11,9,0,4,6,13,12,2,3] [] [] t191599 = true := by
  decide +kernel
def t191598 : CertTree := (.conflictDup 4 6 8 11)
theorem t191598_ok : checkTreeNode 12 85 14 [1,7,11,9,13,4,6,0,12,2,3] [] [] t191598 = true := by
  decide +kernel
def t191597 : CertTree := (.dual 48 [(2,p 0x172d071283111ca40c51852882942),(1,p 0x5c941c420c3c62902946),(2,p 0x2e420e21061e3148),(3,p 0x1121071a2948),(1,p 0x8420294a)] [])
theorem t191597_ok : checkTreeNode 12 85 14 [1,7,11,9,0,4,6,0,12,2,3] [13] [] t191597 = true := by
  decide +kernel
def t191596 : CertTree := (.conflictDup 1 3 8 11)
theorem t191596_ok : checkTreeNode 12 85 14 [1,7,11,9,12,4,6,0,13,2,3] [] [] t191596 = true := by
  decide +kernel
def t191595 : CertTree := (.conflictDup 0 3 6 8)
theorem t191595_ok : checkTreeNode 12 85 14 [1,7,11,9,12,4,6,13,0,2,3] [] [] t191595 = true := by
  decide +kernel
def t191594 : CertTree := (.dual 48 [(2,p 0x2eb968389418420a),(1,p 0x175c941c420c),(2,p 0x175c841c420c),(3,p 0xba2420e),(1,p 0x4210)] [])
theorem t191594_ok : checkTreeNode 12 85 14 [1,7,11,9,12,4,6,0,0,2,3] [13] [] t191594 = true := by
  decide +kernel
def t191593 : CertTree := (.conflictDup 6 8 8 11)
theorem t191593_ok : checkTreeNode 12 85 14 [1,7,9,0,11,4,6,12,13,2,3] [] [] t191593 = true := by
  decide +kernel
def t191592 : CertTree := (.conflictDup 2 4 5 8)
theorem t191592_ok : checkTreeNode 12 85 14 [1,7,9,13,11,4,6,12,0,2,3] [] [] t191592 = true := by
  decide +kernel
def t191591 : CertTree := (.dual 48 [(2,p 0x172d2816938949878c41852082902),(1,p 0xb96940949c68a41842082102),(2,p 0x5cb4a068841842082102),(3,p 0xb4a42908),(1,p 0x2108)] [])
theorem t191591_ok : checkTreeNode 12 85 14 [1,7,9,0,11,4,6,12,0,2,3] [13] [] t191591 = true := by
  decide +kernel
def t191590 : CertTree := (.conflictDup 6 8 8 11)
theorem t191590_ok : checkTreeNode 12 85 14 [1,7,9,11,0,4,6,12,13,2,3] [] [] t191590 = true := by
  decide +kernel
def t191589 : CertTree := (.conflictDup 0 3 4 6)
theorem t191589_ok : checkTreeNode 12 85 14 [1,7,9,11,13,4,6,12,0,2,3] [] [] t191589 = true := by
  decide +kernel
def t191588 : CertTree := (.dual 48 [(2,p 0x2e5a502d271293111ca40c51852882942),(1,p 0x5cb4a04a4e3c62902946),(2,p 0x172d281e3148),(3,p 0x2d291a2948),(1,p 0x294a)] [])
theorem t191588_ok : checkTreeNode 12 85 14 [1,7,9,11,0,4,6,12,0,2,3] [13] [] t191588 = true := by
  decide +kernel
def t167273 : CertTree := (.conflictDup 5 8 8 11)
theorem t167273_ok : checkTreeNode 12 85 13 [1,8,11,0,0,4,6,7,12,2,3] [] [] t167273 = true := by
  decide +kernel
def t167272 : CertTree := (.advance 6 8 t191630)
theorem t167272_ok : checkTreeNode 12 85 13 [1,8,11,0,12,4,6,7,0,2,3] [] [] t167272 = true := by
  dsimp only [t167272, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t191630_ok]
  decide +kernel
def t167271 : CertTree := (.advance 6 8 t191629)
theorem t167271_ok : checkTreeNode 12 85 13 [1,8,11,12,0,4,6,7,0,2,3] [] [] t167271 = true := by
  dsimp only [t167271, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t191629_ok]
  decide +kernel
def t167270 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e25262278c41852082902),(1,p 0x2e5a5025271e68a41842082102),(2,p 0x172d281e68841842082102),(3,p 0x2d291a2908),(1,p 0x162108)] [])
theorem t167270_ok : checkTreeNode 12 85 13 [1,8,11,0,0,4,6,7,0,2,3] [12] [] t167270 = true := by
  decide +kernel
def t167269 : CertTree := (.branch false t191626 [(4,t191627),(8,t191628)])
theorem t167269_ok : checkTreeNode 12 85 13 [1,11,9,7,0,4,6,8,0,2,3] [] [] t167269 = true := by
  dsimp only [t167269, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t191626_ok,t191627_ok,t191628_ok]
  decide +kernel
def t167268 : CertTree := (.dual 48 [(2,p 0x22394818a3162882),(1,p 0x1e314814a3122082),(2,p 0xf18a4122082),(3,p 0xd14a40e1882),(1,p 0x14a50a1082)] [])
theorem t167268_ok : checkTreeNode 12 85 13 [1,0,8,7,0,4,6,12,9,2,3] [] [] t167268 = true := by
  decide +kernel
def t167267 : CertTree := (.dual 20 [(1,p 0x5cb41c5a0c2105122082),(7,p 0x21080a1082)] [])
theorem t167267_ok : checkTreeNode 12 85 13 [1,0,8,7,12,4,6,0,9,2,3] [] [] t167267 = true := by
  decide +kernel
def t167266 : CertTree := (.dual 1 [(1,p 0x8420294a)] [])
theorem t167266_ok : checkTreeNode 12 85 13 [1,12,8,7,0,4,6,0,9,2,3] [] [] t167266 = true := by
  decide +kernel
def t167265 : CertTree := (.dual 48 [(2,p 0x2e5a0e250622394818a3162882),(1,p 0x2e4a0e21061e314814a3122082),(2,p 0x17210710830f18a4122082),(3,p 0x890838d14a40e1882),(1,p 0x421014a50a1082)] [])
theorem t167265_ok : checkTreeNode 12 85 13 [1,0,8,7,0,4,6,0,9,2,3] [12] [] t167265 = true := by
  decide +kernel
def t167264 : CertTree := (.advance 8 10 t191625)
theorem t167264_ok : checkTreeNode 12 85 13 [1,8,0,7,0,4,6,12,11,2,3] [] [] t167264 = true := by
  dsimp only [t167264, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t191625_ok]
  decide +kernel
def t167263 : CertTree := (.conflictDup 4 6 8 11)
theorem t167263_ok : checkTreeNode 12 85 13 [1,8,0,7,12,4,6,0,11,2,3] [] [] t167263 = true := by
  decide +kernel
def t167262 : CertTree := (.advance 8 10 t191624)
theorem t167262_ok : checkTreeNode 12 85 13 [1,8,12,7,0,4,6,0,11,2,3] [] [] t167262 = true := by
  dsimp only [t167262, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t191624_ok]
  decide +kernel
def t167261 : CertTree := (.dual 48 [(2,p 0x2e5a0e250622394834518828c2),(1,p 0x2e4a0e21061e31482c418820c2),(2,p 0x2e420e21061e314824418820c2),(3,p 0x1121071a29481c318818c2),(1,p 0x8420294a)] [])
theorem t167261_ok : checkTreeNode 12 85 13 [1,8,0,7,0,4,6,0,11,2,3] [12] [] t167261 = true := by
  decide +kernel
def t167260 : CertTree := (.conflictDup 6 8 8 11)
theorem t167260_ok : checkTreeNode 12 85 13 [1,8,0,7,0,4,6,11,12,2,3] [] [] t167260 = true := by
  decide +kernel
def t167259 : CertTree := (.branch false t191621 [(2,t191622),(8,t191623)])
theorem t167259_ok : checkTreeNode 12 85 13 [1,8,0,7,12,4,6,11,0,2,3] [] [] t167259 = true := by
  dsimp only [t167259, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t191621_ok,t191622_ok,t191623_ok]
  decide +kernel
def t167258 : CertTree := (.conflictDup 0 3 5 8)
theorem t167258_ok : checkTreeNode 12 85 13 [1,8,12,7,0,4,6,11,0,2,3] [] [] t167258 = true := by
  decide +kernel
def t167257 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e252622394834518828c2),(1,p 0x2e5a5025271e31482c418820c2),(2,p 0x172d281e314824418820c2),(3,p 0x2d291a29481c318818c2),(1,p 0x294a)] [])
theorem t167257_ok : checkTreeNode 12 85 13 [1,8,0,7,0,4,6,11,0,2,3] [12] [] t167257 = true := by
  decide +kernel
def t167256 : CertTree := (.branch false t191618 [(2,t191619),(7,t191620)])
theorem t167256_ok : checkTreeNode 12 85 13 [1,8,0,7,11,4,6,0,12,2,3] [] [] t167256 = true := by
  dsimp only [t167256, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t191618_ok,t191619_ok,t191620_ok]
  decide +kernel
def t167255 : CertTree := (.conflictDup 3 5 6 8)
theorem t167255_ok : checkTreeNode 12 85 13 [1,8,0,7,11,4,6,12,0,2,3] [] [] t167255 = true := by
  decide +kernel
def t167254 : CertTree := (.conflictDup 0 3 4 7)
theorem t167254_ok : checkTreeNode 12 85 13 [1,8,12,7,11,4,6,0,0,2,3] [] [] t167254 = true := by
  decide +kernel
def t167253 : CertTree := (.dual 48 [(2,p 0x2eb968389418420a34518828c2),(1,p 0x175c941c420c2c418820c2),(2,p 0x175c841c420c24418820c2),(3,p 0xba2420e1c318818c2),(1,p 0x4210)] [])
theorem t167253_ok : checkTreeNode 12 85 13 [1,8,0,7,11,4,6,0,0,2,3] [12] [] t167253 = true := by
  decide +kernel
def t167252 : CertTree := (.branch false t191615 [(4,t191616),(7,t191617)])
theorem t167252_ok : checkTreeNode 12 85 13 [1,8,11,7,0,4,6,0,12,2,3] [] [] t167252 = true := by
  dsimp only [t167252, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t191615_ok,t191616_ok,t191617_ok]
  decide +kernel
def t167251 : CertTree := (.conflictDup 2 4 6 8)
theorem t167251_ok : checkTreeNode 12 85 13 [1,8,11,7,0,4,6,12,0,2,3] [] [] t167251 = true := by
  decide +kernel
def t167250 : CertTree := (.conflictDup 1 3 3 5)
theorem t167250_ok : checkTreeNode 12 85 13 [1,8,11,7,12,4,6,0,0,2,3] [] [] t167250 = true := by
  decide +kernel
def t167249 : CertTree := (.dual 48 [(2,p 0x5d72d071283111ca40c51852882942),(1,p 0x175c941c420c3c62902946),(2,p 0xbae420e21061e3148),(3,p 0x5d121071a2948),(1,p 0x8420294a)] [])
theorem t167249_ok : checkTreeNode 12 85 13 [1,8,11,7,0,4,6,0,0,2,3] [12] [] t167249 = true := by
  decide +kernel
def t167248 : CertTree := (.dual 48 [(2,p 0x22394818a3162882),(1,p 0x1e314814a3122082),(2,p 0xf18a4122082),(3,p 0xd14a40e1882),(1,p 0x14a50a1082)] [])
theorem t167248_ok : checkTreeNode 12 85 13 [1,0,7,8,0,4,6,12,9,2,3] [] [] t167248 = true := by
  decide +kernel
def t167247 : CertTree := (.dual 20 [(1,p 0x5cb41c5a0c2105122082),(7,p 0x21080a1082)] [])
theorem t167247_ok : checkTreeNode 12 85 13 [1,0,7,8,12,4,6,0,9,2,3] [] [] t167247 = true := by
  decide +kernel
def t167246 : CertTree := (.dual 1 [(1,p 0x8420294a)] [])
theorem t167246_ok : checkTreeNode 12 85 13 [1,12,7,8,0,4,6,0,9,2,3] [] [] t167246 = true := by
  decide +kernel
def t167245 : CertTree := (.dual 48 [(2,p 0x2e5a0e250622394818a3162882),(1,p 0x2e4a0e21061e314814a3122082),(2,p 0x17210710830f18a4122082),(3,p 0x890838d14a40e1882),(1,p 0x421014a50a1082)] [])
theorem t167245_ok : checkTreeNode 12 85 13 [1,0,7,8,0,4,6,0,9,2,3] [12] [] t167245 = true := by
  decide +kernel
def t167244 : CertTree := (.conflictDup 6 8 8 11)
theorem t167244_ok : checkTreeNode 12 85 13 [1,8,7,0,0,4,6,11,12,2,3] [] [] t167244 = true := by
  decide +kernel
def t167243 : CertTree := (.conflictDup 0 3 4 6)
theorem t167243_ok : checkTreeNode 12 85 13 [1,8,7,0,12,4,6,11,0,2,3] [] [] t167243 = true := by
  decide +kernel
def t167242 : CertTree := (.branch false t191612 [(4,t191613),(8,t191614)])
theorem t167242_ok : checkTreeNode 12 85 13 [1,8,7,12,0,4,6,11,0,2,3] [] [] t167242 = true := by
  dsimp only [t167242, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t191612_ok,t191613_ok,t191614_ok]
  decide +kernel
def t167241 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e25262278c41852082902),(1,p 0x2e5a5025271e68a41842082102),(2,p 0x172d281e68841842082102),(3,p 0x2d291a2908),(1,p 0x162108)] [])
theorem t167241_ok : checkTreeNode 12 85 13 [1,8,7,0,0,4,6,11,0,2,3] [12] [] t167241 = true := by
  decide +kernel
def t167240 : CertTree := (.dual 2 [(1,p 0x8420314a)] [])
theorem t167240_ok : checkTreeNode 12 85 13 [1,8,7,11,0,4,6,0,12,2,3] [] [] t167240 = true := by
  decide +kernel
def t167239 : CertTree := (.conflictDup 2 4 6 8)
theorem t167239_ok : checkTreeNode 12 85 13 [1,8,7,11,0,4,6,12,0,2,3] [] [] t167239 = true := by
  decide +kernel
def t167238 : CertTree := (.conflictDup 0 3 4 6)
theorem t167238_ok : checkTreeNode 12 85 13 [1,8,7,11,12,4,6,0,0,2,3] [] [] t167238 = true := by
  decide +kernel
def t167237 : CertTree := (.dual 48 [(2,p 0x5d72d071283111ca40c51852882942),(1,p 0x175c941c420c3c62902946),(2,p 0xbae420e21061e3148),(3,p 0x5d121071a2948),(1,p 0x8420294a)] [])
theorem t167237_ok : checkTreeNode 12 85 13 [1,8,7,11,0,4,6,0,0,2,3] [12] [] t167237 = true := by
  decide +kernel
def t167236 : CertTree := (.dual 8 [(1,p 0x2239482c418820c2)] [])
theorem t167236_ok : checkTreeNode 12 85 13 [1,7,0,11,0,4,6,9,12,2,3] [] [] t167236 = true := by
  decide +kernel
def t167235 : CertTree := (.branch false t191609 [(2,t191610),(8,t191611)])
theorem t167235_ok : checkTreeNode 12 85 13 [1,7,0,11,12,4,6,9,0,2,3] [] [] t167235 = true := by
  dsimp only [t167235, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t191609_ok,t191610_ok,t191611_ok]
  decide +kernel
def t167234 : CertTree := (.conflictDup 1 3 5 8)
theorem t167234_ok : checkTreeNode 12 85 13 [1,7,12,11,0,4,6,9,0,2,3] [] [] t167234 = true := by
  decide +kernel
def t167233 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e252622394834518828c2),(1,p 0x2e5a5025271e31482c418820c2),(2,p 0x172d281e314824418820c2),(3,p 0x2d291a29481c318818c2),(1,p 0x294a)] [])
theorem t167233_ok : checkTreeNode 12 85 13 [1,7,0,11,0,4,6,9,0,2,3] [12] [] t167233 = true := by
  decide +kernel
def t167232 : CertTree := (.conflictDup 6 8 8 11)
theorem t167232_ok : checkTreeNode 12 85 13 [1,7,0,0,9,4,6,11,12,2,3] [] [] t167232 = true := by
  decide +kernel
def t167231 : CertTree := (.conflictDup 3 5 5 8)
theorem t167231_ok : checkTreeNode 12 85 13 [1,7,0,12,9,4,6,11,0,2,3] [] [] t167231 = true := by
  decide +kernel
def t167230 : CertTree := (.conflictDup 1 3 4 7)
theorem t167230_ok : checkTreeNode 12 85 13 [1,7,12,0,9,4,6,11,0,2,3] [] [] t167230 = true := by
  decide +kernel
def t167229 : CertTree := (.dual 48 [(2,p 0x2e5a502d2712930f34518828c2),(1,p 0x172d2812938d2c418820c2),(2,p 0xb96940d24418820c2),(3,p 0x16948b1c318818c2),(1,p 0x2108)] [])
theorem t167229_ok : checkTreeNode 12 85 13 [1,7,0,0,9,4,6,11,0,2,3] [12] [] t167229 = true := by
  decide +kernel
def t167228 : CertTree := (.dual 1 [(1,p 0x842018c6)] [])
theorem t167228_ok : checkTreeNode 12 85 13 [1,7,0,11,9,4,6,0,12,2,3] [] [] t167228 = true := by
  decide +kernel
def t167227 : CertTree := (.advance 4 6 t191608)
theorem t167227_ok : checkTreeNode 12 85 13 [1,7,0,11,9,4,6,12,0,2,3] [] [] t167227 = true := by
  dsimp only [t167227, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t191608_ok]
  decide +kernel
def t167226 : CertTree := (.conflictDup 1 3 4 7)
theorem t167226_ok : checkTreeNode 12 85 13 [1,7,12,11,9,4,6,0,0,2,3] [] [] t167226 = true := by
  decide +kernel
def t167225 : CertTree := (.dual 48 [(2,p 0x2eb968389418420a34518828c2),(1,p 0x175c941c420c2c418820c2),(2,p 0x175c841c420c24418820c2),(3,p 0xba2420e1c318818c2),(1,p 0x4210)] [])
theorem t167225_ok : checkTreeNode 12 85 13 [1,7,0,11,9,4,6,0,0,2,3] [12] [] t167225 = true := by
  decide +kernel
def t167224 : CertTree := (.advance 8 10 t191607)
theorem t167224_ok : checkTreeNode 12 85 13 [1,7,0,9,0,4,6,12,11,2,3] [] [] t167224 = true := by
  dsimp only [t167224, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t191607_ok]
  decide +kernel
def t167223 : CertTree := (.conflictDup 4 6 8 11)
theorem t167223_ok : checkTreeNode 12 85 13 [1,7,0,9,12,4,6,0,11,2,3] [] [] t167223 = true := by
  decide +kernel
def t167222 : CertTree := (.advance 8 10 t191606)
theorem t167222_ok : checkTreeNode 12 85 13 [1,7,12,9,0,4,6,0,11,2,3] [] [] t167222 = true := by
  dsimp only [t167222, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t191606_ok]
  decide +kernel
def t167221 : CertTree := (.dual 48 [(2,p 0x2e5a0e250622394834518828c2),(1,p 0x2e4a0e21061e31482c418820c2),(2,p 0x2e420e21061e314824418820c2),(3,p 0x1121071a29481c318818c2),(1,p 0x8420294a)] [])
theorem t167221_ok : checkTreeNode 12 85 13 [1,7,0,9,0,4,6,0,11,2,3] [12] [] t167221 = true := by
  decide +kernel
def t167220 : CertTree := (.conflictDup 6 8 8 11)
theorem t167220_ok : checkTreeNode 12 85 13 [1,7,0,9,0,4,6,11,12,2,3] [] [] t167220 = true := by
  decide +kernel
def t167219 : CertTree := (.conflictDup 3 5 5 8)
theorem t167219_ok : checkTreeNode 12 85 13 [1,7,0,9,12,4,6,11,0,2,3] [] [] t167219 = true := by
  decide +kernel
def t167218 : CertTree := (.conflictDup 2 4 5 8)
theorem t167218_ok : checkTreeNode 12 85 13 [1,7,12,9,0,4,6,11,0,2,3] [] [] t167218 = true := by
  decide +kernel
def t167217 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e252622394834518828c2),(1,p 0x2e5a5025271e31482c418820c2),(2,p 0x172d281e314824418820c2),(3,p 0x2d291a29481c318818c2),(1,p 0x294a)] [])
theorem t167217_ok : checkTreeNode 12 85 13 [1,7,0,9,0,4,6,11,0,2,3] [12] [] t167217 = true := by
  decide +kernel
def t167216 : CertTree := (.branch false t191603 [(2,t191604),(7,t191605)])
theorem t167216_ok : checkTreeNode 12 85 13 [1,7,0,9,11,4,6,0,12,2,3] [] [] t167216 = true := by
  dsimp only [t167216, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t191603_ok,t191604_ok,t191605_ok]
  decide +kernel
def t167215 : CertTree := (.branch false t191600 [(2,t191601),(8,t191602)])
theorem t167215_ok : checkTreeNode 12 85 13 [1,7,0,9,11,4,6,12,0,2,3] [] [] t167215 = true := by
  dsimp only [t167215, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t191600_ok,t191601_ok,t191602_ok]
  decide +kernel
def t167214 : CertTree := (.conflictDup 2 4 4 7)
theorem t167214_ok : checkTreeNode 12 85 13 [1,7,12,9,11,4,6,0,0,2,3] [] [] t167214 = true := by
  decide +kernel
def t167213 : CertTree := (.dual 48 [(2,p 0x2eb968389418420a34518828c2),(1,p 0x175c941c420c2c418820c2),(2,p 0x175c841c420c24418820c2),(3,p 0xba2420e1c318818c2),(1,p 0x4210)] [])
theorem t167213_ok : checkTreeNode 12 85 13 [1,7,0,9,11,4,6,0,0,2,3] [12] [] t167213 = true := by
  decide +kernel
def t167212 : CertTree := (.branch false t191597 [(4,t191598),(7,t191599)])
theorem t167212_ok : checkTreeNode 12 85 13 [1,7,11,9,0,4,6,0,12,2,3] [] [] t167212 = true := by
  dsimp only [t167212, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t191597_ok,t191598_ok,t191599_ok]
  decide +kernel
def t167211 : CertTree := (.conflictDup 1 3 6 8)
theorem t167211_ok : checkTreeNode 12 85 13 [1,7,11,9,0,4,6,12,0,2,3] [] [] t167211 = true := by
  decide +kernel
def t167210 : CertTree := (.branch false t191594 [(7,t191595),(8,t191596)])
theorem t167210_ok : checkTreeNode 12 85 13 [1,7,11,9,12,4,6,0,0,2,3] [] [] t167210 = true := by
  dsimp only [t167210, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t191594_ok,t191595_ok,t191596_ok]
  decide +kernel
def t167209 : CertTree := (.dual 48 [(2,p 0x5d72d071283111ca40c51852882942),(1,p 0x175c941c420c3c62902946),(2,p 0xbae420e21061e3148),(3,p 0x5d121071a2948),(1,p 0x8420294a)] [])
theorem t167209_ok : checkTreeNode 12 85 13 [1,7,11,9,0,4,6,0,0,2,3] [12] [] t167209 = true := by
  decide +kernel
def t167208 : CertTree := (.conflictDup 0 3 8 11)
theorem t167208_ok : checkTreeNode 12 85 13 [1,7,9,0,11,4,6,0,12,2,3] [] [] t167208 = true := by
  decide +kernel
def t167207 : CertTree := (.branch false t191591 [(3,t191592),(8,t191593)])
theorem t167207_ok : checkTreeNode 12 85 13 [1,7,9,0,11,4,6,12,0,2,3] [] [] t167207 = true := by
  dsimp only [t167207, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t191591_ok,t191592_ok,t191593_ok]
  decide +kernel
def t167206 : CertTree := (.conflictDup 2 4 4 7)
theorem t167206_ok : checkTreeNode 12 85 13 [1,7,9,12,11,4,6,0,0,2,3] [] [] t167206 = true := by
  decide +kernel
def t167205 : CertTree := (.dual 48 [(2,p 0x5d72d0712830841478c41852082902),(1,p 0x2eb92838841868a41842082102),(2,p 0x2eb90838841868841842082102),(3,p 0x1744841c2908),(1,p 0x84202108)] [])
theorem t167205_ok : checkTreeNode 12 85 13 [1,7,9,0,11,4,6,0,0,2,3] [12] [] t167205 = true := by
  decide +kernel
def t167204 : CertTree := (.conflictDup 0 3 8 11)
theorem t167204_ok : checkTreeNode 12 85 13 [1,7,9,11,0,4,6,0,12,2,3] [] [] t167204 = true := by
  decide +kernel
def t167203 : CertTree := (.branch false t191588 [(4,t191589),(8,t191590)])
theorem t167203_ok : checkTreeNode 12 85 13 [1,7,9,11,0,4,6,12,0,2,3] [] [] t167203 = true := by
  dsimp only [t167203, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t191588_ok,t191589_ok,t191590_ok]
  decide +kernel
def t167202 : CertTree := (.conflictDup 1 3 4 6)
theorem t167202_ok : checkTreeNode 12 85 13 [1,7,9,11,12,4,6,0,0,2,3] [] [] t167202 = true := by
  decide +kernel
def t167201 : CertTree := (.dual 48 [(2,p 0x5d72d071283111ca40c51852882942),(1,p 0x175c941c420c3c62902946),(2,p 0xbae420e21061e3148),(3,p 0x5d121071a2948),(1,p 0x8420294a)] [])
theorem t167201_ok : checkTreeNode 12 85 13 [1,7,9,11,0,4,6,0,0,2,3] [12] [] t167201 = true := by
  decide +kernel
def t131510 : CertTree := (.conflictDup 6 8 8 10)
theorem t131510_ok : checkTreeNode 12 85 12 [1,8,0,0,0,4,6,7,11,2,3] [] [] t131510 = true := by
  decide +kernel
def t131509 : CertTree := (.dual 9998 [(833,p 0x2e5a502d2716930f2c418820c2),(3334,p 0x1218c6)] [])
theorem t131509_ok : checkTreeNode 12 85 12 [1,8,0,0,11,4,6,7,0,2,3] [] [] t131509 = true := by
  decide +kernel
def t131508 : CertTree := (.dual 9998 [(833,p 0x5cb4a05a4e2d262239482c418820c2),(3334,p 0x529418c6)] [])
theorem t131508_ok : checkTreeNode 12 85 12 [1,8,0,11,0,4,6,7,0,2,3] [] [] t131508 = true := by
  decide +kernel
def t131507 : CertTree := (.branch false t167270 [(3,t167271),(4,t167272),(8,t167273)])
theorem t131507_ok : checkTreeNode 12 85 12 [1,8,11,0,0,4,6,7,0,2,3] [] [] t131507 = true := by
  dsimp only [t131507, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t167270_ok,t167271_ok,t167272_ok,t167273_ok]
  decide +kernel
def t131506 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c44f34518828c2),(1,p 0x5cb4a04a4e3cd2c418820c2),(2,p 0x2e5a503cd24418820c2),(3,p 0x5a5234b1c318818c2),(1,p 0x162108)] [])
theorem t131506_ok : checkTreeNode 12 85 12 [1,8,0,0,0,4,6,7,0,2,3] [11] [] t131506 = true := by
  decide +kernel
def t131505 : CertTree := (.conflictDup 2 4 8 11)
theorem t131505_ok : checkTreeNode 12 85 12 [1,0,9,7,0,4,6,8,11,2,3] [] [] t131505 = true := by
  decide +kernel
def t131504 : CertTree := (.conflictDup 3 5 5 8)
theorem t131504_ok : checkTreeNode 12 85 12 [1,0,9,7,11,4,6,8,0,2,3] [] [] t131504 = true := by
  decide +kernel
def t131503 : CertTree := (.advance 0 2 t167269)
theorem t131503_ok : checkTreeNode 12 85 12 [1,11,9,7,0,4,6,8,0,2,3] [] [] t131503 = true := by
  dsimp only [t131503, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t167269_ok]
  decide +kernel
def t131502 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e252622394818a3162882),(1,p 0x2e5a5025271e314814a3122082),(2,p 0xb96940f18a4122082),(3,p 0x16948d14a40e1882),(1,p 0x14a50a1082)] [])
theorem t131502_ok : checkTreeNode 12 85 12 [1,0,9,7,0,4,6,8,0,2,3] [11] [] t131502 = true := by
  decide +kernel
def t131501 : CertTree := (.branch false t167265 [(1,t167266),(4,t167267),(7,t167268)])
theorem t131501_ok : checkTreeNode 12 85 12 [1,0,8,7,0,4,6,0,9,2,3] [] [] t131501 = true := by
  dsimp only [t131501, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t167265_ok,t167266_ok,t167267_ok,t167268_ok]
  decide +kernel
def t131500 : CertTree := (.branch false t167261 [(2,t167262),(4,t167263),(7,t167264)])
theorem t131500_ok : checkTreeNode 12 85 12 [1,8,0,7,0,4,6,0,11,2,3] [] [] t131500 = true := by
  dsimp only [t131500, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t167261_ok,t167262_ok,t167263_ok,t167264_ok]
  decide +kernel
def t131499 : CertTree := (.branch false t167257 [(2,t167258),(4,t167259),(8,t167260)])
theorem t131499_ok : checkTreeNode 12 85 12 [1,8,0,7,0,4,6,11,0,2,3] [] [] t131499 = true := by
  dsimp only [t131499, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t167257_ok,t167258_ok,t167259_ok,t167260_ok]
  decide +kernel
def t131498 : CertTree := (.branch false t167253 [(2,t167254),(7,t167255),(8,t167256)])
theorem t131498_ok : checkTreeNode 12 85 12 [1,8,0,7,11,4,6,0,0,2,3] [] [] t131498 = true := by
  dsimp only [t131498, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t167253_ok,t167254_ok,t167255_ok,t167256_ok]
  decide +kernel
def t131497 : CertTree := (.branch false t167249 [(4,t167250),(7,t167251),(8,t167252)])
theorem t131497_ok : checkTreeNode 12 85 12 [1,8,11,7,0,4,6,0,0,2,3] [] [] t131497 = true := by
  dsimp only [t131497, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t167249_ok,t167250_ok,t167251_ok,t167252_ok]
  decide +kernel
def t131496 : CertTree := (.dual 48 [(2,p 0xbae5a0e250622394834518828c2),(1,p 0xbae4a0e21061e31482c418820c2),(2,p 0xbae420e21061e314824418820c2),(3,p 0x5d121071a29481c318818c2),(1,p 0x8420294a)] [])
theorem t131496_ok : checkTreeNode 12 85 12 [1,8,0,7,0,4,6,0,0,2,3] [11] [] t131496 = true := by
  decide +kernel
def t131495 : CertTree := (.conflictDup 4 6 8 10)
theorem t131495_ok : checkTreeNode 12 85 12 [1,0,7,0,9,4,6,8,11,2,3] [] [] t131495 = true := by
  decide +kernel
def t131494 : CertTree := (.conflictDup 2 4 5 8)
theorem t131494_ok : checkTreeNode 12 85 12 [1,0,7,11,9,4,6,8,0,2,3] [] [] t131494 = true := by
  decide +kernel
def t131493 : CertTree := (.conflictDup 1 3 5 8)
theorem t131493_ok : checkTreeNode 12 85 12 [1,11,7,0,9,4,6,8,0,2,3] [] [] t131493 = true := by
  decide +kernel
def t131492 : CertTree := (.dual 48 [(2,p 0x2e5a502d2712930f1883162882),(1,p 0x172d2812938d1483122082),(2,p 0xb96940d1083122082),(3,p 0x5a5214840e1882),(1,p 0x10840a1082)] [])
theorem t131492_ok : checkTreeNode 12 85 12 [1,0,7,0,9,4,6,8,0,2,3] [11] [] t131492 = true := by
  decide +kernel
def t131491 : CertTree := (.conflictDup 2 4 8 11)
theorem t131491_ok : checkTreeNode 12 85 12 [1,0,7,9,0,4,6,8,11,2,3] [] [] t131491 = true := by
  decide +kernel
def t131490 : CertTree := (.dual 10 [(1,p 0x5cb4a05a4e2526162882)] [])
theorem t131490_ok : checkTreeNode 12 85 12 [1,0,7,9,11,4,6,8,0,2,3] [] [] t131490 = true := by
  decide +kernel
def t131489 : CertTree := (.conflictDup 1 3 5 8)
theorem t131489_ok : checkTreeNode 12 85 12 [1,11,7,9,0,4,6,8,0,2,3] [] [] t131489 = true := by
  decide +kernel
def t131488 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e252622394818a3162882),(1,p 0x2e5a5025271e314814a3122082),(2,p 0xb96940f18a4122082),(3,p 0x16948d14a40e1882),(1,p 0x14a50a1082)] [])
theorem t131488_ok : checkTreeNode 12 85 12 [1,0,7,9,0,4,6,8,0,2,3] [11] [] t131488 = true := by
  decide +kernel
def t131487 : CertTree := (.dual 48 [(2,p 0xf1883162882),(1,p 0xd1483122082),(2,p 0xd1083122082),(3,p 0x14840e1882),(1,p 0x10840a1082)] [])
theorem t131487_ok : checkTreeNode 12 85 12 [1,0,7,0,8,4,6,9,11,2,3] [] [] t131487 = true := by
  decide +kernel
def t131486 : CertTree := (.conflictDup 3 5 5 8)
theorem t131486_ok : checkTreeNode 12 85 12 [1,0,7,11,8,4,6,9,0,2,3] [] [] t131486 = true := by
  decide +kernel
def t131485 : CertTree := (.conflictDup 0 3 5 8)
theorem t131485_ok : checkTreeNode 12 85 12 [1,11,7,0,8,4,6,9,0,2,3] [] [] t131485 = true := by
  decide +kernel
def t131484 : CertTree := (.dual 48 [(2,p 0x2e5a502d2712930f1883162882),(1,p 0x172d2812938d1483122082),(2,p 0xb96940d1083122082),(3,p 0x5a5214840e1882),(1,p 0x10840a1082)] [])
theorem t131484_ok : checkTreeNode 12 85 12 [1,0,7,0,8,4,6,9,0,2,3] [11] [] t131484 = true := by
  decide +kernel
def t131483 : CertTree := (.branch false t167245 [(1,t167246),(4,t167247),(7,t167248)])
theorem t131483_ok : checkTreeNode 12 85 12 [1,0,7,8,0,4,6,0,9,2,3] [] [] t131483 = true := by
  dsimp only [t131483, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t167245_ok,t167246_ok,t167247_ok,t167248_ok]
  decide +kernel
def t131482 : CertTree := (.conflictDup 0 3 8 11)
theorem t131482_ok : checkTreeNode 12 85 12 [1,8,7,0,0,4,6,0,11,2,3] [] [] t131482 = true := by
  decide +kernel
def t131481 : CertTree := (.branch false t167241 [(3,t167242),(4,t167243),(8,t167244)])
theorem t131481_ok : checkTreeNode 12 85 12 [1,8,7,0,0,4,6,11,0,2,3] [] [] t131481 = true := by
  dsimp only [t131481, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t167241_ok,t167242_ok,t167243_ok,t167244_ok]
  decide +kernel
def t131480 : CertTree := (.conflictDup 1 3 4 6)
theorem t131480_ok : checkTreeNode 12 85 12 [1,8,7,0,11,4,6,0,0,2,3] [] [] t131480 = true := by
  decide +kernel
def t131479 : CertTree := (.branch false t167237 [(4,t167238),(7,t167239),(8,t167240)])
theorem t131479_ok : checkTreeNode 12 85 12 [1,8,7,11,0,4,6,0,0,2,3] [] [] t131479 = true := by
  dsimp only [t131479, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t167237_ok,t167238_ok,t167239_ok,t167240_ok]
  decide +kernel
def t131478 : CertTree := (.dual 48 [(2,p 0xbae5a0e25062278c41852082902),(1,p 0xbae4a0e21061e68a41842082102),(2,p 0xbae420e21061e68841842082102),(3,p 0x5d121071a2908),(1,p 0x2108162108)] [])
theorem t131478_ok : checkTreeNode 12 85 12 [1,8,7,0,0,4,6,0,0,2,3] [11] [] t131478 = true := by
  decide +kernel
def t131477 : CertTree := (.dual 48 [(2,p 0x44f34518828c2),(1,p 0x3cd2c418820c2),(2,p 0x3cd24418820c2),(3,p 0x34b1c318818c2),(1,p 0x162108)] [])
theorem t131477_ok : checkTreeNode 12 85 12 [1,7,0,0,0,4,6,9,11,2,3] [] [] t131477 = true := by
  decide +kernel
def t131476 : CertTree := (.conflictDup 4 6 6 8)
theorem t131476_ok : checkTreeNode 12 85 12 [1,7,0,0,11,4,6,9,0,2,3] [] [] t131476 = true := by
  decide +kernel
def t131475 : CertTree := (.branch false t167233 [(2,t167234),(4,t167235),(8,t167236)])
theorem t131475_ok : checkTreeNode 12 85 12 [1,7,0,11,0,4,6,9,0,2,3] [] [] t131475 = true := by
  dsimp only [t131475, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t167233_ok,t167234_ok,t167235_ok,t167236_ok]
  decide +kernel
def t131474 : CertTree := (.conflictDup 0 3 5 8)
theorem t131474_ok : checkTreeNode 12 85 12 [1,7,11,0,0,4,6,9,0,2,3] [] [] t131474 = true := by
  decide +kernel
def t131473 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c44f34518828c2),(1,p 0x5cb4a04a4e3cd2c418820c2),(2,p 0x2e5a503cd24418820c2),(3,p 0x5a5234b1c318818c2),(1,p 0x162108)] [])
theorem t131473_ok : checkTreeNode 12 85 12 [1,7,0,0,0,4,6,9,0,2,3] [11] [] t131473 = true := by
  decide +kernel
def t131472 : CertTree := (.conflictDup 4 6 8 10)
theorem t131472_ok : checkTreeNode 12 85 12 [1,7,0,0,9,4,6,0,11,2,3] [] [] t131472 = true := by
  decide +kernel
def t131471 : CertTree := (.branch false t167229 [(2,t167230),(3,t167231),(8,t167232)])
theorem t131471_ok : checkTreeNode 12 85 12 [1,7,0,0,9,4,6,11,0,2,3] [] [] t131471 = true := by
  dsimp only [t131471, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t167229_ok,t167230_ok,t167231_ok,t167232_ok]
  decide +kernel
def t131470 : CertTree := (.branch false t167225 [(2,t167226),(7,t167227),(8,t167228)])
theorem t131470_ok : checkTreeNode 12 85 12 [1,7,0,11,9,4,6,0,0,2,3] [] [] t131470 = true := by
  dsimp only [t131470, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t167225_ok,t167226_ok,t167227_ok,t167228_ok]
  decide +kernel
def t131469 : CertTree := (.conflictDup 0 3 4 7)
theorem t131469_ok : checkTreeNode 12 85 12 [1,7,11,0,9,4,6,0,0,2,3] [] [] t131469 = true := by
  decide +kernel
def t131468 : CertTree := (.dual 48 [(2,p 0xbae5a0e250610828f34518828c2),(1,p 0x5d7250710830d2c418820c2),(2,p 0x5d7210710830d24418820c2),(3,p 0x2e890838b1c318818c2),(1,p 0x84202108)] [])
theorem t131468_ok : checkTreeNode 12 85 12 [1,7,0,0,9,4,6,0,0,2,3] [11] [] t131468 = true := by
  decide +kernel
def t131467 : CertTree := (.branch false t167221 [(2,t167222),(4,t167223),(7,t167224)])
theorem t131467_ok : checkTreeNode 12 85 12 [1,7,0,9,0,4,6,0,11,2,3] [] [] t131467 = true := by
  dsimp only [t131467, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t167221_ok,t167222_ok,t167223_ok,t167224_ok]
  decide +kernel
def t131466 : CertTree := (.branch false t167217 [(2,t167218),(4,t167219),(8,t167220)])
theorem t131466_ok : checkTreeNode 12 85 12 [1,7,0,9,0,4,6,11,0,2,3] [] [] t131466 = true := by
  dsimp only [t131466, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t167217_ok,t167218_ok,t167219_ok,t167220_ok]
  decide +kernel
def t131465 : CertTree := (.branch false t167213 [(2,t167214),(7,t167215),(8,t167216)])
theorem t131465_ok : checkTreeNode 12 85 12 [1,7,0,9,11,4,6,0,0,2,3] [] [] t131465 = true := by
  dsimp only [t131465, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t167213_ok,t167214_ok,t167215_ok,t167216_ok]
  decide +kernel
def t131464 : CertTree := (.branch false t167209 [(4,t167210),(7,t167211),(8,t167212)])
theorem t131464_ok : checkTreeNode 12 85 12 [1,7,11,9,0,4,6,0,0,2,3] [] [] t131464 = true := by
  dsimp only [t131464, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t167209_ok,t167210_ok,t167211_ok,t167212_ok]
  decide +kernel
def t131463 : CertTree := (.dual 48 [(2,p 0xbae5a0e250622394834518828c2),(1,p 0xbae4a0e21061e31482c418820c2),(2,p 0xbae420e21061e314824418820c2),(3,p 0x5d121071a29481c318818c2),(1,p 0x8420294a)] [])
theorem t131463_ok : checkTreeNode 12 85 12 [1,7,0,9,0,4,6,0,0,2,3] [11] [] t131463 = true := by
  decide +kernel
def t131462 : CertTree := (.conflictDup 1 3 8 11)
theorem t131462_ok : checkTreeNode 12 85 12 [1,7,9,0,0,4,6,0,11,2,3] [] [] t131462 = true := by
  decide +kernel
def t131461 : CertTree := (.conflictDup 0 3 6 8)
theorem t131461_ok : checkTreeNode 12 85 12 [1,7,9,0,0,4,6,11,0,2,3] [] [] t131461 = true := by
  decide +kernel
def t131460 : CertTree := (.branch false t167205 [(3,t167206),(7,t167207),(8,t167208)])
theorem t131460_ok : checkTreeNode 12 85 12 [1,7,9,0,11,4,6,0,0,2,3] [] [] t131460 = true := by
  dsimp only [t131460, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t167205_ok,t167206_ok,t167207_ok,t167208_ok]
  decide +kernel
def t131459 : CertTree := (.branch false t167201 [(4,t167202),(7,t167203),(8,t167204)])
theorem t131459_ok : checkTreeNode 12 85 12 [1,7,9,11,0,4,6,0,0,2,3] [] [] t131459 = true := by
  dsimp only [t131459, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t167201_ok,t167202_ok,t167203_ok,t167204_ok]
  decide +kernel
def t131458 : CertTree := (.dual 48 [(2,p 0xbae5a0e25062278c41852082902),(1,p 0xbae4a0e21061e68a41842082102),(2,p 0xbae420e21061e68841842082102),(3,p 0x5d121071a2908),(1,p 0x2108162108)] [])
theorem t131458_ok : checkTreeNode 12 85 12 [1,7,9,0,0,4,6,0,0,2,3] [11] [] t131458 = true := by
  decide +kernel
def t93391 : CertTree := (.branch false t131506 [(2,t131507),(3,t131508),(4,t131509),(8,t131510)])
theorem t93391_ok : checkTreeNode 12 85 11 [1,8,0,0,0,4,6,7,0,2,3] [] [] t93391 = true := by
  dsimp only [t93391, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t131506_ok,t131507_ok,t131508_ok,t131509_ok,t131510_ok]
  decide +kernel
def t93390 : CertTree := (.branch false t131502 [(1,t131503),(4,t131504),(8,t131505)])
theorem t93390_ok : checkTreeNode 12 85 11 [1,0,9,7,0,4,6,8,0,2,3] [] [] t93390 = true := by
  dsimp only [t93390, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t131502_ok,t131503_ok,t131504_ok,t131505_ok]
  decide +kernel
def t93389 : CertTree := (.advance 8 10 t131501)
theorem t93389_ok : checkTreeNode 12 85 11 [1,0,8,7,0,4,6,0,9,2,3] [] [] t93389 = true := by
  dsimp only [t93389, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t131501_ok]
  decide +kernel
def t93388 : CertTree := (.branch false t131496 [(2,t131497),(4,t131498),(7,t131499),(8,t131500)])
theorem t93388_ok : checkTreeNode 12 85 11 [1,8,0,7,0,4,6,0,0,2,3] [] [] t93388 = true := by
  dsimp only [t93388, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t131496_ok,t131497_ok,t131498_ok,t131499_ok,t131500_ok]
  decide +kernel
def t93387 : CertTree := (.branch false t131492 [(1,t131493),(3,t131494),(8,t131495)])
theorem t93387_ok : checkTreeNode 12 85 11 [1,0,7,0,9,4,6,8,0,2,3] [] [] t93387 = true := by
  dsimp only [t93387, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t131492_ok,t131493_ok,t131494_ok,t131495_ok]
  decide +kernel
def t93386 : CertTree := (.branch false t131488 [(1,t131489),(4,t131490),(8,t131491)])
theorem t93386_ok : checkTreeNode 12 85 11 [1,0,7,9,0,4,6,8,0,2,3] [] [] t93386 = true := by
  dsimp only [t93386, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t131488_ok,t131489_ok,t131490_ok,t131491_ok]
  decide +kernel
def t93385 : CertTree := (.branch false t131484 [(1,t131485),(3,t131486),(8,t131487)])
theorem t93385_ok : checkTreeNode 12 85 11 [1,0,7,0,8,4,6,9,0,2,3] [] [] t93385 = true := by
  dsimp only [t93385, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t131484_ok,t131485_ok,t131486_ok,t131487_ok]
  decide +kernel
def t93384 : CertTree := (.advance 8 10 t131483)
theorem t93384_ok : checkTreeNode 12 85 11 [1,0,7,8,0,4,6,0,9,2,3] [] [] t93384 = true := by
  dsimp only [t93384, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t131483_ok]
  decide +kernel
def t93383 : CertTree := (.branch false t131478 [(3,t131479),(4,t131480),(7,t131481),(8,t131482)])
theorem t93383_ok : checkTreeNode 12 85 11 [1,8,7,0,0,4,6,0,0,2,3] [] [] t93383 = true := by
  dsimp only [t93383, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t131478_ok,t131479_ok,t131480_ok,t131481_ok,t131482_ok]
  decide +kernel
def t93382 : CertTree := (.branch false t131473 [(2,t131474),(3,t131475),(4,t131476),(8,t131477)])
theorem t93382_ok : checkTreeNode 12 85 11 [1,7,0,0,0,4,6,9,0,2,3] [] [] t93382 = true := by
  dsimp only [t93382, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t131473_ok,t131474_ok,t131475_ok,t131476_ok,t131477_ok]
  decide +kernel
def t93381 : CertTree := (.branch false t131468 [(2,t131469),(3,t131470),(7,t131471),(8,t131472)])
theorem t93381_ok : checkTreeNode 12 85 11 [1,7,0,0,9,4,6,0,0,2,3] [] [] t93381 = true := by
  dsimp only [t93381, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t131468_ok,t131469_ok,t131470_ok,t131471_ok,t131472_ok]
  decide +kernel
def t93380 : CertTree := (.branch false t131463 [(2,t131464),(4,t131465),(7,t131466),(8,t131467)])
theorem t93380_ok : checkTreeNode 12 85 11 [1,7,0,9,0,4,6,0,0,2,3] [] [] t93380 = true := by
  dsimp only [t93380, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t131463_ok,t131464_ok,t131465_ok,t131466_ok,t131467_ok]
  decide +kernel
def t93379 : CertTree := (.branch false t131458 [(3,t131459),(4,t131460),(7,t131461),(8,t131462)])
theorem t93379_ok : checkTreeNode 12 85 11 [1,7,9,0,0,4,6,0,0,2,3] [] [] t93379 = true := by
  dsimp only [t93379, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t131458_ok,t131459_ok,t131460_ok,t131461_ok,t131462_ok]
  decide +kernel
def t56745 : CertTree := (.dual 48 [(2,p 0x44f1883162882),(1,p 0x3cd1483122082),(2,p 0x3cd1083122082),(3,p 0xd14840e1882),(1,p 0xb10840a1082)] [])
theorem t56745_ok : checkTreeNode 12 85 10 [1,0,8,0,0,4,6,7,9,2,3] [] [] t56745 = true := by
  decide +kernel
def t56744 : CertTree := (.conflictDup 4 6 6 8)
theorem t56744_ok : checkTreeNode 12 85 10 [1,0,8,0,9,4,6,7,0,2,3] [] [] t56744 = true := by
  decide +kernel
def t56743 : CertTree := (.conflictDup 2 4 5 8)
theorem t56743_ok : checkTreeNode 12 85 10 [1,0,8,9,0,4,6,7,0,2,3] [] [] t56743 = true := by
  decide +kernel
def t56742 : CertTree := (.conflictDup 1 3 5 8)
theorem t56742_ok : checkTreeNode 12 85 10 [1,9,8,0,0,4,6,7,0,2,3] [] [] t56742 = true := by
  decide +kernel
def t56741 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c44f1883162882),(1,p 0x5cb4a04a4e3cd1483122082),(2,p 0x2e5a503cd1083122082),(3,p 0x16948d14840e1882),(1,p 0xb10840a1082)] [])
theorem t56741_ok : checkTreeNode 12 85 10 [1,0,8,0,0,4,6,7,0,2,3] [9] [] t56741 = true := by
  decide +kernel
def t56740 : CertTree := (.advance 5 7 t93391)
theorem t56740_ok : checkTreeNode 12 85 10 [1,8,0,0,0,4,6,7,0,2,3] [] [] t56740 = true := by
  dsimp only [t56740, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t93391_ok]
  decide +kernel
def t56739 : CertTree := (.conflictDup 4 6 8 10)
theorem t56739_ok : checkTreeNode 12 85 10 [1,0,8,0,7,4,6,0,9,2,3] [] [] t56739 = true := by
  decide +kernel
def t56738 : CertTree := (.dual 10005 [(667,p 0x5cb4a05a4e2d261692911c831a3082),(1666,p 0xa1082)] [])
theorem t56738_ok : checkTreeNode 12 85 10 [1,0,8,0,7,4,6,9,0,2,3] [] [] t56738 = true := by
  decide +kernel
def t56737 : CertTree := (.conflictDup 2 4 4 7)
theorem t56737_ok : checkTreeNode 12 85 10 [1,0,8,9,7,4,6,0,0,2,3] [] [] t56737 = true := by
  decide +kernel
def t56736 : CertTree := (.conflictDup 0 2 5 7)
theorem t56736_ok : checkTreeNode 12 85 10 [1,9,8,0,7,4,6,0,0,2,3] [] [] t56736 = true := by
  decide +kernel
def t56735 : CertTree := (.dual 48 [(2,p 0xbae5a0e250610828f1883162882),(1,p 0x5d7250710830d1483122082),(2,p 0x5d7210710830d1083122082),(3,p 0xba2420e14840e1882),(1,p 0x421010840a1082)] [])
theorem t56735_ok : checkTreeNode 12 85 10 [1,0,8,0,7,4,6,0,0,2,3] [9] [] t56735 = true := by
  decide +kernel
def t56734 : CertTree := (.conflictDup 6 8 8 11)
theorem t56734_ok : checkTreeNode 12 85 10 [1,0,0,7,0,4,6,8,9,2,3] [] [] t56734 = true := by
  decide +kernel
def t56733 : CertTree := (.dual 10 [(1,p 0x172d281693894986962882)] [])
theorem t56733_ok : checkTreeNode 12 85 10 [1,0,0,7,9,4,6,8,0,2,3] [] [] t56733 = true := by
  decide +kernel
def t56732 : CertTree := (.advance 5 7 t93390)
theorem t56732_ok : checkTreeNode 12 85 10 [1,0,9,7,0,4,6,8,0,2,3] [] [] t56732 = true := by
  dsimp only [t56732, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t93390_ok]
  decide +kernel
def t56731 : CertTree := (.conflictDup 0 2 5 7)
theorem t56731_ok : checkTreeNode 12 85 10 [1,9,0,7,0,4,6,8,0,2,3] [] [] t56731 = true := by
  decide +kernel
def t56730 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c4472906962882),(1,p 0x5cb4a04a4e3c62905922082),(2,p 0x2e5a503c62904922082),(3,p 0x5a5234529038e1882),(1,p 0x14a50a1082)] [])
theorem t56730_ok : checkTreeNode 12 85 10 [1,0,0,7,0,4,6,8,0,2,3] [9] [] t56730 = true := by
  decide +kernel
def t56729 : CertTree := (.advance 5 7 t93389)
theorem t56729_ok : checkTreeNode 12 85 10 [1,0,8,7,0,4,6,0,9,2,3] [] [] t56729 = true := by
  dsimp only [t56729, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t93389_ok]
  decide +kernel
def t56728 : CertTree := (.conflictDup 2 4 6 8)
theorem t56728_ok : checkTreeNode 12 85 10 [1,0,8,7,0,4,6,9,0,2,3] [] [] t56728 = true := by
  decide +kernel
def t56727 : CertTree := (.dual 48 [(2,p 0x175cb41c4a0c2105162882),(1,p 0xbae4a0e2106122082),(2,p 0xbae420e2106122082),(3,p 0x5d121070e1882),(1,p 0x21080a1082)] [])
theorem t56727_ok : checkTreeNode 12 85 10 [1,0,8,7,9,4,6,0,0,2,3] [] [] t56727 = true := by
  decide +kernel
def t56726 : CertTree := (.conflictDup 0 2 5 7)
theorem t56726_ok : checkTreeNode 12 85 10 [1,9,8,7,0,4,6,0,0,2,3] [] [] t56726 = true := by
  decide +kernel
def t56725 : CertTree := (.dual 48 [(2,p 0xbae5a0e250622394818a3162882),(1,p 0xbae4a0e21061e314814a3122082),(2,p 0x5d7210710830f18a4122082),(3,p 0x2e890838d14a40e1882),(1,p 0x421014a50a1082)] [])
theorem t56725_ok : checkTreeNode 12 85 10 [1,0,8,7,0,4,6,0,0,2,3] [9] [] t56725 = true := by
  decide +kernel
def t56724 : CertTree := (.advance 5 7 t93388)
theorem t56724_ok : checkTreeNode 12 85 10 [1,8,0,7,0,4,6,0,0,2,3] [] [] t56724 = true := by
  dsimp only [t56724, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t93388_ok]
  decide +kernel
def t56723 : CertTree := (.conflictDup 6 8 8 11)
theorem t56723_ok : checkTreeNode 12 85 10 [1,0,7,0,0,4,6,8,9,2,3] [] [] t56723 = true := by
  decide +kernel
def t56722 : CertTree := (.advance 5 7 t93387)
theorem t56722_ok : checkTreeNode 12 85 10 [1,0,7,0,9,4,6,8,0,2,3] [] [] t56722 = true := by
  dsimp only [t56722, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t93387_ok]
  decide +kernel
def t56721 : CertTree := (.advance 5 7 t93386)
theorem t56721_ok : checkTreeNode 12 85 10 [1,0,7,9,0,4,6,8,0,2,3] [] [] t56721 = true := by
  dsimp only [t56721, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t93386_ok]
  decide +kernel
def t56720 : CertTree := (.conflictDup 0 2 5 7)
theorem t56720_ok : checkTreeNode 12 85 10 [1,9,7,0,0,4,6,8,0,2,3] [] [] t56720 = true := by
  decide +kernel
def t56719 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c44f1883162882),(1,p 0x5cb4a04a4e3cd1483122082),(2,p 0x2e5a503cd1083122082),(3,p 0x16948d14840e1882),(1,p 0xb10840a1082)] [])
theorem t56719_ok : checkTreeNode 12 85 10 [1,0,7,0,0,4,6,8,0,2,3] [9] [] t56719 = true := by
  decide +kernel
def t56718 : CertTree := (.dual 10005 [(417,p 0x2e5a0e2d061682911c831a3082),(277,p 0x10840d10830a1082),(2639,p 0x421010840a1082)] [])
theorem t56718_ok : checkTreeNode 12 85 10 [1,0,7,0,8,4,6,0,9,2,3] [] [] t56718 = true := by
  decide +kernel
def t56717 : CertTree := (.advance 5 7 t93385)
theorem t56717_ok : checkTreeNode 12 85 10 [1,0,7,0,8,4,6,9,0,2,3] [] [] t56717 = true := by
  dsimp only [t56717, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t93385_ok]
  decide +kernel
def t56716 : CertTree := (.dual 48 [(2,p 0x175cb41c4a0c2105162882),(1,p 0xbae4a0e2106122082),(2,p 0xbae420e2106122082),(3,p 0x5d121070e1882),(1,p 0x21080a1082)] [])
theorem t56716_ok : checkTreeNode 12 85 10 [1,0,7,9,8,4,6,0,0,2,3] [] [] t56716 = true := by
  decide +kernel
def t56715 : CertTree := (.conflictDup 0 2 5 7)
theorem t56715_ok : checkTreeNode 12 85 10 [1,9,7,0,8,4,6,0,0,2,3] [] [] t56715 = true := by
  decide +kernel
def t56714 : CertTree := (.dual 48 [(2,p 0xbae5a0e250610828f1883162882),(1,p 0x5d7250710830d1483122082),(2,p 0x5d7210710830d1083122082),(3,p 0xba2420e14840e1882),(1,p 0x421010840a1082)] [])
theorem t56714_ok : checkTreeNode 12 85 10 [1,0,7,0,8,4,6,0,0,2,3] [9] [] t56714 = true := by
  decide +kernel
def t56713 : CertTree := (.advance 5 7 t93384)
theorem t56713_ok : checkTreeNode 12 85 10 [1,0,7,8,0,4,6,0,9,2,3] [] [] t56713 = true := by
  dsimp only [t56713, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t93384_ok]
  decide +kernel
def t56712 : CertTree := (.conflictDup 2 4 6 8)
theorem t56712_ok : checkTreeNode 12 85 10 [1,0,7,8,0,4,6,9,0,2,3] [] [] t56712 = true := by
  decide +kernel
def t56711 : CertTree := (.dual 10000 [(408,p 0x2eb96838b418520a21041a3082),(510,p 0xba2420e21060e1882),(919,p 0x5d121070e1882),(102,p 0x21080a1082)] [])
theorem t56711_ok : checkTreeNode 12 85 10 [1,0,7,8,9,4,6,0,0,2,3] [] [] t56711 = true := by
  decide +kernel
def t56710 : CertTree := (.conflictDup 0 2 5 7)
theorem t56710_ok : checkTreeNode 12 85 10 [1,9,7,8,0,4,6,0,0,2,3] [] [] t56710 = true := by
  decide +kernel
def t56709 : CertTree := (.dual 48 [(2,p 0xbae5a0e250622394818a3162882),(1,p 0xbae4a0e21061e314814a3122082),(2,p 0x5d7210710830f18a4122082),(3,p 0x2e890838d14a40e1882),(1,p 0x421014a50a1082)] [])
theorem t56709_ok : checkTreeNode 12 85 10 [1,0,7,8,0,4,6,0,0,2,3] [9] [] t56709 = true := by
  decide +kernel
def t56708 : CertTree := (.advance 5 7 t93383)
theorem t56708_ok : checkTreeNode 12 85 10 [1,8,7,0,0,4,6,0,0,2,3] [] [] t56708 = true := by
  dsimp only [t56708, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t93383_ok]
  decide +kernel
def t56707 : CertTree := (.dual 1 [(1,p 0x842059218c6)] [])
theorem t56707_ok : checkTreeNode 12 85 10 [1,7,0,0,0,4,6,0,9,2,3] [] [] t56707 = true := by
  decide +kernel
def t56706 : CertTree := (.advance 5 7 t93382)
theorem t56706_ok : checkTreeNode 12 85 10 [1,7,0,0,0,4,6,9,0,2,3] [] [] t56706 = true := by
  dsimp only [t56706, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t93382_ok]
  decide +kernel
def t56705 : CertTree := (.advance 5 7 t93381)
theorem t56705_ok : checkTreeNode 12 85 10 [1,7,0,0,9,4,6,0,0,2,3] [] [] t56705 = true := by
  dsimp only [t56705, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t93381_ok]
  decide +kernel
def t56704 : CertTree := (.advance 5 7 t93380)
theorem t56704_ok : checkTreeNode 12 85 10 [1,7,0,9,0,4,6,0,0,2,3] [] [] t56704 = true := by
  dsimp only [t56704, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t93380_ok]
  decide +kernel
def t56703 : CertTree := (.advance 5 7 t93379)
theorem t56703_ok : checkTreeNode 12 85 10 [1,7,9,0,0,4,6,0,0,2,3] [] [] t56703 = true := by
  dsimp only [t56703, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t93379_ok]
  decide +kernel
def t56702 : CertTree := (.dual 48 [(2,p 0x175cb41c4a0c44f34518828c2),(1,p 0x175c941c420c3cd2c418820c2),(2,p 0x175c841c420c3cd24418820c2),(3,p 0xba2420e34b1c318818c2),(1,p 0x2108162108)] [])
theorem t56702_ok : checkTreeNode 12 85 10 [1,7,0,0,0,4,6,0,0,2,3] [9] [] t56702 = true := by
  decide +kernel
def t30344 : CertTree := (.conflictDup 6 8 8 11)
theorem t30344_ok : checkTreeNode 12 85 9 [1,0,0,0,0,4,6,7,8,2,3] [] [] t30344 = true := by
  decide +kernel
def t30343 : CertTree := (.dual 10005 [(667,p 0xb96940b49c5a4c2d252279a3082),(1333,p 0x38a1082),(333,p 0xa1082)] [])
theorem t30343_ok : checkTreeNode 12 85 9 [1,0,0,0,8,4,6,7,0,2,3] [] [] t30343 = true := by
  decide +kernel
def t30342 : CertTree := (.dual 10000 [(417,p 0xb96940b49c5a4c4482907962882),(416,p 0xb96940b49c5a4c4482906922082),(417,p 0x529438a1082),(1667,p 0x38a1082)] [])
theorem t30342_ok : checkTreeNode 12 85 9 [1,0,0,8,0,4,6,7,0,2,3] [] [] t30342 = true := by
  decide +kernel
def t30341 : CertTree := (.branch false t56741 [(1,t56742),(3,t56743),(4,t56744),(8,t56745)])
theorem t30341_ok : checkTreeNode 12 85 9 [1,0,8,0,0,4,6,7,0,2,3] [] [] t30341 = true := by
  dsimp only [t30341, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t56741_ok,t56742_ok,t56743_ok,t56744_ok,t56745_ok]
  decide +kernel
def t30340 : CertTree := (.advance 0 2 t56740)
theorem t30340_ok : checkTreeNode 12 85 9 [1,8,0,0,0,4,6,7,0,2,3] [] [] t30340 = true := by
  dsimp only [t30340, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t56740_ok]
  decide +kernel
def t30339 : CertTree := (.dual 48 [(2,p 0x172d2816938949889e6962882),(1,p 0xb96940949c79a5922082),(2,p 0x5cb4a079a4922082),(3,p 0xb4a469638e1882),(1,p 0xb10840a1082)] [])
theorem t30339_ok : checkTreeNode 12 85 9 [1,0,0,0,0,4,6,7,0,2,3] [8] [] t30339 = true := by
  decide +kernel
def t30338 : CertTree := (.conflictDup 5 7 8 10)
theorem t30338_ok : checkTreeNode 12 85 9 [1,0,0,0,7,4,6,0,8,2,3] [] [] t30338 = true := by
  decide +kernel
def t30337 : CertTree := (.dual 10005 [(667,p 0xb96940b49c5a4c2d252279a3082),(1333,p 0x38a1082),(333,p 0xa1082)] [])
theorem t30337_ok : checkTreeNode 12 85 9 [1,0,0,0,7,4,6,8,0,2,3] [] [] t30337 = true := by
  decide +kernel
def t30336 : CertTree := (.dual 9998 [(333,p 0xbae5a0e2d0610828841079a3082),(1223,p 0x2e890838841848e1882),(777,p 0x1744841c38a1082),(111,p 0x21080a1082)] [])
theorem t30336_ok : checkTreeNode 12 85 9 [1,0,0,8,7,4,6,0,0,2,3] [] [] t30336 = true := by
  decide +kernel
def t30335 : CertTree := (.branch false t56735 [(1,t56736),(3,t56737),(7,t56738),(8,t56739)])
theorem t30335_ok : checkTreeNode 12 85 9 [1,0,8,0,7,4,6,0,0,2,3] [] [] t30335 = true := by
  dsimp only [t30335, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t56735_ok,t56736_ok,t56737_ok,t56738_ok,t56739_ok]
  decide +kernel
def t30334 : CertTree := (.dual 1 [(1,p 0x1321081218c6)] [])
theorem t30334_ok : checkTreeNode 12 85 9 [1,8,0,0,7,4,6,0,0,2,3] [] [] t30334 = true := by
  decide +kernel
def t30333 : CertTree := (.dual 48 [(2,p 0x175cb41c4a0c21051e6962882),(1,p 0xbae4a0e21061a5922082),(2,p 0xbae420e21061a4922082),(3,p 0x5d121071638e1882),(1,p 0x421010840a1082)] [])
theorem t30333_ok : checkTreeNode 12 85 9 [1,0,0,0,7,4,6,0,0,2,3] [8] [] t30333 = true := by
  decide +kernel
def t30332 : CertTree := (.conflictDup 5 7 8 10)
theorem t30332_ok : checkTreeNode 12 85 9 [1,0,0,7,0,4,6,0,8,2,3] [] [] t30332 = true := by
  decide +kernel
def t30331 : CertTree := (.branch false t56730 [(1,t56731),(2,t56732),(4,t56733),(8,t56734)])
theorem t30331_ok : checkTreeNode 12 85 9 [1,0,0,7,0,4,6,8,0,2,3] [] [] t30331 = true := by
  dsimp only [t30331, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t56730_ok,t56731_ok,t56732_ok,t56733_ok,t56734_ok]
  decide +kernel
def t30330 : CertTree := (.dual 9998 [(333,p 0xbae5a0e2d0610828841079a3082),(1223,p 0x2e890838841848e1882),(777,p 0x1744841c38a1082),(111,p 0x21080a1082)] [])
theorem t30330_ok : checkTreeNode 12 85 9 [1,0,0,7,8,4,6,0,0,2,3] [] [] t30330 = true := by
  decide +kernel
def t30329 : CertTree := (.branch false t56725 [(1,t56726),(4,t56727),(7,t56728),(8,t56729)])
theorem t30329_ok : checkTreeNode 12 85 9 [1,0,8,7,0,4,6,0,0,2,3] [] [] t30329 = true := by
  dsimp only [t30329, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t56725_ok,t56726_ok,t56727_ok,t56728_ok,t56729_ok]
  decide +kernel
def t30328 : CertTree := (.advance 0 2 t56724)
theorem t30328_ok : checkTreeNode 12 85 9 [1,8,0,7,0,4,6,0,0,2,3] [] [] t30328 = true := by
  dsimp only [t30328, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t56724_ok]
  decide +kernel
def t30327 : CertTree := (.dual 48 [(2,p 0x175cb41c4a0c4472906962882),(1,p 0x175c941c420c3c62905922082),(2,p 0x175c841c420c3c62904922082),(3,p 0xba2420e34529038e1882),(1,p 0x421014a50a1082)] [])
theorem t30327_ok : checkTreeNode 12 85 9 [1,0,0,7,0,4,6,0,0,2,3] [8] [] t30327 = true := by
  decide +kernel
def t30326 : CertTree := (.conflictDup 5 7 8 10)
theorem t30326_ok : checkTreeNode 12 85 9 [1,0,7,0,0,4,6,0,8,2,3] [] [] t30326 = true := by
  decide +kernel
def t30325 : CertTree := (.branch false t56719 [(1,t56720),(3,t56721),(4,t56722),(8,t56723)])
theorem t30325_ok : checkTreeNode 12 85 9 [1,0,7,0,0,4,6,8,0,2,3] [] [] t30325 = true := by
  dsimp only [t30325, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t56719_ok,t56720_ok,t56721_ok,t56722_ok,t56723_ok]
  decide +kernel
def t30324 : CertTree := (.branch false t56714 [(1,t56715),(3,t56716),(7,t56717),(8,t56718)])
theorem t30324_ok : checkTreeNode 12 85 9 [1,0,7,0,8,4,6,0,0,2,3] [] [] t30324 = true := by
  dsimp only [t30324, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t56714_ok,t56715_ok,t56716_ok,t56717_ok,t56718_ok]
  decide +kernel
def t30323 : CertTree := (.branch false t56709 [(1,t56710),(4,t56711),(7,t56712),(8,t56713)])
theorem t30323_ok : checkTreeNode 12 85 9 [1,0,7,8,0,4,6,0,0,2,3] [] [] t30323 = true := by
  dsimp only [t30323, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t56709_ok,t56710_ok,t56711_ok,t56712_ok,t56713_ok]
  decide +kernel
def t30322 : CertTree := (.advance 0 2 t56708)
theorem t30322_ok : checkTreeNode 12 85 9 [1,8,7,0,0,4,6,0,0,2,3] [] [] t30322 = true := by
  dsimp only [t30322, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t56708_ok]
  decide +kernel
def t30321 : CertTree := (.dual 48 [(2,p 0x175cb41c4a0c44f1883162882),(1,p 0x175c941c420c3cd1483122082),(2,p 0x175c841c420c3cd1083122082),(3,p 0x2e890838d14840e1882),(1,p 0x10840b10840a1082)] [])
theorem t30321_ok : checkTreeNode 12 85 9 [1,0,7,0,0,4,6,0,0,2,3] [8] [] t30321 = true := by
  decide +kernel
def t30320 : CertTree := (.branch false t56702 [(2,t56703),(3,t56704),(4,t56705),(7,t56706),(8,t56707)])
theorem t30320_ok : checkTreeNode 12 85 9 [1,7,0,0,0,4,6,0,0,2,3] [] [] t30320 = true := by
  dsimp only [t30320, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t56702_ok,t56703_ok,t56704_ok,t56705_ok,t56706_ok,t56707_ok]
  decide +kernel
def t15320 : CertTree := (.dual 9998 [(833,p 0xb96838b41879e6922082),(834,p 0x69238a1082),(1666,p 0x59238a1082)] [])
theorem t15320_ok : checkTreeNode 12 85 8 [1,0,0,0,0,4,6,0,7,2,3] [] [] t15320 = true := by
  decide +kernel
def t15319 : CertTree := (.branch false t30339 [(1,t30340),(2,t30341),(3,t30342),(4,t30343),(8,t30344)])
theorem t15319_ok : checkTreeNode 12 85 8 [1,0,0,0,0,4,6,7,0,2,3] [] [] t15319 = true := by
  dsimp only [t15319, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t30339_ok,t30340_ok,t30341_ok,t30342_ok,t30343_ok,t30344_ok]
  decide +kernel
def t15318 : CertTree := (.branch false t30333 [(1,t30334),(2,t30335),(3,t30336),(7,t30337),(8,t30338)])
theorem t15318_ok : checkTreeNode 12 85 8 [1,0,0,0,7,4,6,0,0,2,3] [] [] t15318 = true := by
  dsimp only [t15318, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t30333_ok,t30334_ok,t30335_ok,t30336_ok,t30337_ok,t30338_ok]
  decide +kernel
def t15317 : CertTree := (.branch false t30327 [(1,t30328),(2,t30329),(4,t30330),(7,t30331),(8,t30332)])
theorem t15317_ok : checkTreeNode 12 85 8 [1,0,0,7,0,4,6,0,0,2,3] [] [] t15317 = true := by
  dsimp only [t15317, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t30327_ok,t30328_ok,t30329_ok,t30330_ok,t30331_ok,t30332_ok]
  decide +kernel
def t15316 : CertTree := (.branch false t30321 [(1,t30322),(3,t30323),(4,t30324),(7,t30325),(8,t30326)])
theorem t15316_ok : checkTreeNode 12 85 8 [1,0,7,0,0,4,6,0,0,2,3] [] [] t15316 = true := by
  dsimp only [t15316, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t30321_ok,t30322_ok,t30323_ok,t30324_ok,t30325_ok,t30326_ok]
  decide +kernel
def t15315 : CertTree := (.advance 0 2 t30320)
theorem t15315_ok : checkTreeNode 12 85 8 [1,7,0,0,0,4,6,0,0,2,3] [] [] t15315 = true := by
  dsimp only [t15315, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t30320_ok]
  decide +kernel
def t15314 : CertTree := (.dual 48 [(2,p 0x2eb96838941889e6962882),(1,p 0x2eb92838841879a5922082),(2,p 0x2eb90838841879a4922082),(3,p 0x1744841c69638e1882),(1,p 0x10840b10840a1082)] [])
theorem t15314_ok : checkTreeNode 12 85 8 [1,0,0,0,0,4,6,0,0,2,3] [7] [] t15314 = true := by
  decide +kernel
def t7174 : CertTree := (.branch false t15314 [(1,t15315),(2,t15316),(3,t15317),(4,t15318),(7,t15319),(8,t15320)])
theorem t7174_ok : checkTreeNode 12 85 7 [1,0,0,0,0,4,6,0,0,2,3] [] [] t7174 = true := by
  dsimp only [t7174, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t15314_ok,t15315_ok,t15316_ok,t15317_ok,t15318_ok,t15319_ok,t15320_ok]
  decide +kernel
end Pure12L85
