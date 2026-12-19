import Pure12L85C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000

namespace Pure12L85
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge
open LeapsInBounds.Golomb
def t210952 : CertTree := (.conflictDup 2 4 7 10)
theorem t210952_ok : checkTreeNode 12 85 18 [1,5,17,9,10,11,2,14,8,4,3] [] [] t210952 = true := by
  decide +kernel
def t210951 : CertTree := (.dual 48 [(2,p 0x34518828c2),(1,p 0x2c418820c2),(2,p 0x24418820c2),(3,p 0x1c318818c2)] [])
theorem t210951_ok : checkTreeNode 12 85 18 [1,5,0,9,10,11,2,14,8,4,3] [17] [] t210951 = true := by
  decide +kernel
def t210303 : CertTree := (.conflictDup 2 4 8 11)
theorem t210303_ok : checkTreeNode 12 85 17 [1,5,8,15,11,9,10,2,16,3,4] [] [] t210303 = true := by
  decide +kernel
def t210302 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c),(1,p 0x5cb4a04a4e),(2,p 0x2e5a50),(3,p 0x5a52)] [])
theorem t210302_ok : checkTreeNode 12 85 17 [1,5,8,15,11,9,10,2,0,3,4] [16] [] t210302 = true := by
  decide +kernel
def t210292 : CertTree := (.branch false t210951 [(2,t210952)])
theorem t210292_ok : checkTreeNode 12 85 17 [1,5,0,9,10,11,2,14,8,4,3] [] [] t210292 = true := by
  dsimp only [t210292, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t210951_ok,t210952_ok]
  decide +kernel
def t208618 : CertTree := (.conflictDup 4 6 7 10)
theorem t208618_ok : checkTreeNode 12 85 16 [1,5,8,0,11,9,10,2,15,3,4] [] [] t208618 = true := by
  decide +kernel
def t208617 : CertTree := (.branch false t210302 [(8,t210303)])
theorem t208617_ok : checkTreeNode 12 85 16 [1,5,8,15,11,9,10,2,0,3,4] [] [] t208617 = true := by
  dsimp only [t208617, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t210302_ok,t210303_ok]
  decide +kernel
def t208616 : CertTree := (.dual 48 [(2,p 0x172d2816938949878c41852082902),(1,p 0xb96940949c68a41842082102),(2,p 0x5cb4a068841842082102),(3,p 0xb4a42908),(1,p 0x2108)] [])
theorem t208616_ok : checkTreeNode 12 85 16 [1,5,8,0,11,9,10,2,0,3,4] [15] [] t208616 = true := by
  decide +kernel
def t208615 : CertTree := (.conflictDup 4 6 7 10)
theorem t208615_ok : checkTreeNode 12 85 16 [1,5,8,0,9,11,10,2,15,3,4] [] [] t208615 = true := by
  decide +kernel
def t208614 : CertTree := (.conflictDup 2 4 5 8)
theorem t208614_ok : checkTreeNode 12 85 16 [1,5,8,15,9,11,10,2,0,3,4] [] [] t208614 = true := by
  decide +kernel
def t208613 : CertTree := (.dual 48 [(2,p 0x172d2816938949878c41852082902),(1,p 0xb96940949c68a41842082102),(2,p 0x5cb4a068841842082102),(3,p 0xb4a42908),(1,p 0x2108)] [])
theorem t208613_ok : checkTreeNode 12 85 16 [1,5,8,0,9,11,10,2,0,3,4] [15] [] t208613 = true := by
  decide +kernel
def t208602 : CertTree := (.advance 6 8 t210292)
theorem t208602_ok : checkTreeNode 12 85 16 [1,5,0,9,10,11,2,14,8,4,3] [] [] t208602 = true := by
  dsimp only [t208602, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t210292_ok]
  decide +kernel
def t208601 : CertTree := (.conflictDup 4 7 8 11)
theorem t208601_ok : checkTreeNode 12 85 16 [1,5,12,14,9,11,2,8,15,4,3] [] [] t208601 = true := by
  decide +kernel
def t208600 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c),(1,p 0x5cb4a04a4e),(2,p 0x2e5a50),(3,p 0x5a52)] [])
theorem t208600_ok : checkTreeNode 12 85 16 [1,5,12,14,9,11,2,8,0,4,3] [15] [] t208600 = true := by
  decide +kernel
def t208599 : CertTree := (.conflictDup 5 8 8 11)
theorem t208599_ok : checkTreeNode 12 85 16 [1,5,13,11,9,12,2,8,15,4,3] [] [] t208599 = true := by
  decide +kernel
def t208598 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c),(1,p 0x5cb4a04a4e),(2,p 0x2e5a50),(3,p 0x5a52)] [])
theorem t208598_ok : checkTreeNode 12 85 16 [1,5,13,11,9,12,2,8,0,4,3] [15] [] t208598 = true := by
  decide +kernel
def t202868 : CertTree := (.branch false t208616 [(3,t208617),(8,t208618)])
theorem t202868_ok : checkTreeNode 12 85 15 [1,5,8,0,11,9,10,2,0,3,4] [] [] t202868 = true := by
  dsimp only [t202868, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t208616_ok,t208617_ok,t208618_ok]
  decide +kernel
def t202867 : CertTree := (.branch false t208613 [(3,t208614),(8,t208615)])
theorem t202867_ok : checkTreeNode 12 85 15 [1,5,8,0,9,11,10,2,0,3,4] [] [] t202867 = true := by
  dsimp only [t202867, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t208613_ok,t208614_ok,t208615_ok]
  decide +kernel
def t202814 : CertTree := (.conflictDup 4 7 7 9)
theorem t202814_ok : checkTreeNode 12 85 15 [1,5,0,10,9,11,2,14,8,4,3] [] [] t202814 = true := by
  decide +kernel
def t202813 : CertTree := (.conflictDup 0 3 4 6)
theorem t202813_ok : checkTreeNode 12 85 15 [1,5,14,10,9,11,2,0,8,4,3] [] [] t202813 = true := by
  decide +kernel
def t202812 : CertTree := (.dual 48 [(2,p 0xb968389418420a34518828c2),(1,p 0x5c941c420c2c418820c2),(2,p 0x5c841c420c24418820c2),(3,p 0x22420e1c318818c2),(1,p 0x4210)] [])
theorem t202812_ok : checkTreeNode 12 85 15 [1,5,0,10,9,11,2,0,8,4,3] [14] [] t202812 = true := by
  decide +kernel
def t202811 : CertTree := (.advance 8 11 t208602)
theorem t202811_ok : checkTreeNode 12 85 15 [1,5,0,9,10,11,2,14,8,4,3] [] [] t202811 = true := by
  dsimp only [t202811, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t208602_ok]
  decide +kernel
def t202810 : CertTree := (.conflictDup 2 4 4 7)
theorem t202810_ok : checkTreeNode 12 85 15 [1,5,14,9,10,11,2,0,8,4,3] [] [] t202810 = true := by
  decide +kernel
def t202809 : CertTree := (.dual 48 [(2,p 0xb968389418420a34518828c2),(1,p 0x5c941c420c2c418820c2),(2,p 0x5c841c420c24418820c2),(3,p 0x22420e1c318818c2),(1,p 0x4210)] [])
theorem t202809_ok : checkTreeNode 12 85 15 [1,5,0,9,10,11,2,0,8,4,3] [14] [] t202809 = true := by
  decide +kernel
def t202808 : CertTree := (.conflictDup 5 8 8 11)
theorem t202808_ok : checkTreeNode 12 85 15 [1,5,12,0,9,11,2,8,14,4,3] [] [] t202808 = true := by
  decide +kernel
def t202807 : CertTree := (.branch false t208600 [(8,t208601)])
theorem t202807_ok : checkTreeNode 12 85 15 [1,5,12,14,9,11,2,8,0,4,3] [] [] t202807 = true := by
  dsimp only [t202807, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t208600_ok,t208601_ok]
  decide +kernel
def t202806 : CertTree := (.dual 48 [(2,p 0x172d2816938949878c41852082902),(1,p 0xb96940949c68a41842082102),(2,p 0x5cb4a068841842082102),(3,p 0xb4a42908),(1,p 0x2108)] [])
theorem t202806_ok : checkTreeNode 12 85 15 [1,5,12,0,9,11,2,8,0,4,3] [14] [] t202806 = true := by
  decide +kernel
def t202805 : CertTree := (.branch false t208598 [(8,t208599)])
theorem t202805_ok : checkTreeNode 12 85 15 [1,5,13,11,9,12,2,8,0,4,3] [] [] t202805 = true := by
  dsimp only [t202805, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t208598_ok,t208599_ok]
  decide +kernel
def t202804 : CertTree := (.conflictDup 6 8 8 11)
theorem t202804_ok : checkTreeNode 12 85 15 [1,5,0,12,11,8,2,14,9,4,3] [] [] t202804 = true := by
  decide +kernel
def t202803 : CertTree := (.conflictDup 1 3 4 6)
theorem t202803_ok : checkTreeNode 12 85 15 [1,5,14,12,11,8,2,0,9,4,3] [] [] t202803 = true := by
  decide +kernel
def t202802 : CertTree := (.dual 48 [(2,p 0xb968389418420a34518828c2),(1,p 0x5c941c420c2c418820c2),(2,p 0x5c841c420c24418820c2),(3,p 0x22420e1c318818c2),(1,p 0x4210)] [])
theorem t202802_ok : checkTreeNode 12 85 15 [1,5,0,12,11,8,2,0,9,4,3] [14] [] t202802 = true := by
  decide +kernel
def t202801 : CertTree := (.conflictDup 6 8 8 11)
theorem t202801_ok : checkTreeNode 12 85 15 [1,5,0,11,12,8,2,14,9,4,3] [] [] t202801 = true := by
  decide +kernel
def t202800 : CertTree := (.conflictDup 0 3 4 6)
theorem t202800_ok : checkTreeNode 12 85 15 [1,5,14,11,12,8,2,0,9,4,3] [] [] t202800 = true := by
  decide +kernel
def t202799 : CertTree := (.dual 48 [(2,p 0xb968389418420a34518828c2),(1,p 0x5c941c420c2c418820c2),(2,p 0x5c841c420c24418820c2),(3,p 0x22420e1c318818c2),(1,p 0x4210)] [])
theorem t202799_ok : checkTreeNode 12 85 15 [1,5,0,11,12,8,2,0,9,4,3] [14] [] t202799 = true := by
  decide +kernel
def t202798 : CertTree := (.conflictDup 3 5 7 9)
theorem t202798_ok : checkTreeNode 12 85 15 [1,5,0,9,14,8,2,11,12,4,3] [] [] t202798 = true := by
  decide +kernel
def t202797 : CertTree := (.conflictDup 1 3 8 11)
theorem t202797_ok : checkTreeNode 12 85 15 [1,5,14,9,0,8,2,11,12,4,3] [] [] t202797 = true := by
  decide +kernel
def t202796 : CertTree := (.dual 48 [(2,p 0x22394834518828c2),(1,p 0x1e31482c418820c2),(2,p 0x1e314824418820c2),(3,p 0x1a29481c318818c2),(1,p 0x294a)] [])
theorem t202796_ok : checkTreeNode 12 85 15 [1,5,0,9,0,8,2,11,12,4,3] [14] [] t202796 = true := by
  decide +kernel
def t189601 : CertTree := (.advance 0 3 t202868)
theorem t189601_ok : checkTreeNode 12 85 14 [1,5,8,0,11,9,10,2,0,3,4] [] [] t189601 = true := by
  dsimp only [t189601, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t202868_ok]
  decide +kernel
def t189600 : CertTree := (.advance 0 3 t202867)
theorem t189600_ok : checkTreeNode 12 85 14 [1,5,8,0,9,11,10,2,0,3,4] [] [] t189600 = true := by
  dsimp only [t189600, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t202867_ok]
  decide +kernel
def t189517 : CertTree := (.branch false t202812 [(2,t202813),(7,t202814)])
theorem t189517_ok : checkTreeNode 12 85 14 [1,5,0,10,9,11,2,0,8,4,3] [] [] t189517 = true := by
  dsimp only [t189517, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t202812_ok,t202813_ok,t202814_ok]
  decide +kernel
def t189516 : CertTree := (.conflictDup 6 8 8 11)
theorem t189516_ok : checkTreeNode 12 85 14 [1,5,11,10,9,0,2,13,8,4,3] [] [] t189516 = true := by
  decide +kernel
def t189515 : CertTree := (.conflictDup 5 7 8 11)
theorem t189515_ok : checkTreeNode 12 85 14 [1,5,11,10,9,13,2,0,8,4,3] [] [] t189515 = true := by
  decide +kernel
def t189514 : CertTree := (.dual 48 [(2,p 0x5cb41c99062873103186),(1,p 0x2e4a0e4473143188),(2,p 0x2e420e4473143188),(3,p 0x1121071e318a),(1,p 0x8420318c)] [])
theorem t189514_ok : checkTreeNode 12 85 14 [1,5,11,10,9,0,2,0,8,4,3] [13] [] t189514 = true := by
  decide +kernel
def t189513 : CertTree := (.branch false t202809 [(2,t202810),(7,t202811)])
theorem t189513_ok : checkTreeNode 12 85 14 [1,5,0,9,10,11,2,0,8,4,3] [] [] t189513 = true := by
  dsimp only [t189513, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t202809_ok,t202810_ok,t202811_ok]
  decide +kernel
def t189512 : CertTree := (.conflictDup 6 8 8 11)
theorem t189512_ok : checkTreeNode 12 85 14 [1,5,11,9,10,0,2,13,8,4,3] [] [] t189512 = true := by
  decide +kernel
def t189511 : CertTree := (.conflictDup 5 7 8 11)
theorem t189511_ok : checkTreeNode 12 85 14 [1,5,11,9,10,13,2,0,8,4,3] [] [] t189511 = true := by
  decide +kernel
def t189510 : CertTree := (.dual 48 [(2,p 0x5cb41c99062873103186),(1,p 0x2e4a0e4473143188),(2,p 0x2e420e4473143188),(3,p 0x1121071e318a),(1,p 0x8420318c)] [])
theorem t189510_ok : checkTreeNode 12 85 14 [1,5,11,9,10,0,2,0,8,4,3] [13] [] t189510 = true := by
  decide +kernel
def t189509 : CertTree := (.branch false t202806 [(3,t202807),(8,t202808)])
theorem t189509_ok : checkTreeNode 12 85 14 [1,5,12,0,9,11,2,8,0,4,3] [] [] t189509 = true := by
  dsimp only [t189509, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t202806_ok,t202807_ok,t202808_ok]
  decide +kernel
def t189508 : CertTree := (.conflictDup 3 5 8 11)
theorem t189508_ok : checkTreeNode 12 85 14 [1,5,0,11,9,12,2,8,13,4,3] [] [] t189508 = true := by
  decide +kernel
def t189507 : CertTree := (.advance 5 7 t202805)
theorem t189507_ok : checkTreeNode 12 85 14 [1,5,13,11,9,12,2,8,0,4,3] [] [] t189507 = true := by
  dsimp only [t189507, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t202805_ok]
  decide +kernel
def t189506 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t189506_ok : checkTreeNode 12 85 14 [1,5,0,11,9,12,2,8,0,4,3] [13] [] t189506 = true := by
  decide +kernel
def t189505 : CertTree := (.conflictDup 3 5 8 11)
theorem t189505_ok : checkTreeNode 12 85 14 [1,5,12,11,9,0,2,8,13,4,3] [] [] t189505 = true := by
  decide +kernel
def t189504 : CertTree := (.conflictDup 2 4 5 8)
theorem t189504_ok : checkTreeNode 12 85 14 [1,5,12,11,9,13,2,8,0,4,3] [] [] t189504 = true := by
  decide +kernel
def t189503 : CertTree := (.dual 48 [(2,p 0xb96940b49c99062873103186),(1,p 0x5cb4a04a4e4473143188),(2,p 0x2e5a504473143188),(3,p 0x2d291e318a),(1,p 0x318c)] [])
theorem t189503_ok : checkTreeNode 12 85 14 [1,5,12,11,9,0,2,8,0,4,3] [13] [] t189503 = true := by
  decide +kernel
def t189502 : CertTree := (.conflictDup 0 3 8 10)
theorem t189502_ok : checkTreeNode 12 85 14 [1,5,11,0,9,12,2,8,13,4,3] [] [] t189502 = true := by
  decide +kernel
def t189501 : CertTree := (.conflictDup 3 5 5 8)
theorem t189501_ok : checkTreeNode 12 85 14 [1,5,11,13,9,12,2,8,0,4,3] [] [] t189501 = true := by
  decide +kernel
def t189500 : CertTree := (.dual 48 [(2,p 0x172d2816938949878c41852082902),(1,p 0xb96940949c68a41842082102),(2,p 0x5cb4a068841842082102),(3,p 0xb4a42908),(1,p 0x2108)] [])
theorem t189500_ok : checkTreeNode 12 85 14 [1,5,11,0,9,12,2,8,0,4,3] [13] [] t189500 = true := by
  decide +kernel
def t189499 : CertTree := (.conflictDup 0 3 8 10)
theorem t189499_ok : checkTreeNode 12 85 14 [1,5,11,12,9,0,2,8,13,4,3] [] [] t189499 = true := by
  decide +kernel
def t189498 : CertTree := (.conflictDup 2 4 5 8)
theorem t189498_ok : checkTreeNode 12 85 14 [1,5,11,12,9,13,2,8,0,4,3] [] [] t189498 = true := by
  decide +kernel
def t189497 : CertTree := (.dual 48 [(2,p 0xb96940b49c99062873103186),(1,p 0x5cb4a04a4e4473143188),(2,p 0x2e5a504473143188),(3,p 0x2d291e318a),(1,p 0x318c)] [])
theorem t189497_ok : checkTreeNode 12 85 14 [1,5,11,12,9,0,2,8,0,4,3] [13] [] t189497 = true := by
  decide +kernel
def t189496 : CertTree := (.conflictDup 3 5 8 11)
theorem t189496_ok : checkTreeNode 12 85 14 [1,5,0,9,11,12,2,8,13,4,3] [] [] t189496 = true := by
  decide +kernel
def t189495 : CertTree := (.conflictDup 2 4 5 8)
theorem t189495_ok : checkTreeNode 12 85 14 [1,5,13,9,11,12,2,8,0,4,3] [] [] t189495 = true := by
  decide +kernel
def t189494 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t189494_ok : checkTreeNode 12 85 14 [1,5,0,9,11,12,2,8,0,4,3] [13] [] t189494 = true := by
  decide +kernel
def t189493 : CertTree := (.conflictDup 3 5 8 11)
theorem t189493_ok : checkTreeNode 12 85 14 [1,5,12,9,11,0,2,8,13,4,3] [] [] t189493 = true := by
  decide +kernel
def t189492 : CertTree := (.conflictDup 1 4 4 7)
theorem t189492_ok : checkTreeNode 12 85 14 [1,5,12,9,11,13,2,8,0,4,3] [] [] t189492 = true := by
  decide +kernel
def t189491 : CertTree := (.dual 48 [(2,p 0xb96940b49c99062873103186),(1,p 0x5cb4a04a4e4473143188),(2,p 0x2e5a504473143188),(3,p 0x2d291e318a),(1,p 0x318c)] [])
theorem t189491_ok : checkTreeNode 12 85 14 [1,5,12,9,11,0,2,8,0,4,3] [13] [] t189491 = true := by
  decide +kernel
def t189490 : CertTree := (.conflictDup 2 4 8 11)
theorem t189490_ok : checkTreeNode 12 85 14 [1,5,11,9,0,12,2,8,13,4,3] [] [] t189490 = true := by
  decide +kernel
def t189489 : CertTree := (.conflictDup 3 5 5 8)
theorem t189489_ok : checkTreeNode 12 85 14 [1,5,11,9,13,12,2,8,0,4,3] [] [] t189489 = true := by
  decide +kernel
def t189488 : CertTree := (.dual 48 [(2,p 0x2e5a502d271293111ca40c51852882942),(1,p 0x5cb4a04a4e3c62902946),(2,p 0x172d281e3148),(3,p 0x2d291a2948),(1,p 0x294a)] [])
theorem t189488_ok : checkTreeNode 12 85 14 [1,5,11,9,0,12,2,8,0,4,3] [13] [] t189488 = true := by
  decide +kernel
def t189487 : CertTree := (.conflictDup 2 4 8 11)
theorem t189487_ok : checkTreeNode 12 85 14 [1,5,11,9,12,0,2,8,13,4,3] [] [] t189487 = true := by
  decide +kernel
def t189486 : CertTree := (.conflictDup 1 4 4 6)
theorem t189486_ok : checkTreeNode 12 85 14 [1,5,11,9,12,13,2,8,0,4,3] [] [] t189486 = true := by
  decide +kernel
def t189485 : CertTree := (.dual 48 [(2,p 0xb96940b49c99062873103186),(1,p 0x5cb4a04a4e4473143188),(2,p 0x2e5a504473143188),(3,p 0x2d291e318a),(1,p 0x318c)] [])
theorem t189485_ok : checkTreeNode 12 85 14 [1,5,11,9,12,0,2,8,0,4,3] [13] [] t189485 = true := by
  decide +kernel
def t189484 : CertTree := (.branch false t202802 [(2,t202803),(7,t202804)])
theorem t189484_ok : checkTreeNode 12 85 14 [1,5,0,12,11,8,2,0,9,4,3] [] [] t189484 = true := by
  dsimp only [t189484, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t202802_ok,t202803_ok,t202804_ok]
  decide +kernel
def t189483 : CertTree := (.branch false t202799 [(2,t202800),(7,t202801)])
theorem t189483_ok : checkTreeNode 12 85 14 [1,5,0,11,12,8,2,0,9,4,3] [] [] t189483 = true := by
  dsimp only [t189483, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t202799_ok,t202800_ok,t202801_ok]
  decide +kernel
def t189482 : CertTree := (.conflictDup 3 6 7 11)
theorem t189482_ok : checkTreeNode 12 85 14 [1,5,0,13,9,8,2,12,11,4,3] [] [] t189482 = true := by
  decide +kernel
def t189481 : CertTree := (.conflictDup 1 3 8 11)
theorem t189481_ok : checkTreeNode 12 85 14 [1,5,13,0,9,8,2,12,11,4,3] [] [] t189481 = true := by
  decide +kernel
def t189480 : CertTree := (.dual 48 [(2,p 0xf34518828c2),(1,p 0xd2c418820c2),(2,p 0xd24418820c2),(3,p 0xb1c318818c2),(1,p 0x2108)] [])
theorem t189480_ok : checkTreeNode 12 85 14 [1,5,0,0,9,8,2,12,11,4,3] [13] [] t189480 = true := by
  decide +kernel
def t189479 : CertTree := (.conflictDup 6 8 8 10)
theorem t189479_ok : checkTreeNode 12 85 14 [1,5,0,12,9,8,2,13,11,4,3] [] [] t189479 = true := by
  decide +kernel
def t189478 : CertTree := (.conflictDup 1 3 8 11)
theorem t189478_ok : checkTreeNode 12 85 14 [1,5,13,12,9,8,2,0,11,4,3] [] [] t189478 = true := by
  decide +kernel
def t189477 : CertTree := (.dual 48 [(2,p 0xb968389418420a34518828c2),(1,p 0x5c941c420c2c418820c2),(2,p 0x5c841c420c24418820c2),(3,p 0x22420e1c318818c2),(1,p 0x4210)] [])
theorem t189477_ok : checkTreeNode 12 85 14 [1,5,0,12,9,8,2,0,11,4,3] [13] [] t189477 = true := by
  decide +kernel
def t189476 : CertTree := (.conflictDup 3 5 8 11)
theorem t189476_ok : checkTreeNode 12 85 14 [1,5,0,11,9,8,2,12,13,4,3] [] [] t189476 = true := by
  decide +kernel
def t189475 : CertTree := (.conflictDup 0 3 4 7)
theorem t189475_ok : checkTreeNode 12 85 14 [1,5,13,11,9,8,2,12,0,4,3] [] [] t189475 = true := by
  decide +kernel
def t189474 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t189474_ok : checkTreeNode 12 85 14 [1,5,0,11,9,8,2,12,0,4,3] [13] [] t189474 = true := by
  decide +kernel
def t189473 : CertTree := (.conflictDup 3 6 7 11)
theorem t189473_ok : checkTreeNode 12 85 14 [1,5,0,9,13,8,2,12,11,4,3] [] [] t189473 = true := by
  decide +kernel
def t189472 : CertTree := (.conflictDup 1 3 8 11)
theorem t189472_ok : checkTreeNode 12 85 14 [1,5,13,9,0,8,2,12,11,4,3] [] [] t189472 = true := by
  decide +kernel
def t189471 : CertTree := (.dual 48 [(2,p 0x22394834518828c2),(1,p 0x1e31482c418820c2),(2,p 0x1e314824418820c2),(3,p 0x1a29481c318818c2),(1,p 0x294a)] [])
theorem t189471_ok : checkTreeNode 12 85 14 [1,5,0,9,0,8,2,12,11,4,3] [13] [] t189471 = true := by
  decide +kernel
def t189470 : CertTree := (.conflictDup 6 8 8 10)
theorem t189470_ok : checkTreeNode 12 85 14 [1,5,0,9,12,8,2,13,11,4,3] [] [] t189470 = true := by
  decide +kernel
def t189469 : CertTree := (.conflictDup 1 3 8 11)
theorem t189469_ok : checkTreeNode 12 85 14 [1,5,13,9,12,8,2,0,11,4,3] [] [] t189469 = true := by
  decide +kernel
def t189468 : CertTree := (.dual 48 [(2,p 0xb968389418420a34518828c2),(1,p 0x5c941c420c2c418820c2),(2,p 0x5c841c420c24418820c2),(3,p 0x22420e1c318818c2),(1,p 0x4210)] [])
theorem t189468_ok : checkTreeNode 12 85 14 [1,5,0,9,12,8,2,0,11,4,3] [13] [] t189468 = true := by
  decide +kernel
def t189467 : CertTree := (.branch false t202796 [(2,t202797),(4,t202798)])
theorem t189467_ok : checkTreeNode 12 85 14 [1,5,0,9,0,8,2,11,12,4,3] [] [] t189467 = true := by
  dsimp only [t189467, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t202796_ok,t202797_ok,t202798_ok]
  decide +kernel
def t189466 : CertTree := (.conflictDup 3 5 8 11)
theorem t189466_ok : checkTreeNode 12 85 14 [1,5,0,9,11,8,2,12,13,4,3] [] [] t189466 = true := by
  decide +kernel
def t189465 : CertTree := (.conflictDup 2 4 5 8)
theorem t189465_ok : checkTreeNode 12 85 14 [1,5,13,9,11,8,2,12,0,4,3] [] [] t189465 = true := by
  decide +kernel
def t189464 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t189464_ok : checkTreeNode 12 85 14 [1,5,0,9,11,8,2,12,0,4,3] [13] [] t189464 = true := by
  decide +kernel
def t189463 : CertTree := (.conflictDup 2 4 8 11)
theorem t189463_ok : checkTreeNode 12 85 14 [1,5,11,9,0,8,2,12,13,4,3] [] [] t189463 = true := by
  decide +kernel
def t189462 : CertTree := (.conflictDup 3 5 5 8)
theorem t189462_ok : checkTreeNode 12 85 14 [1,5,11,9,13,8,2,12,0,4,3] [] [] t189462 = true := by
  decide +kernel
def t189461 : CertTree := (.dual 48 [(2,p 0x2e5a502d271293111ca40c51852882942),(1,p 0x5cb4a04a4e3c62902946),(2,p 0x172d281e3148),(3,p 0x2d291a2948),(1,p 0x294a)] [])
theorem t189461_ok : checkTreeNode 12 85 14 [1,5,11,9,0,8,2,12,0,4,3] [13] [] t189461 = true := by
  decide +kernel
def t163273 : CertTree := (.advance 1 3 t189601)
theorem t163273_ok : checkTreeNode 12 85 13 [1,5,8,0,11,9,10,2,0,3,4] [] [] t163273 = true := by
  dsimp only [t163273, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t189601_ok]
  decide +kernel
def t163272 : CertTree := (.conflictDup 3 5 7 11)
theorem t163272_ok : checkTreeNode 12 85 13 [1,5,8,10,11,9,0,2,12,3,4] [] [] t163272 = true := by
  decide +kernel
def t163271 : CertTree := (.conflictDup 0 3 6 8)
theorem t163271_ok : checkTreeNode 12 85 13 [1,5,8,10,11,9,12,2,0,3,4] [] [] t163271 = true := by
  decide +kernel
def t163270 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c8),(1,p 0x2e5a504c839839ca),(2,p 0x2e5a5044839839ca),(3,p 0x2d292239cc),(1,p 0x39ce)] [])
theorem t163270_ok : checkTreeNode 12 85 13 [1,5,8,10,11,9,0,2,0,3,4] [12] [] t163270 = true := by
  decide +kernel
def t163269 : CertTree := (.advance 1 3 t189600)
theorem t163269_ok : checkTreeNode 12 85 13 [1,5,8,0,9,11,10,2,0,3,4] [] [] t163269 = true := by
  dsimp only [t163269, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t189600_ok]
  decide +kernel
def t163268 : CertTree := (.conflictDup 3 5 8 11)
theorem t163268_ok : checkTreeNode 12 85 13 [1,5,8,10,9,11,0,2,12,3,4] [] [] t163268 = true := by
  decide +kernel
def t163267 : CertTree := (.conflictDup 0 3 6 8)
theorem t163267_ok : checkTreeNode 12 85 13 [1,5,8,10,9,11,12,2,0,3,4] [] [] t163267 = true := by
  decide +kernel
def t163266 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c8),(1,p 0x2e5a504c839839ca),(2,p 0x2e5a5044839839ca),(3,p 0x2d292239cc),(1,p 0x39ce)] [])
theorem t163266_ok : checkTreeNode 12 85 13 [1,5,8,10,9,11,0,2,0,3,4] [12] [] t163266 = true := by
  decide +kernel
def t163265 : CertTree := (.conflictDup 4 6 7 11)
theorem t163265_ok : checkTreeNode 12 85 13 [1,5,8,9,11,10,0,2,12,3,4] [] [] t163265 = true := by
  decide +kernel
def t163264 : CertTree := (.conflictDup 0 3 6 8)
theorem t163264_ok : checkTreeNode 12 85 13 [1,5,8,9,11,10,12,2,0,3,4] [] [] t163264 = true := by
  decide +kernel
def t163263 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c8),(1,p 0x2e5a504c839839ca),(2,p 0x2e5a5044839839ca),(3,p 0x2d292239cc),(1,p 0x39ce)] [])
theorem t163263_ok : checkTreeNode 12 85 13 [1,5,8,9,11,10,0,2,0,3,4] [12] [] t163263 = true := by
  decide +kernel
def t163262 : CertTree := (.conflictDup 3 5 8 11)
theorem t163262_ok : checkTreeNode 12 85 13 [1,5,8,9,10,11,0,2,12,3,4] [] [] t163262 = true := by
  decide +kernel
def t163261 : CertTree := (.conflictDup 0 3 6 8)
theorem t163261_ok : checkTreeNode 12 85 13 [1,5,8,9,10,11,12,2,0,3,4] [] [] t163261 = true := by
  decide +kernel
def t163260 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c8),(1,p 0x2e5a504c839839ca),(2,p 0x2e5a5044839839ca),(3,p 0x2d292239cc),(1,p 0x39ce)] [])
theorem t163260_ok : checkTreeNode 12 85 13 [1,5,8,9,10,11,0,2,0,3,4] [12] [] t163260 = true := by
  decide +kernel
def t163104 : CertTree := (.advance 5 7 t189517)
theorem t163104_ok : checkTreeNode 12 85 13 [1,5,0,10,9,11,2,0,8,4,3] [] [] t163104 = true := by
  dsimp only [t163104, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t189517_ok]
  decide +kernel
def t163103 : CertTree := (.branch false t189514 [(5,t189515),(7,t189516)])
theorem t163103_ok : checkTreeNode 12 85 13 [1,5,11,10,9,0,2,0,8,4,3] [] [] t163103 = true := by
  dsimp only [t163103, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t189514_ok,t189515_ok,t189516_ok]
  decide +kernel
def t163102 : CertTree := (.advance 5 7 t189513)
theorem t163102_ok : checkTreeNode 12 85 13 [1,5,0,9,10,11,2,0,8,4,3] [] [] t163102 = true := by
  dsimp only [t163102, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t189513_ok]
  decide +kernel
def t163101 : CertTree := (.branch false t189510 [(5,t189511),(7,t189512)])
theorem t163101_ok : checkTreeNode 12 85 13 [1,5,11,9,10,0,2,0,8,4,3] [] [] t163101 = true := by
  dsimp only [t163101, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t189510_ok,t189511_ok,t189512_ok]
  decide +kernel
def t163100 : CertTree := (.conflictDup 4 6 7 9)
theorem t163100_ok : checkTreeNode 12 85 13 [1,5,0,0,9,11,2,8,12,4,3] [] [] t163100 = true := by
  decide +kernel
def t163099 : CertTree := (.conflictDup 3 5 5 8)
theorem t163099_ok : checkTreeNode 12 85 13 [1,5,0,12,9,11,2,8,0,4,3] [] [] t163099 = true := by
  decide +kernel
def t163098 : CertTree := (.advance 5 7 t189509)
theorem t163098_ok : checkTreeNode 12 85 13 [1,5,12,0,9,11,2,8,0,4,3] [] [] t163098 = true := by
  dsimp only [t163098, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t189509_ok]
  decide +kernel
def t163097 : CertTree := (.dual 48 [(2,p 0x2e5a502d2712930f34518828c2),(1,p 0x172d2812938d2c418820c2),(2,p 0xb96940d24418820c2),(3,p 0x16948b1c318818c2),(1,p 0x2108)] [])
theorem t163097_ok : checkTreeNode 12 85 13 [1,5,0,0,9,11,2,8,0,4,3] [12] [] t163097 = true := by
  decide +kernel
def t163096 : CertTree := (.conflictDup 3 5 7 9)
theorem t163096_ok : checkTreeNode 12 85 13 [1,5,0,11,9,0,2,8,12,4,3] [] [] t163096 = true := by
  decide +kernel
def t163095 : CertTree := (.branch false t189506 [(2,t189507),(8,t189508)])
theorem t163095_ok : checkTreeNode 12 85 13 [1,5,0,11,9,12,2,8,0,4,3] [] [] t163095 = true := by
  dsimp only [t163095, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t189506_ok,t189507_ok,t189508_ok]
  decide +kernel
def t163094 : CertTree := (.branch false t189503 [(5,t189504),(8,t189505)])
theorem t163094_ok : checkTreeNode 12 85 13 [1,5,12,11,9,0,2,8,0,4,3] [] [] t163094 = true := by
  dsimp only [t163094, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t189503_ok,t189504_ok,t189505_ok]
  decide +kernel
def t163093 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e4c8314398834518828c2),(1,p 0x5cb4a04a4e44731431882c418820c2),(2,p 0x2e5a50447314318824418820c2),(3,p 0x2d291e318a1c318818c2),(1,p 0x318c)] [])
theorem t163093_ok : checkTreeNode 12 85 13 [1,5,0,11,9,0,2,8,0,4,3] [12] [] t163093 = true := by
  decide +kernel
def t163092 : CertTree := (.conflictDup 1 3 8 10)
theorem t163092_ok : checkTreeNode 12 85 13 [1,5,11,0,9,0,2,8,12,4,3] [] [] t163092 = true := by
  decide +kernel
def t163091 : CertTree := (.branch false t189500 [(3,t189501),(8,t189502)])
theorem t163091_ok : checkTreeNode 12 85 13 [1,5,11,0,9,12,2,8,0,4,3] [] [] t163091 = true := by
  dsimp only [t163091, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t189500_ok,t189501_ok,t189502_ok]
  decide +kernel
def t163090 : CertTree := (.branch false t189497 [(5,t189498),(8,t189499)])
theorem t163090_ok : checkTreeNode 12 85 13 [1,5,11,12,9,0,2,8,0,4,3] [] [] t163090 = true := by
  dsimp only [t163090, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t189497_ok,t189498_ok,t189499_ok]
  decide +kernel
def t163089 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e4c831478c41852082902),(1,p 0x5cb4a04a4e44731468a41842082102),(2,p 0x2e5a5044731468841842082102),(3,p 0x5a523c63142908),(1,p 0x63182108)] [])
theorem t163089_ok : checkTreeNode 12 85 13 [1,5,11,0,9,0,2,8,0,4,3] [12] [] t163089 = true := by
  decide +kernel
def t163088 : CertTree := (.dual 8 [(1,p 0x2239482c418820c2)] [])
theorem t163088_ok : checkTreeNode 12 85 13 [1,5,0,9,0,11,2,8,12,4,3] [] [] t163088 = true := by
  decide +kernel
def t163087 : CertTree := (.conflictDup 3 5 5 8)
theorem t163087_ok : checkTreeNode 12 85 13 [1,5,0,9,12,11,2,8,0,4,3] [] [] t163087 = true := by
  decide +kernel
def t163086 : CertTree := (.conflictDup 2 4 5 8)
theorem t163086_ok : checkTreeNode 12 85 13 [1,5,12,9,0,11,2,8,0,4,3] [] [] t163086 = true := by
  decide +kernel
def t163085 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e252622394834518828c2),(1,p 0x2e5a5025271e31482c418820c2),(2,p 0x172d281e314824418820c2),(3,p 0x2d291a29481c318818c2),(1,p 0x294a)] [])
theorem t163085_ok : checkTreeNode 12 85 13 [1,5,0,9,0,11,2,8,0,4,3] [12] [] t163085 = true := by
  decide +kernel
def t163084 : CertTree := (.conflictDup 3 5 7 9)
theorem t163084_ok : checkTreeNode 12 85 13 [1,5,0,9,11,0,2,8,12,4,3] [] [] t163084 = true := by
  decide +kernel
def t163083 : CertTree := (.branch false t189494 [(2,t189495),(8,t189496)])
theorem t163083_ok : checkTreeNode 12 85 13 [1,5,0,9,11,12,2,8,0,4,3] [] [] t163083 = true := by
  dsimp only [t163083, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t189494_ok,t189495_ok,t189496_ok]
  decide +kernel
def t163082 : CertTree := (.branch false t189491 [(5,t189492),(8,t189493)])
theorem t163082_ok : checkTreeNode 12 85 13 [1,5,12,9,11,0,2,8,0,4,3] [] [] t163082 = true := by
  dsimp only [t163082, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t189491_ok,t189492_ok,t189493_ok]
  decide +kernel
def t163081 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e4c8314398834518828c2),(1,p 0x5cb4a04a4e44731431882c418820c2),(2,p 0x2e5a50447314318824418820c2),(3,p 0x2d291e318a1c318818c2),(1,p 0x318c)] [])
theorem t163081_ok : checkTreeNode 12 85 13 [1,5,0,9,11,0,2,8,0,4,3] [12] [] t163081 = true := by
  decide +kernel
def t163080 : CertTree := (.conflictDup 1 3 8 10)
theorem t163080_ok : checkTreeNode 12 85 13 [1,5,11,9,0,0,2,8,12,4,3] [] [] t163080 = true := by
  decide +kernel
def t163079 : CertTree := (.branch false t189488 [(4,t189489),(8,t189490)])
theorem t163079_ok : checkTreeNode 12 85 13 [1,5,11,9,0,12,2,8,0,4,3] [] [] t163079 = true := by
  dsimp only [t163079, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t189488_ok,t189489_ok,t189490_ok]
  decide +kernel
def t163078 : CertTree := (.branch false t189485 [(5,t189486),(8,t189487)])
theorem t163078_ok : checkTreeNode 12 85 13 [1,5,11,9,12,0,2,8,0,4,3] [] [] t163078 = true := by
  dsimp only [t163078, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t189485_ok,t189486_ok,t189487_ok]
  decide +kernel
def t163077 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e4d11ca40c51852882942),(1,p 0x172d281293913c62902946),(2,p 0x5cb4a089e3148),(3,p 0xb4a479a2948),(1,p 0x1a294a)] [])
theorem t163077_ok : checkTreeNode 12 85 13 [1,5,11,9,0,0,2,8,0,4,3] [12] [] t163077 = true := by
  decide +kernel
def t163076 : CertTree := (.conflictDup 4 7 7 9)
theorem t163076_ok : checkTreeNode 12 85 13 [1,5,0,0,11,8,2,12,9,4,3] [] [] t163076 = true := by
  decide +kernel
def t163075 : CertTree := (.advance 8 10 t189484)
theorem t163075_ok : checkTreeNode 12 85 13 [1,5,0,12,11,8,2,0,9,4,3] [] [] t163075 = true := by
  dsimp only [t163075, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t189484_ok]
  decide +kernel
def t163074 : CertTree := (.dual 2 [(1,p 0x44841c2108),(1,p 0x2108)] [])
theorem t163074_ok : checkTreeNode 12 85 13 [1,5,12,0,11,8,2,0,9,4,3] [] [] t163074 = true := by
  decide +kernel
def t163073 : CertTree := (.dual 48 [(2,p 0x2e5a0e250610828f34518828c2),(1,p 0x17250710830d2c418820c2),(2,p 0x17210710830d24418820c2),(3,p 0x890838b1c318818c2),(1,p 0x84202108)] [])
theorem t163073_ok : checkTreeNode 12 85 13 [1,5,0,0,11,8,2,0,9,4,3] [12] [] t163073 = true := by
  decide +kernel
def t163072 : CertTree := (.dual 8 [(1,p 0x2239482c418820c2)] [])
theorem t163072_ok : checkTreeNode 12 85 13 [1,5,0,11,0,8,2,12,9,4,3] [] [] t163072 = true := by
  decide +kernel
def t163071 : CertTree := (.advance 8 10 t189483)
theorem t163071_ok : checkTreeNode 12 85 13 [1,5,0,11,12,8,2,0,9,4,3] [] [] t163071 = true := by
  dsimp only [t163071, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t189483_ok]
  decide +kernel
def t163070 : CertTree := (.dual 2 [(1,p 0x44841c294a),(1,p 0x294a)] [])
theorem t163070_ok : checkTreeNode 12 85 13 [1,5,12,11,0,8,2,0,9,4,3] [] [] t163070 = true := by
  decide +kernel
def t163069 : CertTree := (.dual 48 [(2,p 0x2e5a0e250622394834518828c2),(1,p 0x2e4a0e21061e31482c418820c2),(2,p 0x2e420e21061e314824418820c2),(3,p 0x1121071a29481c318818c2),(1,p 0x8420294a)] [])
theorem t163069_ok : checkTreeNode 12 85 13 [1,5,0,11,0,8,2,0,9,4,3] [12] [] t163069 = true := by
  decide +kernel
def t163068 : CertTree := (.branch false t189480 [(2,t189481),(3,t189482)])
theorem t163068_ok : checkTreeNode 12 85 13 [1,5,0,0,9,8,2,12,11,4,3] [] [] t163068 = true := by
  dsimp only [t163068, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t189480_ok,t189481_ok,t189482_ok]
  decide +kernel
def t163067 : CertTree := (.branch false t189477 [(2,t189478),(7,t189479)])
theorem t163067_ok : checkTreeNode 12 85 13 [1,5,0,12,9,8,2,0,11,4,3] [] [] t163067 = true := by
  dsimp only [t163067, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t189477_ok,t189478_ok,t189479_ok]
  decide +kernel
def t163066 : CertTree := (.conflictDup 0 3 8 11)
theorem t163066_ok : checkTreeNode 12 85 13 [1,5,12,0,9,8,2,0,11,4,3] [] [] t163066 = true := by
  decide +kernel
def t163065 : CertTree := (.dual 48 [(2,p 0x2e5a0e250610828f34518828c2),(1,p 0x17250710830d2c418820c2),(2,p 0x17210710830d24418820c2),(3,p 0x890838b1c318818c2),(1,p 0x84202108)] [])
theorem t163065_ok : checkTreeNode 12 85 13 [1,5,0,0,9,8,2,0,11,4,3] [12] [] t163065 = true := by
  decide +kernel
def t163064 : CertTree := (.conflictDup 4 7 8 11)
theorem t163064_ok : checkTreeNode 12 85 13 [1,5,0,0,9,8,2,11,12,4,3] [] [] t163064 = true := by
  decide +kernel
def t163063 : CertTree := (.conflictDup 3 5 5 8)
theorem t163063_ok : checkTreeNode 12 85 13 [1,5,0,12,9,8,2,11,0,4,3] [] [] t163063 = true := by
  decide +kernel
def t163062 : CertTree := (.conflictDup 1 3 4 6)
theorem t163062_ok : checkTreeNode 12 85 13 [1,5,12,0,9,8,2,11,0,4,3] [] [] t163062 = true := by
  decide +kernel
def t163061 : CertTree := (.dual 48 [(2,p 0x2e5a502d2712930f34518828c2),(1,p 0x172d2812938d2c418820c2),(2,p 0xb96940d24418820c2),(3,p 0x16948b1c318818c2),(1,p 0x2108)] [])
theorem t163061_ok : checkTreeNode 12 85 13 [1,5,0,0,9,8,2,11,0,4,3] [12] [] t163061 = true := by
  decide +kernel
def t163060 : CertTree := (.conflictDup 4 7 8 11)
theorem t163060_ok : checkTreeNode 12 85 13 [1,5,0,11,9,8,2,0,12,4,3] [] [] t163060 = true := by
  decide +kernel
def t163059 : CertTree := (.branch false t189474 [(2,t189475),(8,t189476)])
theorem t163059_ok : checkTreeNode 12 85 13 [1,5,0,11,9,8,2,12,0,4,3] [] [] t163059 = true := by
  dsimp only [t163059, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t189474_ok,t189475_ok,t189476_ok]
  decide +kernel
def t163058 : CertTree := (.conflictDup 1 3 4 6)
theorem t163058_ok : checkTreeNode 12 85 13 [1,5,12,11,9,8,2,0,0,4,3] [] [] t163058 = true := by
  decide +kernel
def t163057 : CertTree := (.dual 48 [(2,p 0x2eb968389418420a34518828c2),(1,p 0x175c941c420c2c418820c2),(2,p 0x175c841c420c24418820c2),(3,p 0xba2420e1c318818c2),(1,p 0x4210)] [])
theorem t163057_ok : checkTreeNode 12 85 13 [1,5,0,11,9,8,2,0,0,4,3] [12] [] t163057 = true := by
  decide +kernel
def t163056 : CertTree := (.branch false t189471 [(2,t189472),(4,t189473)])
theorem t163056_ok : checkTreeNode 12 85 13 [1,5,0,9,0,8,2,12,11,4,3] [] [] t163056 = true := by
  dsimp only [t163056, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t189471_ok,t189472_ok,t189473_ok]
  decide +kernel
def t163055 : CertTree := (.branch false t189468 [(2,t189469),(7,t189470)])
theorem t163055_ok : checkTreeNode 12 85 13 [1,5,0,9,12,8,2,0,11,4,3] [] [] t163055 = true := by
  dsimp only [t163055, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t189468_ok,t189469_ok,t189470_ok]
  decide +kernel
def t163054 : CertTree := (.conflictDup 0 3 8 11)
theorem t163054_ok : checkTreeNode 12 85 13 [1,5,12,9,0,8,2,0,11,4,3] [] [] t163054 = true := by
  decide +kernel
def t163053 : CertTree := (.dual 48 [(2,p 0x2e5a0e250622394834518828c2),(1,p 0x2e4a0e21061e31482c418820c2),(2,p 0x2e420e21061e314824418820c2),(3,p 0x1121071a29481c318818c2),(1,p 0x8420294a)] [])
theorem t163053_ok : checkTreeNode 12 85 13 [1,5,0,9,0,8,2,0,11,4,3] [12] [] t163053 = true := by
  decide +kernel
def t163052 : CertTree := (.advance 6 8 t189467)
theorem t163052_ok : checkTreeNode 12 85 13 [1,5,0,9,0,8,2,11,12,4,3] [] [] t163052 = true := by
  dsimp only [t163052, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t189467_ok]
  decide +kernel
def t163051 : CertTree := (.conflictDup 3 5 5 8)
theorem t163051_ok : checkTreeNode 12 85 13 [1,5,0,9,12,8,2,11,0,4,3] [] [] t163051 = true := by
  decide +kernel
def t163050 : CertTree := (.conflictDup 2 4 5 8)
theorem t163050_ok : checkTreeNode 12 85 13 [1,5,12,9,0,8,2,11,0,4,3] [] [] t163050 = true := by
  decide +kernel
def t163049 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e252622394834518828c2),(1,p 0x2e5a5025271e31482c418820c2),(2,p 0x172d281e314824418820c2),(3,p 0x2d291a29481c318818c2),(1,p 0x294a)] [])
theorem t163049_ok : checkTreeNode 12 85 13 [1,5,0,9,0,8,2,11,0,4,3] [12] [] t163049 = true := by
  decide +kernel
def t163048 : CertTree := (.conflictDup 4 6 8 11)
theorem t163048_ok : checkTreeNode 12 85 13 [1,5,0,9,11,8,2,0,12,4,3] [] [] t163048 = true := by
  decide +kernel
def t163047 : CertTree := (.branch false t189464 [(2,t189465),(8,t189466)])
theorem t163047_ok : checkTreeNode 12 85 13 [1,5,0,9,11,8,2,12,0,4,3] [] [] t163047 = true := by
  dsimp only [t163047, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t189464_ok,t189465_ok,t189466_ok]
  decide +kernel
def t163046 : CertTree := (.conflictDup 2 4 4 7)
theorem t163046_ok : checkTreeNode 12 85 13 [1,5,12,9,11,8,2,0,0,4,3] [] [] t163046 = true := by
  decide +kernel
def t163045 : CertTree := (.dual 48 [(2,p 0x2eb968389418420a34518828c2),(1,p 0x175c941c420c2c418820c2),(2,p 0x175c841c420c24418820c2),(3,p 0xba2420e1c318818c2),(1,p 0x4210)] [])
theorem t163045_ok : checkTreeNode 12 85 13 [1,5,0,9,11,8,2,0,0,4,3] [12] [] t163045 = true := by
  decide +kernel
def t163044 : CertTree := (.conflictDup 1 3 8 10)
theorem t163044_ok : checkTreeNode 12 85 13 [1,5,11,9,0,8,2,0,12,4,3] [] [] t163044 = true := by
  decide +kernel
def t163043 : CertTree := (.branch false t189461 [(4,t189462),(8,t189463)])
theorem t163043_ok : checkTreeNode 12 85 13 [1,5,11,9,0,8,2,12,0,4,3] [] [] t163043 = true := by
  dsimp only [t163043, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t189461_ok,t189462_ok,t189463_ok]
  decide +kernel
def t163042 : CertTree := (.conflictDup 2 4 4 6)
theorem t163042_ok : checkTreeNode 12 85 13 [1,5,11,9,12,8,2,0,0,4,3] [] [] t163042 = true := by
  decide +kernel
def t163041 : CertTree := (.dual 48 [(2,p 0x5d72d071283111ca40c51852882942),(1,p 0x175c941c420c3c62902946),(2,p 0xbae420e21061e3148),(3,p 0x5d121071a2948),(1,p 0x8420294a)] [])
theorem t163041_ok : checkTreeNode 12 85 13 [1,5,11,9,0,8,2,0,0,4,3] [12] [] t163041 = true := by
  decide +kernel
def t163040 : CertTree := (.conflictDup 4 6 8 11)
theorem t163040_ok : checkTreeNode 12 85 13 [1,5,9,0,11,8,2,0,12,4,3] [] [] t163040 = true := by
  decide +kernel
def t163039 : CertTree := (.conflictDup 1 3 6 8)
theorem t163039_ok : checkTreeNode 12 85 13 [1,5,9,0,11,8,2,12,0,4,3] [] [] t163039 = true := by
  decide +kernel
def t163038 : CertTree := (.conflictDup 2 4 4 7)
theorem t163038_ok : checkTreeNode 12 85 13 [1,5,9,12,11,8,2,0,0,4,3] [] [] t163038 = true := by
  decide +kernel
def t163037 : CertTree := (.dual 48 [(2,p 0x5d72d0712830841478c41852082902),(1,p 0x2eb92838841868a41842082102),(2,p 0x2eb90838841868841842082102),(3,p 0x1744841c2908),(1,p 0x84202108)] [])
theorem t163037_ok : checkTreeNode 12 85 13 [1,5,9,0,11,8,2,0,0,4,3] [12] [] t163037 = true := by
  decide +kernel
def t163036 : CertTree := (.dual 2 [(1,p 0x44841c314a)] [])
theorem t163036_ok : checkTreeNode 12 85 13 [1,5,9,11,0,8,2,0,12,4,3] [] [] t163036 = true := by
  decide +kernel
def t163035 : CertTree := (.conflictDup 1 3 6 8)
theorem t163035_ok : checkTreeNode 12 85 13 [1,5,9,11,0,8,2,12,0,4,3] [] [] t163035 = true := by
  decide +kernel
def t163034 : CertTree := (.conflictDup 2 4 4 6)
theorem t163034_ok : checkTreeNode 12 85 13 [1,5,9,11,12,8,2,0,0,4,3] [] [] t163034 = true := by
  decide +kernel
def t163033 : CertTree := (.dual 48 [(2,p 0x5d72d071283111ca40c51852882942),(1,p 0x175c941c420c3c62902946),(2,p 0xbae420e21061e3148),(3,p 0x5d121071a2948),(1,p 0x8420294a)] [])
theorem t163033_ok : checkTreeNode 12 85 13 [1,5,9,11,0,8,2,0,0,4,3] [12] [] t163033 = true := by
  decide +kernel
def t125476 : CertTree := (.conflictDup 0 3 8 10)
theorem t125476_ok : checkTreeNode 12 85 12 [1,5,8,0,0,9,10,2,11,3,4] [] [] t125476 = true := by
  decide +kernel
def t125475 : CertTree := (.advance 6 8 t163273)
theorem t125475_ok : checkTreeNode 12 85 12 [1,5,8,0,11,9,10,2,0,3,4] [] [] t125475 = true := by
  dsimp only [t125475, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t163273_ok]
  decide +kernel
def t125474 : CertTree := (.conflictDup 2 4 5 7)
theorem t125474_ok : checkTreeNode 12 85 12 [1,5,8,11,0,9,10,2,0,3,4] [] [] t125474 = true := by
  decide +kernel
def t125473 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e25262278c41852082902),(1,p 0x2e5a5025271e68a41842082102),(2,p 0x172d281e68841842082102),(3,p 0x2d291a2908),(1,p 0x162108)] [])
theorem t125473_ok : checkTreeNode 12 85 12 [1,5,8,0,0,9,10,2,0,3,4] [11] [] t125473 = true := by
  decide +kernel
def t125472 : CertTree := (.conflictDup 0 3 8 10)
theorem t125472_ok : checkTreeNode 12 85 12 [1,5,8,0,10,9,0,2,11,3,4] [] [] t125472 = true := by
  decide +kernel
def t125471 : CertTree := (.conflictDup 1 3 6 8)
theorem t125471_ok : checkTreeNode 12 85 12 [1,5,8,0,10,9,11,2,0,3,4] [] [] t125471 = true := by
  decide +kernel
def t125470 : CertTree := (.conflictDup 2 4 4 6)
theorem t125470_ok : checkTreeNode 12 85 12 [1,5,8,11,10,9,0,2,0,3,4] [] [] t125470 = true := by
  decide +kernel
def t125469 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839478c41852082902),(1,p 0x5cb4a0990730739468a41842082102),(2,p 0x5cb4a0890730739468841842082102),(3,p 0x5a524473982908),(1,p 0x739c2108)] [])
theorem t125469_ok : checkTreeNode 12 85 12 [1,5,8,0,10,9,0,2,0,3,4] [11] [] t125469 = true := by
  decide +kernel
def t125468 : CertTree := (.conflictDup 2 4 8 11)
theorem t125468_ok : checkTreeNode 12 85 12 [1,5,8,10,0,9,0,2,11,3,4] [] [] t125468 = true := by
  decide +kernel
def t125467 : CertTree := (.conflictDup 1 3 6 8)
theorem t125467_ok : checkTreeNode 12 85 12 [1,5,8,10,0,9,11,2,0,3,4] [] [] t125467 = true := by
  decide +kernel
def t125466 : CertTree := (.branch false t163270 [(6,t163271),(8,t163272)])
theorem t125466_ok : checkTreeNode 12 85 12 [1,5,8,10,11,9,0,2,0,3,4] [] [] t125466 = true := by
  dsimp only [t125466, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t163270_ok,t163271_ok,t163272_ok]
  decide +kernel
def t125465 : CertTree := (.dual 48 [(2,p 0x5cb4a0b9273111ca40c51852882942),(1,p 0x172d282641cc3c62902946),(2,p 0xb96941120e61e3148),(3,p 0x1694911ce61a2948),(1,p 0x739c294a)] [])
theorem t125465_ok : checkTreeNode 12 85 12 [1,5,8,10,0,9,0,2,0,3,4] [11] [] t125465 = true := by
  decide +kernel
def t125464 : CertTree := (.conflictDup 0 3 8 10)
theorem t125464_ok : checkTreeNode 12 85 12 [1,5,8,0,9,0,10,2,11,3,4] [] [] t125464 = true := by
  decide +kernel
def t125463 : CertTree := (.advance 6 8 t163269)
theorem t125463_ok : checkTreeNode 12 85 12 [1,5,8,0,9,11,10,2,0,3,4] [] [] t125463 = true := by
  dsimp only [t125463, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t163269_ok]
  decide +kernel
def t125462 : CertTree := (.dual 10000 [(1250,p 0x5cb4a0524e4483143188),(1250,p 0x318c)] [])
theorem t125462_ok : checkTreeNode 12 85 12 [1,5,8,11,9,0,10,2,0,3,4] [] [] t125462 = true := by
  decide +kernel
def t125461 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e4c831478c41852082902),(1,p 0x5cb4a04a4e44731468a41842082102),(2,p 0x2e5a5044731468841842082102),(3,p 0x5a523c63142908),(1,p 0x63182108)] [])
theorem t125461_ok : checkTreeNode 12 85 12 [1,5,8,0,9,0,10,2,0,3,4] [11] [] t125461 = true := by
  decide +kernel
def t125460 : CertTree := (.conflictDup 0 3 8 10)
theorem t125460_ok : checkTreeNode 12 85 12 [1,5,8,0,9,10,0,2,11,3,4] [] [] t125460 = true := by
  decide +kernel
def t125459 : CertTree := (.conflictDup 1 3 6 8)
theorem t125459_ok : checkTreeNode 12 85 12 [1,5,8,0,9,10,11,2,0,3,4] [] [] t125459 = true := by
  decide +kernel
def t125458 : CertTree := (.conflictDup 2 4 4 6)
theorem t125458_ok : checkTreeNode 12 85 12 [1,5,8,11,9,10,0,2,0,3,4] [] [] t125458 = true := by
  decide +kernel
def t125457 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839478c41852082902),(1,p 0x5cb4a0990730739468a41842082102),(2,p 0x5cb4a0890730739468841842082102),(3,p 0x5a524473982908),(1,p 0x739c2108)] [])
theorem t125457_ok : checkTreeNode 12 85 12 [1,5,8,0,9,10,0,2,0,3,4] [11] [] t125457 = true := by
  decide +kernel
def t125456 : CertTree := (.conflictDup 2 4 8 11)
theorem t125456_ok : checkTreeNode 12 85 12 [1,5,8,10,9,0,0,2,11,3,4] [] [] t125456 = true := by
  decide +kernel
def t125455 : CertTree := (.conflictDup 1 3 6 8)
theorem t125455_ok : checkTreeNode 12 85 12 [1,5,8,10,9,0,11,2,0,3,4] [] [] t125455 = true := by
  decide +kernel
def t125454 : CertTree := (.branch false t163266 [(6,t163267),(8,t163268)])
theorem t125454_ok : checkTreeNode 12 85 12 [1,5,8,10,9,11,0,2,0,3,4] [] [] t125454 = true := by
  dsimp only [t125454, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t163266_ok,t163267_ok,t163268_ok]
  decide +kernel
def t125453 : CertTree := (.dual 48 [(2,p 0x172d282e99062873103186),(1,p 0xb9694134473143188),(2,p 0xb9694114473143188),(3,p 0xb4a489e318a),(1,p 0x1e318c)] [])
theorem t125453_ok : checkTreeNode 12 85 12 [1,5,8,10,9,0,0,2,0,3,4] [11] [] t125453 = true := by
  decide +kernel
def t125452 : CertTree := (.conflictDup 0 3 8 10)
theorem t125452_ok : checkTreeNode 12 85 12 [1,5,8,9,0,10,0,2,11,3,4] [] [] t125452 = true := by
  decide +kernel
def t125451 : CertTree := (.conflictDup 1 3 6 8)
theorem t125451_ok : checkTreeNode 12 85 12 [1,5,8,9,0,10,11,2,0,3,4] [] [] t125451 = true := by
  decide +kernel
def t125450 : CertTree := (.branch false t163263 [(6,t163264),(8,t163265)])
theorem t125450_ok : checkTreeNode 12 85 12 [1,5,8,9,11,10,0,2,0,3,4] [] [] t125450 = true := by
  dsimp only [t125450, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t163263_ok,t163264_ok,t163265_ok]
  decide +kernel
def t125449 : CertTree := (.dual 48 [(2,p 0x5cb4a0b9273111ca40c51852882942),(1,p 0x172d282641cc3c62902946),(2,p 0xb96941120e61e3148),(3,p 0x1694911ce61a2948),(1,p 0x739c294a)] [])
theorem t125449_ok : checkTreeNode 12 85 12 [1,5,8,9,0,10,0,2,0,3,4] [11] [] t125449 = true := by
  decide +kernel
def t125448 : CertTree := (.conflictDup 0 3 8 10)
theorem t125448_ok : checkTreeNode 12 85 12 [1,5,8,9,10,0,0,2,11,3,4] [] [] t125448 = true := by
  decide +kernel
def t125447 : CertTree := (.conflictDup 1 3 6 8)
theorem t125447_ok : checkTreeNode 12 85 12 [1,5,8,9,10,0,11,2,0,3,4] [] [] t125447 = true := by
  decide +kernel
def t125446 : CertTree := (.branch false t163260 [(6,t163261),(8,t163262)])
theorem t125446_ok : checkTreeNode 12 85 12 [1,5,8,9,10,11,0,2,0,3,4] [] [] t125446 = true := by
  dsimp only [t125446, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t163260_ok,t163261_ok,t163262_ok]
  decide +kernel
def t125445 : CertTree := (.dual 48 [(2,p 0x172d282e99062873103186),(1,p 0xb9694134473143188),(2,p 0xb9694114473143188),(3,p 0xb4a489e318a),(1,p 0x1e318c)] [])
theorem t125445_ok : checkTreeNode 12 85 12 [1,5,8,9,10,0,0,2,0,3,4] [11] [] t125445 = true := by
  decide +kernel
def t125193 : CertTree := (.conflictDup 3 5 7 9)
theorem t125193_ok : checkTreeNode 12 85 12 [1,5,0,10,9,0,2,11,8,4,3] [] [] t125193 = true := by
  decide +kernel
def t125192 : CertTree := (.advance 8 10 t163104)
theorem t125192_ok : checkTreeNode 12 85 12 [1,5,0,10,9,11,2,0,8,4,3] [] [] t125192 = true := by
  dsimp only [t125192, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t163104_ok]
  decide +kernel
def t125191 : CertTree := (.advance 8 10 t163103)
theorem t125191_ok : checkTreeNode 12 85 12 [1,5,11,10,9,0,2,0,8,4,3] [] [] t125191 = true := by
  dsimp only [t125191, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t163103_ok]
  decide +kernel
def t125190 : CertTree := (.dual 48 [(2,p 0x2e5a0e4c8314398834518828c2),(1,p 0x2e4a0e44731431882c418820c2),(2,p 0x2e420e447314318824418820c2),(3,p 0x1121071e318a1c318818c2),(1,p 0x8420318c)] [])
theorem t125190_ok : checkTreeNode 12 85 12 [1,5,0,10,9,0,2,0,8,4,3] [11] [] t125190 = true := by
  decide +kernel
def t125189 : CertTree := (.conflictDup 3 5 7 9)
theorem t125189_ok : checkTreeNode 12 85 12 [1,5,0,9,10,0,2,11,8,4,3] [] [] t125189 = true := by
  decide +kernel
def t125188 : CertTree := (.advance 8 10 t163102)
theorem t125188_ok : checkTreeNode 12 85 12 [1,5,0,9,10,11,2,0,8,4,3] [] [] t125188 = true := by
  dsimp only [t125188, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t163102_ok]
  decide +kernel
def t125187 : CertTree := (.advance 8 10 t163101)
theorem t125187_ok : checkTreeNode 12 85 12 [1,5,11,9,10,0,2,0,8,4,3] [] [] t125187 = true := by
  dsimp only [t125187, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t163101_ok]
  decide +kernel
def t125186 : CertTree := (.dual 48 [(2,p 0x2e5a0e4c8314398834518828c2),(1,p 0x2e4a0e44731431882c418820c2),(2,p 0x2e420e447314318824418820c2),(3,p 0x1121071e318a1c318818c2),(1,p 0x8420318c)] [])
theorem t125186_ok : checkTreeNode 12 85 12 [1,5,0,9,10,0,2,0,8,4,3] [11] [] t125186 = true := by
  decide +kernel
def t125185 : CertTree := (.dual 6 [(1,p 0x88e628d24418820c2)] [])
theorem t125185_ok : checkTreeNode 12 85 12 [1,5,0,0,9,0,2,8,11,4,3] [] [] t125185 = true := by
  decide +kernel
def t125184 : CertTree := (.branch false t163097 [(2,t163098),(3,t163099),(8,t163100)])
theorem t125184_ok : checkTreeNode 12 85 12 [1,5,0,0,9,11,2,8,0,4,3] [] [] t125184 = true := by
  dsimp only [t125184, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t163097_ok,t163098_ok,t163099_ok,t163100_ok]
  decide +kernel
def t125183 : CertTree := (.branch false t163093 [(2,t163094),(5,t163095),(8,t163096)])
theorem t125183_ok : checkTreeNode 12 85 12 [1,5,0,11,9,0,2,8,0,4,3] [] [] t125183 = true := by
  dsimp only [t125183, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t163093_ok,t163094_ok,t163095_ok,t163096_ok]
  decide +kernel
def t125182 : CertTree := (.branch false t163089 [(3,t163090),(5,t163091),(8,t163092)])
theorem t125182_ok : checkTreeNode 12 85 12 [1,5,11,0,9,0,2,8,0,4,3] [] [] t125182 = true := by
  dsimp only [t125182, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t163089_ok,t163090_ok,t163091_ok,t163092_ok]
  decide +kernel
def t125181 : CertTree := (.dual 48 [(2,p 0xb96940b49c990628f34518828c2),(1,p 0xb96940949c88e628d2c418820c2),(2,p 0x5cb4a088e628d24418820c2),(3,p 0xb4a478c628b1c318818c2),(1,p 0x63182108)] [])
theorem t125181_ok : checkTreeNode 12 85 12 [1,5,0,0,9,0,2,8,0,4,3] [11] [] t125181 = true := by
  decide +kernel
def t125180 : CertTree := (.dual 6 [(1,p 0x89e314824418820c2)] [])
theorem t125180_ok : checkTreeNode 12 85 12 [1,5,0,9,0,0,2,8,11,4,3] [] [] t125180 = true := by
  decide +kernel
def t125179 : CertTree := (.branch false t163085 [(2,t163086),(4,t163087),(8,t163088)])
theorem t125179_ok : checkTreeNode 12 85 12 [1,5,0,9,0,11,2,8,0,4,3] [] [] t125179 = true := by
  dsimp only [t125179, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t163085_ok,t163086_ok,t163087_ok,t163088_ok]
  decide +kernel
def t125178 : CertTree := (.branch false t163081 [(2,t163082),(5,t163083),(8,t163084)])
theorem t125178_ok : checkTreeNode 12 85 12 [1,5,0,9,11,0,2,8,0,4,3] [] [] t125178 = true := by
  dsimp only [t125178, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t163081_ok,t163082_ok,t163083_ok,t163084_ok]
  decide +kernel
def t125177 : CertTree := (.branch false t163077 [(4,t163078),(5,t163079),(8,t163080)])
theorem t125177_ok : checkTreeNode 12 85 12 [1,5,11,9,0,0,2,8,0,4,3] [] [] t125177 = true := by
  dsimp only [t125177, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t163077_ok,t163078_ok,t163079_ok,t163080_ok]
  decide +kernel
def t125176 : CertTree := (.dual 48 [(2,p 0xb96940b49c9a2394834518828c2),(1,p 0xb96940949c89e31482c418820c2),(2,p 0x5cb4a089e314824418820c2),(3,p 0xb4a479a29481c318818c2),(1,p 0x1a294a)] [])
theorem t125176_ok : checkTreeNode 12 85 12 [1,5,0,9,0,0,2,8,0,4,3] [11] [] t125176 = true := by
  decide +kernel
def t125175 : CertTree := (.conflictDup 6 8 8 10)
theorem t125175_ok : checkTreeNode 12 85 12 [1,5,0,0,0,8,2,11,9,4,3] [] [] t125175 = true := by
  decide +kernel
def t125174 : CertTree := (.branch false t163073 [(2,t163074),(3,t163075),(7,t163076)])
theorem t125174_ok : checkTreeNode 12 85 12 [1,5,0,0,11,8,2,0,9,4,3] [] [] t125174 = true := by
  dsimp only [t125174, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t163073_ok,t163074_ok,t163075_ok,t163076_ok]
  decide +kernel
def t125173 : CertTree := (.branch false t163069 [(2,t163070),(4,t163071),(7,t163072)])
theorem t125173_ok : checkTreeNode 12 85 12 [1,5,0,11,0,8,2,0,9,4,3] [] [] t125173 = true := by
  dsimp only [t125173, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t163069_ok,t163070_ok,t163071_ok,t163072_ok]
  decide +kernel
def t125172 : CertTree := (.conflictDup 1 3 8 11)
theorem t125172_ok : checkTreeNode 12 85 12 [1,5,11,0,0,8,2,0,9,4,3] [] [] t125172 = true := by
  decide +kernel
def t125171 : CertTree := (.dual 48 [(2,p 0x5cb41c4a0c44f34518828c2),(1,p 0x5c941c420c3cd2c418820c2),(2,p 0x5c841c420c3cd24418820c2),(3,p 0x22420e34b1c318818c2),(1,p 0x2108162108)] [])
theorem t125171_ok : checkTreeNode 12 85 12 [1,5,0,0,0,8,2,0,9,4,3] [11] [] t125171 = true := by
  decide +kernel
def t125170 : CertTree := (.branch false t163065 [(2,t163066),(3,t163067),(7,t163068)])
theorem t125170_ok : checkTreeNode 12 85 12 [1,5,0,0,9,8,2,0,11,4,3] [] [] t125170 = true := by
  dsimp only [t125170, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t163065_ok,t163066_ok,t163067_ok,t163068_ok]
  decide +kernel
def t125169 : CertTree := (.branch false t163061 [(2,t163062),(3,t163063),(8,t163064)])
theorem t125169_ok : checkTreeNode 12 85 12 [1,5,0,0,9,8,2,11,0,4,3] [] [] t125169 = true := by
  dsimp only [t125169, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t163061_ok,t163062_ok,t163063_ok,t163064_ok]
  decide +kernel
def t125168 : CertTree := (.branch false t163057 [(2,t163058),(7,t163059),(8,t163060)])
theorem t125168_ok : checkTreeNode 12 85 12 [1,5,0,11,9,8,2,0,0,4,3] [] [] t125168 = true := by
  dsimp only [t125168, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t163057_ok,t163058_ok,t163059_ok,t163060_ok]
  decide +kernel
def t125167 : CertTree := (.conflictDup 0 3 4 6)
theorem t125167_ok : checkTreeNode 12 85 12 [1,5,11,0,9,8,2,0,0,4,3] [] [] t125167 = true := by
  decide +kernel
def t125166 : CertTree := (.dual 48 [(2,p 0xbae5a0e250610828f34518828c2),(1,p 0x5d7250710830d2c418820c2),(2,p 0x5d7210710830d24418820c2),(3,p 0x2e890838b1c318818c2),(1,p 0x84202108)] [])
theorem t125166_ok : checkTreeNode 12 85 12 [1,5,0,0,9,8,2,0,0,4,3] [11] [] t125166 = true := by
  decide +kernel
def t125165 : CertTree := (.branch false t163053 [(2,t163054),(4,t163055),(7,t163056)])
theorem t125165_ok : checkTreeNode 12 85 12 [1,5,0,9,0,8,2,0,11,4,3] [] [] t125165 = true := by
  dsimp only [t125165, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t163053_ok,t163054_ok,t163055_ok,t163056_ok]
  decide +kernel
def t125164 : CertTree := (.branch false t163049 [(2,t163050),(4,t163051),(8,t163052)])
theorem t125164_ok : checkTreeNode 12 85 12 [1,5,0,9,0,8,2,11,0,4,3] [] [] t125164 = true := by
  dsimp only [t125164, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t163049_ok,t163050_ok,t163051_ok,t163052_ok]
  decide +kernel
def t125163 : CertTree := (.branch false t163045 [(2,t163046),(7,t163047),(8,t163048)])
theorem t125163_ok : checkTreeNode 12 85 12 [1,5,0,9,11,8,2,0,0,4,3] [] [] t125163 = true := by
  dsimp only [t125163, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t163045_ok,t163046_ok,t163047_ok,t163048_ok]
  decide +kernel
def t125162 : CertTree := (.branch false t163041 [(4,t163042),(7,t163043),(8,t163044)])
theorem t125162_ok : checkTreeNode 12 85 12 [1,5,11,9,0,8,2,0,0,4,3] [] [] t125162 = true := by
  dsimp only [t125162, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t163041_ok,t163042_ok,t163043_ok,t163044_ok]
  decide +kernel
def t125161 : CertTree := (.dual 48 [(2,p 0xbae5a0e250622394834518828c2),(1,p 0xbae4a0e21061e31482c418820c2),(2,p 0xbae420e21061e314824418820c2),(3,p 0x5d121071a29481c318818c2),(1,p 0x8420294a)] [])
theorem t125161_ok : checkTreeNode 12 85 12 [1,5,0,9,0,8,2,0,0,4,3] [11] [] t125161 = true := by
  decide +kernel
def t125160 : CertTree := (.conflictDup 0 3 8 10)
theorem t125160_ok : checkTreeNode 12 85 12 [1,5,9,0,0,8,2,0,11,4,3] [] [] t125160 = true := by
  decide +kernel
def t125159 : CertTree := (.dual 2 [(1,p 0x2929162108),(1,p 0x162108)] [])
theorem t125159_ok : checkTreeNode 12 85 12 [1,5,9,0,0,8,2,11,0,4,3] [] [] t125159 = true := by
  decide +kernel
def t125158 : CertTree := (.branch false t163037 [(3,t163038),(7,t163039),(8,t163040)])
theorem t125158_ok : checkTreeNode 12 85 12 [1,5,9,0,11,8,2,0,0,4,3] [] [] t125158 = true := by
  dsimp only [t125158, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t163037_ok,t163038_ok,t163039_ok,t163040_ok]
  decide +kernel
def t125157 : CertTree := (.branch false t163033 [(4,t163034),(7,t163035),(8,t163036)])
theorem t125157_ok : checkTreeNode 12 85 12 [1,5,9,11,0,8,2,0,0,4,3] [] [] t125157 = true := by
  dsimp only [t125157, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t163033_ok,t163034_ok,t163035_ok,t163036_ok]
  decide +kernel
def t125156 : CertTree := (.dual 48 [(2,p 0xbae5a0e25062278c41852082902),(1,p 0xbae4a0e21061e68a41842082102),(2,p 0xbae420e21061e68841842082102),(3,p 0x5d121071a2908),(1,p 0x2108162108)] [])
theorem t125156_ok : checkTreeNode 12 85 12 [1,5,9,0,0,8,2,0,0,4,3] [11] [] t125156 = true := by
  decide +kernel
def t88600 : CertTree := (.conflictDup 1 3 8 10)
theorem t88600_ok : checkTreeNode 12 85 11 [1,5,8,0,0,9,0,2,10,3,4] [] [] t88600 = true := by
  decide +kernel
def t88599 : CertTree := (.branch false t125473 [(3,t125474),(4,t125475),(8,t125476)])
theorem t88599_ok : checkTreeNode 12 85 11 [1,5,8,0,0,9,10,2,0,3,4] [] [] t88599 = true := by
  dsimp only [t88599, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t125473_ok,t125474_ok,t125475_ok,t125476_ok]
  decide +kernel
def t88598 : CertTree := (.branch false t125469 [(3,t125470),(6,t125471),(8,t125472)])
theorem t88598_ok : checkTreeNode 12 85 11 [1,5,8,0,10,9,0,2,0,3,4] [] [] t88598 = true := by
  dsimp only [t88598, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t125469_ok,t125470_ok,t125471_ok,t125472_ok]
  decide +kernel
def t88597 : CertTree := (.branch false t125465 [(4,t125466),(6,t125467),(8,t125468)])
theorem t88597_ok : checkTreeNode 12 85 11 [1,5,8,10,0,9,0,2,0,3,4] [] [] t88597 = true := by
  dsimp only [t88597, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t125465_ok,t125466_ok,t125467_ok,t125468_ok]
  decide +kernel
def t88596 : CertTree := (.dual 48 [(2,p 0xb96941724e62278c41852082902),(1,p 0xb96941320e61e68a41842082102),(2,p 0xb96941120e61e68841842082102),(3,p 0x1694911ce61a2908),(1,p 0x1ce7162108)] [])
theorem t88596_ok : checkTreeNode 12 85 11 [1,5,8,0,0,9,0,2,0,3,4] [10] [] t88596 = true := by
  decide +kernel
def t88595 : CertTree := (.conflictDup 1 3 8 10)
theorem t88595_ok : checkTreeNode 12 85 11 [1,5,8,0,9,0,0,2,10,3,4] [] [] t88595 = true := by
  decide +kernel
def t88594 : CertTree := (.branch false t125461 [(3,t125462),(5,t125463),(8,t125464)])
theorem t88594_ok : checkTreeNode 12 85 11 [1,5,8,0,9,0,10,2,0,3,4] [] [] t88594 = true := by
  dsimp only [t88594, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t125461_ok,t125462_ok,t125463_ok,t125464_ok]
  decide +kernel
def t88593 : CertTree := (.branch false t125457 [(3,t125458),(6,t125459),(8,t125460)])
theorem t88593_ok : checkTreeNode 12 85 11 [1,5,8,0,9,10,0,2,0,3,4] [] [] t88593 = true := by
  dsimp only [t88593, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t125457_ok,t125458_ok,t125459_ok,t125460_ok]
  decide +kernel
def t88592 : CertTree := (.branch false t125453 [(5,t125454),(6,t125455),(8,t125456)])
theorem t88592_ok : checkTreeNode 12 85 11 [1,5,8,10,9,0,0,2,0,3,4] [] [] t88592 = true := by
  dsimp only [t88592, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t125453_ok,t125454_ok,t125455_ok,t125456_ok]
  decide +kernel
def t88591 : CertTree := (.dual 48 [(2,p 0xb9694174c831478c41852082902),(1,p 0xb96941344731468a41842082102),(2,p 0xb96941144731468841842082102),(3,p 0x1694913c63142908),(1,p 0x3c63182108)] [])
theorem t88591_ok : checkTreeNode 12 85 11 [1,5,8,0,9,0,0,2,0,3,4] [10] [] t88591 = true := by
  decide +kernel
def t88590 : CertTree := (.conflictDup 2 4 8 11)
theorem t88590_ok : checkTreeNode 12 85 11 [1,5,8,9,0,0,0,2,10,3,4] [] [] t88590 = true := by
  decide +kernel
def t88589 : CertTree := (.dual 8 [(1,p 0x172d281493913452902946),(4,p 0x1a294a)] [])
theorem t88589_ok : checkTreeNode 12 85 11 [1,5,8,9,0,0,10,2,0,3,4] [] [] t88589 = true := by
  decide +kernel
def t88588 : CertTree := (.branch false t125449 [(4,t125450),(6,t125451),(8,t125452)])
theorem t88588_ok : checkTreeNode 12 85 11 [1,5,8,9,0,10,0,2,0,3,4] [] [] t88588 = true := by
  dsimp only [t88588, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t125449_ok,t125450_ok,t125451_ok,t125452_ok]
  decide +kernel
def t88587 : CertTree := (.branch false t125445 [(5,t125446),(6,t125447),(8,t125448)])
theorem t88587_ok : checkTreeNode 12 85 11 [1,5,8,9,10,0,0,2,0,3,4] [] [] t88587 = true := by
  dsimp only [t88587, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t125445_ok,t125446_ok,t125447_ok,t125448_ok]
  decide +kernel
def t88586 : CertTree := (.dual 48 [(2,p 0xb9694174d11ca40c51852882942),(1,p 0x2e5a504d13c62902946),(2,p 0x172d282289e3148),(3,p 0x2d292279a2948),(1,p 0x79a294a)] [])
theorem t88586_ok : checkTreeNode 12 85 11 [1,5,8,9,0,0,0,2,0,3,4] [10] [] t88586 = true := by
  decide +kernel
def t88264 : CertTree := (.conflictDup 6 8 8 10)
theorem t88264_ok : checkTreeNode 12 85 11 [1,5,0,0,9,0,2,10,8,4,3] [] [] t88264 = true := by
  decide +kernel
def t88263 : CertTree := (.conflictDup 5 7 8 10)
theorem t88263_ok : checkTreeNode 12 85 11 [1,5,0,0,9,10,2,0,8,4,3] [] [] t88263 = true := by
  decide +kernel
def t88262 : CertTree := (.branch false t125190 [(2,t125191),(5,t125192),(7,t125193)])
theorem t88262_ok : checkTreeNode 12 85 11 [1,5,0,10,9,0,2,0,8,4,3] [] [] t88262 = true := by
  dsimp only [t88262, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t125190_ok,t125191_ok,t125192_ok,t125193_ok]
  decide +kernel
def t88261 : CertTree := (.conflictDup 1 3 8 11)
theorem t88261_ok : checkTreeNode 12 85 11 [1,5,10,0,9,0,2,0,8,4,3] [] [] t88261 = true := by
  decide +kernel
def t88260 : CertTree := (.dual 48 [(2,p 0x5cb41c990628f34518828c2),(1,p 0x5c941c88e628d2c418820c2),(2,p 0x5c841c88e628d24418820c2),(3,p 0x44841c78c628b1c318818c2),(1,p 0x1084063182108)] [])
theorem t88260_ok : checkTreeNode 12 85 11 [1,5,0,0,9,0,2,0,8,4,3] [10] [] t88260 = true := by
  decide +kernel
def t88259 : CertTree := (.conflictDup 6 8 8 10)
theorem t88259_ok : checkTreeNode 12 85 11 [1,5,0,9,0,0,2,10,8,4,3] [] [] t88259 = true := by
  decide +kernel
def t88258 : CertTree := (.conflictDup 5 7 8 10)
theorem t88258_ok : checkTreeNode 12 85 11 [1,5,0,9,0,10,2,0,8,4,3] [] [] t88258 = true := by
  decide +kernel
def t88257 : CertTree := (.branch false t125186 [(2,t125187),(5,t125188),(7,t125189)])
theorem t88257_ok : checkTreeNode 12 85 11 [1,5,0,9,10,0,2,0,8,4,3] [] [] t88257 = true := by
  dsimp only [t88257, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t125186_ok,t125187_ok,t125188_ok,t125189_ok]
  decide +kernel
def t88256 : CertTree := (.conflictDup 1 3 8 11)
theorem t88256_ok : checkTreeNode 12 85 11 [1,5,10,9,0,0,2,0,8,4,3] [] [] t88256 = true := by
  decide +kernel
def t88255 : CertTree := (.dual 48 [(2,p 0x5cb41c9a2394834518828c2),(1,p 0x5c941c89e31482c418820c2),(2,p 0x5c841c89e314824418820c2),(3,p 0x44841c79a29481c318818c2),(1,p 0x21081a294a)] [])
theorem t88255_ok : checkTreeNode 12 85 11 [1,5,0,9,0,0,2,0,8,4,3] [10] [] t88255 = true := by
  decide +kernel
def t88254 : CertTree := (.branch false t125181 [(2,t125182),(3,t125183),(5,t125184),(8,t125185)])
theorem t88254_ok : checkTreeNode 12 85 11 [1,5,0,0,9,0,2,8,0,4,3] [] [] t88254 = true := by
  dsimp only [t88254, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t125181_ok,t125182_ok,t125183_ok,t125184_ok,t125185_ok]
  decide +kernel
def t88253 : CertTree := (.branch false t125176 [(2,t125177),(4,t125178),(5,t125179),(8,t125180)])
theorem t88253_ok : checkTreeNode 12 85 11 [1,5,0,9,0,0,2,8,0,4,3] [] [] t88253 = true := by
  dsimp only [t88253, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t125176_ok,t125177_ok,t125178_ok,t125179_ok,t125180_ok]
  decide +kernel
def t88252 : CertTree := (.branch false t125171 [(2,t125172),(3,t125173),(4,t125174),(7,t125175)])
theorem t88252_ok : checkTreeNode 12 85 11 [1,5,0,0,0,8,2,0,9,4,3] [] [] t88252 = true := by
  dsimp only [t88252, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t125171_ok,t125172_ok,t125173_ok,t125174_ok,t125175_ok]
  decide +kernel
def t88251 : CertTree := (.branch false t125166 [(2,t125167),(3,t125168),(7,t125169),(8,t125170)])
theorem t88251_ok : checkTreeNode 12 85 11 [1,5,0,0,9,8,2,0,0,4,3] [] [] t88251 = true := by
  dsimp only [t88251, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t125166_ok,t125167_ok,t125168_ok,t125169_ok,t125170_ok]
  decide +kernel
def t88250 : CertTree := (.branch false t125161 [(2,t125162),(4,t125163),(7,t125164),(8,t125165)])
theorem t88250_ok : checkTreeNode 12 85 11 [1,5,0,9,0,8,2,0,0,4,3] [] [] t88250 = true := by
  dsimp only [t88250, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t125161_ok,t125162_ok,t125163_ok,t125164_ok,t125165_ok]
  decide +kernel
def t88249 : CertTree := (.branch false t125156 [(3,t125157),(4,t125158),(7,t125159),(8,t125160)])
theorem t88249_ok : checkTreeNode 12 85 11 [1,5,9,0,0,8,2,0,0,4,3] [] [] t88249 = true := by
  dsimp only [t88249, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t125156_ok,t125157_ok,t125158_ok,t125159_ok,t125160_ok]
  decide +kernel
def t52598 : CertTree := (.conflictDup 0 3 7 10)
theorem t52598_ok : checkTreeNode 12 85 10 [1,5,8,0,0,0,0,2,9,3,4] [] [] t52598 = true := by
  decide +kernel
def t52597 : CertTree := (.dual 10001 [(385,p 0xb96940b49c8a258a41842082102),(384,p 0xb96940b49c8a258841842082102),(385,p 0xb96940a49c89a58841842082102),(3846,p 0x6962108)] [])
theorem t52597_ok : checkTreeNode 12 85 10 [1,5,8,0,0,0,9,2,0,3,4] [] [] t52597 = true := by
  decide +kernel
def t52596 : CertTree := (.branch false t88596 [(3,t88597),(4,t88598),(6,t88599),(8,t88600)])
theorem t52596_ok : checkTreeNode 12 85 10 [1,5,8,0,0,9,0,2,0,3,4] [] [] t52596 = true := by
  dsimp only [t52596, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t88596_ok,t88597_ok,t88598_ok,t88599_ok,t88600_ok]
  decide +kernel
def t52595 : CertTree := (.branch false t88591 [(3,t88592),(5,t88593),(6,t88594),(8,t88595)])
theorem t52595_ok : checkTreeNode 12 85 10 [1,5,8,0,9,0,0,2,0,3,4] [] [] t52595 = true := by
  dsimp only [t52595, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t88591_ok,t88592_ok,t88593_ok,t88594_ok,t88595_ok]
  decide +kernel
def t52594 : CertTree := (.branch false t88586 [(4,t88587),(5,t88588),(6,t88589),(8,t88590)])
theorem t52594_ok : checkTreeNode 12 85 10 [1,5,8,9,0,0,0,2,0,3,4] [] [] t52594 = true := by
  dsimp only [t52594, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t88586_ok,t88587_ok,t88588_ok,t88589_ok,t88590_ok]
  decide +kernel
def t52593 : CertTree := (.dual 48 [(2,p 0x172d282e9a278c41852082902),(1,p 0x172d282689e68a41842082102),(2,p 0x172d282289e68841842082102),(3,p 0x2d292279a2908),(1,p 0x1e6962108)] [])
theorem t52593_ok : checkTreeNode 12 85 10 [1,5,8,0,0,0,0,2,0,3,4] [9] [] t52593 = true := by
  decide +kernel
def t52329 : CertTree := (.dual 48 [(2,p 0x1344f34518828c2),(1,p 0x113cd2c418820c2),(2,p 0x113cd24418820c2),(3,p 0xf34b1c318818c2),(1,p 0x6962108)] [])
theorem t52329_ok : checkTreeNode 12 85 10 [1,5,0,0,0,0,2,9,8,4,3] [] [] t52329 = true := by
  decide +kernel
def t52328 : CertTree := (.dual 2 [(1,p 0x44841c59218c6),(1,p 0x59218c6)] [])
theorem t52328_ok : checkTreeNode 12 85 10 [1,5,0,0,0,9,2,0,8,4,3] [] [] t52328 = true := by
  decide +kernel
def t52327 : CertTree := (.branch false t88260 [(2,t88261),(3,t88262),(5,t88263),(7,t88264)])
theorem t52327_ok : checkTreeNode 12 85 10 [1,5,0,0,9,0,2,0,8,4,3] [] [] t52327 = true := by
  dsimp only [t52327, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t88260_ok,t88261_ok,t88262_ok,t88263_ok,t88264_ok]
  decide +kernel
def t52326 : CertTree := (.branch false t88255 [(2,t88256),(4,t88257),(5,t88258),(7,t88259)])
theorem t52326_ok : checkTreeNode 12 85 10 [1,5,0,9,0,0,2,0,8,4,3] [] [] t52326 = true := by
  dsimp only [t52326, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t88255_ok,t88256_ok,t88257_ok,t88258_ok,t88259_ok]
  decide +kernel
def t52325 : CertTree := (.conflictDup 0 3 8 11)
theorem t52325_ok : checkTreeNode 12 85 10 [1,5,9,0,0,0,2,0,8,4,3] [] [] t52325 = true := by
  decide +kernel
def t52324 : CertTree := (.dual 48 [(2,p 0xb96839344f34518828c2),(1,p 0xb9283913cd2c418820c2),(2,p 0xb9083913cd24418820c2),(3,p 0x890838f34b1c318818c2),(1,p 0x84206962108)] [])
theorem t52324_ok : checkTreeNode 12 85 10 [1,5,0,0,0,0,2,0,8,4,3] [9] [] t52324 = true := by
  decide +kernel
def t52323 : CertTree := (.dual 48 [(2,p 0x1344f34518828c2),(1,p 0x113cd2c418820c2),(2,p 0x113cd24418820c2),(3,p 0xf34b1c318818c2),(1,p 0x6962108)] [])
theorem t52323_ok : checkTreeNode 12 85 10 [1,5,0,0,0,0,2,8,9,4,3] [] [] t52323 = true := by
  decide +kernel
def t52322 : CertTree := (.dual 1 [(1,p 0x94a459218c6)] [])
theorem t52322_ok : checkTreeNode 12 85 10 [1,5,0,0,0,9,2,8,0,4,3] [] [] t52322 = true := by
  decide +kernel
def t52321 : CertTree := (.advance 6 8 t88254)
theorem t52321_ok : checkTreeNode 12 85 10 [1,5,0,0,9,0,2,8,0,4,3] [] [] t52321 = true := by
  dsimp only [t52321, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t88254_ok]
  decide +kernel
def t52320 : CertTree := (.advance 6 8 t88253)
theorem t52320_ok : checkTreeNode 12 85 10 [1,5,0,9,0,0,2,8,0,4,3] [] [] t52320 = true := by
  dsimp only [t52320, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t88253_ok]
  decide +kernel
def t52319 : CertTree := (.dual 9999 [(769,p 0xb96940b49c89e58a41842082102),(3077,p 0x94a47962108),(2308,p 0x162108),(769,p 0x294a)] [])
theorem t52319_ok : checkTreeNode 12 85 10 [1,5,9,0,0,0,2,8,0,4,3] [] [] t52319 = true := by
  decide +kernel
def t52318 : CertTree := (.dual 48 [(2,p 0x172d2816939344f34518828c2),(1,p 0x172d281293913cd2c418820c2),(2,p 0xb9694113cd24418820c2),(3,p 0x16948f34b1c318818c2),(1,p 0x6962108)] [])
theorem t52318_ok : checkTreeNode 12 85 10 [1,5,0,0,0,0,2,8,0,4,3] [9] [] t52318 = true := by
  decide +kernel
def t52317 : CertTree := (.advance 5 7 t88252)
theorem t52317_ok : checkTreeNode 12 85 10 [1,5,0,0,0,8,2,0,9,4,3] [] [] t52317 = true := by
  dsimp only [t52317, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t88252_ok]
  decide +kernel
def t52316 : CertTree := (.dual 1 [(1,p 0x94a459218c6)] [])
theorem t52316_ok : checkTreeNode 12 85 10 [1,5,0,0,0,8,2,9,0,4,3] [] [] t52316 = true := by
  decide +kernel
def t52315 : CertTree := (.advance 5 7 t88251)
theorem t52315_ok : checkTreeNode 12 85 10 [1,5,0,0,9,8,2,0,0,4,3] [] [] t52315 = true := by
  dsimp only [t52315, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t88251_ok]
  decide +kernel
def t52314 : CertTree := (.advance 5 7 t88250)
theorem t52314_ok : checkTreeNode 12 85 10 [1,5,0,9,0,8,2,0,0,4,3] [] [] t52314 = true := by
  dsimp only [t52314, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t88250_ok]
  decide +kernel
def t52313 : CertTree := (.advance 5 7 t88249)
theorem t52313_ok : checkTreeNode 12 85 10 [1,5,9,0,0,8,2,0,0,4,3] [] [] t52313 = true := by
  dsimp only [t52313, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t88249_ok]
  decide +kernel
def t52312 : CertTree := (.dual 48 [(2,p 0x175cb41c4a0c44f34518828c2),(1,p 0x175c941c420c3cd2c418820c2),(2,p 0x175c841c420c3cd24418820c2),(3,p 0xba2420e34b1c318818c2),(1,p 0x2108162108)] [])
theorem t52312_ok : checkTreeNode 12 85 10 [1,5,0,0,0,8,2,0,0,4,3] [9] [] t52312 = true := by
  decide +kernel
def t27787 : CertTree := (.branch false t52593 [(3,t52594),(4,t52595),(5,t52596),(6,t52597),(8,t52598)])
theorem t27787_ok : checkTreeNode 12 85 9 [1,5,8,0,0,0,0,2,0,3,4] [] [] t27787 = true := by
  dsimp only [t27787, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t52593_ok,t52594_ok,t52595_ok,t52596_ok,t52597_ok,t52598_ok]
  decide +kernel
def t27786 : CertTree := (.dual 48 [(2,p 0x2e5a505d344f34518828c2),(1,p 0x2e5a504d13cd2c418820c2),(2,p 0x2e5a504513cd24418820c2),(3,p 0x5a5244f34b1c318818c2),(1,p 0x1e6962108)] [])
theorem t27786_ok : checkTreeNode 12 85 9 [1,5,0,0,0,0,0,2,0,3,4] [8] [] t27786 = true := by
  decide +kernel
def t27542 : CertTree := (.branch false t52324 [(2,t52325),(3,t52326),(4,t52327),(5,t52328),(7,t52329)])
theorem t27542_ok : checkTreeNode 12 85 9 [1,5,0,0,0,0,2,0,8,4,3] [] [] t27542 = true := by
  dsimp only [t27542, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t52324_ok,t52325_ok,t52326_ok,t52327_ok,t52328_ok,t52329_ok]
  decide +kernel
def t27541 : CertTree := (.branch false t52318 [(2,t52319),(3,t52320),(4,t52321),(5,t52322),(8,t52323)])
theorem t27541_ok : checkTreeNode 12 85 9 [1,5,0,0,0,0,2,8,0,4,3] [] [] t27541 = true := by
  dsimp only [t27541, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t52318_ok,t52319_ok,t52320_ok,t52321_ok,t52322_ok,t52323_ok]
  decide +kernel
def t27540 : CertTree := (.branch false t52312 [(2,t52313),(3,t52314),(4,t52315),(7,t52316),(8,t52317)])
theorem t27540_ok : checkTreeNode 12 85 9 [1,5,0,0,0,8,2,0,0,4,3] [] [] t27540 = true := by
  dsimp only [t27540, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t52312_ok,t52313_ok,t52314_ok,t52315_ok,t52316_ok,t52317_ok]
  decide +kernel
end Pure12L85
