import Pure11L72C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000

namespace Pure11L72
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge
open LeapsInBounds.Golomb
def t227810 : CertTree := (.conflictDup 2 5 5 9)
theorem t227810_ok : checkTreeNode 11 72 16 [3,1,15,10,7,12,9,5,6,2] [] [] t227810 = true := by
  decide +kernel
def t227809 : CertTree := (.dual 2 [(1,p 0xe18c4)] [])
theorem t227809_ok : checkTreeNode 11 72 16 [3,1,0,10,7,12,9,5,6,2] [15] [] t227809 = true := by
  decide +kernel
def t227808 : CertTree := (.conflictDup 1 4 6 9)
theorem t227808_ok : checkTreeNode 11 72 16 [3,1,15,7,9,10,12,5,6,2] [14] [] t227808 = true := by
  decide +kernel
def t227807 : CertTree := (.dual 30 [(1,p 0x34518828c2),(2,p 0x2c418820c2),(2,p 0x1c318818c2)] [])
theorem t227807_ok : checkTreeNode 11 72 16 [3,1,0,7,9,10,12,5,6,2] [15,14] [] t227807 = true := by
  decide +kernel
def t227806 : CertTree := (.conflictDup 0 4 6 10)
theorem t227806_ok : checkTreeNode 11 72 16 [3,1,8,15,10,7,6,5,14,2] [] [] t227806 = true := by
  decide +kernel
def t227805 : CertTree := (.dual 30 [(1,p 0x78c41852082902),(2,p 0x68a41842082102),(2,p 0x2908),(1,p 0x2108)] [])
theorem t227805_ok : checkTreeNode 11 72 16 [3,1,8,0,10,7,6,5,14,2] [15] [] t227805 = true := by
  decide +kernel
def t224520 : CertTree := (.branch false t227809 [(2,t227810)])
theorem t224520_ok : checkTreeNode 11 72 15 [3,1,0,10,7,12,9,5,6,2] [] [] t224520 = true := by
  dsimp only [t224520, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t227809_ok,t227810_ok]
  decide +kernel
def t224519 : CertTree := (.conflictDup 2 4 6 10)
theorem t224519_ok : checkTreeNode 11 72 15 [3,1,14,9,7,12,10,5,6,2] [] [] t224519 = true := by
  decide +kernel
def t224518 : CertTree := (.dual 1 [(1,p 0x18c6)] [])
theorem t224518_ok : checkTreeNode 11 72 15 [3,1,0,9,7,12,10,5,6,2] [14] [] t224518 = true := by
  decide +kernel
def t224517 : CertTree := (.conflictDup 0 4 6 10)
theorem t224517_ok : checkTreeNode 11 72 15 [3,1,14,7,9,10,12,5,6,2] [] [] t224517 = true := by
  decide +kernel
def t224516 : CertTree := (.branch false t227807 [(2,t227808)])
theorem t224516_ok : checkTreeNode 11 72 15 [3,1,0,7,9,10,12,5,6,2] [14] [] t224516 = true := by
  dsimp only [t224516, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t227807_ok,t227808_ok]
  decide +kernel
def t224515 : CertTree := (.branch false t227805 [(3,t227806)])
theorem t224515_ok : checkTreeNode 11 72 15 [3,1,8,0,10,7,6,5,14,2] [] [] t224515 = true := by
  dsimp only [t224515, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t227805_ok,t227806_ok]
  decide +kernel
def t224514 : CertTree := (.conflictDup 1 4 4 7)
theorem t224514_ok : checkTreeNode 11 72 15 [3,1,8,14,10,7,6,5,0,2] [] [] t224514 = true := by
  decide +kernel
def t224513 : CertTree := (.dual 30 [(1,p 0x15292814938a49878c41852082902),(2,p 0xa94940a49c68a41842082102),(2,p 0x54a4a02908),(1,p 0xa4a42108)] [])
theorem t224513_ok : checkTreeNode 11 72 15 [3,1,8,0,10,7,6,5,0,2] [14] [] t224513 = true := by
  decide +kernel
def t224512 : CertTree := (.conflictDup 0 4 6 10)
theorem t224512_ok : checkTreeNode 11 72 15 [3,1,8,14,7,10,6,5,13,2] [] [] t224512 = true := by
  decide +kernel
def t224511 : CertTree := (.dual 30 [(1,p 0x78c41852082902),(2,p 0x68a41842082102),(2,p 0x2908),(1,p 0x2108)] [])
theorem t224511_ok : checkTreeNode 11 72 15 [3,1,8,0,7,10,6,5,13,2] [14] [] t224511 = true := by
  decide +kernel
def t216999 : CertTree := (.advance 6 8 t224520)
theorem t216999_ok : checkTreeNode 11 72 14 [3,1,0,10,7,12,9,5,6,2] [] [] t216999 = true := by
  dsimp only [t216999, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t224520_ok]
  decide +kernel
def t216998 : CertTree := (.branch false t224518 [(2,t224519)])
theorem t216998_ok : checkTreeNode 11 72 14 [3,1,0,9,7,12,10,5,6,2] [] [] t216998 = true := by
  dsimp only [t216998, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t224518_ok,t224519_ok]
  decide +kernel
def t216997 : CertTree := (.branch false t224516 [(2,t224517)])
theorem t216997_ok : checkTreeNode 11 72 14 [3,1,0,7,9,10,12,5,6,2] [] [] t216997 = true := by
  dsimp only [t216997, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t224516_ok,t224517_ok]
  decide +kernel
def t216996 : CertTree := (.conflictDup 3 5 5 8)
theorem t216996_ok : checkTreeNode 11 72 14 [3,1,0,8,13,10,6,5,7,2] [] [] t216996 = true := by
  decide +kernel
def t216995 : CertTree := (.conflictDup 1 3 7 10)
theorem t216995_ok : checkTreeNode 11 72 14 [3,1,13,8,0,10,6,5,7,2] [] [] t216995 = true := by
  decide +kernel
def t216994 : CertTree := (.dual 30 [(1,p 0x22394834518828c2),(2,p 0x1e31482c418820c2),(2,p 0x1a29481c318818c2),(1,p 0x294a)] [])
theorem t216994_ok : checkTreeNode 11 72 14 [3,1,0,8,0,10,6,5,7,2] [13] [] t216994 = true := by
  decide +kernel
def t216993 : CertTree := (.branch false t224513 [(3,t224514),(8,t224515)])
theorem t216993_ok : checkTreeNode 11 72 14 [3,1,8,0,10,7,6,5,0,2] [] [] t216993 = true := by
  dsimp only [t216993, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t224513_ok,t224514_ok,t224515_ok]
  decide +kernel
def t216992 : CertTree := (.branch false t224511 [(3,t224512)])
theorem t216992_ok : checkTreeNode 11 72 14 [3,1,8,0,7,10,6,5,13,2] [] [] t216992 = true := by
  dsimp only [t216992, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t224511_ok,t224512_ok]
  decide +kernel
def t216991 : CertTree := (.conflictDup 2 4 5 8)
theorem t216991_ok : checkTreeNode 11 72 14 [3,1,8,13,7,10,6,5,0,2] [] [] t216991 = true := by
  decide +kernel
def t216990 : CertTree := (.dual 30 [(1,p 0x15292814938a49878c41852082902),(2,p 0xa94940a49c68a41842082102),(2,p 0x54a4a02908),(1,p 0xa4a42108)] [])
theorem t216990_ok : checkTreeNode 11 72 14 [3,1,8,0,7,10,6,5,0,2] [13] [] t216990 = true := by
  decide +kernel
def t216989 : CertTree := (.conflictDup 2 4 7 9)
theorem t216989_ok : checkTreeNode 11 72 14 [3,1,8,10,7,0,6,5,13,2] [] [] t216989 = true := by
  decide +kernel
def t216988 : CertTree := (.conflictDup 1 4 5 7)
theorem t216988_ok : checkTreeNode 11 72 14 [3,1,8,10,7,13,6,5,0,2] [] [] t216988 = true := by
  decide +kernel
def t216987 : CertTree := (.dual 30 [(1,p 0xa94940a49ca9062873103186),(2,p 0x54a4a0524e4473143188),(2,p 0x1529281e318a),(1,p 0xa4a4318c)] [])
theorem t216987_ok : checkTreeNode 11 72 14 [3,1,8,10,7,0,6,5,0,2] [13] [] t216987 = true := by
  decide +kernel
def t216986 : CertTree := (.conflictDup 2 4 8 10)
theorem t216986_ok : checkTreeNode 11 72 14 [3,1,8,7,10,0,6,5,13,2] [] [] t216986 = true := by
  decide +kernel
def t216985 : CertTree := (.conflictDup 0 4 5 7)
theorem t216985_ok : checkTreeNode 11 72 14 [3,1,8,7,10,13,6,5,0,2] [] [] t216985 = true := by
  decide +kernel
def t216984 : CertTree := (.dual 30 [(1,p 0xa94940a49ca9062873103186),(2,p 0x54a4a0524e4473143188),(2,p 0x1529281e318a),(1,p 0xa4a4318c)] [])
theorem t216984_ok : checkTreeNode 11 72 14 [3,1,8,7,10,0,6,5,0,2] [13] [] t216984 = true := by
  decide +kernel
def t201617 : CertTree := (.conflictDup 3 5 6 10)
theorem t201617_ok : checkTreeNode 11 72 13 [3,1,0,12,10,7,9,5,6,2] [] [] t201617 = true := by
  decide +kernel
def t201616 : CertTree := (.conflictDup 1 3 7 10)
theorem t201616_ok : checkTreeNode 11 72 13 [3,1,12,0,10,7,9,5,6,2] [] [] t201616 = true := by
  decide +kernel
def t201615 : CertTree := (.dual 30 [(1,p 0xf34518828c2),(2,p 0xd2c418820c2),(2,p 0xb1c318818c2),(1,p 0x2108)] [])
theorem t201615_ok : checkTreeNode 11 72 13 [3,1,0,0,10,7,9,5,6,2] [12] [] t201615 = true := by
  decide +kernel
def t201614 : CertTree := (.conflictDup 3 5 6 10)
theorem t201614_ok : checkTreeNode 11 72 13 [3,1,0,10,12,7,9,5,6,2] [] [] t201614 = true := by
  decide +kernel
def t201613 : CertTree := (.conflictDup 1 3 7 10)
theorem t201613_ok : checkTreeNode 11 72 13 [3,1,12,10,0,7,9,5,6,2] [] [] t201613 = true := by
  decide +kernel
def t201612 : CertTree := (.dual 30 [(1,p 0x22394834518828c2),(2,p 0x1e31482c418820c2),(2,p 0x1a29481c318818c2),(1,p 0x294a)] [])
theorem t201612_ok : checkTreeNode 11 72 13 [3,1,0,10,0,7,9,5,6,2] [12] [] t201612 = true := by
  decide +kernel
def t201611 : CertTree := (.conflictDup 3 5 6 9)
theorem t201611_ok : checkTreeNode 11 72 13 [3,1,0,12,9,7,10,5,6,2] [] [] t201611 = true := by
  decide +kernel
def t201610 : CertTree := (.conflictDup 1 3 7 10)
theorem t201610_ok : checkTreeNode 11 72 13 [3,1,12,0,9,7,10,5,6,2] [] [] t201610 = true := by
  decide +kernel
def t201609 : CertTree := (.dual 30 [(1,p 0xf34518828c2),(2,p 0xd2c418820c2),(2,p 0xb1c318818c2),(1,p 0x2108)] [])
theorem t201609_ok : checkTreeNode 11 72 13 [3,1,0,0,9,7,10,5,6,2] [12] [] t201609 = true := by
  decide +kernel
def t201608 : CertTree := (.conflictDup 3 5 5 7)
theorem t201608_ok : checkTreeNode 11 72 13 [3,1,0,10,9,7,12,5,6,2] [] [] t201608 = true := by
  decide +kernel
def t201607 : CertTree := (.conflictDup 1 3 7 10)
theorem t201607_ok : checkTreeNode 11 72 13 [3,1,12,10,9,7,0,5,6,2] [] [] t201607 = true := by
  decide +kernel
def t201606 : CertTree := (.dual 2 [(1,p 0x1ce70e18c4)] [])
theorem t201606_ok : checkTreeNode 11 72 13 [3,1,0,10,9,7,0,5,6,2] [12] [] t201606 = true := by
  decide +kernel
def t201605 : CertTree := (.conflictDup 3 5 6 9)
theorem t201605_ok : checkTreeNode 11 72 13 [3,1,0,9,12,7,10,5,6,2] [] [] t201605 = true := by
  decide +kernel
def t201604 : CertTree := (.conflictDup 1 3 7 10)
theorem t201604_ok : checkTreeNode 11 72 13 [3,1,12,9,0,7,10,5,6,2] [] [] t201604 = true := by
  decide +kernel
def t201603 : CertTree := (.dual 4 [(1,p 0x1a314824318818c2)] [])
theorem t201603_ok : checkTreeNode 11 72 13 [3,1,0,9,0,7,10,5,6,2] [12] [] t201603 = true := by
  decide +kernel
def t201602 : CertTree := (.conflictDup 4 6 6 8)
theorem t201602_ok : checkTreeNode 11 72 13 [3,1,0,9,10,7,12,5,6,2] [] [] t201602 = true := by
  decide +kernel
def t201601 : CertTree := (.conflictDup 1 3 7 10)
theorem t201601_ok : checkTreeNode 11 72 13 [3,1,12,9,10,7,0,5,6,2] [] [] t201601 = true := by
  decide +kernel
def t201600 : CertTree := (.dual 2 [(1,p 0x1ce70e18c4)] [])
theorem t201600_ok : checkTreeNode 11 72 13 [3,1,0,9,10,7,0,5,6,2] [12] [] t201600 = true := by
  decide +kernel
def t201599 : CertTree := (.conflictDup 3 5 5 7)
theorem t201599_ok : checkTreeNode 11 72 13 [3,1,0,12,7,10,9,5,6,2] [] [] t201599 = true := by
  decide +kernel
def t201598 : CertTree := (.conflictDup 1 3 7 10)
theorem t201598_ok : checkTreeNode 11 72 13 [3,1,12,0,7,10,9,5,6,2] [] [] t201598 = true := by
  decide +kernel
def t201597 : CertTree := (.dual 2 [(1,p 0x48e18c4)] [])
theorem t201597_ok : checkTreeNode 11 72 13 [3,1,0,0,7,10,9,5,6,2] [12] [] t201597 = true := by
  decide +kernel
def t201596 : CertTree := (.advance 7 10 t216999)
theorem t201596_ok : checkTreeNode 11 72 13 [3,1,0,10,7,12,9,5,6,2] [] [] t201596 = true := by
  dsimp only [t201596, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t216999_ok]
  decide +kernel
def t201595 : CertTree := (.conflictDup 1 3 7 10)
theorem t201595_ok : checkTreeNode 11 72 13 [3,1,12,10,7,0,9,5,6,2] [] [] t201595 = true := by
  decide +kernel
def t201594 : CertTree := (.dual 2 [(1,p 0x18c60e18c4),(1,p 0x318c)] [])
theorem t201594_ok : checkTreeNode 11 72 13 [3,1,0,10,7,0,9,5,6,2] [12] [] t201594 = true := by
  decide +kernel
def t201593 : CertTree := (.conflictDup 3 5 5 7)
theorem t201593_ok : checkTreeNode 11 72 13 [3,1,0,12,7,9,10,5,6,2] [] [] t201593 = true := by
  decide +kernel
def t201592 : CertTree := (.conflictDup 1 3 7 10)
theorem t201592_ok : checkTreeNode 11 72 13 [3,1,12,0,7,9,10,5,6,2] [] [] t201592 = true := by
  decide +kernel
def t201591 : CertTree := (.dual 2 [(1,p 0x48e18c4)] [])
theorem t201591_ok : checkTreeNode 11 72 13 [3,1,0,0,7,9,10,5,6,2] [12] [] t201591 = true := by
  decide +kernel
def t201590 : CertTree := (.conflictDup 3 5 6 8)
theorem t201590_ok : checkTreeNode 11 72 13 [3,1,0,10,7,9,12,5,6,2] [] [] t201590 = true := by
  decide +kernel
def t201589 : CertTree := (.conflictDup 1 3 7 10)
theorem t201589_ok : checkTreeNode 11 72 13 [3,1,12,10,7,9,0,5,6,2] [] [] t201589 = true := by
  decide +kernel
def t201588 : CertTree := (.dual 2 [(1,p 0x1ce70e18c4)] [])
theorem t201588_ok : checkTreeNode 11 72 13 [3,1,0,10,7,9,0,5,6,2] [12] [] t201588 = true := by
  decide +kernel
def t201587 : CertTree := (.advance 7 10 t216998)
theorem t201587_ok : checkTreeNode 11 72 13 [3,1,0,9,7,12,10,5,6,2] [] [] t201587 = true := by
  dsimp only [t201587, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t216998_ok]
  decide +kernel
def t201586 : CertTree := (.conflictDup 1 3 7 10)
theorem t201586_ok : checkTreeNode 11 72 13 [3,1,12,9,7,0,10,5,6,2] [] [] t201586 = true := by
  decide +kernel
def t201585 : CertTree := (.dual 2 [(1,p 0x18c60e18c4),(1,p 0x318c)] [])
theorem t201585_ok : checkTreeNode 11 72 13 [3,1,0,9,7,0,10,5,6,2] [12] [] t201585 = true := by
  decide +kernel
def t201584 : CertTree := (.conflictDup 4 6 6 8)
theorem t201584_ok : checkTreeNode 11 72 13 [3,1,0,9,7,10,12,5,6,2] [] [] t201584 = true := by
  decide +kernel
def t201583 : CertTree := (.conflictDup 1 3 7 10)
theorem t201583_ok : checkTreeNode 11 72 13 [3,1,12,9,7,10,0,5,6,2] [] [] t201583 = true := by
  decide +kernel
def t201582 : CertTree := (.dual 2 [(1,p 0x1ce70e18c4)] [])
theorem t201582_ok : checkTreeNode 11 72 13 [3,1,0,9,7,10,0,5,6,2] [12] [] t201582 = true := by
  decide +kernel
def t201581 : CertTree := (.conflictDup 4 6 6 10)
theorem t201581_ok : checkTreeNode 11 72 13 [3,1,0,7,12,10,9,5,6,2] [] [] t201581 = true := by
  decide +kernel
def t201580 : CertTree := (.conflictDup 1 3 7 10)
theorem t201580_ok : checkTreeNode 11 72 13 [3,1,12,7,0,10,9,5,6,2] [] [] t201580 = true := by
  decide +kernel
def t201579 : CertTree := (.dual 4 [(1,p 0x1a314824318818c2)] [])
theorem t201579_ok : checkTreeNode 11 72 13 [3,1,0,7,0,10,9,5,6,2] [12] [] t201579 = true := by
  decide +kernel
def t201578 : CertTree := (.conflictDup 4 6 6 10)
theorem t201578_ok : checkTreeNode 11 72 13 [3,1,0,7,10,12,9,5,6,2] [] [] t201578 = true := by
  decide +kernel
def t201577 : CertTree := (.conflictDup 1 3 7 10)
theorem t201577_ok : checkTreeNode 11 72 13 [3,1,12,7,10,0,9,5,6,2] [] [] t201577 = true := by
  decide +kernel
def t201576 : CertTree := (.dual 2 [(1,p 0x18c60e18c4),(1,p 0x318c)] [])
theorem t201576_ok : checkTreeNode 11 72 13 [3,1,0,7,10,0,9,5,6,2] [12] [] t201576 = true := by
  decide +kernel
def t201575 : CertTree := (.conflictDup 4 6 6 9)
theorem t201575_ok : checkTreeNode 11 72 13 [3,1,0,7,12,9,10,5,6,2] [] [] t201575 = true := by
  decide +kernel
def t201574 : CertTree := (.conflictDup 1 3 7 10)
theorem t201574_ok : checkTreeNode 11 72 13 [3,1,12,7,0,9,10,5,6,2] [] [] t201574 = true := by
  decide +kernel
def t201573 : CertTree := (.dual 4 [(1,p 0x1a314824318818c2)] [])
theorem t201573_ok : checkTreeNode 11 72 13 [3,1,0,7,0,9,10,5,6,2] [12] [] t201573 = true := by
  decide +kernel
def t201572 : CertTree := (.conflictDup 3 5 6 8)
theorem t201572_ok : checkTreeNode 11 72 13 [3,1,0,7,10,9,12,5,6,2] [] [] t201572 = true := by
  decide +kernel
def t201571 : CertTree := (.conflictDup 1 3 7 10)
theorem t201571_ok : checkTreeNode 11 72 13 [3,1,12,7,10,9,0,5,6,2] [] [] t201571 = true := by
  decide +kernel
def t201570 : CertTree := (.dual 2 [(1,p 0x1ce70e18c4)] [])
theorem t201570_ok : checkTreeNode 11 72 13 [3,1,0,7,10,9,0,5,6,2] [12] [] t201570 = true := by
  decide +kernel
def t201569 : CertTree := (.conflictDup 4 6 6 9)
theorem t201569_ok : checkTreeNode 11 72 13 [3,1,0,7,9,12,10,5,6,2] [] [] t201569 = true := by
  decide +kernel
def t201568 : CertTree := (.conflictDup 1 3 7 10)
theorem t201568_ok : checkTreeNode 11 72 13 [3,1,12,7,9,0,10,5,6,2] [] [] t201568 = true := by
  decide +kernel
def t201567 : CertTree := (.dual 2 [(1,p 0x18c60e18c4),(1,p 0x318c)] [])
theorem t201567_ok : checkTreeNode 11 72 13 [3,1,0,7,9,0,10,5,6,2] [12] [] t201567 = true := by
  decide +kernel
def t201566 : CertTree := (.advance 7 10 t216997)
theorem t201566_ok : checkTreeNode 11 72 13 [3,1,0,7,9,10,12,5,6,2] [] [] t201566 = true := by
  dsimp only [t201566, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t216997_ok]
  decide +kernel
def t201565 : CertTree := (.conflictDup 1 3 7 10)
theorem t201565_ok : checkTreeNode 11 72 13 [3,1,12,7,9,10,0,5,6,2] [] [] t201565 = true := by
  decide +kernel
def t201564 : CertTree := (.dual 2 [(1,p 0x1ce70e18c4)] [])
theorem t201564_ok : checkTreeNode 11 72 13 [3,1,0,7,9,10,0,5,6,2] [12] [] t201564 = true := by
  decide +kernel
def t201563 : CertTree := (.branch false t216994 [(2,t216995),(4,t216996)])
theorem t201563_ok : checkTreeNode 11 72 13 [3,1,0,8,0,10,6,5,7,2] [] [] t201563 = true := by
  dsimp only [t201563, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t216994_ok,t216995_ok,t216996_ok]
  decide +kernel
def t201562 : CertTree := (.advance 5 7 t216993)
theorem t201562_ok : checkTreeNode 11 72 13 [3,1,8,0,10,7,6,5,0,2] [] [] t201562 = true := by
  dsimp only [t201562, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t216993_ok]
  decide +kernel
def t201561 : CertTree := (.conflictDup 4 6 6 9)
theorem t201561_ok : checkTreeNode 11 72 13 [3,1,0,9,7,12,6,5,8,2] [] [] t201561 = true := by
  decide +kernel
def t201560 : CertTree := (.conflictDup 1 3 7 9)
theorem t201560_ok : checkTreeNode 11 72 13 [3,1,12,9,7,0,6,5,8,2] [] [] t201560 = true := by
  decide +kernel
def t201559 : CertTree := (.dual 30 [(1,p 0x548314398834518828c2),(2,p 0x44731431882c418820c2),(2,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t201559_ok : checkTreeNode 11 72 13 [3,1,0,9,7,0,6,5,8,2] [12] [] t201559 = true := by
  decide +kernel
def t201558 : CertTree := (.conflictDup 5 7 8 10)
theorem t201558_ok : checkTreeNode 11 72 13 [3,1,9,0,7,8,6,5,12,2] [] [] t201558 = true := by
  decide +kernel
def t201557 : CertTree := (.conflictDup 3 5 5 8)
theorem t201557_ok : checkTreeNode 11 72 13 [3,1,9,12,7,8,6,5,0,2] [] [] t201557 = true := by
  decide +kernel
def t201556 : CertTree := (.dual 30 [(1,p 0x15292814938a49878c41852082902),(2,p 0xa94940a49c68a41842082102),(2,p 0x54a4a02908),(1,p 0xa4a42108)] [])
theorem t201556_ok : checkTreeNode 11 72 13 [3,1,9,0,7,8,6,5,0,2] [12] [] t201556 = true := by
  decide +kernel
def t201555 : CertTree := (.conflictDup 2 4 7 9)
theorem t201555_ok : checkTreeNode 11 72 13 [3,1,9,8,7,0,6,5,12,2] [] [] t201555 = true := by
  decide +kernel
def t201554 : CertTree := (.conflictDup 1 4 5 7)
theorem t201554_ok : checkTreeNode 11 72 13 [3,1,9,8,7,12,6,5,0,2] [] [] t201554 = true := by
  decide +kernel
def t201553 : CertTree := (.dual 30 [(1,p 0xa94940a49ca9062873103186),(2,p 0x54a4a0524e4473143188),(2,p 0x1529281e318a),(1,p 0xa4a4318c)] [])
theorem t201553_ok : checkTreeNode 11 72 13 [3,1,9,8,7,0,6,5,0,2] [12] [] t201553 = true := by
  decide +kernel
def t201552 : CertTree := (.branch false t216990 [(3,t216991),(8,t216992)])
theorem t201552_ok : checkTreeNode 11 72 13 [3,1,8,0,7,10,6,5,0,2] [] [] t201552 = true := by
  dsimp only [t201552, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t216990_ok,t216991_ok,t216992_ok]
  decide +kernel
def t201551 : CertTree := (.branch false t216987 [(5,t216988),(8,t216989)])
theorem t201551_ok : checkTreeNode 11 72 13 [3,1,8,10,7,0,6,5,0,2] [] [] t201551 = true := by
  dsimp only [t201551, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t216987_ok,t216988_ok,t216989_ok]
  decide +kernel
def t201550 : CertTree := (.conflictDup 4 6 6 10)
theorem t201550_ok : checkTreeNode 11 72 13 [3,1,0,7,9,12,6,5,8,2] [] [] t201550 = true := by
  decide +kernel
def t201549 : CertTree := (.conflictDup 1 3 7 9)
theorem t201549_ok : checkTreeNode 11 72 13 [3,1,12,7,9,0,6,5,8,2] [] [] t201549 = true := by
  decide +kernel
def t201548 : CertTree := (.dual 30 [(1,p 0x548314398834518828c2),(2,p 0x44731431882c418820c2),(2,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t201548_ok : checkTreeNode 11 72 13 [3,1,0,7,9,0,6,5,8,2] [12] [] t201548 = true := by
  decide +kernel
def t201547 : CertTree := (.conflictDup 5 7 8 10)
theorem t201547_ok : checkTreeNode 11 72 13 [3,1,9,7,0,8,6,5,12,2] [] [] t201547 = true := by
  decide +kernel
def t201546 : CertTree := (.conflictDup 3 5 5 8)
theorem t201546_ok : checkTreeNode 11 72 13 [3,1,9,7,12,8,6,5,0,2] [] [] t201546 = true := by
  decide +kernel
def t201545 : CertTree := (.dual 30 [(1,p 0x2a525029271493111ca40c51852882942),(2,p 0x54a4a0524e3c62902946),(2,p 0x1529281a2948),(1,p 0xa4a4294a)] [])
theorem t201545_ok : checkTreeNode 11 72 13 [3,1,9,7,0,8,6,5,0,2] [12] [] t201545 = true := by
  decide +kernel
def t201544 : CertTree := (.conflictDup 1 4 7 9)
theorem t201544_ok : checkTreeNode 11 72 13 [3,1,9,7,8,0,6,5,12,2] [] [] t201544 = true := by
  decide +kernel
def t201543 : CertTree := (.conflictDup 0 4 4 6)
theorem t201543_ok : checkTreeNode 11 72 13 [3,1,9,7,8,12,6,5,0,2] [] [] t201543 = true := by
  decide +kernel
def t201542 : CertTree := (.dual 30 [(1,p 0xa94940a49ca9062873103186),(2,p 0x54a4a0524e4473143188),(2,p 0x1529281e318a),(1,p 0xa4a4318c)] [])
theorem t201542_ok : checkTreeNode 11 72 13 [3,1,9,7,8,0,6,5,0,2] [12] [] t201542 = true := by
  decide +kernel
def t201541 : CertTree := (.branch false t216984 [(5,t216985),(8,t216986)])
theorem t201541_ok : checkTreeNode 11 72 13 [3,1,8,7,10,0,6,5,0,2] [] [] t201541 = true := by
  dsimp only [t201541, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t216984_ok,t216985_ok,t216986_ok]
  decide +kernel
def t175085 : CertTree := (.branch false t201615 [(2,t201616),(3,t201617)])
theorem t175085_ok : checkTreeNode 11 72 12 [3,1,0,0,10,7,9,5,6,2] [] [] t175085 = true := by
  dsimp only [t175085, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t201615_ok,t201616_ok,t201617_ok]
  decide +kernel
def t175084 : CertTree := (.branch false t201612 [(2,t201613),(4,t201614)])
theorem t175084_ok : checkTreeNode 11 72 12 [3,1,0,10,0,7,9,5,6,2] [] [] t175084 = true := by
  dsimp only [t175084, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t201612_ok,t201613_ok,t201614_ok]
  decide +kernel
def t175083 : CertTree := (.branch false t201609 [(2,t201610),(3,t201611)])
theorem t175083_ok : checkTreeNode 11 72 12 [3,1,0,0,9,7,10,5,6,2] [] [] t175083 = true := by
  dsimp only [t175083, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t201609_ok,t201610_ok,t201611_ok]
  decide +kernel
def t175082 : CertTree := (.branch false t201606 [(2,t201607),(6,t201608)])
theorem t175082_ok : checkTreeNode 11 72 12 [3,1,0,10,9,7,0,5,6,2] [] [] t175082 = true := by
  dsimp only [t175082, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t201606_ok,t201607_ok,t201608_ok]
  decide +kernel
def t175081 : CertTree := (.branch false t201603 [(2,t201604),(4,t201605)])
theorem t175081_ok : checkTreeNode 11 72 12 [3,1,0,9,0,7,10,5,6,2] [] [] t175081 = true := by
  dsimp only [t175081, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t201603_ok,t201604_ok,t201605_ok]
  decide +kernel
def t175080 : CertTree := (.branch false t201600 [(2,t201601),(6,t201602)])
theorem t175080_ok : checkTreeNode 11 72 12 [3,1,0,9,10,7,0,5,6,2] [] [] t175080 = true := by
  dsimp only [t175080, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t201600_ok,t201601_ok,t201602_ok]
  decide +kernel
def t175079 : CertTree := (.branch false t201597 [(2,t201598),(3,t201599)])
theorem t175079_ok : checkTreeNode 11 72 12 [3,1,0,0,7,10,9,5,6,2] [] [] t175079 = true := by
  dsimp only [t175079, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t201597_ok,t201598_ok,t201599_ok]
  decide +kernel
def t175078 : CertTree := (.branch false t201594 [(2,t201595),(5,t201596)])
theorem t175078_ok : checkTreeNode 11 72 12 [3,1,0,10,7,0,9,5,6,2] [] [] t175078 = true := by
  dsimp only [t175078, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t201594_ok,t201595_ok,t201596_ok]
  decide +kernel
def t175077 : CertTree := (.branch false t201591 [(2,t201592),(3,t201593)])
theorem t175077_ok : checkTreeNode 11 72 12 [3,1,0,0,7,9,10,5,6,2] [] [] t175077 = true := by
  dsimp only [t175077, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t201591_ok,t201592_ok,t201593_ok]
  decide +kernel
def t175076 : CertTree := (.branch false t201588 [(2,t201589),(6,t201590)])
theorem t175076_ok : checkTreeNode 11 72 12 [3,1,0,10,7,9,0,5,6,2] [] [] t175076 = true := by
  dsimp only [t175076, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t201588_ok,t201589_ok,t201590_ok]
  decide +kernel
def t175075 : CertTree := (.branch false t201585 [(2,t201586),(5,t201587)])
theorem t175075_ok : checkTreeNode 11 72 12 [3,1,0,9,7,0,10,5,6,2] [] [] t175075 = true := by
  dsimp only [t175075, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t201585_ok,t201586_ok,t201587_ok]
  decide +kernel
def t175074 : CertTree := (.branch false t201582 [(2,t201583),(6,t201584)])
theorem t175074_ok : checkTreeNode 11 72 12 [3,1,0,9,7,10,0,5,6,2] [] [] t175074 = true := by
  dsimp only [t175074, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t201582_ok,t201583_ok,t201584_ok]
  decide +kernel
def t175073 : CertTree := (.branch false t201579 [(2,t201580),(4,t201581)])
theorem t175073_ok : checkTreeNode 11 72 12 [3,1,0,7,0,10,9,5,6,2] [] [] t175073 = true := by
  dsimp only [t175073, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t201579_ok,t201580_ok,t201581_ok]
  decide +kernel
def t175072 : CertTree := (.branch false t201576 [(2,t201577),(5,t201578)])
theorem t175072_ok : checkTreeNode 11 72 12 [3,1,0,7,10,0,9,5,6,2] [] [] t175072 = true := by
  dsimp only [t175072, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t201576_ok,t201577_ok,t201578_ok]
  decide +kernel
def t175071 : CertTree := (.branch false t201573 [(2,t201574),(4,t201575)])
theorem t175071_ok : checkTreeNode 11 72 12 [3,1,0,7,0,9,10,5,6,2] [] [] t175071 = true := by
  dsimp only [t175071, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t201573_ok,t201574_ok,t201575_ok]
  decide +kernel
def t175070 : CertTree := (.branch false t201570 [(2,t201571),(6,t201572)])
theorem t175070_ok : checkTreeNode 11 72 12 [3,1,0,7,10,9,0,5,6,2] [] [] t175070 = true := by
  dsimp only [t175070, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t201570_ok,t201571_ok,t201572_ok]
  decide +kernel
def t175069 : CertTree := (.branch false t201567 [(2,t201568),(5,t201569)])
theorem t175069_ok : checkTreeNode 11 72 12 [3,1,0,7,9,0,10,5,6,2] [] [] t175069 = true := by
  dsimp only [t175069, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t201567_ok,t201568_ok,t201569_ok]
  decide +kernel
def t175068 : CertTree := (.branch false t201564 [(2,t201565),(6,t201566)])
theorem t175068_ok : checkTreeNode 11 72 12 [3,1,0,7,9,10,0,5,6,2] [] [] t175068 = true := by
  dsimp only [t175068, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t201564_ok,t201565_ok,t201566_ok]
  decide +kernel
def t175067 : CertTree := (.advance 7 9 t201563)
theorem t175067_ok : checkTreeNode 11 72 12 [3,1,0,8,0,10,6,5,7,2] [] [] t175067 = true := by
  dsimp only [t175067, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t201563_ok]
  decide +kernel
def t175066 : CertTree := (.advance 0 3 t201562)
theorem t175066_ok : checkTreeNode 11 72 12 [3,1,8,0,10,7,6,5,0,2] [] [] t175066 = true := by
  dsimp only [t175066, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t201562_ok]
  decide +kernel
def t175065 : CertTree := (.branch false t201559 [(2,t201560),(5,t201561)])
theorem t175065_ok : checkTreeNode 11 72 12 [3,1,0,9,7,0,6,5,8,2] [] [] t175065 = true := by
  dsimp only [t175065, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t201559_ok,t201560_ok,t201561_ok]
  decide +kernel
def t175064 : CertTree := (.branch false t201556 [(3,t201557),(8,t201558)])
theorem t175064_ok : checkTreeNode 11 72 12 [3,1,9,0,7,8,6,5,0,2] [] [] t175064 = true := by
  dsimp only [t175064, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t201556_ok,t201557_ok,t201558_ok]
  decide +kernel
def t175063 : CertTree := (.branch false t201553 [(5,t201554),(8,t201555)])
theorem t175063_ok : checkTreeNode 11 72 12 [3,1,9,8,7,0,6,5,0,2] [] [] t175063 = true := by
  dsimp only [t175063, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t201553_ok,t201554_ok,t201555_ok]
  decide +kernel
def t175062 : CertTree := (.advance 0 3 t201552)
theorem t175062_ok : checkTreeNode 11 72 12 [3,1,8,0,7,10,6,5,0,2] [] [] t175062 = true := by
  dsimp only [t175062, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t201552_ok]
  decide +kernel
def t175061 : CertTree := (.advance 0 3 t201551)
theorem t175061_ok : checkTreeNode 11 72 12 [3,1,8,10,7,0,6,5,0,2] [] [] t175061 = true := by
  dsimp only [t175061, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t201551_ok]
  decide +kernel
def t175060 : CertTree := (.branch false t201548 [(2,t201549),(5,t201550)])
theorem t175060_ok : checkTreeNode 11 72 12 [3,1,0,7,9,0,6,5,8,2] [] [] t175060 = true := by
  dsimp only [t175060, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t201548_ok,t201549_ok,t201550_ok]
  decide +kernel
def t175059 : CertTree := (.branch false t201545 [(4,t201546),(8,t201547)])
theorem t175059_ok : checkTreeNode 11 72 12 [3,1,9,7,0,8,6,5,0,2] [] [] t175059 = true := by
  dsimp only [t175059, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t201545_ok,t201546_ok,t201547_ok]
  decide +kernel
def t175058 : CertTree := (.branch false t201542 [(5,t201543),(8,t201544)])
theorem t175058_ok : checkTreeNode 11 72 12 [3,1,9,7,8,0,6,5,0,2] [] [] t175058 = true := by
  dsimp only [t175058, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t201542_ok,t201543_ok,t201544_ok]
  decide +kernel
def t175057 : CertTree := (.advance 0 3 t201541)
theorem t175057_ok : checkTreeNode 11 72 12 [3,1,8,7,10,0,6,5,0,2] [] [] t175057 = true := by
  dsimp only [t175057, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t201541_ok]
  decide +kernel
def t140515 : CertTree := (.advance 7 9 t175085)
theorem t140515_ok : checkTreeNode 11 72 11 [3,1,0,0,10,7,9,5,6,2] [] [] t140515 = true := by
  dsimp only [t140515, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t175085_ok]
  decide +kernel
def t140514 : CertTree := (.advance 7 9 t175084)
theorem t140514_ok : checkTreeNode 11 72 11 [3,1,0,10,0,7,9,5,6,2] [] [] t140514 = true := by
  dsimp only [t140514, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t175084_ok]
  decide +kernel
def t140513 : CertTree := (.conflictDup 1 3 7 9)
theorem t140513_ok : checkTreeNode 11 72 11 [3,1,10,0,0,7,9,5,6,2] [] [] t140513 = true := by
  decide +kernel
def t140512 : CertTree := (.dual 30 [(1,p 0x44f34518828c2),(2,p 0x3cd2c418820c2),(2,p 0x34b1c318818c2),(1,p 0x162108)] [])
theorem t140512_ok : checkTreeNode 11 72 11 [3,1,0,0,0,7,9,5,6,2] [10] [] t140512 = true := by
  decide +kernel
def t140511 : CertTree := (.advance 7 9 t175083)
theorem t140511_ok : checkTreeNode 11 72 11 [3,1,0,0,9,7,10,5,6,2] [] [] t140511 = true := by
  dsimp only [t140511, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t175083_ok]
  decide +kernel
def t140510 : CertTree := (.advance 7 9 t175082)
theorem t140510_ok : checkTreeNode 11 72 11 [3,1,0,10,9,7,0,5,6,2] [] [] t140510 = true := by
  dsimp only [t140510, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t175082_ok]
  decide +kernel
def t140509 : CertTree := (.conflictDup 1 3 7 9)
theorem t140509_ok : checkTreeNode 11 72 11 [3,1,10,0,9,7,0,5,6,2] [] [] t140509 = true := by
  decide +kernel
def t140508 : CertTree := (.dual 2 [(1,p 0x3c739848e18c4)] [])
theorem t140508_ok : checkTreeNode 11 72 11 [3,1,0,0,9,7,0,5,6,2] [10] [] t140508 = true := by
  decide +kernel
def t140507 : CertTree := (.advance 7 9 t175081)
theorem t140507_ok : checkTreeNode 11 72 11 [3,1,0,9,0,7,10,5,6,2] [] [] t140507 = true := by
  dsimp only [t140507, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t175081_ok]
  decide +kernel
def t140506 : CertTree := (.advance 7 9 t175080)
theorem t140506_ok : checkTreeNode 11 72 11 [3,1,0,9,10,7,0,5,6,2] [] [] t140506 = true := by
  dsimp only [t140506, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t175080_ok]
  decide +kernel
def t140505 : CertTree := (.conflictDup 1 3 7 9)
theorem t140505_ok : checkTreeNode 11 72 11 [3,1,10,9,0,7,0,5,6,2] [] [] t140505 = true := by
  decide +kernel
def t140504 : CertTree := (.dual 3 [(1,p 0x447398314a1c318818c2)] [])
theorem t140504_ok : checkTreeNode 11 72 11 [3,1,0,9,0,7,0,5,6,2] [10] [] t140504 = true := by
  decide +kernel
def t140503 : CertTree := (.advance 7 9 t175079)
theorem t140503_ok : checkTreeNode 11 72 11 [3,1,0,0,7,10,9,5,6,2] [] [] t140503 = true := by
  dsimp only [t140503, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t175079_ok]
  decide +kernel
def t140502 : CertTree := (.advance 7 9 t175078)
theorem t140502_ok : checkTreeNode 11 72 11 [3,1,0,10,7,0,9,5,6,2] [] [] t140502 = true := by
  dsimp only [t140502, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t175078_ok]
  decide +kernel
def t140501 : CertTree := (.conflictDup 1 3 7 9)
theorem t140501_ok : checkTreeNode 11 72 11 [3,1,10,0,7,0,9,5,6,2] [] [] t140501 = true := by
  decide +kernel
def t140500 : CertTree := (.dual 30 [(1,p 0xa90628f34518828c2),(2,p 0x88e628d2c418820c2),(2,p 0x78c628b1c318818c2),(1,p 0x63182108)] [])
theorem t140500_ok : checkTreeNode 11 72 11 [3,1,0,0,7,0,9,5,6,2] [10] [] t140500 = true := by
  decide +kernel
def t140499 : CertTree := (.advance 7 9 t175077)
theorem t140499_ok : checkTreeNode 11 72 11 [3,1,0,0,7,9,10,5,6,2] [] [] t140499 = true := by
  dsimp only [t140499, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t175077_ok]
  decide +kernel
def t140498 : CertTree := (.advance 7 9 t175076)
theorem t140498_ok : checkTreeNode 11 72 11 [3,1,0,10,7,9,0,5,6,2] [] [] t140498 = true := by
  dsimp only [t140498, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t175076_ok]
  decide +kernel
def t140497 : CertTree := (.conflictDup 1 3 7 9)
theorem t140497_ok : checkTreeNode 11 72 11 [3,1,10,0,7,9,0,5,6,2] [] [] t140497 = true := by
  decide +kernel
def t140496 : CertTree := (.dual 2 [(1,p 0x3c739848e18c4)] [])
theorem t140496_ok : checkTreeNode 11 72 11 [3,1,0,0,7,9,0,5,6,2] [10] [] t140496 = true := by
  decide +kernel
def t140495 : CertTree := (.advance 7 9 t175075)
theorem t140495_ok : checkTreeNode 11 72 11 [3,1,0,9,7,0,10,5,6,2] [] [] t140495 = true := by
  dsimp only [t140495, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t175075_ok]
  decide +kernel
def t140494 : CertTree := (.advance 7 9 t175074)
theorem t140494_ok : checkTreeNode 11 72 11 [3,1,0,9,7,10,0,5,6,2] [] [] t140494 = true := by
  dsimp only [t140494, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t175074_ok]
  decide +kernel
def t140493 : CertTree := (.conflictDup 1 3 7 9)
theorem t140493_ok : checkTreeNode 11 72 11 [3,1,10,9,7,0,0,5,6,2] [] [] t140493 = true := by
  decide +kernel
def t140492 : CertTree := (.dual 2 [(1,p 0x44631818c6),(1,p 0x631818c6)] [])
theorem t140492_ok : checkTreeNode 11 72 11 [3,1,0,9,7,0,0,5,6,2] [10] [] t140492 = true := by
  decide +kernel
def t140491 : CertTree := (.advance 7 9 t175073)
theorem t140491_ok : checkTreeNode 11 72 11 [3,1,0,7,0,10,9,5,6,2] [] [] t140491 = true := by
  dsimp only [t140491, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t175073_ok]
  decide +kernel
def t140490 : CertTree := (.advance 7 9 t175072)
theorem t140490_ok : checkTreeNode 11 72 11 [3,1,0,7,10,0,9,5,6,2] [] [] t140490 = true := by
  dsimp only [t140490, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t175072_ok]
  decide +kernel
def t140489 : CertTree := (.conflictDup 1 3 7 9)
theorem t140489_ok : checkTreeNode 11 72 11 [3,1,10,7,0,0,9,5,6,2] [] [] t140489 = true := by
  decide +kernel
def t140488 : CertTree := (.dual 30 [(1,p 0xaa2394834518828c2),(2,p 0x89e31482c418820c2),(2,p 0x79a29481c318818c2),(1,p 0x1a294a)] [])
theorem t140488_ok : checkTreeNode 11 72 11 [3,1,0,7,0,0,9,5,6,2] [10] [] t140488 = true := by
  decide +kernel
def t140487 : CertTree := (.advance 7 9 t175071)
theorem t140487_ok : checkTreeNode 11 72 11 [3,1,0,7,0,9,10,5,6,2] [] [] t140487 = true := by
  dsimp only [t140487, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t175071_ok]
  decide +kernel
def t140486 : CertTree := (.advance 7 9 t175070)
theorem t140486_ok : checkTreeNode 11 72 11 [3,1,0,7,10,9,0,5,6,2] [] [] t140486 = true := by
  dsimp only [t140486, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t175070_ok]
  decide +kernel
def t140485 : CertTree := (.conflictDup 1 3 7 9)
theorem t140485_ok : checkTreeNode 11 72 11 [3,1,10,7,0,9,0,5,6,2] [] [] t140485 = true := by
  decide +kernel
def t140484 : CertTree := (.dual 10002 [(833,p 0x1320e61e314824418820c2),(834,p 0x111ce61a314824418820c2),(2500,p 0x739c294a)] [])
theorem t140484_ok : checkTreeNode 11 72 11 [3,1,0,7,0,9,0,5,6,2] [10] [] t140484 = true := by
  decide +kernel
def t140483 : CertTree := (.advance 7 9 t175069)
theorem t140483_ok : checkTreeNode 11 72 11 [3,1,0,7,9,0,10,5,6,2] [] [] t140483 = true := by
  dsimp only [t140483, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t175069_ok]
  decide +kernel
def t140482 : CertTree := (.advance 7 9 t175068)
theorem t140482_ok : checkTreeNode 11 72 11 [3,1,0,7,9,10,0,5,6,2] [] [] t140482 = true := by
  dsimp only [t140482, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t175068_ok]
  decide +kernel
def t140481 : CertTree := (.conflictDup 1 3 7 9)
theorem t140481_ok : checkTreeNode 11 72 11 [3,1,10,7,9,0,0,5,6,2] [] [] t140481 = true := by
  decide +kernel
def t140480 : CertTree := (.dual 2 [(1,p 0x44631818c6),(1,p 0x631818c6)] [])
theorem t140480_ok : checkTreeNode 11 72 11 [3,1,0,7,9,0,0,5,6,2] [10] [] t140480 = true := by
  decide +kernel
def t140479 : CertTree := (.conflictDup 4 6 6 9)
theorem t140479_ok : checkTreeNode 11 72 11 [3,1,0,0,8,10,6,5,7,2] [] [] t140479 = true := by
  decide +kernel
def t140478 : CertTree := (.conflictDup 3 5 6 9)
theorem t140478_ok : checkTreeNode 11 72 11 [3,1,0,10,8,0,6,5,7,2] [] [] t140478 = true := by
  decide +kernel
def t140477 : CertTree := (.conflictDup 0 3 7 10)
theorem t140477_ok : checkTreeNode 11 72 11 [3,1,10,0,8,0,6,5,7,2] [] [] t140477 = true := by
  decide +kernel
def t140476 : CertTree := (.dual 30 [(1,p 0xa90628f34518828c2),(2,p 0x88e628d2c418820c2),(2,p 0x78c628b1c318818c2),(1,p 0x63182108)] [])
theorem t140476_ok : checkTreeNode 11 72 11 [3,1,0,0,8,0,6,5,7,2] [10] [] t140476 = true := by
  decide +kernel
def t140475 : CertTree := (.advance 6 8 t175067)
theorem t140475_ok : checkTreeNode 11 72 11 [3,1,0,8,0,10,6,5,7,2] [] [] t140475 = true := by
  dsimp only [t140475, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t175067_ok]
  decide +kernel
def t140474 : CertTree := (.conflictDup 3 5 6 9)
theorem t140474_ok : checkTreeNode 11 72 11 [3,1,0,8,10,0,6,5,7,2] [] [] t140474 = true := by
  decide +kernel
def t140473 : CertTree := (.conflictDup 0 3 7 10)
theorem t140473_ok : checkTreeNode 11 72 11 [3,1,10,8,0,0,6,5,7,2] [] [] t140473 = true := by
  decide +kernel
def t140472 : CertTree := (.dual 30 [(1,p 0xaa2394834518828c2),(2,p 0x89e31482c418820c2),(2,p 0x79a29481c318818c2),(1,p 0x1a294a)] [])
theorem t140472_ok : checkTreeNode 11 72 11 [3,1,0,8,0,0,6,5,7,2] [10] [] t140472 = true := by
  decide +kernel
def t140471 : CertTree := (.conflictDup 3 5 7 10)
theorem t140471_ok : checkTreeNode 11 72 11 [3,1,0,9,8,7,6,5,10,2] [] [] t140471 = true := by
  decide +kernel
def t140470 : CertTree := (.conflictDup 1 3 6 8)
theorem t140470_ok : checkTreeNode 11 72 11 [3,1,10,9,8,7,6,5,0,2] [] [] t140470 = true := by
  decide +kernel
def t140469 : CertTree := (.dual 30 [(1,p 0xa94940a49c524c34518828c2),(2,p 0x54a4a0524e2c418820c2),(2,p 0x2a52501c318818c2),(1,p 0x5252)] [])
theorem t140469_ok : checkTreeNode 11 72 11 [3,1,0,9,8,7,6,5,0,2] [10] [] t140469 = true := by
  decide +kernel
def t140468 : CertTree := (.conflictDup 3 5 7 10)
theorem t140468_ok : checkTreeNode 11 72 11 [3,1,0,8,9,7,6,5,10,2] [] [] t140468 = true := by
  decide +kernel
def t140467 : CertTree := (.conflictDup 1 3 6 8)
theorem t140467_ok : checkTreeNode 11 72 11 [3,1,10,8,9,7,6,5,0,2] [] [] t140467 = true := by
  decide +kernel
def t140466 : CertTree := (.dual 30 [(1,p 0xa94940a49c524c34518828c2),(2,p 0x54a4a0524e2c418820c2),(2,p 0x2a52501c318818c2),(1,p 0x5252)] [])
theorem t140466_ok : checkTreeNode 11 72 11 [3,1,0,8,9,7,6,5,0,2] [10] [] t140466 = true := by
  decide +kernel
def t140465 : CertTree := (.conflictDup 0 3 8 10)
theorem t140465_ok : checkTreeNode 11 72 11 [3,1,8,0,0,7,6,5,10,2] [] [] t140465 = true := by
  decide +kernel
def t140464 : CertTree := (.advance 6 8 t175066)
theorem t140464_ok : checkTreeNode 11 72 11 [3,1,8,0,10,7,6,5,0,2] [] [] t140464 = true := by
  dsimp only [t140464, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t175066_ok]
  decide +kernel
def t140463 : CertTree := (.conflictDup 2 4 5 8)
theorem t140463_ok : checkTreeNode 11 72 11 [3,1,8,10,0,7,6,5,0,2] [] [] t140463 = true := by
  decide +kernel
def t140462 : CertTree := (.dual 30 [(1,p 0x54a4a0524e29262278c41852082902),(2,p 0x2a525029271e68a41842082102),(2,p 0x1529281a2908),(1,p 0x2929162108)] [])
theorem t140462_ok : checkTreeNode 11 72 11 [3,1,8,0,0,7,6,5,0,2] [10] [] t140462 = true := by
  decide +kernel
def t140461 : CertTree := (.advance 6 8 t175065)
theorem t140461_ok : checkTreeNode 11 72 11 [3,1,0,9,7,0,6,5,8,2] [] [] t140461 = true := by
  dsimp only [t140461, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t175065_ok]
  decide +kernel
def t140460 : CertTree := (.conflictDup 4 6 7 9)
theorem t140460_ok : checkTreeNode 11 72 11 [3,1,0,9,7,8,6,5,10,2] [] [] t140460 = true := by
  decide +kernel
def t140459 : CertTree := (.conflictDup 1 3 6 8)
theorem t140459_ok : checkTreeNode 11 72 11 [3,1,10,9,7,8,6,5,0,2] [] [] t140459 = true := by
  decide +kernel
def t140458 : CertTree := (.dual 30 [(1,p 0xa94940a49c524c34518828c2),(2,p 0x54a4a0524e2c418820c2),(2,p 0x2a52501c318818c2),(1,p 0x5252)] [])
theorem t140458_ok : checkTreeNode 11 72 11 [3,1,0,9,7,8,6,5,0,2] [10] [] t140458 = true := by
  decide +kernel
def t140457 : CertTree := (.advance 6 8 t175064)
theorem t140457_ok : checkTreeNode 11 72 11 [3,1,9,0,7,8,6,5,0,2] [] [] t140457 = true := by
  dsimp only [t140457, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t175064_ok]
  decide +kernel
def t140456 : CertTree := (.advance 6 8 t175063)
theorem t140456_ok : checkTreeNode 11 72 11 [3,1,9,8,7,0,6,5,0,2] [] [] t140456 = true := by
  dsimp only [t140456, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t175063_ok]
  decide +kernel
def t140455 : CertTree := (.conflictDup 0 3 8 10)
theorem t140455_ok : checkTreeNode 11 72 11 [3,1,8,0,7,0,6,5,10,2] [] [] t140455 = true := by
  decide +kernel
def t140454 : CertTree := (.advance 6 8 t175062)
theorem t140454_ok : checkTreeNode 11 72 11 [3,1,8,0,7,10,6,5,0,2] [] [] t140454 = true := by
  dsimp only [t140454, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t175062_ok]
  decide +kernel
def t140453 : CertTree := (.advance 6 8 t175061)
theorem t140453_ok : checkTreeNode 11 72 11 [3,1,8,10,7,0,6,5,0,2] [] [] t140453 = true := by
  dsimp only [t140453, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t175061_ok]
  decide +kernel
def t140452 : CertTree := (.dual 30 [(1,p 0x54a4a0524e54831478c41852082902),(2,p 0x54a4a0524e44731468a41842082102),(2,p 0x2a52503c63142908),(1,p 0x1494863182108)] [])
theorem t140452_ok : checkTreeNode 11 72 11 [3,1,8,0,7,0,6,5,0,2] [10] [] t140452 = true := by
  decide +kernel
def t140451 : CertTree := (.advance 6 8 t175060)
theorem t140451_ok : checkTreeNode 11 72 11 [3,1,0,7,9,0,6,5,8,2] [] [] t140451 = true := by
  dsimp only [t140451, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t175060_ok]
  decide +kernel
def t140450 : CertTree := (.conflictDup 4 6 7 10)
theorem t140450_ok : checkTreeNode 11 72 11 [3,1,0,7,9,8,6,5,10,2] [] [] t140450 = true := by
  decide +kernel
def t140449 : CertTree := (.conflictDup 1 3 6 8)
theorem t140449_ok : checkTreeNode 11 72 11 [3,1,10,7,9,8,6,5,0,2] [] [] t140449 = true := by
  decide +kernel
def t140448 : CertTree := (.dual 30 [(1,p 0xa94940a49c524c34518828c2),(2,p 0x54a4a0524e2c418820c2),(2,p 0x2a52501c318818c2),(1,p 0x5252)] [])
theorem t140448_ok : checkTreeNode 11 72 11 [3,1,0,7,9,8,6,5,0,2] [10] [] t140448 = true := by
  decide +kernel
def t140447 : CertTree := (.advance 6 8 t175059)
theorem t140447_ok : checkTreeNode 11 72 11 [3,1,9,7,0,8,6,5,0,2] [] [] t140447 = true := by
  dsimp only [t140447, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t175059_ok]
  decide +kernel
def t140446 : CertTree := (.advance 6 8 t175058)
theorem t140446_ok : checkTreeNode 11 72 11 [3,1,9,7,8,0,6,5,0,2] [] [] t140446 = true := by
  dsimp only [t140446, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t175058_ok]
  decide +kernel
def t140445 : CertTree := (.conflictDup 0 3 8 10)
theorem t140445_ok : checkTreeNode 11 72 11 [3,1,8,7,0,0,6,5,10,2] [] [] t140445 = true := by
  decide +kernel
def t140444 : CertTree := (.conflictDup 1 4 5 7)
theorem t140444_ok : checkTreeNode 11 72 11 [3,1,8,7,0,10,6,5,0,2] [] [] t140444 = true := by
  decide +kernel
def t140443 : CertTree := (.advance 6 8 t175057)
theorem t140443_ok : checkTreeNode 11 72 11 [3,1,8,7,10,0,6,5,0,2] [] [] t140443 = true := by
  dsimp only [t140443, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t175057_ok]
  decide +kernel
def t140442 : CertTree := (.dual 30 [(1,p 0x54a4a0524e5511ca40c51852882942),(2,p 0x1529281493913c62902946),(2,p 0x54a4a079a2948),(1,p 0x29291a294a)] [])
theorem t140442_ok : checkTreeNode 11 72 11 [3,1,8,7,0,0,6,5,0,2] [10] [] t140442 = true := by
  decide +kernel
def t101297 : CertTree := (.branch false t140512 [(2,t140513),(3,t140514),(4,t140515)])
theorem t101297_ok : checkTreeNode 11 72 10 [3,1,0,0,0,7,9,5,6,2] [] [] t101297 = true := by
  dsimp only [t101297, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t140512_ok,t140513_ok,t140514_ok,t140515_ok]
  decide +kernel
def t101296 : CertTree := (.branch false t140508 [(2,t140509),(3,t140510),(6,t140511)])
theorem t101296_ok : checkTreeNode 11 72 10 [3,1,0,0,9,7,0,5,6,2] [] [] t101296 = true := by
  dsimp only [t101296, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t140508_ok,t140509_ok,t140510_ok,t140511_ok]
  decide +kernel
def t101295 : CertTree := (.branch false t140504 [(2,t140505),(4,t140506),(6,t140507)])
theorem t101295_ok : checkTreeNode 11 72 10 [3,1,0,9,0,7,0,5,6,2] [] [] t101295 = true := by
  dsimp only [t101295, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t140504_ok,t140505_ok,t140506_ok,t140507_ok]
  decide +kernel
def t101294 : CertTree := (.conflictDup 0 3 7 10)
theorem t101294_ok : checkTreeNode 11 72 10 [3,1,9,0,0,7,0,5,6,2] [] [] t101294 = true := by
  decide +kernel
def t101293 : CertTree := (.dual 9 [(1,p 0x2241cc34b1c318818c2),(1,p 0x1e39cc34b1c318818c2),(1,p 0x1e39cc3491c318818c2),(1,p 0x1ce7162108)] [])
theorem t101293_ok : checkTreeNode 11 72 10 [3,1,0,0,0,7,0,5,6,2] [9] [] t101293 = true := by
  decide +kernel
def t101292 : CertTree := (.branch false t140500 [(2,t140501),(3,t140502),(5,t140503)])
theorem t101292_ok : checkTreeNode 11 72 10 [3,1,0,0,7,0,9,5,6,2] [] [] t101292 = true := by
  dsimp only [t101292, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t140500_ok,t140501_ok,t140502_ok,t140503_ok]
  decide +kernel
def t101291 : CertTree := (.branch false t140496 [(2,t140497),(3,t140498),(6,t140499)])
theorem t101291_ok : checkTreeNode 11 72 10 [3,1,0,0,7,9,0,5,6,2] [] [] t101291 = true := by
  dsimp only [t101291, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t140496_ok,t140497_ok,t140498_ok,t140499_ok]
  decide +kernel
def t101290 : CertTree := (.branch false t140492 [(2,t140493),(5,t140494),(6,t140495)])
theorem t101290_ok : checkTreeNode 11 72 10 [3,1,0,9,7,0,0,5,6,2] [] [] t101290 = true := by
  dsimp only [t101290, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t140492_ok,t140493_ok,t140494_ok,t140495_ok]
  decide +kernel
def t101289 : CertTree := (.conflictDup 0 3 7 10)
theorem t101289_ok : checkTreeNode 11 72 10 [3,1,9,0,7,0,0,5,6,2] [] [] t101289 = true := by
  decide +kernel
def t101288 : CertTree := (.dual 3 [(1,p 0x1e78c628b1c318818c2)] [])
theorem t101288_ok : checkTreeNode 11 72 10 [3,1,0,0,7,0,0,5,6,2] [9] [] t101288 = true := by
  decide +kernel
def t101287 : CertTree := (.branch false t140488 [(2,t140489),(4,t140490),(5,t140491)])
theorem t101287_ok : checkTreeNode 11 72 10 [3,1,0,7,0,0,9,5,6,2] [] [] t101287 = true := by
  dsimp only [t101287, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t140488_ok,t140489_ok,t140490_ok,t140491_ok]
  decide +kernel
def t101286 : CertTree := (.branch false t140484 [(2,t140485),(4,t140486),(6,t140487)])
theorem t101286_ok : checkTreeNode 11 72 10 [3,1,0,7,0,9,0,5,6,2] [] [] t101286 = true := by
  dsimp only [t101286, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t140484_ok,t140485_ok,t140486_ok,t140487_ok]
  decide +kernel
def t101285 : CertTree := (.branch false t140480 [(2,t140481),(5,t140482),(6,t140483)])
theorem t101285_ok : checkTreeNode 11 72 10 [3,1,0,7,9,0,0,5,6,2] [] [] t101285 = true := by
  dsimp only [t101285, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t140480_ok,t140481_ok,t140482_ok,t140483_ok]
  decide +kernel
def t101284 : CertTree := (.conflictDup 0 3 7 10)
theorem t101284_ok : checkTreeNode 11 72 10 [3,1,9,7,0,0,0,5,6,2] [] [] t101284 = true := by
  decide +kernel
def t101283 : CertTree := (.dual 10000 [(455,p 0x2a99a314824418820c2),(227,p 0x2689a314824418820c2),(454,p 0x2689a314824418818c2),(1591,p 0x1134d14a40e18c4),(228,p 0x3cd18a50e18c4),(227,p 0x1a294a)] [])
theorem t101283_ok : checkTreeNode 11 72 10 [3,1,0,7,0,0,0,5,6,2] [9] [] t101283 = true := by
  decide +kernel
def t101282 : CertTree := (.branch false t140476 [(2,t140477),(3,t140478),(5,t140479)])
theorem t101282_ok : checkTreeNode 11 72 10 [3,1,0,0,8,0,6,5,7,2] [] [] t101282 = true := by
  dsimp only [t101282, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t140476_ok,t140477_ok,t140478_ok,t140479_ok]
  decide +kernel
def t101281 : CertTree := (.branch false t140472 [(2,t140473),(4,t140474),(5,t140475)])
theorem t101281_ok : checkTreeNode 11 72 10 [3,1,0,8,0,0,6,5,7,2] [] [] t101281 = true := by
  dsimp only [t101281, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t140472_ok,t140473_ok,t140474_ok,t140475_ok]
  decide +kernel
def t101280 : CertTree := (.conflictDup 6 8 8 10)
theorem t101280_ok : checkTreeNode 11 72 10 [3,1,0,0,8,7,6,5,9,2] [] [] t101280 = true := by
  decide +kernel
def t101279 : CertTree := (.branch false t140469 [(2,t140470),(8,t140471)])
theorem t101279_ok : checkTreeNode 11 72 10 [3,1,0,9,8,7,6,5,0,2] [] [] t101279 = true := by
  dsimp only [t101279, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t140469_ok,t140470_ok,t140471_ok]
  decide +kernel
def t101278 : CertTree := (.conflictDup 0 3 5 7)
theorem t101278_ok : checkTreeNode 11 72 10 [3,1,9,0,8,7,6,5,0,2] [] [] t101278 = true := by
  decide +kernel
def t101277 : CertTree := (.dual 30 [(1,p 0x2a5250292714930f34518828c2),(2,p 0x15292814938d2c418820c2),(2,p 0xa94940b1c318818c2),(1,p 0xa4a42108)] [])
theorem t101277_ok : checkTreeNode 11 72 10 [3,1,0,0,8,7,6,5,0,2] [9] [] t101277 = true := by
  decide +kernel
def t101276 : CertTree := (.conflictDup 6 8 8 10)
theorem t101276_ok : checkTreeNode 11 72 10 [3,1,0,8,0,7,6,5,9,2] [] [] t101276 = true := by
  decide +kernel
def t101275 : CertTree := (.branch false t140466 [(2,t140467),(8,t140468)])
theorem t101275_ok : checkTreeNode 11 72 10 [3,1,0,8,9,7,6,5,0,2] [] [] t101275 = true := by
  dsimp only [t101275, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t140466_ok,t140467_ok,t140468_ok]
  decide +kernel
def t101274 : CertTree := (.conflictDup 1 4 5 8)
theorem t101274_ok : checkTreeNode 11 72 10 [3,1,9,8,0,7,6,5,0,2] [] [] t101274 = true := by
  decide +kernel
def t101273 : CertTree := (.dual 30 [(1,p 0x54a4a0524e292622394834518828c2),(2,p 0x2a525029271e31482c418820c2),(2,p 0x1529281a29481c318818c2),(1,p 0xa4a4294a)] [])
theorem t101273_ok : checkTreeNode 11 72 10 [3,1,0,8,0,7,6,5,0,2] [9] [] t101273 = true := by
  decide +kernel
def t101272 : CertTree := (.branch false t140462 [(3,t140463),(4,t140464),(8,t140465)])
theorem t101272_ok : checkTreeNode 11 72 10 [3,1,8,0,0,7,6,5,0,2] [] [] t101272 = true := by
  dsimp only [t101272, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t140462_ok,t140463_ok,t140464_ok,t140465_ok]
  decide +kernel
def t101271 : CertTree := (.conflictDup 5 7 7 10)
theorem t101271_ok : checkTreeNode 11 72 10 [3,1,0,0,7,9,6,5,8,2] [] [] t101271 = true := by
  decide +kernel
def t101270 : CertTree := (.advance 8 10 t140461)
theorem t101270_ok : checkTreeNode 11 72 10 [3,1,0,9,7,0,6,5,8,2] [] [] t101270 = true := by
  dsimp only [t101270, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t140461_ok]
  decide +kernel
def t101269 : CertTree := (.conflictDup 1 3 8 10)
theorem t101269_ok : checkTreeNode 11 72 10 [3,1,9,0,7,0,6,5,8,2] [] [] t101269 = true := by
  decide +kernel
def t101268 : CertTree := (.dual 30 [(1,p 0xa90628f34518828c2),(2,p 0x88e628d2c418820c2),(2,p 0x78c628b1c318818c2),(1,p 0x63182108)] [])
theorem t101268_ok : checkTreeNode 11 72 10 [3,1,0,0,7,0,6,5,8,2] [9] [] t101268 = true := by
  decide +kernel
def t101267 : CertTree := (.conflictDup 6 8 8 10)
theorem t101267_ok : checkTreeNode 11 72 10 [3,1,0,0,7,8,6,5,9,2] [] [] t101267 = true := by
  decide +kernel
def t101266 : CertTree := (.branch false t140458 [(2,t140459),(8,t140460)])
theorem t101266_ok : checkTreeNode 11 72 10 [3,1,0,9,7,8,6,5,0,2] [] [] t101266 = true := by
  dsimp only [t101266, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t140458_ok,t140459_ok,t140460_ok]
  decide +kernel
def t101265 : CertTree := (.advance 1 3 t140457)
theorem t101265_ok : checkTreeNode 11 72 10 [3,1,9,0,7,8,6,5,0,2] [] [] t101265 = true := by
  dsimp only [t101265, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t140457_ok]
  decide +kernel
def t101264 : CertTree := (.dual 30 [(1,p 0x2a5250292714930f34518828c2),(2,p 0x15292814938d2c418820c2),(2,p 0xa94940b1c318818c2),(1,p 0xa4a42108)] [])
theorem t101264_ok : checkTreeNode 11 72 10 [3,1,0,0,7,8,6,5,0,2] [9] [] t101264 = true := by
  decide +kernel
def t101263 : CertTree := (.conflictDup 6 8 8 10)
theorem t101263_ok : checkTreeNode 11 72 10 [3,1,0,8,7,0,6,5,9,2] [] [] t101263 = true := by
  decide +kernel
def t101262 : CertTree := (.conflictDup 3 5 5 7)
theorem t101262_ok : checkTreeNode 11 72 10 [3,1,0,8,7,9,6,5,0,2] [] [] t101262 = true := by
  decide +kernel
def t101261 : CertTree := (.advance 1 3 t140456)
theorem t101261_ok : checkTreeNode 11 72 10 [3,1,9,8,7,0,6,5,0,2] [] [] t101261 = true := by
  dsimp only [t101261, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t140456_ok]
  decide +kernel
def t101260 : CertTree := (.dual 30 [(1,p 0x54a4a0524e548314398834518828c2),(2,p 0x54a4a0524e44731431882c418820c2),(2,p 0x1529281e318a1c318818c2),(1,p 0xa4a4318c)] [])
theorem t101260_ok : checkTreeNode 11 72 10 [3,1,0,8,7,0,6,5,0,2] [9] [] t101260 = true := by
  decide +kernel
def t101259 : CertTree := (.branch false t140452 [(3,t140453),(5,t140454),(8,t140455)])
theorem t101259_ok : checkTreeNode 11 72 10 [3,1,8,0,7,0,6,5,0,2] [] [] t101259 = true := by
  dsimp only [t101259, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t140452_ok,t140453_ok,t140454_ok,t140455_ok]
  decide +kernel
def t101258 : CertTree := (.conflictDup 5 7 7 10)
theorem t101258_ok : checkTreeNode 11 72 10 [3,1,0,7,0,9,6,5,8,2] [] [] t101258 = true := by
  decide +kernel
def t101257 : CertTree := (.advance 8 10 t140451)
theorem t101257_ok : checkTreeNode 11 72 10 [3,1,0,7,9,0,6,5,8,2] [] [] t101257 = true := by
  dsimp only [t101257, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t140451_ok]
  decide +kernel
def t101256 : CertTree := (.conflictDup 1 3 8 10)
theorem t101256_ok : checkTreeNode 11 72 10 [3,1,9,7,0,0,6,5,8,2] [] [] t101256 = true := by
  decide +kernel
def t101255 : CertTree := (.dual 30 [(1,p 0xaa2394834518828c2),(2,p 0x89e31482c418820c2),(2,p 0x79a29481c318818c2),(1,p 0x1a294a)] [])
theorem t101255_ok : checkTreeNode 11 72 10 [3,1,0,7,0,0,6,5,8,2] [9] [] t101255 = true := by
  decide +kernel
def t101254 : CertTree := (.conflictDup 6 8 8 10)
theorem t101254_ok : checkTreeNode 11 72 10 [3,1,0,7,0,8,6,5,9,2] [] [] t101254 = true := by
  decide +kernel
def t101253 : CertTree := (.branch false t140448 [(2,t140449),(8,t140450)])
theorem t101253_ok : checkTreeNode 11 72 10 [3,1,0,7,9,8,6,5,0,2] [] [] t101253 = true := by
  dsimp only [t101253, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t140448_ok,t140449_ok,t140450_ok]
  decide +kernel
def t101252 : CertTree := (.advance 1 3 t140447)
theorem t101252_ok : checkTreeNode 11 72 10 [3,1,9,7,0,8,6,5,0,2] [] [] t101252 = true := by
  dsimp only [t101252, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t140447_ok]
  decide +kernel
def t101251 : CertTree := (.dual 30 [(1,p 0x54a4a0524e292622394834518828c2),(2,p 0x2a525029271e31482c418820c2),(2,p 0x1529281a29481c318818c2),(1,p 0xa4a4294a)] [])
theorem t101251_ok : checkTreeNode 11 72 10 [3,1,0,7,0,8,6,5,0,2] [9] [] t101251 = true := by
  decide +kernel
def t101250 : CertTree := (.conflictDup 6 8 8 10)
theorem t101250_ok : checkTreeNode 11 72 10 [3,1,0,7,8,0,6,5,9,2] [] [] t101250 = true := by
  decide +kernel
def t101249 : CertTree := (.conflictDup 3 5 5 7)
theorem t101249_ok : checkTreeNode 11 72 10 [3,1,0,7,8,9,6,5,0,2] [] [] t101249 = true := by
  decide +kernel
def t101248 : CertTree := (.advance 1 3 t140446)
theorem t101248_ok : checkTreeNode 11 72 10 [3,1,9,7,8,0,6,5,0,2] [] [] t101248 = true := by
  dsimp only [t101248, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t140446_ok]
  decide +kernel
def t101247 : CertTree := (.dual 30 [(1,p 0x54a4a0524e548314398834518828c2),(2,p 0x54a4a0524e44731431882c418820c2),(2,p 0x1529281e318a1c318818c2),(1,p 0xa4a4318c)] [])
theorem t101247_ok : checkTreeNode 11 72 10 [3,1,0,7,8,0,6,5,0,2] [9] [] t101247 = true := by
  decide +kernel
def t101246 : CertTree := (.branch false t140442 [(4,t140443),(5,t140444),(8,t140445)])
theorem t101246_ok : checkTreeNode 11 72 10 [3,1,8,7,0,0,6,5,0,2] [] [] t101246 = true := by
  dsimp only [t101246, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t140442_ok,t140443_ok,t140444_ok,t140445_ok]
  decide +kernel
def t62504 : CertTree := (.branch false t101293 [(2,t101294),(3,t101295),(4,t101296),(6,t101297)])
theorem t62504_ok : checkTreeNode 11 72 9 [3,1,0,0,0,7,0,5,6,2] [] [] t62504 = true := by
  dsimp only [t62504, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t101293_ok,t101294_ok,t101295_ok,t101296_ok,t101297_ok]
  decide +kernel
def t62503 : CertTree := (.branch false t101288 [(2,t101289),(3,t101290),(5,t101291),(6,t101292)])
theorem t62503_ok : checkTreeNode 11 72 9 [3,1,0,0,7,0,0,5,6,2] [] [] t62503 = true := by
  dsimp only [t62503, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t101288_ok,t101289_ok,t101290_ok,t101291_ok,t101292_ok]
  decide +kernel
def t62502 : CertTree := (.branch false t101283 [(2,t101284),(4,t101285),(5,t101286),(6,t101287)])
theorem t62502_ok : checkTreeNode 11 72 9 [3,1,0,7,0,0,0,5,6,2] [] [] t62502 = true := by
  dsimp only [t62502, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t101283_ok,t101284_ok,t101285_ok,t101286_ok,t101287_ok]
  decide +kernel
def t62501 : CertTree := (.conflictDup 5 7 7 10)
theorem t62501_ok : checkTreeNode 11 72 9 [3,1,0,0,0,8,6,5,7,2] [] [] t62501 = true := by
  decide +kernel
def t62500 : CertTree := (.advance 8 10 t101282)
theorem t62500_ok : checkTreeNode 11 72 9 [3,1,0,0,8,0,6,5,7,2] [] [] t62500 = true := by
  dsimp only [t62500, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t101282_ok]
  decide +kernel
def t62499 : CertTree := (.advance 8 10 t101281)
theorem t62499_ok : checkTreeNode 11 72 9 [3,1,0,8,0,0,6,5,7,2] [] [] t62499 = true := by
  dsimp only [t62499, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t101281_ok]
  decide +kernel
def t62498 : CertTree := (.conflictDup 1 3 8 10)
theorem t62498_ok : checkTreeNode 11 72 9 [3,1,8,0,0,0,6,5,7,2] [] [] t62498 = true := by
  decide +kernel
def t62497 : CertTree := (.dual 30 [(1,p 0x1544f34518828c2),(2,p 0x113cd2c418820c2),(2,p 0xf34b1c318818c2),(1,p 0x6962108)] [])
theorem t62497_ok : checkTreeNode 11 72 9 [3,1,0,0,0,0,6,5,7,2] [8] [] t62497 = true := by
  decide +kernel
def t62496 : CertTree := (.conflictDup 5 7 7 9)
theorem t62496_ok : checkTreeNode 11 72 9 [3,1,0,0,0,7,6,5,8,2] [] [] t62496 = true := by
  decide +kernel
def t62495 : CertTree := (.branch false t101277 [(2,t101278),(3,t101279),(8,t101280)])
theorem t62495_ok : checkTreeNode 11 72 9 [3,1,0,0,8,7,6,5,0,2] [] [] t62495 = true := by
  dsimp only [t62495, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t101277_ok,t101278_ok,t101279_ok,t101280_ok]
  decide +kernel
def t62494 : CertTree := (.branch false t101273 [(2,t101274),(4,t101275),(8,t101276)])
theorem t62494_ok : checkTreeNode 11 72 9 [3,1,0,8,0,7,6,5,0,2] [] [] t62494 = true := by
  dsimp only [t62494, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t101273_ok,t101274_ok,t101275_ok,t101276_ok]
  decide +kernel
def t62493 : CertTree := (.advance 1 3 t101272)
theorem t62493_ok : checkTreeNode 11 72 9 [3,1,8,0,0,7,6,5,0,2] [] [] t62493 = true := by
  dsimp only [t62493, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t101272_ok]
  decide +kernel
def t62492 : CertTree := (.dual 30 [(1,p 0xa94940a49c524c44f34518828c2),(2,p 0x54a4a0524e3cd2c418820c2),(2,p 0x2a525034b1c318818c2),(1,p 0x2929162108)] [])
theorem t62492_ok : checkTreeNode 11 72 9 [3,1,0,0,0,7,6,5,0,2] [8] [] t62492 = true := by
  decide +kernel
def t62491 : CertTree := (.branch false t101268 [(2,t101269),(3,t101270),(5,t101271)])
theorem t62491_ok : checkTreeNode 11 72 9 [3,1,0,0,7,0,6,5,8,2] [] [] t62491 = true := by
  dsimp only [t62491, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t101268_ok,t101269_ok,t101270_ok,t101271_ok]
  decide +kernel
def t62490 : CertTree := (.branch false t101264 [(2,t101265),(3,t101266),(8,t101267)])
theorem t62490_ok : checkTreeNode 11 72 9 [3,1,0,0,7,8,6,5,0,2] [] [] t62490 = true := by
  dsimp only [t62490, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t101264_ok,t101265_ok,t101266_ok,t101267_ok]
  decide +kernel
def t62489 : CertTree := (.branch false t101260 [(2,t101261),(5,t101262),(8,t101263)])
theorem t62489_ok : checkTreeNode 11 72 9 [3,1,0,8,7,0,6,5,0,2] [] [] t62489 = true := by
  dsimp only [t62489, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t101260_ok,t101261_ok,t101262_ok,t101263_ok]
  decide +kernel
def t62488 : CertTree := (.advance 1 3 t101259)
theorem t62488_ok : checkTreeNode 11 72 9 [3,1,8,0,7,0,6,5,0,2] [] [] t62488 = true := by
  dsimp only [t62488, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t101259_ok]
  decide +kernel
def t62487 : CertTree := (.dual 30 [(1,p 0xa94940a49ca90628f34518828c2),(2,p 0xa94940a49c88e628d2c418820c2),(2,p 0x54a4a078c628b1c318818c2),(1,p 0x1494863182108)] [])
theorem t62487_ok : checkTreeNode 11 72 9 [3,1,0,0,7,0,6,5,0,2] [8] [] t62487 = true := by
  decide +kernel
def t62486 : CertTree := (.branch false t101255 [(2,t101256),(4,t101257),(5,t101258)])
theorem t62486_ok : checkTreeNode 11 72 9 [3,1,0,7,0,0,6,5,8,2] [] [] t62486 = true := by
  dsimp only [t62486, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t101255_ok,t101256_ok,t101257_ok,t101258_ok]
  decide +kernel
def t62485 : CertTree := (.branch false t101251 [(2,t101252),(4,t101253),(8,t101254)])
theorem t62485_ok : checkTreeNode 11 72 9 [3,1,0,7,0,8,6,5,0,2] [] [] t62485 = true := by
  dsimp only [t62485, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t101251_ok,t101252_ok,t101253_ok,t101254_ok]
  decide +kernel
def t62484 : CertTree := (.branch false t101247 [(2,t101248),(5,t101249),(8,t101250)])
theorem t62484_ok : checkTreeNode 11 72 9 [3,1,0,7,8,0,6,5,0,2] [] [] t62484 = true := by
  dsimp only [t62484, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t101247_ok,t101248_ok,t101249_ok,t101250_ok]
  decide +kernel
def t62483 : CertTree := (.advance 1 3 t101246)
theorem t62483_ok : checkTreeNode 11 72 9 [3,1,8,7,0,0,6,5,0,2] [] [] t62483 = true := by
  dsimp only [t62483, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t101246_ok]
  decide +kernel
def t62482 : CertTree := (.dual 30 [(1,p 0xa94940a49caa2394834518828c2),(2,p 0xa94940a49c89e31482c418820c2),(2,p 0x54a4a079a29481c318818c2),(1,p 0x29291a294a)] [])
theorem t62482_ok : checkTreeNode 11 72 9 [3,1,0,7,0,0,6,5,0,2] [8] [] t62482 = true := by
  decide +kernel
def t31901 : CertTree := (.dual 2 [(1,p 0x69648e18c4),(1,p 0x6962108)] [])
theorem t31901_ok : checkTreeNode 11 72 8 [3,1,0,0,0,0,7,5,6,2] [] [] t31901 = true := by
  decide +kernel
def t31900 : CertTree := (.advance 8 10 t62504)
theorem t31900_ok : checkTreeNode 11 72 8 [3,1,0,0,0,7,0,5,6,2] [] [] t31900 = true := by
  dsimp only [t31900, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t62504_ok]
  decide +kernel
def t31899 : CertTree := (.advance 8 10 t62503)
theorem t31899_ok : checkTreeNode 11 72 8 [3,1,0,0,7,0,0,5,6,2] [] [] t31899 = true := by
  dsimp only [t31899, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t62503_ok]
  decide +kernel
def t31898 : CertTree := (.advance 8 10 t62502)
theorem t31898_ok : checkTreeNode 11 72 8 [3,1,0,7,0,0,0,5,6,2] [] [] t31898 = true := by
  dsimp only [t31898, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t62502_ok]
  decide +kernel
def t31897 : CertTree := (.conflictDup 1 3 8 10)
theorem t31897_ok : checkTreeNode 11 72 8 [3,1,7,0,0,0,0,5,6,2] [] [] t31897 = true := by
  decide +kernel
def t31896 : CertTree := (.dual 30 [(1,p 0x55544f34518828c2),(2,p 0x5513cd2c418820c2),(2,p 0x3cf34b1c318818c2),(1,p 0x1e6962108)] [])
theorem t31896_ok : checkTreeNode 11 72 8 [3,1,0,0,0,0,0,5,6,2] [7] [] t31896 = true := by
  decide +kernel
def t31895 : CertTree := (.branch false t62497 [(2,t62498),(3,t62499),(4,t62500),(5,t62501)])
theorem t31895_ok : checkTreeNode 11 72 8 [3,1,0,0,0,0,6,5,7,2] [] [] t31895 = true := by
  dsimp only [t31895, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t62497_ok,t62498_ok,t62499_ok,t62500_ok,t62501_ok]
  decide +kernel
def t31894 : CertTree := (.branch false t62492 [(2,t62493),(3,t62494),(4,t62495),(8,t62496)])
theorem t31894_ok : checkTreeNode 11 72 8 [3,1,0,0,0,7,6,5,0,2] [] [] t31894 = true := by
  dsimp only [t31894, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t62492_ok,t62493_ok,t62494_ok,t62495_ok,t62496_ok]
  decide +kernel
def t31893 : CertTree := (.branch false t62487 [(2,t62488),(3,t62489),(5,t62490),(8,t62491)])
theorem t31893_ok : checkTreeNode 11 72 8 [3,1,0,0,7,0,6,5,0,2] [] [] t31893 = true := by
  dsimp only [t31893, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t62487_ok,t62488_ok,t62489_ok,t62490_ok,t62491_ok]
  decide +kernel
def t31892 : CertTree := (.branch false t62482 [(2,t62483),(4,t62484),(5,t62485),(8,t62486)])
theorem t31892_ok : checkTreeNode 11 72 8 [3,1,0,7,0,0,6,5,0,2] [] [] t31892 = true := by
  dsimp only [t31892, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t62482_ok,t62483_ok,t62484_ok,t62485_ok,t62486_ok]
  decide +kernel
def t31891 : CertTree := (.conflictDup 0 3 6 8)
theorem t31891_ok : checkTreeNode 11 72 8 [3,1,7,0,0,0,6,5,0,2] [] [] t31891 = true := by
  decide +kernel
def t31890 : CertTree := (.dual 30 [(1,p 0x15292814939544f34518828c2),(2,p 0x1529281493913cd2c418820c2),(2,p 0xa94940f34b1c318818c2),(1,p 0xa4a46962108)] [])
theorem t31890_ok : checkTreeNode 11 72 8 [3,1,0,0,0,0,6,5,0,2] [7] [] t31890 = true := by
  decide +kernel
def t13352 : CertTree := (.conflictDup 1 3 8 10)
theorem t13352_ok : checkTreeNode 11 72 7 [3,1,6,0,0,0,0,0,5,2] [] [] t13352 = true := by
  decide +kernel
def t13351 : CertTree := (.dual 10000 [(476,p 0x1555134b24418820c2),(476,p 0x154cf34b24418820c2),(1429,p 0x153cf34b1c318818c2),(2381,p 0x1e6962108)] [])
theorem t13351_ok : checkTreeNode 11 72 7 [3,1,0,0,0,0,0,0,5,2] [6] [] t13351 = true := by
  decide +kernel
def t13350 : CertTree := (.branch false t31896 [(2,t31897),(3,t31898),(4,t31899),(5,t31900),(6,t31901)])
theorem t13350_ok : checkTreeNode 11 72 7 [3,1,0,0,0,0,0,5,6,2] [] [] t13350 = true := by
  dsimp only [t13350, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t31896_ok,t31897_ok,t31898_ok,t31899_ok,t31900_ok,t31901_ok]
  decide +kernel
def t13349 : CertTree := (.branch false t31890 [(2,t31891),(3,t31892),(4,t31893),(5,t31894),(8,t31895)])
theorem t13349_ok : checkTreeNode 11 72 7 [3,1,0,0,0,0,6,5,0,2] [] [] t13349 = true := by
  dsimp only [t13349, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t31890_ok,t31891_ok,t31892_ok,t31893_ok,t31894_ok,t31895_ok]
  decide +kernel
end Pure11L72
