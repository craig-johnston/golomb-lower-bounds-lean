import Pure12L85C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000

namespace Pure12L85
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge
open LeapsInBounds.Golomb
def t209747 : CertTree := (.conflictDup 5 7 7 9)
theorem t209747_ok : checkTreeNode 12 85 16 [1,6,0,5,4,8,10,15,3,11,2] [] [] t209747 = true := by
  decide +kernel
def t209746 : CertTree := (.conflictDup 0 3 4 7)
theorem t209746_ok : checkTreeNode 12 85 16 [1,6,15,5,4,8,10,0,3,11,2] [] [] t209746 = true := by
  decide +kernel
def t209745 : CertTree := (.dual 48 [(2,p 0xb968389418420a34518828c2),(1,p 0x5c941c420c2c418820c2),(2,p 0x5c841c420c24418820c2),(3,p 0x22420e1c318818c2),(1,p 0x4210)] [])
theorem t209745_ok : checkTreeNode 12 85 16 [1,6,0,5,4,8,10,0,3,11,2] [15] [] t209745 = true := by
  decide +kernel
def t206295 : CertTree := (.branch false t209745 [(2,t209746),(7,t209747)])
theorem t206295_ok : checkTreeNode 12 85 15 [1,6,0,5,4,8,10,0,3,11,2] [] [] t206295 = true := by
  dsimp only [t206295, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t209745_ok,t209746_ok,t209747_ok]
  decide +kernel
def t196869 : CertTree := (.advance 8 10 t206295)
theorem t196869_ok : checkTreeNode 12 85 14 [1,6,0,5,4,8,10,0,3,11,2] [] [] t196869 = true := by
  dsimp only [t196869, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t206295_ok]
  decide +kernel
def t176872 : CertTree := (.conflictDup 3 5 9 11)
theorem t176872_ok : checkTreeNode 12 85 13 [1,6,0,10,4,5,0,8,3,12,2] [] [] t176872 = true := by
  decide +kernel
def t176871 : CertTree := (.dual 48 [(2,p 0xb96a48b5205a8e34518828c2),(1,p 0x5cb5245a902c418820c2),(2,p 0x5cb5245a9024418820c2),(3,p 0x2e5a921c318818c2),(1,p 0x5a94)] [])
theorem t176871_ok : checkTreeNode 12 85 13 [1,6,0,10,4,5,12,8,3,0,2] [] [] t176871 = true := by
  decide +kernel
def t176870 : CertTree := (.conflictDup 0 3 3 6)
theorem t176870_ok : checkTreeNode 12 85 13 [1,6,12,10,4,5,0,8,3,0,2] [] [] t176870 = true := by
  decide +kernel
def t176869 : CertTree := (.dual 48 [(2,p 0xb96a48b520b92730839439c834518828c2),(1,p 0x5cb5245a904c839839ca2c418820c2),(2,p 0x5cb5245a9044839839ca24418820c2),(3,p 0x172d492239cc1c318818c2),(1,p 0xb52839ce)] [])
theorem t176869_ok : checkTreeNode 12 85 13 [1,6,0,10,4,5,0,8,3,0,2] [12] [] t176869 = true := by
  decide +kernel
def t176868 : CertTree := (.conflictDup 0 3 8 11)
theorem t176868_ok : checkTreeNode 12 85 13 [1,6,10,0,4,5,0,8,3,12,2] [] [] t176868 = true := by
  decide +kernel
def t176867 : CertTree := (.conflictDup 0 3 5 7)
theorem t176867_ok : checkTreeNode 12 85 13 [1,6,10,0,4,5,12,8,3,0,2] [] [] t176867 = true := by
  decide +kernel
def t176866 : CertTree := (.conflictDup 1 3 3 5)
theorem t176866_ok : checkTreeNode 12 85 13 [1,6,10,12,4,5,0,8,3,0,2] [] [] t176866 = true := by
  decide +kernel
def t176865 : CertTree := (.dual 48 [(2,p 0xb96a48b520b92730839478c41852082902),(1,p 0xb96a48b520990730739468a41842082102),(2,p 0xb96a48b520890730739468841842082102),(3,p 0x2e5a924473982908),(1,p 0x16a50739c2108)] [])
theorem t176865_ok : checkTreeNode 12 85 13 [1,6,10,0,4,5,0,8,3,0,2] [12] [] t176865 = true := by
  decide +kernel
def t176864 : CertTree := (.conflictDup 1 3 9 11)
theorem t176864_ok : checkTreeNode 12 85 13 [1,6,8,0,4,5,11,10,3,12,2] [] [] t176864 = true := by
  decide +kernel
def t176863 : CertTree := (.conflictDup 2 5 6 9)
theorem t176863_ok : checkTreeNode 12 85 13 [1,6,8,12,4,5,11,10,3,0,2] [] [] t176863 = true := by
  decide +kernel
def t176862 : CertTree := (.dual 48 [(2,p 0x172d4916a40b51c78c41852082902),(1,p 0xb96a48b52068a41842082102),(2,p 0xb96a48b52068841842082102),(3,p 0x5cb5242908),(1,p 0xb5282108)] [])
theorem t176862_ok : checkTreeNode 12 85 13 [1,6,8,0,4,5,11,10,3,0,2] [12] [] t176862 = true := by
  decide +kernel
def t176861 : CertTree := (.conflictDup 4 6 9 11)
theorem t176861_ok : checkTreeNode 12 85 13 [1,6,0,5,4,10,0,8,3,12,2] [] [] t176861 = true := by
  decide +kernel
def t176860 : CertTree := (.dual 10000 [(833,p 0xb96a48b520528e2c518828c2),(417,p 0xb96a48b520528e24418820c2),(1250,p 0x5294)] [])
theorem t176860_ok : checkTreeNode 12 85 13 [1,6,0,5,4,10,12,8,3,0,2] [] [] t176860 = true := by
  decide +kernel
def t176859 : CertTree := (.conflictDup 0 3 3 6)
theorem t176859_ok : checkTreeNode 12 85 13 [1,6,12,5,4,10,0,8,3,0,2] [] [] t176859 = true := by
  decide +kernel
def t176858 : CertTree := (.dual 48 [(2,p 0xb96a48b520b92730839439c834518828c2),(1,p 0x5cb5245a904c839839ca2c418820c2),(2,p 0x5cb5245a9044839839ca24418820c2),(3,p 0x172d492239cc1c318818c2),(1,p 0xb52839ce)] [])
theorem t176858_ok : checkTreeNode 12 85 13 [1,6,0,5,4,10,0,8,3,0,2] [12] [] t176858 = true := by
  decide +kernel
def t176857 : CertTree := (.advance 9 11 t196869)
theorem t176857_ok : checkTreeNode 12 85 13 [1,6,0,5,4,8,10,0,3,11,2] [] [] t176857 = true := by
  dsimp only [t176857, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t196869_ok]
  decide +kernel
def t143664 : CertTree := (.branch false t176869 [(2,t176870),(6,t176871),(9,t176872)])
theorem t143664_ok : checkTreeNode 12 85 12 [1,6,0,10,4,5,0,8,3,0,2] [] [] t143664 = true := by
  dsimp only [t143664, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t176869_ok,t176870_ok,t176871_ok,t176872_ok]
  decide +kernel
def t143663 : CertTree := (.branch false t176865 [(3,t176866),(6,t176867),(9,t176868)])
theorem t143663_ok : checkTreeNode 12 85 12 [1,6,10,0,4,5,0,8,3,0,2] [] [] t143663 = true := by
  dsimp only [t143663, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t176865_ok,t176866_ok,t176867_ok,t176868_ok]
  decide +kernel
def t143662 : CertTree := (.conflictDup 7 9 9 11)
theorem t143662_ok : checkTreeNode 12 85 12 [1,6,8,0,4,5,0,10,3,11,2] [] [] t143662 = true := by
  decide +kernel
def t143661 : CertTree := (.branch false t176862 [(3,t176863),(9,t176864)])
theorem t143661_ok : checkTreeNode 12 85 12 [1,6,8,0,4,5,11,10,3,0,2] [] [] t143661 = true := by
  dsimp only [t143661, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t176862_ok,t176863_ok,t176864_ok]
  decide +kernel
def t143660 : CertTree := (.conflictDup 0 3 3 5)
theorem t143660_ok : checkTreeNode 12 85 12 [1,6,8,11,4,5,0,10,3,0,2] [] [] t143660 = true := by
  decide +kernel
def t143659 : CertTree := (.dual 48 [(2,p 0xb96a48b520b92730839478c41852082902),(1,p 0xb96a48b520990730739468a41842082102),(2,p 0xb96a48b520890730739468841842082102),(3,p 0x2e5a924473982908),(1,p 0x16a50739c2108)] [])
theorem t143659_ok : checkTreeNode 12 85 12 [1,6,8,0,4,5,0,10,3,0,2] [11] [] t143659 = true := by
  decide +kernel
def t143658 : CertTree := (.dual 10003 [(526,p 0x4c8314418834518828c2),(527,p 0x44831439882c518828c2)] [])
theorem t143658_ok : checkTreeNode 12 85 12 [1,7,0,5,4,0,6,11,3,10,2] [] [] t143658 = true := by
  decide +kernel
def t143657 : CertTree := (.conflictDup 4 6 8 11)
theorem t143657_ok : checkTreeNode 12 85 12 [1,7,0,5,4,11,6,0,3,10,2] [] [] t143657 = true := by
  decide +kernel
def t143656 : CertTree := (.dual 6 [(1,p 0x2e4a0e3c73143988)] [])
theorem t143656_ok : checkTreeNode 12 85 12 [1,7,11,5,4,0,6,0,3,10,2] [] [] t143656 = true := by
  decide +kernel
def t143655 : CertTree := (.dual 48 [(2,p 0x2e5a0e4c8314398834518828c2),(1,p 0x2e4a0e44731431882c418820c2),(2,p 0x2e420e447314318824418820c2),(3,p 0x1121071e318a1c318818c2),(1,p 0x8420318c)] [])
theorem t143655_ok : checkTreeNode 12 85 12 [1,7,0,5,4,0,6,0,3,10,2] [11] [] t143655 = true := by
  decide +kernel
def t143654 : CertTree := (.conflictDup 5 7 8 11)
theorem t143654_ok : checkTreeNode 12 85 12 [1,7,0,5,4,10,6,0,3,11,2] [] [] t143654 = true := by
  decide +kernel
def t143653 : CertTree := (.conflictDup 4 6 7 9)
theorem t143653_ok : checkTreeNode 12 85 12 [1,7,0,5,4,10,6,11,3,0,2] [] [] t143653 = true := by
  decide +kernel
def t143652 : CertTree := (.conflictDup 2 4 5 7)
theorem t143652_ok : checkTreeNode 12 85 12 [1,7,11,5,4,10,6,0,3,0,2] [] [] t143652 = true := by
  decide +kernel
def t143651 : CertTree := (.dual 48 [(2,p 0x5cb524b968389418420a34518828c2),(1,p 0x2e5a925c941c420c2c418820c2),(2,p 0x2e5a925c841c420c24418820c2),(3,p 0x172d4922420e1c318818c2),(1,p 0xb5284210)] [])
theorem t143651_ok : checkTreeNode 12 85 12 [1,7,0,5,4,10,6,0,3,0,2] [11] [] t143651 = true := by
  decide +kernel
def t143650 : CertTree := (.branch false t176858 [(2,t176859),(6,t176860),(9,t176861)])
theorem t143650_ok : checkTreeNode 12 85 12 [1,6,0,5,4,10,0,8,3,0,2] [] [] t143650 = true := by
  dsimp only [t143650, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t176858_ok,t176859_ok,t176860_ok,t176861_ok]
  decide +kernel
def t143649 : CertTree := (.dual 10 [(1,p 0x4c831439882c518828c2),(1,p 0x631818c6)] [])
theorem t143649_ok : checkTreeNode 12 85 12 [1,6,0,5,4,0,8,11,3,10,2] [] [] t143649 = true := by
  decide +kernel
def t143648 : CertTree := (.conflictDup 4 6 8 11)
theorem t143648_ok : checkTreeNode 12 85 12 [1,6,0,5,4,11,8,0,3,10,2] [] [] t143648 = true := by
  decide +kernel
def t143647 : CertTree := (.dual 6 [(1,p 0x2e4a0e3c73143988)] [])
theorem t143647_ok : checkTreeNode 12 85 12 [1,6,11,5,4,0,8,0,3,10,2] [] [] t143647 = true := by
  decide +kernel
def t143646 : CertTree := (.dual 48 [(2,p 0x2e5a0e4c8314398834518828c2),(1,p 0x2e4a0e44731431882c418820c2),(2,p 0x2e420e447314318824418820c2),(3,p 0x1121071e318a1c318818c2),(1,p 0x8420318c)] [])
theorem t143646_ok : checkTreeNode 12 85 12 [1,6,0,5,4,0,8,0,3,10,2] [11] [] t143646 = true := by
  decide +kernel
def t143645 : CertTree := (.conflictDup 4 6 8 10)
theorem t143645_ok : checkTreeNode 12 85 12 [1,6,0,5,4,10,8,0,3,11,2] [] [] t143645 = true := by
  decide +kernel
def t143644 : CertTree := (.conflictDup 4 6 7 9)
theorem t143644_ok : checkTreeNode 12 85 12 [1,6,0,5,4,10,8,11,3,0,2] [] [] t143644 = true := by
  decide +kernel
def t143643 : CertTree := (.conflictDup 0 3 5 7)
theorem t143643_ok : checkTreeNode 12 85 12 [1,6,11,5,4,10,8,0,3,0,2] [] [] t143643 = true := by
  decide +kernel
def t143642 : CertTree := (.dual 48 [(2,p 0x5cb524b968389418420a34518828c2),(1,p 0x2e5a925c941c420c2c418820c2),(2,p 0x2e5a925c841c420c24418820c2),(3,p 0x172d4922420e1c318818c2),(1,p 0xb5284210)] [])
theorem t143642_ok : checkTreeNode 12 85 12 [1,6,0,5,4,10,8,0,3,0,2] [11] [] t143642 = true := by
  decide +kernel
def t143641 : CertTree := (.advance 4 6 t176857)
theorem t143641_ok : checkTreeNode 12 85 12 [1,6,0,5,4,8,10,0,3,11,2] [] [] t143641 = true := by
  dsimp only [t143641, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t176857_ok]
  decide +kernel
def t143640 : CertTree := (.dual 10000 [(833,p 0xb96a48b520528e2c518828c2),(417,p 0xb96a48b520528e24418820c2),(1250,p 0x5294)] [])
theorem t143640_ok : checkTreeNode 12 85 12 [1,6,0,5,4,8,10,11,3,0,2] [] [] t143640 = true := by
  decide +kernel
def t143639 : CertTree := (.conflictDup 0 3 5 7)
theorem t143639_ok : checkTreeNode 12 85 12 [1,6,11,5,4,8,10,0,3,0,2] [] [] t143639 = true := by
  decide +kernel
def t143638 : CertTree := (.dual 48 [(2,p 0x5cb524b968389418420a34518828c2),(1,p 0x2e5a925c941c420c2c418820c2),(2,p 0x2e5a925c841c420c24418820c2),(3,p 0x172d4922420e1c318818c2),(1,p 0xb5284210)] [])
theorem t143638_ok : checkTreeNode 12 85 12 [1,6,0,5,4,8,10,0,3,0,2] [11] [] t143638 = true := by
  decide +kernel
def t104563 : CertTree := (.conflictDup 1 3 8 10)
theorem t104563_ok : checkTreeNode 12 85 11 [1,7,6,0,4,5,0,0,3,10,2] [] [] t104563 = true := by
  decide +kernel
def t104562 : CertTree := (.conflictDup 1 3 7 9)
theorem t104562_ok : checkTreeNode 12 85 11 [1,7,6,0,4,5,0,10,3,0,2] [] [] t104562 = true := by
  decide +kernel
def t104561 : CertTree := (.dual 16 [(1,p 0xb96a4972d0712830941478e41862083102),(2,p 0xb96a4894202108)] [])
theorem t104561_ok : checkTreeNode 12 85 11 [1,7,6,0,4,5,10,0,3,0,2] [] [] t104561 = true := by
  decide +kernel
def t104560 : CertTree := (.conflictDup 0 3 3 5)
theorem t104560_ok : checkTreeNode 12 85 11 [1,7,6,10,4,5,0,0,3,0,2] [] [] t104560 = true := by
  decide +kernel
def t104559 : CertTree := (.dual 48 [(2,p 0x172d492eb92730839478c41852082902),(1,p 0x172d492e990730739468a41842082102),(2,p 0x172d492e890730739468841842082102),(3,p 0xb96a4914473982908),(1,p 0x5a9444739c2108)] [])
theorem t104559_ok : checkTreeNode 12 85 11 [1,7,6,0,4,5,0,0,3,0,2] [10] [] t104559 = true := by
  decide +kernel
def t104558 : CertTree := (.dual 1 [(1,p 0x1ce71218c6)] [])
theorem t104558_ok : checkTreeNode 12 85 11 [1,6,0,0,4,5,0,8,3,10,2] [] [] t104558 = true := by
  decide +kernel
def t104557 : CertTree := (.dual 48 [(2,p 0x2e5a922d4816a38f34518828c2),(1,p 0x172d4916a40d2c418820c2),(2,p 0x172d4916a40d24418820c2),(3,p 0xb96a48b1c318818c2),(1,p 0xb5282108)] [])
theorem t104557_ok : checkTreeNode 12 85 11 [1,6,0,0,4,5,10,8,3,0,2] [] [] t104557 = true := by
  decide +kernel
def t104556 : CertTree := (.advance 7 9 t143664)
theorem t104556_ok : checkTreeNode 12 85 11 [1,6,0,10,4,5,0,8,3,0,2] [] [] t104556 = true := by
  dsimp only [t104556, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t143664_ok]
  decide +kernel
def t104555 : CertTree := (.advance 7 9 t143663)
theorem t104555_ok : checkTreeNode 12 85 11 [1,6,10,0,4,5,0,8,3,0,2] [] [] t104555 = true := by
  dsimp only [t104555, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t143663_ok]
  decide +kernel
def t104554 : CertTree := (.dual 48 [(2,p 0x172d4916a41724e610728f34518828c2),(1,p 0x172d4916a41320e60e728d2c418820c2),(2,p 0x172d4916a41120e60e728d24418820c2),(3,p 0x5cb52488e730b1c318818c2),(1,p 0x16a50739c2108)] [])
theorem t104554_ok : checkTreeNode 12 85 11 [1,6,0,0,4,5,0,8,3,0,2] [10] [] t104554 = true := by
  decide +kernel
def t104553 : CertTree := (.conflictDup 5 7 8 10)
theorem t104553_ok : checkTreeNode 12 85 11 [1,6,0,0,4,5,8,0,3,10,2] [] [] t104553 = true := by
  decide +kernel
def t104552 : CertTree := (.conflictDup 5 7 7 9)
theorem t104552_ok : checkTreeNode 12 85 11 [1,6,0,0,4,5,8,10,3,0,2] [] [] t104552 = true := by
  decide +kernel
def t104551 : CertTree := (.dual 10006 [(417,p 0xb96a4972d0716830b4144a083c718838c2),(833,p 0x5cb5244a1024318818c2),(417,p 0xb96a48942018c6)] [])
theorem t104551_ok : checkTreeNode 12 85 11 [1,6,0,10,4,5,8,0,3,0,2] [] [] t104551 = true := by
  decide +kernel
def t104550 : CertTree := (.conflictDup 0 3 4 7)
theorem t104550_ok : checkTreeNode 12 85 11 [1,6,10,0,4,5,8,0,3,0,2] [] [] t104550 = true := by
  decide +kernel
def t104549 : CertTree := (.dual 48 [(2,p 0x172d492e5a0e250610828f34518828c2),(1,p 0xb96a497250710830d2c418820c2),(2,p 0xb96a497210710830d24418820c2),(3,p 0x5cb524890838b1c318818c2),(1,p 0x16a5084202108)] [])
theorem t104549_ok : checkTreeNode 12 85 11 [1,6,0,0,4,5,8,0,3,0,2] [10] [] t104549 = true := by
  decide +kernel
def t104548 : CertTree := (.conflictDup 0 3 8 11)
theorem t104548_ok : checkTreeNode 12 85 11 [1,6,8,0,4,5,0,0,3,10,2] [] [] t104548 = true := by
  decide +kernel
def t104547 : CertTree := (.branch false t143659 [(3,t143660),(6,t143661),(9,t143662)])
theorem t104547_ok : checkTreeNode 12 85 11 [1,6,8,0,4,5,0,10,3,0,2] [] [] t104547 = true := by
  dsimp only [t104547, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t143659_ok,t143660_ok,t143661_ok,t143662_ok]
  decide +kernel
def t104546 : CertTree := (.conflictDup 0 3 5 7)
theorem t104546_ok : checkTreeNode 12 85 11 [1,6,8,0,4,5,10,0,3,0,2] [] [] t104546 = true := by
  decide +kernel
def t104545 : CertTree := (.conflictDup 1 3 3 5)
theorem t104545_ok : checkTreeNode 12 85 11 [1,6,8,10,4,5,0,0,3,0,2] [] [] t104545 = true := by
  decide +kernel
def t104544 : CertTree := (.dual 48 [(2,p 0x172d492eb92730839478c41852082902),(1,p 0x172d492e990730739468a41842082102),(2,p 0x172d492e890730739468841842082102),(3,p 0xb96a4914473982908),(1,p 0x5a9444739c2108)] [])
theorem t104544_ok : checkTreeNode 12 85 11 [1,6,8,0,4,5,0,0,3,0,2] [10] [] t104544 = true := by
  decide +kernel
def t104543 : CertTree := (.branch false t143655 [(2,t143656),(5,t143657),(7,t143658)])
theorem t104543_ok : checkTreeNode 12 85 11 [1,7,0,5,4,0,6,0,3,10,2] [] [] t104543 = true := by
  dsimp only [t104543, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t143655_ok,t143656_ok,t143657_ok,t143658_ok]
  decide +kernel
def t104542 : CertTree := (.dual 10000 [(313,p 0xb96a48b5205a8e4c931439882c518828c2),(312,p 0xb96a48b5205a8e4c831431882c518828c2),(312,p 0xb96a48b5205a8e4c831431882c418820c2),(313,p 0xb96a48b5205a8e44731431882c418820c2)] [])
theorem t104542_ok : checkTreeNode 12 85 11 [1,7,0,5,4,0,6,10,3,0,2] [] [] t104542 = true := by
  decide +kernel
def t104541 : CertTree := (.branch false t143651 [(2,t143652),(7,t143653),(9,t143654)])
theorem t104541_ok : checkTreeNode 12 85 11 [1,7,0,5,4,10,6,0,3,0,2] [] [] t104541 = true := by
  dsimp only [t104541, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t143651_ok,t143652_ok,t143653_ok,t143654_ok]
  decide +kernel
def t104540 : CertTree := (.dual 8 [(1,p 0x172d492e520e4473143988),(1,p 0xa528318c)] [])
theorem t104540_ok : checkTreeNode 12 85 11 [1,7,10,5,4,0,6,0,3,0,2] [] [] t104540 = true := by
  decide +kernel
def t104539 : CertTree := (.dual 48 [(2,p 0x172d492e5a0e4c8314398834518828c2),(1,p 0x172d492e4a0e44731431882c418820c2),(2,p 0x172d492e420e447314318824418820c2),(3,p 0xb96a49121071e318a1c318818c2),(1,p 0x16a508420318c)] [])
theorem t104539_ok : checkTreeNode 12 85 11 [1,7,0,5,4,0,6,0,3,0,2] [10] [] t104539 = true := by
  decide +kernel
def t104538 : CertTree := (.dual 10003 [(1429,p 0x1334631431882c418820c2),(5714,p 0x1e318c)] [])
theorem t104538_ok : checkTreeNode 12 85 11 [1,6,0,5,4,0,0,8,3,10,2] [] [] t104538 = true := by
  decide +kernel
def t104537 : CertTree := (.dual 10 [(1,p 0xb96a48b5205a8e4c8314398834518828c2)] [])
theorem t104537_ok : checkTreeNode 12 85 11 [1,6,0,5,4,0,10,8,3,0,2] [] [] t104537 = true := by
  decide +kernel
def t104536 : CertTree := (.advance 7 9 t143650)
theorem t104536_ok : checkTreeNode 12 85 11 [1,6,0,5,4,10,0,8,3,0,2] [] [] t104536 = true := by
  dsimp only [t104536, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t143650_ok]
  decide +kernel
def t104535 : CertTree := (.dual 48 [(2,p 0x2e5a922d482e99062873103186),(1,p 0x172d4916a4134473143188),(2,p 0x172d4916a4114473143188),(3,p 0x5cb52489e318a),(1,p 0x2d4a1e318c)] [])
theorem t104535_ok : checkTreeNode 12 85 11 [1,6,10,5,4,0,0,8,3,0,2] [] [] t104535 = true := by
  decide +kernel
def t104534 : CertTree := (.dual 48 [(2,p 0x172d4916a4174c8314398834518828c2),(1,p 0x172d4916a41344731431882c418820c2),(2,p 0x172d4916a411447314318824418820c2),(3,p 0x5cb52489e318a1c318818c2),(1,p 0x2d4a1e318c)] [])
theorem t104534_ok : checkTreeNode 12 85 11 [1,6,0,5,4,0,0,8,3,0,2] [10] [] t104534 = true := by
  decide +kernel
def t104533 : CertTree := (.branch false t143646 [(2,t143647),(5,t143648),(7,t143649)])
theorem t104533_ok : checkTreeNode 12 85 11 [1,6,0,5,4,0,8,0,3,10,2] [] [] t104533 = true := by
  dsimp only [t104533, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t143646_ok,t143647_ok,t143648_ok,t143649_ok]
  decide +kernel
def t104532 : CertTree := (.dual 10 [(1,p 0xb96a48b5205a8e4c8314398834518828c2)] [])
theorem t104532_ok : checkTreeNode 12 85 11 [1,6,0,5,4,0,8,10,3,0,2] [] [] t104532 = true := by
  decide +kernel
def t104531 : CertTree := (.branch false t143642 [(2,t143643),(7,t143644),(9,t143645)])
theorem t104531_ok : checkTreeNode 12 85 11 [1,6,0,5,4,10,8,0,3,0,2] [] [] t104531 = true := by
  dsimp only [t104531, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t143642_ok,t143643_ok,t143644_ok,t143645_ok]
  decide +kernel
def t104530 : CertTree := (.dual 48 [(2,p 0x2e5a925cb41c99062873103186),(1,p 0x172d492e4a0e4473143188),(2,p 0x172d492e420e4473143188),(3,p 0xb96a49121071e318a),(1,p 0x16a508420318c)] [])
theorem t104530_ok : checkTreeNode 12 85 11 [1,6,10,5,4,0,8,0,3,0,2] [] [] t104530 = true := by
  decide +kernel
def t104529 : CertTree := (.dual 48 [(2,p 0x172d492e5a0e4c8314398834518828c2),(1,p 0x172d492e4a0e44731431882c418820c2),(2,p 0x172d492e420e447314318824418820c2),(3,p 0xb96a49121071e318a1c318818c2),(1,p 0x16a508420318c)] [])
theorem t104529_ok : checkTreeNode 12 85 11 [1,6,0,5,4,0,8,0,3,0,2] [10] [] t104529 = true := by
  decide +kernel
def t104528 : CertTree := (.conflictDup 4 6 9 11)
theorem t104528_ok : checkTreeNode 12 85 11 [1,6,0,5,4,8,0,0,3,10,2] [] [] t104528 = true := by
  decide +kernel
def t104527 : CertTree := (.dual 10001 [(405,p 0xb96a48b520b92730939441c834618830c2),(406,p 0xb96a48b520992730839439c834518828c2),(1081,p 0xb96a48739c18c6)] [])
theorem t104527_ok : checkTreeNode 12 85 11 [1,6,0,5,4,8,0,10,3,0,2] [] [] t104527 = true := by
  decide +kernel
def t104526 : CertTree := (.branch false t143638 [(2,t143639),(7,t143640),(9,t143641)])
theorem t104526_ok : checkTreeNode 12 85 11 [1,6,0,5,4,8,10,0,3,0,2] [] [] t104526 = true := by
  dsimp only [t104526, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t143638_ok,t143639_ok,t143640_ok,t143641_ok]
  decide +kernel
def t104525 : CertTree := (.conflictDup 0 3 3 6)
theorem t104525_ok : checkTreeNode 12 85 11 [1,6,10,5,4,8,0,0,3,0,2] [] [] t104525 = true := by
  decide +kernel
def t104524 : CertTree := (.dual 48 [(2,p 0x172d492eb92730839439c834518828c2),(1,p 0xb96a4974c839839ca2c418820c2),(2,p 0xb96a49744839839ca24418820c2),(3,p 0x5cb5248a239cc1c318818c2),(1,p 0x2d4a2239ce)] [])
theorem t104524_ok : checkTreeNode 12 85 11 [1,6,0,5,4,8,0,0,3,0,2] [10] [] t104524 = true := by
  decide +kernel
def t66710 : CertTree := (.branch false t104559 [(3,t104560),(6,t104561),(7,t104562),(9,t104563)])
theorem t66710_ok : checkTreeNode 12 85 10 [1,7,6,0,4,5,0,0,3,0,2] [] [] t66710 = true := by
  dsimp only [t66710, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t104559_ok,t104560_ok,t104561_ok,t104562_ok,t104563_ok]
  decide +kernel
def t66709 : CertTree := (.branch false t104554 [(2,t104555),(3,t104556),(6,t104557),(9,t104558)])
theorem t66709_ok : checkTreeNode 12 85 10 [1,6,0,0,4,5,0,8,3,0,2] [] [] t66709 = true := by
  dsimp only [t66709, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t104554_ok,t104555_ok,t104556_ok,t104557_ok,t104558_ok]
  decide +kernel
def t66708 : CertTree := (.branch false t104549 [(2,t104550),(3,t104551),(7,t104552),(9,t104553)])
theorem t66708_ok : checkTreeNode 12 85 10 [1,6,0,0,4,5,8,0,3,0,2] [] [] t66708 = true := by
  dsimp only [t66708, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t104549_ok,t104550_ok,t104551_ok,t104552_ok,t104553_ok]
  decide +kernel
def t66707 : CertTree := (.branch false t104544 [(3,t104545),(6,t104546),(7,t104547),(9,t104548)])
theorem t66707_ok : checkTreeNode 12 85 10 [1,6,8,0,4,5,0,0,3,0,2] [] [] t66707 = true := by
  dsimp only [t66707, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t104544_ok,t104545_ok,t104546_ok,t104547_ok,t104548_ok]
  decide +kernel
def t66706 : CertTree := (.branch false t104539 [(2,t104540),(5,t104541),(7,t104542),(9,t104543)])
theorem t66706_ok : checkTreeNode 12 85 10 [1,7,0,5,4,0,6,0,3,0,2] [] [] t66706 = true := by
  dsimp only [t66706, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t104539_ok,t104540_ok,t104541_ok,t104542_ok,t104543_ok]
  decide +kernel
def t66705 : CertTree := (.branch false t104534 [(2,t104535),(5,t104536),(6,t104537),(9,t104538)])
theorem t66705_ok : checkTreeNode 12 85 10 [1,6,0,5,4,0,0,8,3,0,2] [] [] t66705 = true := by
  dsimp only [t66705, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t104534_ok,t104535_ok,t104536_ok,t104537_ok,t104538_ok]
  decide +kernel
def t66704 : CertTree := (.branch false t104529 [(2,t104530),(5,t104531),(7,t104532),(9,t104533)])
theorem t66704_ok : checkTreeNode 12 85 10 [1,6,0,5,4,0,8,0,3,0,2] [] [] t66704 = true := by
  dsimp only [t66704, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t104529_ok,t104530_ok,t104531_ok,t104532_ok,t104533_ok]
  decide +kernel
def t66703 : CertTree := (.branch false t104524 [(2,t104525),(6,t104526),(7,t104527),(9,t104528)])
theorem t66703_ok : checkTreeNode 12 85 10 [1,6,0,5,4,8,0,0,3,0,2] [] [] t66703 = true := by
  dsimp only [t66703, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t104524_ok,t104525_ok,t104526_ok,t104527_ok,t104528_ok]
  decide +kernel
def t35876 : CertTree := (.conflictDup 7 9 9 11)
theorem t35876_ok : checkTreeNode 12 85 9 [1,0,6,0,4,5,0,7,3,8,2] [] [] t35876 = true := by
  decide +kernel
def t35875 : CertTree := (.dual 48 [(2,p 0x2e5a922d4816a38f1883162882),(1,p 0x172d4916a40d1483122082),(2,p 0x172d4916a40d1083122082),(3,p 0x2e5a9214840e1882),(1,p 0x5a9410840a1082)] [])
theorem t35875_ok : checkTreeNode 12 85 9 [1,0,6,0,4,5,8,7,3,0,2] [] [] t35875 = true := by
  decide +kernel
def t35874 : CertTree := (.dual 48 [(2,p 0x5cb5245a905c939841ca1ce4162882),(1,p 0x2e5a922d482641cc1ce5122082),(2,p 0x2e5a922d482241cc1ce5122082),(3,p 0xb96a4911ce60e1882),(1,p 0x5a941ce70a1082)] [])
theorem t35874_ok : checkTreeNode 12 85 9 [1,0,6,8,4,5,0,7,3,0,2] [] [] t35874 = true := by
  decide +kernel
def t35873 : CertTree := (.conflictDup 0 2 4 6)
theorem t35873_ok : checkTreeNode 12 85 9 [1,8,6,0,4,5,0,7,3,0,2] [] [] t35873 = true := by
  decide +kernel
def t35872 : CertTree := (.dual 48 [(2,p 0x172d4916a41724e610728f1883162882),(1,p 0x172d4916a41320e60e728d1483122082),(2,p 0x172d4916a41120e60e728d1083122082),(3,p 0x172d492239cc14840e1882),(1,p 0xb52839ce10840a1082)] [])
theorem t35872_ok : checkTreeNode 12 85 9 [1,0,6,0,4,5,0,7,3,0,2] [8] [] t35872 = true := by
  decide +kernel
def t35871 : CertTree := (.advance 4 6 t66710)
theorem t35871_ok : checkTreeNode 12 85 9 [1,7,6,0,4,5,0,0,3,0,2] [] [] t35871 = true := by
  dsimp only [t35871, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t66710_ok]
  decide +kernel
def t35870 : CertTree := (.dual 4 [(1,p 0x4cf1ce60e728b1c318818c2),(1,p 0x131ce71618c6)] [])
theorem t35870_ok : checkTreeNode 12 85 9 [1,6,0,0,4,5,0,0,3,8,2] [] [] t35870 = true := by
  decide +kernel
def t35869 : CertTree := (.advance 4 6 t66709)
theorem t35869_ok : checkTreeNode 12 85 9 [1,6,0,0,4,5,0,8,3,0,2] [] [] t35869 = true := by
  dsimp only [t35869, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t66709_ok]
  decide +kernel
def t35868 : CertTree := (.advance 4 6 t66708)
theorem t35868_ok : checkTreeNode 12 85 9 [1,6,0,0,4,5,8,0,3,0,2] [] [] t35868 = true := by
  dsimp only [t35868, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t66708_ok]
  decide +kernel
def t35867 : CertTree := (.dual 10000 [(714,p 0x172d492e992730939439c834618830c2),(1429,p 0xb96a4933c739818c6)] [])
theorem t35867_ok : checkTreeNode 12 85 9 [1,6,0,8,4,5,0,0,3,0,2] [] [] t35867 = true := by
  decide +kernel
def t35866 : CertTree := (.advance 4 6 t66707)
theorem t35866_ok : checkTreeNode 12 85 9 [1,6,8,0,4,5,0,0,3,0,2] [] [] t35866 = true := by
  dsimp only [t35866, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t66707_ok]
  decide +kernel
def t35865 : CertTree := (.dual 48 [(2,p 0x2e5a925d724e610728f34518828c2),(1,p 0x2e5a925d320e60e728d2c418820c2),(2,p 0x2e5a925d120e60e728d24418820c2),(3,p 0x172d492288e730b1c318818c2),(1,p 0x5a9444739c2108)] [])
theorem t35865_ok : checkTreeNode 12 85 9 [1,6,0,0,4,5,0,0,3,0,2] [8] [] t35865 = true := by
  decide +kernel
def t35864 : CertTree := (.advance 3 5 t66706)
theorem t35864_ok : checkTreeNode 12 85 9 [1,7,0,5,4,0,6,0,3,0,2] [] [] t35864 = true := by
  dsimp only [t35864, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t66706_ok]
  decide +kernel
def t35863 : CertTree := (.dual 1 [(1,p 0x113c631818c6)] [])
theorem t35863_ok : checkTreeNode 12 85 9 [1,6,0,5,4,0,0,0,3,8,2] [] [] t35863 = true := by
  decide +kernel
def t35862 : CertTree := (.advance 3 5 t66705)
theorem t35862_ok : checkTreeNode 12 85 9 [1,6,0,5,4,0,0,8,3,0,2] [] [] t35862 = true := by
  dsimp only [t35862, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t66705_ok]
  decide +kernel
def t35861 : CertTree := (.advance 3 5 t66704)
theorem t35861_ok : checkTreeNode 12 85 9 [1,6,0,5,4,0,8,0,3,0,2] [] [] t35861 = true := by
  dsimp only [t35861, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t66704_ok]
  decide +kernel
def t35860 : CertTree := (.advance 3 5 t66703)
theorem t35860_ok : checkTreeNode 12 85 9 [1,6,0,5,4,8,0,0,3,0,2] [] [] t35860 = true := by
  dsimp only [t35860, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t66703_ok]
  decide +kernel
def t35859 : CertTree := (.dual 48 [(2,p 0x5cb524bae99062873103186),(1,p 0x2e5a925d34473143188),(2,p 0x2e5a925d14473143188),(3,p 0x172d492289e318a),(1,p 0xb52889e318c)] [])
theorem t35859_ok : checkTreeNode 12 85 9 [1,6,8,5,4,0,0,0,3,0,2] [] [] t35859 = true := by
  decide +kernel
def t35858 : CertTree := (.dual 48 [(2,p 0x2e5a925d74c8314398834518828c2),(1,p 0x2e5a925d344731431882c418820c2),(2,p 0x2e5a925d1447314318824418820c2),(3,p 0x172d492289e318a1c318818c2),(1,p 0xb52889e318c)] [])
theorem t35858_ok : checkTreeNode 12 85 9 [1,6,0,5,4,0,0,0,3,0,2] [8] [] t35858 = true := by
  decide +kernel
def t18167 : CertTree := (.conflictDup 4 6 9 11)
theorem t18167_ok : checkTreeNode 12 85 8 [1,0,6,0,4,5,0,0,3,7,2] [] [] t18167 = true := by
  decide +kernel
def t18166 : CertTree := (.branch false t35872 [(1,t35873),(3,t35874),(6,t35875),(9,t35876)])
theorem t18166_ok : checkTreeNode 12 85 8 [1,0,6,0,4,5,0,7,3,0,2] [] [] t18166 = true := by
  dsimp only [t18166, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t35872_ok,t35873_ok,t35874_ok,t35875_ok,t35876_ok]
  decide +kernel
def t18165 : CertTree := (.dual 50 [(1,p 0x172d492e5a0e2d0612828f1c831a3082),(1,p 0x172d492e5a0e250612828f1c83162882),(8,p 0x5cb524990838b10830e1882)] [])
theorem t18165_ok : checkTreeNode 12 85 8 [1,0,6,0,4,5,7,0,3,0,2] [] [] t18165 = true := by
  decide +kernel
def t18164 : CertTree := (.dual 48 [(2,p 0xb96a4975c939841ca1ce4162882),(1,p 0x5cb524ba641cc1ce5122082),(2,p 0x5cb524ba241cc1ce5122082),(3,p 0x2e5a924511ce60e1882),(1,p 0x16a5111ce70a1082)] [])
theorem t18164_ok : checkTreeNode 12 85 8 [1,0,6,7,4,5,0,0,3,0,2] [] [] t18164 = true := by
  decide +kernel
def t18163 : CertTree := (.advance 0 2 t35871)
theorem t18163_ok : checkTreeNode 12 85 8 [1,7,6,0,4,5,0,0,3,0,2] [] [] t18163 = true := by
  dsimp only [t18163, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t35871_ok]
  decide +kernel
def t18162 : CertTree := (.dual 48 [(2,p 0x2e5a925d724e610728f1883162882),(1,p 0x2e5a925d320e60e728d1483122082),(2,p 0x2e5a925d120e60e728d1083122082),(3,p 0x5cb5248a239cc14840e1882),(1,p 0x2d4a2239ce10840a1082)] [])
theorem t18162_ok : checkTreeNode 12 85 8 [1,0,6,0,4,5,0,0,3,0,2] [7] [] t18162 = true := by
  decide +kernel
def t18161 : CertTree := (.branch false t35865 [(2,t35866),(3,t35867),(6,t35868),(7,t35869),(9,t35870)])
theorem t18161_ok : checkTreeNode 12 85 8 [1,6,0,0,4,5,0,0,3,0,2] [] [] t18161 = true := by
  dsimp only [t18161, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t35865_ok,t35866_ok,t35867_ok,t35868_ok,t35869_ok,t35870_ok]
  decide +kernel
def t18160 : CertTree := (.conflictDup 3 5 9 11)
theorem t18160_ok : checkTreeNode 12 85 8 [1,0,0,5,4,0,6,0,3,7,2] [] [] t18160 = true := by
  decide +kernel
def t18159 : CertTree := (.dual 10 [(1,p 0x172d4916a40b51c99062873106962882)] [])
theorem t18159_ok : checkTreeNode 12 85 8 [1,0,0,5,4,0,6,7,3,0,2] [] [] t18159 = true := by
  decide +kernel
def t18158 : CertTree := (.dual 10000 [(833,p 0xb96a4972d071283084146962882),(834,p 0xb96a48842048a1082)] [])
theorem t18158_ok : checkTreeNode 12 85 8 [1,0,0,5,4,7,6,0,3,0,2] [] [] t18158 = true := by
  decide +kernel
def t18157 : CertTree := (.dual 8 [(1,p 0x172d492e5a0e3c731439881cc3162882)] [])
theorem t18157_ok : checkTreeNode 12 85 8 [1,0,7,5,4,0,6,0,3,0,2] [] [] t18157 = true := by
  decide +kernel
def t18156 : CertTree := (.advance 0 2 t35864)
theorem t18156_ok : checkTreeNode 12 85 8 [1,7,0,5,4,0,6,0,3,0,2] [] [] t18156 = true := by
  dsimp only [t18156, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t35864_ok]
  decide +kernel
def t18155 : CertTree := (.dual 48 [(2,p 0x2e5a925cb41c99062873106962882),(1,p 0x2e5a925c941c88e62863105922082),(2,p 0x2e5a925c841c88e62863104922082),(3,p 0x172d4922420e3c631438e1882),(1,p 0xb528421018c60a1082)] [])
theorem t18155_ok : checkTreeNode 12 85 8 [1,0,0,5,4,0,6,0,3,0,2] [7] [] t18155 = true := by
  decide +kernel
def t18154 : CertTree := (.branch false t35858 [(2,t35859),(5,t35860),(6,t35861),(7,t35862),(9,t35863)])
theorem t18154_ok : checkTreeNode 12 85 8 [1,6,0,5,4,0,0,0,3,0,2] [] [] t18154 = true := by
  dsimp only [t18154, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t35858_ok,t35859_ok,t35860_ok,t35861_ok,t35862_ok,t35863_ok]
  decide +kernel
def t8503 : CertTree := (.conflictDup 4 6 8 10)
theorem t8503_ok : checkTreeNode 12 85 7 [1,0,0,0,4,5,0,0,3,6,2] [] [] t8503 = true := by
  decide +kernel
def t8502 : CertTree := (.conflictDup 4 6 7 9)
theorem t8502_ok : checkTreeNode 12 85 7 [1,0,0,0,4,5,0,6,3,0,2] [] [] t8502 = true := by
  decide +kernel
def t8501 : CertTree := (.dual 10006 [(417,p 0x2e5a925cb41c5a0c2d052679e3882),(1250,p 0x2e5a9225081638e1882)] [])
theorem t8501_ok : checkTreeNode 12 85 7 [1,0,0,0,4,5,6,0,3,0,2] [] [] t8501 = true := by
  decide +kernel
def t8500 : CertTree := (.dual 9998 [(485,p 0x2e5a925d724e612728839069a3082),(243,p 0x2e5a925d324e60e72873906962882),(583,p 0xb96a4933c739848a1082),(582,p 0x2e5a9244739c38a1082)] [])
theorem t8500_ok : checkTreeNode 12 85 7 [1,0,0,6,4,5,0,0,3,0,2] [] [] t8500 = true := by
  decide +kernel
def t8499 : CertTree := (.branch false t18162 [(1,t18163),(3,t18164),(6,t18165),(7,t18166),(9,t18167)])
theorem t8499_ok : checkTreeNode 12 85 7 [1,0,6,0,4,5,0,0,3,0,2] [] [] t8499 = true := by
  dsimp only [t8499, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t18162_ok,t18163_ok,t18164_ok,t18165_ok,t18166_ok,t18167_ok]
  decide +kernel
def t8498 : CertTree := (.advance 0 2 t18161)
theorem t8498_ok : checkTreeNode 12 85 7 [1,6,0,0,4,5,0,0,3,0,2] [] [] t8498 = true := by
  dsimp only [t8498, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t18161_ok]
  decide +kernel
def t8497 : CertTree := (.dual 48 [(2,p 0x5cb524bae49cc20e51e6962882),(1,p 0x5cb524ba641cc1ce51a5922082),(2,p 0x5cb524ba241cc1ce51a4922082),(3,p 0x2e5a924511ce61638e1882),(1,p 0x2d4a2239ce10840a1082)] [])
theorem t8497_ok : checkTreeNode 12 85 7 [1,0,0,0,4,5,0,0,3,0,2] [6] [] t8497 = true := by
  decide +kernel
def t8496 : CertTree := (.conflictDup 3 5 8 10)
theorem t8496_ok : checkTreeNode 12 85 7 [1,0,0,5,4,0,0,0,3,6,2] [] [] t8496 = true := by
  decide +kernel
def t8495 : CertTree := (.conflictDup 3 5 7 9)
theorem t8495_ok : checkTreeNode 12 85 7 [1,0,0,5,4,0,0,6,3,0,2] [] [] t8495 = true := by
  decide +kernel
def t8494 : CertTree := (.branch false t18155 [(1,t18156),(2,t18157),(5,t18158),(7,t18159),(9,t18160)])
theorem t8494_ok : checkTreeNode 12 85 7 [1,0,0,5,4,0,6,0,3,0,2] [] [] t8494 = true := by
  dsimp only [t8494, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t18155_ok,t18156_ok,t18157_ok,t18158_ok,t18159_ok,t18160_ok]
  decide +kernel
def t8493 : CertTree := (.dual 9998 [(485,p 0x2e5a925d724e612728839069a3082),(243,p 0x2e5a925d324e60e72873906962882),(583,p 0xb96a4933c739848a1082),(582,p 0x2e5a9244739c38a1082)] [])
theorem t8493_ok : checkTreeNode 12 85 7 [1,0,0,5,4,6,0,0,3,0,2] [] [] t8493 = true := by
  decide +kernel
def t8492 : CertTree := (.dual 10002 [(531,p 0x2e5a925d74c8314398818c3162882),(439,p 0x2e5a925d3447314398818c3162882),(151,p 0x172d492a79a318a18c40a1082),(19,p 0x172d492679a318a18c40a1082),(15,p 0x1729492679a318a18c40a1082),(19,p 0x1729492279a318a18c40a1082),(351,p 0x2e529244f18c60a1082),(195,p 0x5a9444f18c60a1082),(20,p 0x16a50f18c60a1082),(317,p 0x5a941ce70a1082),(34,p 0x2d4a0a1082)] [])
theorem t8492_ok : checkTreeNode 12 85 7 [1,0,6,5,4,0,0,0,3,0,2] [] [] t8492 = true := by
  decide +kernel
def t8491 : CertTree := (.advance 0 2 t18154)
theorem t8491_ok : checkTreeNode 12 85 7 [1,6,0,5,4,0,0,0,3,0,2] [] [] t8491 = true := by
  dsimp only [t8491, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t18154_ok]
  decide +kernel
def t8490 : CertTree := (.dual 48 [(2,p 0x5cb524bae99062873106962882),(1,p 0x5cb524ba688e62863105922082),(2,p 0x5cb524ba288e62863104922082),(3,p 0x2e5a924513c631438e1882),(1,p 0x5a9444f18c60a1082)] [])
theorem t8490_ok : checkTreeNode 12 85 7 [1,0,0,5,4,0,0,0,3,0,2] [6] [] t8490 = true := by
  decide +kernel
def t3202 : CertTree := (.branch false t8497 [(1,t8498),(2,t8499),(3,t8500),(6,t8501),(7,t8502),(9,t8503)])
theorem t3202_ok : checkTreeNode 12 85 6 [1,0,0,0,4,5,0,0,3,0,2] [] [] t3202 = true := by
  dsimp only [t3202, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t8497_ok,t8498_ok,t8499_ok,t8500_ok,t8501_ok,t8502_ok,t8503_ok]
  decide +kernel
def t3201 : CertTree := (.branch false t8490 [(1,t8491),(2,t8492),(5,t8493),(6,t8494),(7,t8495),(9,t8496)])
theorem t3201_ok : checkTreeNode 12 85 6 [1,0,0,5,4,0,0,0,3,0,2] [] [] t3201 = true := by
  dsimp only [t3201, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t8490_ok,t8491_ok,t8492_ok,t8493_ok,t8494_ok,t8495_ok,t8496_ok]
  decide +kernel
end Pure12L85
