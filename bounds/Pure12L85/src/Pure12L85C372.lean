import Pure12L85C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000

namespace Pure12L85
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge
open LeapsInBounds.Golomb
def t211194 : CertTree := (.conflictDup 0 4 7 11)
theorem t211194_ok : checkTreeNode 12 85 19 [1,6,18,4,5,11,8,14,3,10,2] [] [] t211194 = true := by
  decide +kernel
def t211193 : CertTree := (.dual 48 [(2,p 0x34518828c2),(1,p 0x2c418820c2),(2,p 0x24418820c2),(3,p 0x1c318818c2)] [])
theorem t211193_ok : checkTreeNode 12 85 19 [1,6,0,4,5,11,8,14,3,10,2] [18] [] t211193 = true := by
  decide +kernel
def t211074 : CertTree := (.branch false t211193 [(2,t211194)])
theorem t211074_ok : checkTreeNode 12 85 18 [1,6,0,4,5,11,8,14,3,10,2] [] [] t211074 = true := by
  dsimp only [t211074, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t211193_ok,t211194_ok]
  decide +kernel
def t210735 : CertTree := (.advance 7 9 t211074)
theorem t210735_ok : checkTreeNode 12 85 17 [1,6,0,4,5,11,8,14,3,10,2] [] [] t210735 = true := by
  dsimp only [t210735, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t211074_ok]
  decide +kernel
def t209735 : CertTree := (.conflictDup 4 7 7 10)
theorem t209735_ok : checkTreeNode 12 85 16 [1,6,0,4,12,5,9,15,3,8,2] [] [] t209735 = true := by
  decide +kernel
def t209734 : CertTree := (.conflictDup 0 4 4 7)
theorem t209734_ok : checkTreeNode 12 85 16 [1,6,15,4,12,5,9,0,3,8,2] [] [] t209734 = true := by
  decide +kernel
def t209733 : CertTree := (.dual 48 [(2,p 0xb968389418420a34518828c2),(1,p 0x5c941c420c2c418820c2),(2,p 0x5c841c420c24418820c2),(3,p 0x22420e1c318818c2),(1,p 0x4210)] [])
theorem t209733_ok : checkTreeNode 12 85 16 [1,6,0,4,12,5,9,0,3,8,2] [15] [] t209733 = true := by
  decide +kernel
def t209732 : CertTree := (.conflictDup 1 3 7 9)
theorem t209732_ok : checkTreeNode 12 85 16 [1,6,12,4,0,5,9,15,3,8,2] [] [] t209732 = true := by
  decide +kernel
def t209731 : CertTree := (.conflictDup 0 3 3 5)
theorem t209731_ok : checkTreeNode 12 85 16 [1,6,12,4,15,5,9,0,3,8,2] [] [] t209731 = true := by
  decide +kernel
def t209730 : CertTree := (.dual 48 [(2,p 0x172d071283111ca40c51852882942),(1,p 0x5c941c420c3c62902946),(2,p 0x2e420e21061e3148),(3,p 0x1121071a2948),(1,p 0x8420294a)] [])
theorem t209730_ok : checkTreeNode 12 85 16 [1,6,12,4,0,5,9,0,3,8,2] [15] [] t209730 = true := by
  decide +kernel
def t209729 : CertTree := (.advance 4 6 t210735)
theorem t209729_ok : checkTreeNode 12 85 16 [1,6,0,4,5,11,8,14,3,10,2] [] [] t209729 = true := by
  dsimp only [t209729, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t210735_ok]
  decide +kernel
def t206279 : CertTree := (.branch false t209733 [(2,t209734),(7,t209735)])
theorem t206279_ok : checkTreeNode 12 85 15 [1,6,0,4,12,5,9,0,3,8,2] [] [] t206279 = true := by
  dsimp only [t206279, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t209733_ok,t209734_ok,t209735_ok]
  decide +kernel
def t206278 : CertTree := (.branch false t209730 [(4,t209731),(7,t209732)])
theorem t206278_ok : checkTreeNode 12 85 15 [1,6,12,4,0,5,9,0,3,8,2] [] [] t206278 = true := by
  dsimp only [t206278, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t209730_ok,t209731_ok,t209732_ok]
  decide +kernel
def t206277 : CertTree := (.conflictDup 5 7 7 9)
theorem t206277_ok : checkTreeNode 12 85 15 [1,7,0,4,5,11,6,14,3,10,2] [] [] t206277 = true := by
  decide +kernel
def t206276 : CertTree := (.conflictDup 0 3 4 7)
theorem t206276_ok : checkTreeNode 12 85 15 [1,7,14,4,5,11,6,0,3,10,2] [] [] t206276 = true := by
  decide +kernel
def t206275 : CertTree := (.dual 48 [(2,p 0xb968389418420a34518828c2),(1,p 0x5c941c420c2c418820c2),(2,p 0x5c841c420c24418820c2),(3,p 0x22420e1c318818c2),(1,p 0x4210)] [])
theorem t206275_ok : checkTreeNode 12 85 15 [1,7,0,4,5,11,6,0,3,10,2] [14] [] t206275 = true := by
  decide +kernel
def t206274 : CertTree := (.advance 8 11 t209729)
theorem t206274_ok : checkTreeNode 12 85 15 [1,6,0,4,5,11,8,14,3,10,2] [] [] t206274 = true := by
  dsimp only [t206274, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t209729_ok]
  decide +kernel
def t206273 : CertTree := (.conflictDup 1 4 4 7)
theorem t206273_ok : checkTreeNode 12 85 15 [1,6,14,4,5,11,8,0,3,10,2] [] [] t206273 = true := by
  decide +kernel
def t206272 : CertTree := (.dual 48 [(2,p 0xb968389418420a34518828c2),(1,p 0x5c941c420c2c418820c2),(2,p 0x5c841c420c24418820c2),(3,p 0x22420e1c318818c2),(1,p 0x4210)] [])
theorem t206272_ok : checkTreeNode 12 85 15 [1,6,0,4,5,11,8,0,3,10,2] [14] [] t206272 = true := by
  decide +kernel
def t196850 : CertTree := (.advance 5 7 t206279)
theorem t196850_ok : checkTreeNode 12 85 14 [1,6,0,4,12,5,9,0,3,8,2] [] [] t196850 = true := by
  dsimp only [t196850, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t206279_ok]
  decide +kernel
def t196849 : CertTree := (.advance 5 7 t206278)
theorem t196849_ok : checkTreeNode 12 85 14 [1,6,12,4,0,5,9,0,3,8,2] [] [] t196849 = true := by
  dsimp only [t196849, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t206278_ok]
  decide +kernel
def t196848 : CertTree := (.branch false t206275 [(2,t206276),(7,t206277)])
theorem t196848_ok : checkTreeNode 12 85 14 [1,7,0,4,5,11,6,0,3,10,2] [] [] t196848 = true := by
  dsimp only [t196848, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t206275_ok,t206276_ok,t206277_ok]
  decide +kernel
def t196847 : CertTree := (.branch false t206272 [(2,t206273),(7,t206274)])
theorem t196847_ok : checkTreeNode 12 85 14 [1,6,0,4,5,11,8,0,3,10,2] [] [] t196847 = true := by
  dsimp only [t196847, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t206272_ok,t206273_ok,t206274_ok]
  decide +kernel
def t176840 : CertTree := (.dual 10002 [(1667,p 0x1e314824418820c2),(1666,p 0x294a)] [])
theorem t176840_ok : checkTreeNode 12 85 13 [1,6,0,4,0,5,9,12,3,8,2] [] [] t176840 = true := by
  decide +kernel
def t176839 : CertTree := (.advance 8 11 t196850)
theorem t176839_ok : checkTreeNode 12 85 13 [1,6,0,4,12,5,9,0,3,8,2] [] [] t176839 = true := by
  dsimp only [t176839, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t196850_ok]
  decide +kernel
def t176838 : CertTree := (.advance 8 11 t196849)
theorem t176838_ok : checkTreeNode 12 85 13 [1,6,12,4,0,5,9,0,3,8,2] [] [] t176838 = true := by
  dsimp only [t176838, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t196849_ok]
  decide +kernel
def t176837 : CertTree := (.dual 48 [(2,p 0x2e5a0e250622394834518828c2),(1,p 0x2e4a0e21061e31482c418820c2),(2,p 0x2e420e21061e314824418820c2),(3,p 0x1121071a29481c318818c2),(1,p 0x8420294a)] [])
theorem t176837_ok : checkTreeNode 12 85 13 [1,6,0,4,0,5,9,0,3,8,2] [12] [] t176837 = true := by
  decide +kernel
def t176836 : CertTree := (.advance 8 10 t196848)
theorem t176836_ok : checkTreeNode 12 85 13 [1,7,0,4,5,11,6,0,3,10,2] [] [] t176836 = true := by
  dsimp only [t176836, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t196848_ok]
  decide +kernel
def t176835 : CertTree := (.conflictDup 4 6 8 10)
theorem t176835_ok : checkTreeNode 12 85 13 [1,6,0,4,5,10,0,8,3,12,2] [] [] t176835 = true := by
  decide +kernel
def t176834 : CertTree := (.dual 9944 [(109,p 0x172d4916a40b51c528c34518828c2),(656,p 0xb96a48b5205a8e34518828c2),(109,p 0xb96a48b5205a8e2c418820c2),(55,p 0x5cb5245a902c418820c2),(109,p 0x5cb5245a9024418820c2),(164,p 0x5a941c318818c2)] [])
theorem t176834_ok : checkTreeNode 12 85 13 [1,6,0,4,5,10,12,8,3,0,2] [] [] t176834 = true := by
  decide +kernel
def t176833 : CertTree := (.conflictDup 0 3 3 6)
theorem t176833_ok : checkTreeNode 12 85 13 [1,6,12,4,5,10,0,8,3,0,2] [] [] t176833 = true := by
  decide +kernel
def t176832 : CertTree := (.dual 48 [(2,p 0xb96a48b520b92730839439c834518828c2),(1,p 0x5cb5245a904c839839ca2c418820c2),(2,p 0x5cb5245a9044839839ca24418820c2),(3,p 0x172d492239cc1c318818c2),(1,p 0xb52839ce)] [])
theorem t176832_ok : checkTreeNode 12 85 13 [1,6,0,4,5,10,0,8,3,0,2] [12] [] t176832 = true := by
  decide +kernel
def t176831 : CertTree := (.advance 8 10 t196847)
theorem t176831_ok : checkTreeNode 12 85 13 [1,6,0,4,5,11,8,0,3,10,2] [] [] t176831 = true := by
  dsimp only [t176831, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t196847_ok]
  decide +kernel
def t176830 : CertTree := (.conflictDup 4 6 7 9)
theorem t176830_ok : checkTreeNode 12 85 13 [1,6,0,4,5,10,8,12,3,11,2] [] [] t176830 = true := by
  decide +kernel
def t176829 : CertTree := (.conflictDup 2 4 8 11)
theorem t176829_ok : checkTreeNode 12 85 13 [1,6,12,4,5,10,8,0,3,11,2] [] [] t176829 = true := by
  decide +kernel
def t176828 : CertTree := (.dual 48 [(2,p 0xb968389418420a34518828c2),(1,p 0x5c941c420c2c418820c2),(2,p 0x5c841c420c24418820c2),(3,p 0x22420e1c318818c2),(1,p 0x4210)] [])
theorem t176828_ok : checkTreeNode 12 85 13 [1,6,0,4,5,10,8,0,3,11,2] [12] [] t176828 = true := by
  decide +kernel
def t143607 : CertTree := (.branch false t176837 [(2,t176838),(4,t176839),(7,t176840)])
theorem t143607_ok : checkTreeNode 12 85 12 [1,6,0,4,0,5,9,0,3,8,2] [] [] t143607 = true := by
  dsimp only [t143607, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t176837_ok,t176838_ok,t176839_ok,t176840_ok]
  decide +kernel
def t143606 : CertTree := (.dual 10003 [(526,p 0x4c8314418834518828c2),(527,p 0x44831439882c518828c2)] [])
theorem t143606_ok : checkTreeNode 12 85 12 [1,7,0,4,5,0,6,11,3,10,2] [] [] t143606 = true := by
  decide +kernel
def t143605 : CertTree := (.advance 9 11 t176836)
theorem t143605_ok : checkTreeNode 12 85 12 [1,7,0,4,5,11,6,0,3,10,2] [] [] t143605 = true := by
  dsimp only [t143605, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t176836_ok]
  decide +kernel
def t143604 : CertTree := (.conflictDup 2 4 8 11)
theorem t143604_ok : checkTreeNode 12 85 12 [1,7,11,4,5,0,6,0,3,10,2] [] [] t143604 = true := by
  decide +kernel
def t143603 : CertTree := (.dual 48 [(2,p 0x2e5a0e4c8314398834518828c2),(1,p 0x2e4a0e44731431882c418820c2),(2,p 0x2e420e447314318824418820c2),(3,p 0x1121071e318a1c318818c2),(1,p 0x8420318c)] [])
theorem t143603_ok : checkTreeNode 12 85 12 [1,7,0,4,5,0,6,0,3,10,2] [11] [] t143603 = true := by
  decide +kernel
def t143602 : CertTree := (.conflictDup 5 7 8 11)
theorem t143602_ok : checkTreeNode 12 85 12 [1,7,0,4,5,10,6,0,3,11,2] [] [] t143602 = true := by
  decide +kernel
def t143601 : CertTree := (.dual 48 [(2,p 0xb96a48b5205a8e34518828c2),(1,p 0x5cb5245a902c418820c2),(2,p 0x5cb5245a9024418820c2),(3,p 0x2e5a921c318818c2),(1,p 0x5a94)] [])
theorem t143601_ok : checkTreeNode 12 85 12 [1,7,0,4,5,10,6,11,3,0,2] [] [] t143601 = true := by
  decide +kernel
def t143600 : CertTree := (.conflictDup 2 4 4 6)
theorem t143600_ok : checkTreeNode 12 85 12 [1,7,11,4,5,10,6,0,3,0,2] [] [] t143600 = true := by
  decide +kernel
def t143599 : CertTree := (.dual 48 [(2,p 0x5cb524b968389418420a34518828c2),(1,p 0x2e5a925c941c420c2c418820c2),(2,p 0x2e5a925c841c420c24418820c2),(3,p 0x172d4922420e1c318818c2),(1,p 0xb5284210)] [])
theorem t143599_ok : checkTreeNode 12 85 12 [1,7,0,4,5,10,6,0,3,0,2] [11] [] t143599 = true := by
  decide +kernel
def t143598 : CertTree := (.branch false t176832 [(2,t176833),(6,t176834),(9,t176835)])
theorem t143598_ok : checkTreeNode 12 85 12 [1,6,0,4,5,10,0,8,3,0,2] [] [] t143598 = true := by
  dsimp only [t143598, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t176832_ok,t176833_ok,t176834_ok,t176835_ok]
  decide +kernel
def t143597 : CertTree := (.dual 10 [(1,p 0x4c831439882c518828c2),(1,p 0x631818c6)] [])
theorem t143597_ok : checkTreeNode 12 85 12 [1,6,0,4,5,0,8,11,3,10,2] [] [] t143597 = true := by
  decide +kernel
def t143596 : CertTree := (.advance 9 11 t176831)
theorem t143596_ok : checkTreeNode 12 85 12 [1,6,0,4,5,11,8,0,3,10,2] [] [] t143596 = true := by
  dsimp only [t143596, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t176831_ok]
  decide +kernel
def t143595 : CertTree := (.conflictDup 2 4 8 11)
theorem t143595_ok : checkTreeNode 12 85 12 [1,6,11,4,5,0,8,0,3,10,2] [] [] t143595 = true := by
  decide +kernel
def t143594 : CertTree := (.dual 48 [(2,p 0x2e5a0e4c8314398834518828c2),(1,p 0x2e4a0e44731431882c418820c2),(2,p 0x2e420e447314318824418820c2),(3,p 0x1121071e318a1c318818c2),(1,p 0x8420318c)] [])
theorem t143594_ok : checkTreeNode 12 85 12 [1,6,0,4,5,0,8,0,3,10,2] [11] [] t143594 = true := by
  decide +kernel
def t143593 : CertTree := (.branch false t176828 [(2,t176829),(7,t176830)])
theorem t143593_ok : checkTreeNode 12 85 12 [1,6,0,4,5,10,8,0,3,11,2] [] [] t143593 = true := by
  dsimp only [t143593, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t176828_ok,t176829_ok,t176830_ok]
  decide +kernel
def t143592 : CertTree := (.conflictDup 3 6 6 8)
theorem t143592_ok : checkTreeNode 12 85 12 [1,6,0,4,5,10,8,11,3,0,2] [] [] t143592 = true := by
  decide +kernel
def t143591 : CertTree := (.conflictDup 0 3 5 7)
theorem t143591_ok : checkTreeNode 12 85 12 [1,6,11,4,5,10,8,0,3,0,2] [] [] t143591 = true := by
  decide +kernel
def t143590 : CertTree := (.dual 48 [(2,p 0x5cb524b968389418420a34518828c2),(1,p 0x2e5a925c941c420c2c418820c2),(2,p 0x2e5a925c841c420c24418820c2),(3,p 0x172d4922420e1c318818c2),(1,p 0xb5284210)] [])
theorem t143590_ok : checkTreeNode 12 85 12 [1,6,0,4,5,10,8,0,3,0,2] [11] [] t143590 = true := by
  decide +kernel
def t143589 : CertTree := (.conflictDup 4 6 9 11)
theorem t143589_ok : checkTreeNode 12 85 12 [1,6,0,4,5,8,10,0,3,11,2] [] [] t143589 = true := by
  decide +kernel
def t143588 : CertTree := (.dual 9944 [(109,p 0x172d4916a40b51c528c34518828c2),(656,p 0xb96a48b5205a8e34518828c2),(109,p 0xb96a48b5205a8e2c418820c2),(55,p 0x5cb5245a902c418820c2),(109,p 0x5cb5245a9024418820c2),(164,p 0x5a941c318818c2)] [])
theorem t143588_ok : checkTreeNode 12 85 12 [1,6,0,4,5,8,10,11,3,0,2] [] [] t143588 = true := by
  decide +kernel
def t143587 : CertTree := (.conflictDup 0 3 5 7)
theorem t143587_ok : checkTreeNode 12 85 12 [1,6,11,4,5,8,10,0,3,0,2] [] [] t143587 = true := by
  decide +kernel
def t143586 : CertTree := (.dual 48 [(2,p 0x5cb524b968389418420a34518828c2),(1,p 0x2e5a925c941c420c2c418820c2),(2,p 0x2e5a925c841c420c24418820c2),(3,p 0x172d4922420e1c318818c2),(1,p 0xb5284210)] [])
theorem t143586_ok : checkTreeNode 12 85 12 [1,6,0,4,5,8,10,0,3,0,2] [11] [] t143586 = true := by
  decide +kernel
def t104462 : CertTree := (.advance 8 10 t143607)
theorem t104462_ok : checkTreeNode 12 85 11 [1,6,0,4,0,5,9,0,3,8,2] [] [] t104462 = true := by
  dsimp only [t104462, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t143607_ok]
  decide +kernel
def t104461 : CertTree := (.conflictDup 3 5 8 10)
theorem t104461_ok : checkTreeNode 12 85 11 [1,6,0,4,9,5,0,8,3,10,2] [] [] t104461 = true := by
  decide +kernel
def t104460 : CertTree := (.conflictDup 3 6 6 8)
theorem t104460_ok : checkTreeNode 12 85 11 [1,6,0,4,9,5,10,8,3,0,2] [] [] t104460 = true := by
  decide +kernel
def t104459 : CertTree := (.conflictDup 2 4 4 6)
theorem t104459_ok : checkTreeNode 12 85 11 [1,6,10,4,9,5,0,8,3,0,2] [] [] t104459 = true := by
  decide +kernel
def t104458 : CertTree := (.dual 48 [(2,p 0xb96a48b520b92730839439c834518828c2),(1,p 0x5cb5245a904c839839ca2c418820c2),(2,p 0x5cb5245a9044839839ca24418820c2),(3,p 0x172d492239cc1c318818c2),(1,p 0xb52839ce)] [])
theorem t104458_ok : checkTreeNode 12 85 11 [1,6,0,4,9,5,0,8,3,0,2] [10] [] t104458 = true := by
  decide +kernel
def t104457 : CertTree := (.conflictDup 5 7 7 9)
theorem t104457_ok : checkTreeNode 12 85 11 [1,6,0,4,0,5,8,10,3,9,2] [] [] t104457 = true := by
  decide +kernel
def t104456 : CertTree := (.conflictDup 3 5 8 11)
theorem t104456_ok : checkTreeNode 12 85 11 [1,6,0,4,10,5,8,0,3,9,2] [] [] t104456 = true := by
  decide +kernel
def t104455 : CertTree := (.conflictDup 2 4 8 11)
theorem t104455_ok : checkTreeNode 12 85 11 [1,6,10,4,0,5,8,0,3,9,2] [] [] t104455 = true := by
  decide +kernel
def t104454 : CertTree := (.dual 48 [(2,p 0x2e5a0e250622394834518828c2),(1,p 0x2e4a0e21061e31482c418820c2),(2,p 0x2e420e21061e314824418820c2),(3,p 0x1121071a29481c318818c2),(1,p 0x8420294a)] [])
theorem t104454_ok : checkTreeNode 12 85 11 [1,6,0,4,0,5,8,0,3,9,2] [10] [] t104454 = true := by
  decide +kernel
def t104453 : CertTree := (.conflictDup 3 5 9 11)
theorem t104453_ok : checkTreeNode 12 85 11 [1,6,0,4,8,5,9,0,3,10,2] [] [] t104453 = true := by
  decide +kernel
def t104452 : CertTree := (.conflictDup 4 6 7 9)
theorem t104452_ok : checkTreeNode 12 85 11 [1,6,0,4,8,5,9,10,3,0,2] [] [] t104452 = true := by
  decide +kernel
def t104451 : CertTree := (.conflictDup 2 4 5 7)
theorem t104451_ok : checkTreeNode 12 85 11 [1,6,10,4,8,5,9,0,3,0,2] [] [] t104451 = true := by
  decide +kernel
def t104450 : CertTree := (.dual 48 [(2,p 0x5cb524b968389418420a34518828c2),(1,p 0x2e5a925c941c420c2c418820c2),(2,p 0x2e5a925c841c420c24418820c2),(3,p 0x172d4922420e1c318818c2),(1,p 0xb5284210)] [])
theorem t104450_ok : checkTreeNode 12 85 11 [1,6,0,4,8,5,9,0,3,0,2] [10] [] t104450 = true := by
  decide +kernel
def t104449 : CertTree := (.branch false t143603 [(2,t143604),(5,t143605),(7,t143606)])
theorem t104449_ok : checkTreeNode 12 85 11 [1,7,0,4,5,0,6,0,3,10,2] [] [] t104449 = true := by
  dsimp only [t104449, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t143603_ok,t143604_ok,t143605_ok,t143606_ok]
  decide +kernel
def t104448 : CertTree := (.dual 10000 [(313,p 0xb96a48b5205a8e4c931439882c518828c2),(312,p 0xb96a48b5205a8e4c831431882c518828c2),(312,p 0xb96a48b5205a8e4c831431882c418820c2),(313,p 0xb96a48b5205a8e44731431882c418820c2)] [])
theorem t104448_ok : checkTreeNode 12 85 11 [1,7,0,4,5,0,6,10,3,0,2] [] [] t104448 = true := by
  decide +kernel
def t104447 : CertTree := (.branch false t143599 [(2,t143600),(7,t143601),(9,t143602)])
theorem t104447_ok : checkTreeNode 12 85 11 [1,7,0,4,5,10,6,0,3,0,2] [] [] t104447 = true := by
  dsimp only [t104447, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t143599_ok,t143600_ok,t143601_ok,t143602_ok]
  decide +kernel
def t104446 : CertTree := (.dual 48 [(2,p 0x2e5a925cb41c99062873103186),(1,p 0x172d492e4a0e4473143188),(2,p 0x172d492e420e4473143188),(3,p 0xb96a49121071e318a),(1,p 0x16a508420318c)] [])
theorem t104446_ok : checkTreeNode 12 85 11 [1,7,10,4,5,0,6,0,3,0,2] [] [] t104446 = true := by
  decide +kernel
def t104445 : CertTree := (.dual 48 [(2,p 0x172d492e5a0e4c8314398834518828c2),(1,p 0x172d492e4a0e44731431882c418820c2),(2,p 0x172d492e420e447314318824418820c2),(3,p 0xb96a49121071e318a1c318818c2),(1,p 0x16a508420318c)] [])
theorem t104445_ok : checkTreeNode 12 85 11 [1,7,0,4,5,0,6,0,3,0,2] [10] [] t104445 = true := by
  decide +kernel
def t104444 : CertTree := (.dual 10003 [(1429,p 0x1334631431882c418820c2),(5714,p 0x1e318c)] [])
theorem t104444_ok : checkTreeNode 12 85 11 [1,6,0,4,5,0,0,8,3,10,2] [] [] t104444 = true := by
  decide +kernel
def t104443 : CertTree := (.dual 10 [(1,p 0xb96a48b5205a8e4c8314398834518828c2)] [])
theorem t104443_ok : checkTreeNode 12 85 11 [1,6,0,4,5,0,10,8,3,0,2] [] [] t104443 = true := by
  decide +kernel
def t104442 : CertTree := (.advance 7 9 t143598)
theorem t104442_ok : checkTreeNode 12 85 11 [1,6,0,4,5,10,0,8,3,0,2] [] [] t104442 = true := by
  dsimp only [t104442, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t143598_ok]
  decide +kernel
def t104441 : CertTree := (.dual 48 [(2,p 0x2e5a922d482e99062873103186),(1,p 0x172d4916a4134473143188),(2,p 0x172d4916a4114473143188),(3,p 0x5cb52489e318a),(1,p 0x2d4a1e318c)] [])
theorem t104441_ok : checkTreeNode 12 85 11 [1,6,10,4,5,0,0,8,3,0,2] [] [] t104441 = true := by
  decide +kernel
def t104440 : CertTree := (.dual 48 [(2,p 0x172d4916a4174c8314398834518828c2),(1,p 0x172d4916a41344731431882c418820c2),(2,p 0x172d4916a411447314318824418820c2),(3,p 0x5cb52489e318a1c318818c2),(1,p 0x2d4a1e318c)] [])
theorem t104440_ok : checkTreeNode 12 85 11 [1,6,0,4,5,0,0,8,3,0,2] [10] [] t104440 = true := by
  decide +kernel
def t104439 : CertTree := (.branch false t143594 [(2,t143595),(5,t143596),(7,t143597)])
theorem t104439_ok : checkTreeNode 12 85 11 [1,6,0,4,5,0,8,0,3,10,2] [] [] t104439 = true := by
  dsimp only [t104439, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t143594_ok,t143595_ok,t143596_ok,t143597_ok]
  decide +kernel
def t104438 : CertTree := (.dual 10 [(1,p 0xb96a48b5205a8e4c8314398834518828c2)] [])
theorem t104438_ok : checkTreeNode 12 85 11 [1,6,0,4,5,0,8,10,3,0,2] [] [] t104438 = true := by
  decide +kernel
def t104437 : CertTree := (.branch false t143590 [(2,t143591),(7,t143592),(9,t143593)])
theorem t104437_ok : checkTreeNode 12 85 11 [1,6,0,4,5,10,8,0,3,0,2] [] [] t104437 = true := by
  dsimp only [t104437, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t143590_ok,t143591_ok,t143592_ok,t143593_ok]
  decide +kernel
def t104436 : CertTree := (.dual 48 [(2,p 0x2e5a925cb41c99062873103186),(1,p 0x172d492e4a0e4473143188),(2,p 0x172d492e420e4473143188),(3,p 0xb96a49121071e318a),(1,p 0x16a508420318c)] [])
theorem t104436_ok : checkTreeNode 12 85 11 [1,6,10,4,5,0,8,0,3,0,2] [] [] t104436 = true := by
  decide +kernel
def t104435 : CertTree := (.dual 48 [(2,p 0x172d492e5a0e4c8314398834518828c2),(1,p 0x172d492e4a0e44731431882c418820c2),(2,p 0x172d492e420e447314318824418820c2),(3,p 0xb96a49121071e318a1c318818c2),(1,p 0x16a508420318c)] [])
theorem t104435_ok : checkTreeNode 12 85 11 [1,6,0,4,5,0,8,0,3,0,2] [10] [] t104435 = true := by
  decide +kernel
def t104434 : CertTree := (.conflictDup 4 6 8 10)
theorem t104434_ok : checkTreeNode 12 85 11 [1,6,0,4,5,8,0,0,3,10,2] [] [] t104434 = true := by
  decide +kernel
def t104433 : CertTree := (.conflictDup 4 6 7 9)
theorem t104433_ok : checkTreeNode 12 85 11 [1,6,0,4,5,8,0,10,3,0,2] [] [] t104433 = true := by
  decide +kernel
def t104432 : CertTree := (.branch false t143586 [(2,t143587),(7,t143588),(9,t143589)])
theorem t104432_ok : checkTreeNode 12 85 11 [1,6,0,4,5,8,10,0,3,0,2] [] [] t104432 = true := by
  dsimp only [t104432, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t143586_ok,t143587_ok,t143588_ok,t143589_ok]
  decide +kernel
def t104431 : CertTree := (.conflictDup 0 3 3 6)
theorem t104431_ok : checkTreeNode 12 85 11 [1,6,10,4,5,8,0,0,3,0,2] [] [] t104431 = true := by
  decide +kernel
def t104430 : CertTree := (.dual 48 [(2,p 0x172d492eb92730839439c834518828c2),(1,p 0xb96a4974c839839ca2c418820c2),(2,p 0xb96a49744839839ca24418820c2),(3,p 0x5cb5248a239cc1c318818c2),(1,p 0x2d4a2239ce)] [])
theorem t104430_ok : checkTreeNode 12 85 11 [1,6,0,4,5,8,0,0,3,0,2] [10] [] t104430 = true := by
  decide +kernel
def t66584 : CertTree := (.conflictDup 5 7 9 11)
theorem t66584_ok : checkTreeNode 12 85 10 [1,7,0,4,0,5,6,0,3,9,2] [] [] t66584 = true := by
  decide +kernel
def t66583 : CertTree := (.dual 6 [(1,p 0x2e5a922d481e314824418820c2)] [])
theorem t66583_ok : checkTreeNode 12 85 10 [1,7,0,4,0,5,6,9,3,0,2] [] [] t66583 = true := by
  decide +kernel
def t66582 : CertTree := (.dual 33 [(1,p 0xb96a4972d0716830a4144a083c718838c2),(1,p 0xb96a4972d071683094144a083c718838c2),(3,p 0x5cb52418c6)] [])
theorem t66582_ok : checkTreeNode 12 85 10 [1,7,0,4,9,5,6,0,3,0,2] [] [] t66582 = true := by
  decide +kernel
def t66581 : CertTree := (.dual 8 [(1,p 0x172d49264a0e21061e3148),(1,p 0xb96a49321071a2948)] [])
theorem t66581_ok : checkTreeNode 12 85 10 [1,7,9,4,0,5,6,0,3,0,2] [] [] t66581 = true := by
  decide +kernel
def t66580 : CertTree := (.dual 48 [(2,p 0x172d492e5a0e250622394834518828c2),(1,p 0x172d492e4a0e21061e31482c418820c2),(2,p 0x172d492e420e21061e314824418820c2),(3,p 0xb96a49121071a29481c318818c2),(1,p 0x16a508420294a)] [])
theorem t66580_ok : checkTreeNode 12 85 10 [1,7,0,4,0,5,6,0,3,0,2] [9] [] t66580 = true := by
  decide +kernel
def t66579 : CertTree := (.dual 5 [(1,p 0x131ce61a314824418818c2),(1,p 0x739c294a)] [])
theorem t66579_ok : checkTreeNode 12 85 10 [1,6,0,4,0,5,0,9,3,8,2] [] [] t66579 = true := by
  decide +kernel
def t66578 : CertTree := (.advance 9 11 t104462)
theorem t66578_ok : checkTreeNode 12 85 10 [1,6,0,4,0,5,9,0,3,8,2] [] [] t66578 = true := by
  dsimp only [t66578, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t104462_ok]
  decide +kernel
def t66577 : CertTree := (.conflictDup 3 5 8 11)
theorem t66577_ok : checkTreeNode 12 85 10 [1,6,0,4,9,5,0,0,3,8,2] [] [] t66577 = true := by
  decide +kernel
def t66576 : CertTree := (.conflictDup 2 4 8 11)
theorem t66576_ok : checkTreeNode 12 85 10 [1,6,9,4,0,5,0,0,3,8,2] [] [] t66576 = true := by
  decide +kernel
def t66575 : CertTree := (.dual 48 [(2,p 0x5d724e622394834518828c2),(1,p 0x5d320e61e31482c418820c2),(2,p 0x5d120e61e314824418820c2),(3,p 0x4511ce61a29481c318818c2),(1,p 0x44739c294a)] [])
theorem t66575_ok : checkTreeNode 12 85 10 [1,6,0,4,0,5,0,0,3,8,2] [9] [] t66575 = true := by
  decide +kernel
def t66574 : CertTree := (.conflictDup 7 9 9 11)
theorem t66574_ok : checkTreeNode 12 85 10 [1,6,0,4,0,5,0,8,3,9,2] [] [] t66574 = true := by
  decide +kernel
def t66573 : CertTree := (.dual 6 [(1,p 0x2e5a922d481e314824418820c2)] [])
theorem t66573_ok : checkTreeNode 12 85 10 [1,6,0,4,0,5,9,8,3,0,2] [] [] t66573 = true := by
  decide +kernel
def t66572 : CertTree := (.branch false t104458 [(2,t104459),(6,t104460),(9,t104461)])
theorem t66572_ok : checkTreeNode 12 85 10 [1,6,0,4,9,5,0,8,3,0,2] [] [] t66572 = true := by
  dsimp only [t66572, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t104458_ok,t104459_ok,t104460_ok,t104461_ok]
  decide +kernel
def t66571 : CertTree := (.dual 9998 [(222,p 0xb96a48b520b9273111ca40c51852882942),(111,p 0x2e5a922d482641cc3c72902946),(889,p 0x2e5a922d482641cc3c62902946),(111,p 0x2e5a9229482639cc3c62902946),(389,p 0xb96a48f1ce6162948),(111,p 0xa52839ce)] [])
theorem t66571_ok : checkTreeNode 12 85 10 [1,6,9,4,0,5,0,8,3,0,2] [] [] t66571 = true := by
  decide +kernel
def t66570 : CertTree := (.dual 48 [(2,p 0x172d4916a41724e622394834518828c2),(1,p 0x172d4916a41320e61e31482c418820c2),(2,p 0x172d4916a41120e61e314824418820c2),(3,p 0xb96a4911ce61a29481c318818c2),(1,p 0x16a50739c294a)] [])
theorem t66570_ok : checkTreeNode 12 85 10 [1,6,0,4,0,5,0,8,3,0,2] [9] [] t66570 = true := by
  decide +kernel
def t66569 : CertTree := (.branch false t104454 [(2,t104455),(4,t104456),(7,t104457)])
theorem t66569_ok : checkTreeNode 12 85 10 [1,6,0,4,0,5,8,0,3,9,2] [] [] t66569 = true := by
  dsimp only [t66569, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t104454_ok,t104455_ok,t104456_ok,t104457_ok]
  decide +kernel
def t66568 : CertTree := (.dual 6 [(1,p 0x2e5a922d481e314824418820c2)] [])
theorem t66568_ok : checkTreeNode 12 85 10 [1,6,0,4,0,5,8,9,3,0,2] [] [] t66568 = true := by
  decide +kernel
def t66567 : CertTree := (.conflictDup 3 5 5 7)
theorem t66567_ok : checkTreeNode 12 85 10 [1,6,0,4,9,5,8,0,3,0,2] [] [] t66567 = true := by
  decide +kernel
def t66566 : CertTree := (.conflictDup 2 4 5 7)
theorem t66566_ok : checkTreeNode 12 85 10 [1,6,9,4,0,5,8,0,3,0,2] [] [] t66566 = true := by
  decide +kernel
def t66565 : CertTree := (.dual 48 [(2,p 0x172d492e5a0e250622394834518828c2),(1,p 0x172d492e4a0e21061e31482c418820c2),(2,p 0x172d492e420e21061e314824418820c2),(3,p 0xb96a49121071a29481c318818c2),(1,p 0x16a508420294a)] [])
theorem t66565_ok : checkTreeNode 12 85 10 [1,6,0,4,0,5,8,0,3,0,2] [9] [] t66565 = true := by
  decide +kernel
def t66564 : CertTree := (.conflictDup 3 5 8 10)
theorem t66564_ok : checkTreeNode 12 85 10 [1,6,0,4,8,5,0,0,3,9,2] [] [] t66564 = true := by
  decide +kernel
def t66563 : CertTree := (.conflictDup 3 5 7 9)
theorem t66563_ok : checkTreeNode 12 85 10 [1,6,0,4,8,5,0,9,3,0,2] [] [] t66563 = true := by
  decide +kernel
def t66562 : CertTree := (.branch false t104450 [(2,t104451),(7,t104452),(9,t104453)])
theorem t66562_ok : checkTreeNode 12 85 10 [1,6,0,4,8,5,9,0,3,0,2] [] [] t66562 = true := by
  dsimp only [t66562, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t104450_ok,t104451_ok,t104452_ok,t104453_ok]
  decide +kernel
def t66561 : CertTree := (.conflictDup 2 4 4 6)
theorem t66561_ok : checkTreeNode 12 85 10 [1,6,9,4,8,5,0,0,3,0,2] [] [] t66561 = true := by
  decide +kernel
def t66560 : CertTree := (.dual 48 [(2,p 0x172d492eb92730839439c834518828c2),(1,p 0xb96a4974c839839ca2c418820c2),(2,p 0xb96a49744839839ca24418820c2),(3,p 0x5cb5248a239cc1c318818c2),(1,p 0x2d4a2239ce)] [])
theorem t66560_ok : checkTreeNode 12 85 10 [1,6,0,4,8,5,0,0,3,0,2] [9] [] t66560 = true := by
  decide +kernel
def t66559 : CertTree := (.branch false t104445 [(2,t104446),(5,t104447),(7,t104448),(9,t104449)])
theorem t66559_ok : checkTreeNode 12 85 10 [1,7,0,4,5,0,6,0,3,0,2] [] [] t66559 = true := by
  dsimp only [t66559, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t104445_ok,t104446_ok,t104447_ok,t104448_ok,t104449_ok]
  decide +kernel
def t66558 : CertTree := (.branch false t104440 [(2,t104441),(5,t104442),(6,t104443),(9,t104444)])
theorem t66558_ok : checkTreeNode 12 85 10 [1,6,0,4,5,0,0,8,3,0,2] [] [] t66558 = true := by
  dsimp only [t66558, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t104440_ok,t104441_ok,t104442_ok,t104443_ok,t104444_ok]
  decide +kernel
def t66557 : CertTree := (.branch false t104435 [(2,t104436),(5,t104437),(7,t104438),(9,t104439)])
theorem t66557_ok : checkTreeNode 12 85 10 [1,6,0,4,5,0,8,0,3,0,2] [] [] t66557 = true := by
  dsimp only [t66557, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t104435_ok,t104436_ok,t104437_ok,t104438_ok,t104439_ok]
  decide +kernel
def t66556 : CertTree := (.branch false t104430 [(2,t104431),(6,t104432),(7,t104433),(9,t104434)])
theorem t66556_ok : checkTreeNode 12 85 10 [1,6,0,4,5,8,0,0,3,0,2] [] [] t66556 = true := by
  dsimp only [t66556, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t104430_ok,t104431_ok,t104432_ok,t104433_ok,t104434_ok]
  decide +kernel
def t35793 : CertTree := (.conflictDup 5 7 7 9)
theorem t35793_ok : checkTreeNode 12 85 9 [1,0,0,4,0,5,6,8,3,7,2] [] [] t35793 = true := by
  decide +kernel
def t35792 : CertTree := (.conflictDup 3 5 8 11)
theorem t35792_ok : checkTreeNode 12 85 9 [1,0,0,4,8,5,6,0,3,7,2] [] [] t35792 = true := by
  decide +kernel
def t35791 : CertTree := (.conflictDup 2 4 8 11)
theorem t35791_ok : checkTreeNode 12 85 9 [1,0,8,4,0,5,6,0,3,7,2] [] [] t35791 = true := by
  decide +kernel
def t35790 : CertTree := (.conflictDup 0 2 9 11)
theorem t35790_ok : checkTreeNode 12 85 9 [1,8,0,4,0,5,6,0,3,7,2] [] [] t35790 = true := by
  decide +kernel
def t35789 : CertTree := (.dual 48 [(2,p 0x5cb41c4a0c4472906962882),(1,p 0x5c941c420c3c62905922082),(2,p 0x5c841c420c3c62904922082),(3,p 0x22420e34529038e1882),(1,p 0x421014a50a1082)] [])
theorem t35789_ok : checkTreeNode 12 85 9 [1,0,0,4,0,5,6,0,3,7,2] [8] [] t35789 = true := by
  decide +kernel
def t35788 : CertTree := (.branch false t66580 [(2,t66581),(4,t66582),(7,t66583),(9,t66584)])
theorem t35788_ok : checkTreeNode 12 85 9 [1,7,0,4,0,5,6,0,3,0,2] [] [] t35788 = true := by
  dsimp only [t35788, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t66580_ok,t66581_ok,t66582_ok,t66583_ok,t66584_ok]
  decide +kernel
def t35787 : CertTree := (.branch false t66575 [(2,t66576),(4,t66577),(6,t66578),(7,t66579)])
theorem t35787_ok : checkTreeNode 12 85 9 [1,6,0,4,0,5,0,0,3,8,2] [] [] t35787 = true := by
  dsimp only [t35787, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t66575_ok,t66576_ok,t66577_ok,t66578_ok,t66579_ok]
  decide +kernel
def t35786 : CertTree := (.branch false t66570 [(2,t66571),(4,t66572),(6,t66573),(9,t66574)])
theorem t35786_ok : checkTreeNode 12 85 9 [1,6,0,4,0,5,0,8,3,0,2] [] [] t35786 = true := by
  dsimp only [t35786, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t66570_ok,t66571_ok,t66572_ok,t66573_ok,t66574_ok]
  decide +kernel
def t35785 : CertTree := (.branch false t66565 [(2,t66566),(4,t66567),(7,t66568),(9,t66569)])
theorem t35785_ok : checkTreeNode 12 85 9 [1,6,0,4,0,5,8,0,3,0,2] [] [] t35785 = true := by
  dsimp only [t35785, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t66565_ok,t66566_ok,t66567_ok,t66568_ok,t66569_ok]
  decide +kernel
def t35784 : CertTree := (.branch false t66560 [(2,t66561),(6,t66562),(7,t66563),(9,t66564)])
theorem t35784_ok : checkTreeNode 12 85 9 [1,6,0,4,8,5,0,0,3,0,2] [] [] t35784 = true := by
  dsimp only [t35784, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t66560_ok,t66561_ok,t66562_ok,t66563_ok,t66564_ok]
  decide +kernel
def t35783 : CertTree := (.dual 10000 [(476,p 0x2e5a9255324e61e3148),(476,p 0x2e5a924d320e61a3148),(1429,p 0x2e5a924d11ce61a3148)] [])
theorem t35783_ok : checkTreeNode 12 85 9 [1,6,8,4,0,5,0,0,3,0,2] [] [] t35783 = true := by
  decide +kernel
def t35782 : CertTree := (.dual 48 [(2,p 0x2e5a925d724e622394834518828c2),(1,p 0x2e5a925d320e61e31482c418820c2),(2,p 0x2e5a925d120e61e314824418820c2),(3,p 0x2e5a924511ce61a29481c318818c2),(1,p 0x5a9444739c294a)] [])
theorem t35782_ok : checkTreeNode 12 85 9 [1,6,0,4,0,5,0,0,3,0,2] [8] [] t35782 = true := by
  decide +kernel
def t35781 : CertTree := (.advance 3 5 t66559)
theorem t35781_ok : checkTreeNode 12 85 9 [1,7,0,4,5,0,6,0,3,0,2] [] [] t35781 = true := by
  dsimp only [t35781, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t66559_ok]
  decide +kernel
def t35780 : CertTree := (.dual 5 [(1,p 0x99e318c24318818c2),(1,p 0x113c631818c6),(2,p 0x89e318c),(1,p 0x1e318c)] [])
theorem t35780_ok : checkTreeNode 12 85 9 [1,6,0,4,5,0,0,0,3,8,2] [] [] t35780 = true := by
  decide +kernel
def t35779 : CertTree := (.advance 3 5 t66558)
theorem t35779_ok : checkTreeNode 12 85 9 [1,6,0,4,5,0,0,8,3,0,2] [] [] t35779 = true := by
  dsimp only [t35779, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t66558_ok]
  decide +kernel
def t35778 : CertTree := (.advance 3 5 t66557)
theorem t35778_ok : checkTreeNode 12 85 9 [1,6,0,4,5,0,8,0,3,0,2] [] [] t35778 = true := by
  dsimp only [t35778, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t66557_ok]
  decide +kernel
def t35777 : CertTree := (.advance 3 5 t66556)
theorem t35777_ok : checkTreeNode 12 85 9 [1,6,0,4,5,8,0,0,3,0,2] [] [] t35777 = true := by
  dsimp only [t35777, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t66556_ok]
  decide +kernel
def t35776 : CertTree := (.dual 48 [(2,p 0x5cb524bae99062873103186),(1,p 0x2e5a925d34473143188),(2,p 0x2e5a925d14473143188),(3,p 0x172d492289e318a),(1,p 0xb52889e318c)] [])
theorem t35776_ok : checkTreeNode 12 85 9 [1,6,8,4,5,0,0,0,3,0,2] [] [] t35776 = true := by
  decide +kernel
def t35775 : CertTree := (.dual 48 [(2,p 0x2e5a925d74c8314398834518828c2),(1,p 0x2e5a925d344731431882c418820c2),(2,p 0x2e5a925d1447314318824418820c2),(3,p 0x172d492289e318a1c318818c2),(1,p 0xb52889e318c)] [])
theorem t35775_ok : checkTreeNode 12 85 9 [1,6,0,4,5,0,0,0,3,0,2] [8] [] t35775 = true := by
  decide +kernel
def t18101 : CertTree := (.dual 10001 [(1667,p 0x2641cc34629048e1882),(833,p 0x1e39cc34629048e1882)] [])
theorem t18101_ok : checkTreeNode 12 85 8 [1,0,0,4,0,5,0,7,3,6,2] [] [] t18101 = true := by
  decide +kernel
def t18100 : CertTree := (.dual 10 [(1,p 0x5cb41c4a0c3c72906922082),(2,p 0x529438a1082)] [])
theorem t18100_ok : checkTreeNode 12 85 8 [1,0,0,4,0,5,7,0,3,6,2] [] [] t18100 = true := by
  decide +kernel
def t18099 : CertTree := (.conflictDup 3 5 8 11)
theorem t18099_ok : checkTreeNode 12 85 8 [1,0,0,4,7,5,0,0,3,6,2] [] [] t18099 = true := by
  decide +kernel
def t18098 : CertTree := (.conflictDup 2 4 8 11)
theorem t18098_ok : checkTreeNode 12 85 8 [1,0,7,4,0,5,0,0,3,6,2] [] [] t18098 = true := by
  decide +kernel
def t18097 : CertTree := (.conflictDup 0 2 9 11)
theorem t18097_ok : checkTreeNode 12 85 8 [1,7,0,4,0,5,0,0,3,6,2] [] [] t18097 = true := by
  decide +kernel
def t18096 : CertTree := (.dual 48 [(2,p 0xbae49cc4472906962882),(1,p 0xba641cc3c62905922082),(2,p 0xba241cc3c62904922082),(3,p 0x8a239cc34529038e1882),(1,p 0x2239ce14a50a1082)] [])
theorem t18096_ok : checkTreeNode 12 85 8 [1,0,0,4,0,5,0,0,3,6,2] [7] [] t18096 = true := by
  decide +kernel
def t18095 : CertTree := (.branch false t35789 [(1,t35790),(2,t35791),(4,t35792),(7,t35793)])
theorem t18095_ok : checkTreeNode 12 85 8 [1,0,0,4,0,5,6,0,3,7,2] [] [] t18095 = true := by
  dsimp only [t18095, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t35789_ok,t35790_ok,t35791_ok,t35792_ok,t35793_ok]
  decide +kernel
def t18094 : CertTree := (.dual 48 [(2,p 0xb96a48b5205a8e4472906962882),(1,p 0x5cb5245a903c62905922082),(2,p 0x5cb5245a903c62904922082),(3,p 0x2e5a9234529038e1882),(1,p 0x5a9414a50a1082)] [])
theorem t18094_ok : checkTreeNode 12 85 8 [1,0,0,4,0,5,6,7,3,0,2] [] [] t18094 = true := by
  decide +kernel
def t18093 : CertTree := (.conflictDup 3 5 5 7)
theorem t18093_ok : checkTreeNode 12 85 8 [1,0,0,4,7,5,6,0,3,0,2] [] [] t18093 = true := by
  decide +kernel
def t18092 : CertTree := (.conflictDup 2 4 5 7)
theorem t18092_ok : checkTreeNode 12 85 8 [1,0,7,4,0,5,6,0,3,0,2] [] [] t18092 = true := by
  decide +kernel
def t18091 : CertTree := (.advance 0 2 t35788)
theorem t18091_ok : checkTreeNode 12 85 8 [1,7,0,4,0,5,6,0,3,0,2] [] [] t18091 = true := by
  dsimp only [t18091, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t35788_ok]
  decide +kernel
def t18090 : CertTree := (.dual 48 [(2,p 0x2e5a925cb41c4a0c4472906962882),(1,p 0x2e5a925c941c420c3c62905922082),(2,p 0x2e5a925c841c420c3c62904922082),(3,p 0x172d4922420e34529038e1882),(1,p 0xb528421014a50a1082)] [])
theorem t18090_ok : checkTreeNode 12 85 8 [1,0,0,4,0,5,6,0,3,0,2] [7] [] t18090 = true := by
  decide +kernel
def t18089 : CertTree := (.branch false t35782 [(2,t35783),(4,t35784),(6,t35785),(7,t35786),(9,t35787)])
theorem t18089_ok : checkTreeNode 12 85 8 [1,6,0,4,0,5,0,0,3,0,2] [] [] t18089 = true := by
  dsimp only [t18089, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t35782_ok,t35783_ok,t35784_ok,t35785_ok,t35786_ok,t35787_ok]
  decide +kernel
def t18088 : CertTree := (.conflictDup 3 5 9 11)
theorem t18088_ok : checkTreeNode 12 85 8 [1,0,0,4,5,0,6,0,3,7,2] [] [] t18088 = true := by
  decide +kernel
def t18087 : CertTree := (.dual 10 [(1,p 0x172d4916a40b51c99062873106962882)] [])
theorem t18087_ok : checkTreeNode 12 85 8 [1,0,0,4,5,0,6,7,3,0,2] [] [] t18087 = true := by
  decide +kernel
def t18086 : CertTree := (.dual 10000 [(833,p 0xb96a4972d071283084146962882),(834,p 0xb96a48842048a1082)] [])
theorem t18086_ok : checkTreeNode 12 85 8 [1,0,0,4,5,7,6,0,3,0,2] [] [] t18086 = true := by
  decide +kernel
def t18085 : CertTree := (.dual 8 [(1,p 0x172d492e5a0e3c731439881cc3162882)] [])
theorem t18085_ok : checkTreeNode 12 85 8 [1,0,7,4,5,0,6,0,3,0,2] [] [] t18085 = true := by
  decide +kernel
def t18084 : CertTree := (.advance 0 2 t35781)
theorem t18084_ok : checkTreeNode 12 85 8 [1,7,0,4,5,0,6,0,3,0,2] [] [] t18084 = true := by
  dsimp only [t18084, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t35781_ok]
  decide +kernel
def t18083 : CertTree := (.dual 48 [(2,p 0x2e5a925cb41c99062873106962882),(1,p 0x2e5a925c941c88e62863105922082),(2,p 0x2e5a925c841c88e62863104922082),(3,p 0x172d4922420e3c631438e1882),(1,p 0xb528421018c60a1082)] [])
theorem t18083_ok : checkTreeNode 12 85 8 [1,0,0,4,5,0,6,0,3,0,2] [7] [] t18083 = true := by
  decide +kernel
def t18082 : CertTree := (.branch false t35775 [(2,t35776),(5,t35777),(6,t35778),(7,t35779),(9,t35780)])
theorem t18082_ok : checkTreeNode 12 85 8 [1,6,0,4,5,0,0,0,3,0,2] [] [] t18082 = true := by
  dsimp only [t18082, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t35775_ok,t35776_ok,t35777_ok,t35778_ok,t35779_ok,t35780_ok]
  decide +kernel
def t8467 : CertTree := (.branch false t18096 [(1,t18097),(2,t18098),(4,t18099),(6,t18100),(7,t18101)])
theorem t8467_ok : checkTreeNode 12 85 7 [1,0,0,4,0,5,0,0,3,6,2] [] [] t8467 = true := by
  dsimp only [t8467, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t18096_ok,t18097_ok,t18098_ok,t18099_ok,t18100_ok,t18101_ok]
  decide +kernel
def t8466 : CertTree := (.dual 10005 [(34,p 0x2e5a922d482e59cc4c929069a3082),(1208,p 0x2e5a922d482649cc3c62905922082),(134,p 0x2e5a922d482641cc3c62905922082),(201,p 0xb96a48a52039ce34629038a1082),(604,p 0x529414a50a1082)] [])
theorem t8466_ok : checkTreeNode 12 85 7 [1,0,0,4,0,5,0,6,3,0,2] [] [] t8466 = true := by
  decide +kernel
def t8465 : CertTree := (.branch false t18090 [(1,t18091),(2,t18092),(4,t18093),(7,t18094),(9,t18095)])
theorem t8465_ok : checkTreeNode 12 85 7 [1,0,0,4,0,5,6,0,3,0,2] [] [] t8465 = true := by
  dsimp only [t8465, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t18090_ok,t18091_ok,t18092_ok,t18093_ok,t18094_ok,t18095_ok]
  decide +kernel
def t8464 : CertTree := (.dual 9998 [(485,p 0x2e5a925d724e612728839069a3082),(243,p 0x2e5a925d324e60e72873906962882),(583,p 0xb96a4933c739848a1082),(582,p 0x2e5a9244739c38a1082)] [])
theorem t8464_ok : checkTreeNode 12 85 7 [1,0,0,4,6,5,0,0,3,0,2] [] [] t8464 = true := by
  decide +kernel
def t8463 : CertTree := (.dual 10000 [(682,p 0x2e5a925d324e61e394818a3122082),(454,p 0x2e5a925d324e61e314818a3122082),(455,p 0x172d492678e730d14a4122082),(227,p 0xb96a48f1ce60a1082)] [])
theorem t8463_ok : checkTreeNode 12 85 7 [1,0,6,4,0,5,0,0,3,0,2] [] [] t8463 = true := by
  decide +kernel
def t8462 : CertTree := (.advance 0 2 t18089)
theorem t8462_ok : checkTreeNode 12 85 7 [1,6,0,4,0,5,0,0,3,0,2] [] [] t8462 = true := by
  dsimp only [t8462, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t18089_ok]
  decide +kernel
def t8461 : CertTree := (.dual 48 [(2,p 0x5cb524bae49cc4472906962882),(1,p 0x5cb524ba641cc3c62905922082),(2,p 0x5cb524ba241cc3c62904922082),(3,p 0x5cb5248a239cc34529038e1882),(1,p 0x2d4a2239ce14a50a1082)] [])
theorem t8461_ok : checkTreeNode 12 85 7 [1,0,0,4,0,5,0,0,3,0,2] [6] [] t8461 = true := by
  decide +kernel
def t8460 : CertTree := (.conflictDup 3 5 8 10)
theorem t8460_ok : checkTreeNode 12 85 7 [1,0,0,4,5,0,0,0,3,6,2] [] [] t8460 = true := by
  decide +kernel
def t8459 : CertTree := (.conflictDup 3 5 7 9)
theorem t8459_ok : checkTreeNode 12 85 7 [1,0,0,4,5,0,0,6,3,0,2] [] [] t8459 = true := by
  decide +kernel
def t8458 : CertTree := (.branch false t18083 [(1,t18084),(2,t18085),(5,t18086),(7,t18087),(9,t18088)])
theorem t8458_ok : checkTreeNode 12 85 7 [1,0,0,4,5,0,6,0,3,0,2] [] [] t8458 = true := by
  dsimp only [t8458, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t18083_ok,t18084_ok,t18085_ok,t18086_ok,t18087_ok,t18088_ok]
  decide +kernel
def t8457 : CertTree := (.dual 9998 [(485,p 0x2e5a925d724e612728839069a3082),(243,p 0x2e5a925d324e60e72873906962882),(583,p 0xb96a4933c739848a1082),(582,p 0x2e5a9244739c38a1082)] [])
theorem t8457_ok : checkTreeNode 12 85 7 [1,0,0,4,5,6,0,0,3,0,2] [] [] t8457 = true := by
  decide +kernel
def t8456 : CertTree := (.dual 10002 [(531,p 0x2e5a925d74c8314398818c3162882),(439,p 0x2e5a925d3447314398818c3162882),(151,p 0x172d492a79a318a18c40a1082),(19,p 0x172d492679a318a18c40a1082),(15,p 0x1729492679a318a18c40a1082),(19,p 0x1729492279a318a18c40a1082),(351,p 0x2e529244f18c60a1082),(195,p 0x5a9444f18c60a1082),(20,p 0x16a50f18c60a1082),(317,p 0x5a941ce70a1082),(34,p 0x2d4a0a1082)] [])
theorem t8456_ok : checkTreeNode 12 85 7 [1,0,6,4,5,0,0,0,3,0,2] [] [] t8456 = true := by
  decide +kernel
def t8455 : CertTree := (.advance 0 2 t18082)
theorem t8455_ok : checkTreeNode 12 85 7 [1,6,0,4,5,0,0,0,3,0,2] [] [] t8455 = true := by
  dsimp only [t8455, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t18082_ok]
  decide +kernel
def t8454 : CertTree := (.dual 48 [(2,p 0x5cb524bae99062873106962882),(1,p 0x5cb524ba688e62863105922082),(2,p 0x5cb524ba288e62863104922082),(3,p 0x2e5a924513c631438e1882),(1,p 0x5a9444f18c60a1082)] [])
theorem t8454_ok : checkTreeNode 12 85 7 [1,0,0,4,5,0,0,0,3,0,2] [6] [] t8454 = true := by
  decide +kernel
def t3194 : CertTree := (.branch false t8461 [(1,t8462),(2,t8463),(4,t8464),(6,t8465),(7,t8466),(9,t8467)])
theorem t3194_ok : checkTreeNode 12 85 6 [1,0,0,4,0,5,0,0,3,0,2] [] [] t3194 = true := by
  dsimp only [t3194, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t8461_ok,t8462_ok,t8463_ok,t8464_ok,t8465_ok,t8466_ok,t8467_ok]
  decide +kernel
def t3193 : CertTree := (.branch false t8454 [(1,t8455),(2,t8456),(5,t8457),(6,t8458),(7,t8459),(9,t8460)])
theorem t3193_ok : checkTreeNode 12 85 6 [1,0,0,4,5,0,0,0,3,0,2] [] [] t3193 = true := by
  dsimp only [t3193, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t8454_ok,t8455_ok,t8456_ok,t8457_ok,t8458_ok,t8459_ok,t8460_ok]
  decide +kernel
end Pure12L85
