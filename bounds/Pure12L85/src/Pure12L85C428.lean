import Pure12L85C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000

namespace Pure12L85
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge
open LeapsInBounds.Golomb
def t208142 : CertTree := (.conflictDup 3 6 7 9)
theorem t208142_ok : checkTreeNode 12 85 16 [1,2,0,10,4,8,9,15,7,6,5] [] [] t208142 = true := by
  decide +kernel
def t208141 : CertTree := (.conflictDup 0 3 8 11)
theorem t208141_ok : checkTreeNode 12 85 16 [1,2,15,10,4,8,9,0,7,6,5] [] [] t208141 = true := by
  decide +kernel
def t208140 : CertTree := (.dual 48 [(2,p 0xb968389418420a34518828c2),(1,p 0x5c941c420c2c418820c2),(2,p 0x5c841c420c24418820c2),(3,p 0x22420e1c318818c2),(1,p 0x4210)] [])
theorem t208140_ok : checkTreeNode 12 85 16 [1,2,0,10,4,8,9,0,7,6,5] [15] [] t208140 = true := by
  decide +kernel
def t208139 : CertTree := (.conflictDup 3 6 7 9)
theorem t208139_ok : checkTreeNode 12 85 16 [1,2,0,8,4,10,9,15,7,6,5] [] [] t208139 = true := by
  decide +kernel
def t208138 : CertTree := (.conflictDup 0 3 8 11)
theorem t208138_ok : checkTreeNode 12 85 16 [1,2,15,8,4,10,9,0,7,6,5] [] [] t208138 = true := by
  decide +kernel
def t208137 : CertTree := (.dual 48 [(2,p 0xb968389418420a34518828c2),(1,p 0x5c941c420c2c418820c2),(2,p 0x5c841c420c24418820c2),(3,p 0x22420e1c318818c2),(1,p 0x4210)] [])
theorem t208137_ok : checkTreeNode 12 85 16 [1,2,0,8,4,10,9,0,7,6,5] [15] [] t208137 = true := by
  decide +kernel
def t201639 : CertTree := (.branch false t208140 [(2,t208141),(7,t208142)])
theorem t201639_ok : checkTreeNode 12 85 15 [1,2,0,10,4,8,9,0,7,6,5] [] [] t201639 = true := by
  dsimp only [t201639, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t208140_ok,t208141_ok,t208142_ok]
  decide +kernel
def t201638 : CertTree := (.conflictDup 4 6 8 11)
theorem t201638_ok : checkTreeNode 12 85 15 [1,2,0,8,4,14,10,9,7,6,5] [] [] t201638 = true := by
  decide +kernel
def t201637 : CertTree := (.conflictDup 2 4 7 10)
theorem t201637_ok : checkTreeNode 12 85 15 [1,2,14,8,4,0,10,9,7,6,5] [] [] t201637 = true := by
  decide +kernel
def t201636 : CertTree := (.dual 48 [(2,p 0x4c8314398834518828c2),(1,p 0x44731431882c418820c2),(2,p 0x447314318824418820c2),(3,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t201636_ok : checkTreeNode 12 85 15 [1,2,0,8,4,0,10,9,7,6,5] [14] [] t201636 = true := by
  decide +kernel
def t201635 : CertTree := (.conflictDup 4 6 8 11)
theorem t201635_ok : checkTreeNode 12 85 15 [1,2,0,8,4,14,9,10,7,6,5] [] [] t201635 = true := by
  decide +kernel
def t201634 : CertTree := (.conflictDup 1 5 7 11)
theorem t201634_ok : checkTreeNode 12 85 15 [1,2,14,8,4,0,9,10,7,6,5] [] [] t201634 = true := by
  decide +kernel
def t201633 : CertTree := (.dual 48 [(2,p 0x4c8314398834518828c2),(1,p 0x44731431882c418820c2),(2,p 0x447314318824418820c2),(3,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t201633_ok : checkTreeNode 12 85 15 [1,2,0,8,4,0,9,10,7,6,5] [14] [] t201633 = true := by
  decide +kernel
def t201632 : CertTree := (.branch false t208137 [(2,t208138),(7,t208139)])
theorem t201632_ok : checkTreeNode 12 85 15 [1,2,0,8,4,10,9,0,7,6,5] [] [] t201632 = true := by
  dsimp only [t201632, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t208137_ok,t208138_ok,t208139_ok]
  decide +kernel
def t186591 : CertTree := (.advance 3 5 t201639)
theorem t186591_ok : checkTreeNode 12 85 14 [1,2,0,10,4,8,9,0,7,6,5] [] [] t186591 = true := by
  dsimp only [t186591, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t201639_ok]
  decide +kernel
def t186590 : CertTree := (.branch false t201636 [(2,t201637),(5,t201638)])
theorem t186590_ok : checkTreeNode 12 85 14 [1,2,0,8,4,0,10,9,7,6,5] [] [] t186590 = true := by
  dsimp only [t186590, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t201636_ok,t201637_ok,t201638_ok]
  decide +kernel
def t186589 : CertTree := (.branch false t201633 [(2,t201634),(5,t201635)])
theorem t186589_ok : checkTreeNode 12 85 14 [1,2,0,8,4,0,9,10,7,6,5] [] [] t186589 = true := by
  dsimp only [t186589, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t201633_ok,t201634_ok,t201635_ok]
  decide +kernel
def t186588 : CertTree := (.advance 4 6 t201632)
theorem t186588_ok : checkTreeNode 12 85 14 [1,2,0,8,4,10,9,0,7,6,5] [] [] t186588 = true := by
  dsimp only [t186588, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t201632_ok]
  decide +kernel
def t186587 : CertTree := (.conflictDup 6 8 8 11)
theorem t186587_ok : checkTreeNode 12 85 14 [1,2,0,8,4,10,7,13,9,6,5] [] [] t186587 = true := by
  decide +kernel
def t186586 : CertTree := (.conflictDup 1 3 8 10)
theorem t186586_ok : checkTreeNode 12 85 14 [1,2,13,8,4,10,7,0,9,6,5] [] [] t186586 = true := by
  decide +kernel
def t186585 : CertTree := (.dual 48 [(2,p 0xb968389418420a34518828c2),(1,p 0x5c941c420c2c418820c2),(2,p 0x5c841c420c24418820c2),(3,p 0x22420e1c318818c2),(1,p 0x4210)] [])
theorem t186585_ok : checkTreeNode 12 85 14 [1,2,0,8,4,10,7,0,9,6,5] [13] [] t186585 = true := by
  decide +kernel
def t157755 : CertTree := (.advance 8 10 t186591)
theorem t157755_ok : checkTreeNode 12 85 13 [1,2,0,10,4,8,9,0,7,6,5] [] [] t157755 = true := by
  dsimp only [t157755, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t186591_ok]
  decide +kernel
def t157754 : CertTree := (.advance 8 10 t186590)
theorem t157754_ok : checkTreeNode 12 85 13 [1,2,0,8,4,0,10,9,7,6,5] [] [] t157754 = true := by
  dsimp only [t157754, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t186590_ok]
  decide +kernel
def t157753 : CertTree := (.advance 8 10 t186589)
theorem t157753_ok : checkTreeNode 12 85 13 [1,2,0,8,4,0,9,10,7,6,5] [] [] t157753 = true := by
  dsimp only [t157753, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t186589_ok]
  decide +kernel
def t157752 : CertTree := (.advance 8 10 t186588)
theorem t157752_ok : checkTreeNode 12 85 13 [1,2,0,8,4,10,9,0,7,6,5] [] [] t157752 = true := by
  dsimp only [t157752, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t186588_ok]
  decide +kernel
def t157751 : CertTree := (.branch false t186585 [(2,t186586),(7,t186587)])
theorem t157751_ok : checkTreeNode 12 85 13 [1,2,0,8,4,10,7,0,9,6,5] [] [] t157751 = true := by
  dsimp only [t157751, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t186585_ok,t186586_ok,t186587_ok]
  decide +kernel
def t117830 : CertTree := (.conflictDup 4 7 8 11)
theorem t117830_ok : checkTreeNode 12 85 12 [1,2,0,0,6,4,11,8,9,5,7] [] [] t117830 = true := by
  decide +kernel
def t117829 : CertTree := (.conflictDup 3 6 8 11)
theorem t117829_ok : checkTreeNode 12 85 12 [1,2,0,11,6,4,0,8,9,5,7] [] [] t117829 = true := by
  decide +kernel
def t117828 : CertTree := (.conflictDup 0 3 8 10)
theorem t117828_ok : checkTreeNode 12 85 12 [1,2,11,0,6,4,0,8,9,5,7] [] [] t117828 = true := by
  decide +kernel
def t117827 : CertTree := (.dual 48 [(2,p 0x1724e610728f34518828c2),(1,p 0x1320e60e728d2c418820c2),(2,p 0x1120e60e728d24418820c2),(3,p 0x88e730b1c318818c2),(1,p 0x739c2108)] [])
theorem t117827_ok : checkTreeNode 12 85 12 [1,2,0,0,6,4,0,8,9,5,7] [11] [] t117827 = true := by
  decide +kernel
def t117809 : CertTree := (.advance 4 6 t157755)
theorem t117809_ok : checkTreeNode 12 85 12 [1,2,0,10,4,8,9,0,7,6,5] [] [] t117809 = true := by
  dsimp only [t117809, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t157755_ok]
  decide +kernel
def t117808 : CertTree := (.advance 3 5 t157754)
theorem t117808_ok : checkTreeNode 12 85 12 [1,2,0,8,4,0,10,9,7,6,5] [] [] t117808 = true := by
  dsimp only [t117808, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t157754_ok]
  decide +kernel
def t117807 : CertTree := (.advance 3 5 t157753)
theorem t117807_ok : checkTreeNode 12 85 12 [1,2,0,8,4,0,9,10,7,6,5] [] [] t117807 = true := by
  dsimp only [t117807, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t157753_ok]
  decide +kernel
def t117806 : CertTree := (.advance 3 5 t157752)
theorem t117806_ok : checkTreeNode 12 85 12 [1,2,0,8,4,10,9,0,7,6,5] [] [] t117806 = true := by
  dsimp only [t117806, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t157752_ok]
  decide +kernel
def t117805 : CertTree := (.advance 3 5 t157751)
theorem t117805_ok : checkTreeNode 12 85 12 [1,2,0,8,4,10,7,0,9,6,5] [] [] t117805 = true := by
  dsimp only [t117805, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t157751_ok]
  decide +kernel
def t79521 : CertTree := (.branch false t117827 [(2,t117828),(3,t117829),(6,t117830)])
theorem t79521_ok : checkTreeNode 12 85 11 [1,2,0,0,6,4,0,8,9,5,7] [] [] t79521 = true := by
  dsimp only [t79521, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t117827_ok,t117828_ok,t117829_ok,t117830_ok]
  decide +kernel
def t79484 : CertTree := (.dual 4 [(1,p 0xd24318818c2)] [])
theorem t79484_ok : checkTreeNode 12 85 11 [1,2,0,0,4,10,9,8,7,6,5] [] [] t79484 = true := by
  decide +kernel
def t79483 : CertTree := (.dual 9 [(1,p 0x4c831439882c518828c2)] [])
theorem t79483_ok : checkTreeNode 12 85 11 [1,2,0,10,4,0,9,8,7,6,5] [] [] t79483 = true := by
  decide +kernel
def t79482 : CertTree := (.conflictDup 0 3 8 10)
theorem t79482_ok : checkTreeNode 12 85 11 [1,2,10,0,4,0,9,8,7,6,5] [] [] t79482 = true := by
  decide +kernel
def t79481 : CertTree := (.dual 48 [(2,p 0x990628f34518828c2),(1,p 0x88e628d2c418820c2),(2,p 0x88e628d24418820c2),(3,p 0x78c628b1c318818c2),(1,p 0x63182108)] [])
theorem t79481_ok : checkTreeNode 12 85 11 [1,2,0,0,4,0,9,8,7,6,5] [10] [] t79481 = true := by
  decide +kernel
def t79480 : CertTree := (.conflictDup 5 7 8 11)
theorem t79480_ok : checkTreeNode 12 85 11 [1,2,0,0,4,10,8,9,7,6,5] [] [] t79480 = true := by
  decide +kernel
def t79479 : CertTree := (.dual 9 [(1,p 0x4c831439882c518828c2)] [])
theorem t79479_ok : checkTreeNode 12 85 11 [1,2,0,10,4,0,8,9,7,6,5] [] [] t79479 = true := by
  decide +kernel
def t79478 : CertTree := (.conflictDup 0 3 8 10)
theorem t79478_ok : checkTreeNode 12 85 11 [1,2,10,0,4,0,8,9,7,6,5] [] [] t79478 = true := by
  decide +kernel
def t79477 : CertTree := (.dual 48 [(2,p 0x990628f34518828c2),(1,p 0x88e628d2c418820c2),(2,p 0x88e628d24418820c2),(3,p 0x78c628b1c318818c2),(1,p 0x63182108)] [])
theorem t79477_ok : checkTreeNode 12 85 11 [1,2,0,0,4,0,8,9,7,6,5] [10] [] t79477 = true := by
  decide +kernel
def t79476 : CertTree := (.conflictDup 5 7 8 11)
theorem t79476_ok : checkTreeNode 12 85 11 [1,2,0,0,4,8,10,9,7,6,5] [] [] t79476 = true := by
  decide +kernel
def t79475 : CertTree := (.conflictDup 3 6 7 10)
theorem t79475_ok : checkTreeNode 12 85 11 [1,2,0,10,4,8,0,9,7,6,5] [] [] t79475 = true := by
  decide +kernel
def t79474 : CertTree := (.conflictDup 0 3 8 10)
theorem t79474_ok : checkTreeNode 12 85 11 [1,2,10,0,4,8,0,9,7,6,5] [] [] t79474 = true := by
  decide +kernel
def t79473 : CertTree := (.dual 48 [(2,p 0x1724e610728f34518828c2),(1,p 0x1320e60e728d2c418820c2),(2,p 0x1120e60e728d24418820c2),(3,p 0x88e730b1c318818c2),(1,p 0x739c2108)] [])
theorem t79473_ok : checkTreeNode 12 85 11 [1,2,0,0,4,8,0,9,7,6,5] [10] [] t79473 = true := by
  decide +kernel
def t79472 : CertTree := (.conflictDup 5 7 7 9)
theorem t79472_ok : checkTreeNode 12 85 11 [1,2,0,0,4,8,9,10,7,6,5] [] [] t79472 = true := by
  decide +kernel
def t79471 : CertTree := (.advance 9 11 t117809)
theorem t79471_ok : checkTreeNode 12 85 11 [1,2,0,10,4,8,9,0,7,6,5] [] [] t79471 = true := by
  dsimp only [t79471, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t117809_ok]
  decide +kernel
def t79470 : CertTree := (.conflictDup 0 3 8 10)
theorem t79470_ok : checkTreeNode 12 85 11 [1,2,10,0,4,8,9,0,7,6,5] [] [] t79470 = true := by
  decide +kernel
def t79469 : CertTree := (.dual 48 [(2,p 0x2e5a0e250610828f34518828c2),(1,p 0x17250710830d2c418820c2),(2,p 0x17210710830d24418820c2),(3,p 0x890838b1c318818c2),(1,p 0x84202108)] [])
theorem t79469_ok : checkTreeNode 12 85 11 [1,2,0,0,4,8,9,0,7,6,5] [10] [] t79469 = true := by
  decide +kernel
def t79468 : CertTree := (.advance 9 11 t117808)
theorem t79468_ok : checkTreeNode 12 85 11 [1,2,0,8,4,0,10,9,7,6,5] [] [] t79468 = true := by
  dsimp only [t79468, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t117808_ok]
  decide +kernel
def t79467 : CertTree := (.conflictDup 3 6 7 10)
theorem t79467_ok : checkTreeNode 12 85 11 [1,2,0,8,4,10,0,9,7,6,5] [] [] t79467 = true := by
  decide +kernel
def t79466 : CertTree := (.conflictDup 2 4 8 11)
theorem t79466_ok : checkTreeNode 12 85 11 [1,2,10,8,4,0,0,9,7,6,5] [] [] t79466 = true := by
  decide +kernel
def t79465 : CertTree := (.dual 48 [(2,p 0x174c8314398834518828c2),(1,p 0x1344731431882c418820c2),(2,p 0x11447314318824418820c2),(3,p 0x89e318a1c318818c2),(1,p 0x1e318c)] [])
theorem t79465_ok : checkTreeNode 12 85 11 [1,2,0,8,4,0,0,9,7,6,5] [10] [] t79465 = true := by
  decide +kernel
def t79464 : CertTree := (.advance 9 11 t117807)
theorem t79464_ok : checkTreeNode 12 85 11 [1,2,0,8,4,0,9,10,7,6,5] [] [] t79464 = true := by
  dsimp only [t79464, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t117807_ok]
  decide +kernel
def t79463 : CertTree := (.advance 9 11 t117806)
theorem t79463_ok : checkTreeNode 12 85 11 [1,2,0,8,4,10,9,0,7,6,5] [] [] t79463 = true := by
  dsimp only [t79463, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t117806_ok]
  decide +kernel
def t79462 : CertTree := (.conflictDup 2 4 8 11)
theorem t79462_ok : checkTreeNode 12 85 11 [1,2,10,8,4,0,9,0,7,6,5] [] [] t79462 = true := by
  decide +kernel
def t79461 : CertTree := (.dual 48 [(2,p 0x2e5a0e4c8314398834518828c2),(1,p 0x2e4a0e44731431882c418820c2),(2,p 0x2e420e447314318824418820c2),(3,p 0x1121071e318a1c318818c2),(1,p 0x8420318c)] [])
theorem t79461_ok : checkTreeNode 12 85 11 [1,2,0,8,4,0,9,0,7,6,5] [10] [] t79461 = true := by
  decide +kernel
def t79460 : CertTree := (.conflictDup 5 7 8 11)
theorem t79460_ok : checkTreeNode 12 85 11 [1,2,0,0,4,10,9,7,8,6,5] [] [] t79460 = true := by
  decide +kernel
def t79459 : CertTree := (.conflictDup 3 5 8 10)
theorem t79459_ok : checkTreeNode 12 85 11 [1,2,0,10,4,0,9,7,8,6,5] [] [] t79459 = true := by
  decide +kernel
def t79458 : CertTree := (.dual 16 [(1,p 0x3c731458a41852082902),(4,p 0x3c63142908)] [])
theorem t79458_ok : checkTreeNode 12 85 11 [1,2,10,0,4,0,9,7,8,6,5] [] [] t79458 = true := by
  decide +kernel
def t79457 : CertTree := (.dual 48 [(2,p 0x990628f34518828c2),(1,p 0x88e628d2c418820c2),(2,p 0x88e628d24418820c2),(3,p 0x78c628b1c318818c2),(1,p 0x63182108)] [])
theorem t79457_ok : checkTreeNode 12 85 11 [1,2,0,0,4,0,9,7,8,6,5] [10] [] t79457 = true := by
  decide +kernel
def t79456 : CertTree := (.conflictDup 5 7 8 11)
theorem t79456_ok : checkTreeNode 12 85 11 [1,2,0,0,4,9,10,7,8,6,5] [] [] t79456 = true := by
  decide +kernel
def t79455 : CertTree := (.conflictDup 3 5 8 10)
theorem t79455_ok : checkTreeNode 12 85 11 [1,2,0,10,4,9,0,7,8,6,5] [] [] t79455 = true := by
  decide +kernel
def t79454 : CertTree := (.conflictDup 0 3 4 6)
theorem t79454_ok : checkTreeNode 12 85 11 [1,2,10,0,4,9,0,7,8,6,5] [] [] t79454 = true := by
  decide +kernel
def t79453 : CertTree := (.dual 48 [(2,p 0x1724e610728f34518828c2),(1,p 0x1320e60e728d2c418820c2),(2,p 0x1120e60e728d24418820c2),(3,p 0x88e730b1c318818c2),(1,p 0x739c2108)] [])
theorem t79453_ok : checkTreeNode 12 85 11 [1,2,0,0,4,9,0,7,8,6,5] [10] [] t79453 = true := by
  decide +kernel
def t79452 : CertTree := (.dual 9 [(1,p 0x4c831439882c518828c2)] [])
theorem t79452_ok : checkTreeNode 12 85 11 [1,2,0,9,4,0,10,7,8,6,5] [] [] t79452 = true := by
  decide +kernel
def t79451 : CertTree := (.conflictDup 4 6 8 10)
theorem t79451_ok : checkTreeNode 12 85 11 [1,2,0,9,4,10,0,7,8,6,5] [] [] t79451 = true := by
  decide +kernel
def t79450 : CertTree := (.conflictDup 2 4 8 11)
theorem t79450_ok : checkTreeNode 12 85 11 [1,2,10,9,4,0,0,7,8,6,5] [] [] t79450 = true := by
  decide +kernel
def t79449 : CertTree := (.dual 48 [(2,p 0x174c8314398834518828c2),(1,p 0x1344731431882c418820c2),(2,p 0x11447314318824418820c2),(3,p 0x89e318a1c318818c2),(1,p 0x1e318c)] [])
theorem t79449_ok : checkTreeNode 12 85 11 [1,2,0,9,4,0,0,7,8,6,5] [10] [] t79449 = true := by
  decide +kernel
def t79448 : CertTree := (.conflictDup 4 7 8 11)
theorem t79448_ok : checkTreeNode 12 85 11 [1,2,0,0,4,9,8,7,10,6,5] [] [] t79448 = true := by
  decide +kernel
def t79447 : CertTree := (.dual 12 [(1,p 0x172d2816938a4984a4a34618830c2)] [])
theorem t79447_ok : checkTreeNode 12 85 11 [1,2,0,10,4,9,8,7,0,6,5] [] [] t79447 = true := by
  decide +kernel
def t79446 : CertTree := (.conflictDup 0 3 4 6)
theorem t79446_ok : checkTreeNode 12 85 11 [1,2,10,0,4,9,8,7,0,6,5] [] [] t79446 = true := by
  decide +kernel
def t79445 : CertTree := (.dual 48 [(2,p 0x2e5a502d2712930f34518828c2),(1,p 0x172d2812938d2c418820c2),(2,p 0xb96940d24418820c2),(3,p 0x16948b1c318818c2),(1,p 0x2108)] [])
theorem t79445_ok : checkTreeNode 12 85 11 [1,2,0,0,4,9,8,7,0,6,5] [10] [] t79445 = true := by
  decide +kernel
def t79444 : CertTree := (.conflictDup 4 7 7 10)
theorem t79444_ok : checkTreeNode 12 85 11 [1,2,0,0,4,8,10,7,9,6,5] [] [] t79444 = true := by
  decide +kernel
def t79443 : CertTree := (.conflictDup 3 6 7 10)
theorem t79443_ok : checkTreeNode 12 85 11 [1,2,0,10,4,8,0,7,9,6,5] [] [] t79443 = true := by
  decide +kernel
def t79442 : CertTree := (.conflictDup 1 3 4 6)
theorem t79442_ok : checkTreeNode 12 85 11 [1,2,10,0,4,8,0,7,9,6,5] [] [] t79442 = true := by
  decide +kernel
def t79441 : CertTree := (.dual 48 [(2,p 0x1724e610728f34518828c2),(1,p 0x1320e60e728d2c418820c2),(2,p 0x1120e60e728d24418820c2),(3,p 0x88e730b1c318818c2),(1,p 0x739c2108)] [])
theorem t79441_ok : checkTreeNode 12 85 11 [1,2,0,0,4,8,0,7,9,6,5] [10] [] t79441 = true := by
  decide +kernel
def t79440 : CertTree := (.conflictDup 4 7 8 11)
theorem t79440_ok : checkTreeNode 12 85 11 [1,2,0,0,4,8,9,7,10,6,5] [] [] t79440 = true := by
  decide +kernel
def t79439 : CertTree := (.dual 12 [(1,p 0x172d2816938a4984a4a34618830c2)] [])
theorem t79439_ok : checkTreeNode 12 85 11 [1,2,0,10,4,8,9,7,0,6,5] [] [] t79439 = true := by
  decide +kernel
def t79438 : CertTree := (.conflictDup 1 3 4 6)
theorem t79438_ok : checkTreeNode 12 85 11 [1,2,10,0,4,8,9,7,0,6,5] [] [] t79438 = true := by
  decide +kernel
def t79437 : CertTree := (.dual 48 [(2,p 0x2e5a502d2712930f34518828c2),(1,p 0x172d2812938d2c418820c2),(2,p 0xb96940d24418820c2),(3,p 0x16948b1c318818c2),(1,p 0x2108)] [])
theorem t79437_ok : checkTreeNode 12 85 11 [1,2,0,0,4,8,9,7,0,6,5] [10] [] t79437 = true := by
  decide +kernel
def t79436 : CertTree := (.conflictDup 3 6 8 11)
theorem t79436_ok : checkTreeNode 12 85 11 [1,2,0,9,4,8,0,7,10,6,5] [] [] t79436 = true := by
  decide +kernel
def t79435 : CertTree := (.dual 12 [(1,p 0x172d2816938a4984a4a34618830c2)] [])
theorem t79435_ok : checkTreeNode 12 85 11 [1,2,0,9,4,8,10,7,0,6,5] [] [] t79435 = true := by
  decide +kernel
def t79434 : CertTree := (.conflictDup 1 3 4 6)
theorem t79434_ok : checkTreeNode 12 85 11 [1,2,10,9,4,8,0,7,0,6,5] [] [] t79434 = true := by
  decide +kernel
def t79433 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c834518828c2),(1,p 0x2e5a504c839839ca2c418820c2),(2,p 0x2e5a5044839839ca24418820c2),(3,p 0x2d292239cc1c318818c2),(1,p 0x39ce)] [])
theorem t79433_ok : checkTreeNode 12 85 11 [1,2,0,9,4,8,0,7,0,6,5] [10] [] t79433 = true := by
  decide +kernel
def t79432 : CertTree := (.dual 9 [(1,p 0x4c831439882c518828c2)] [])
theorem t79432_ok : checkTreeNode 12 85 11 [1,2,0,8,4,0,10,7,9,6,5] [] [] t79432 = true := by
  decide +kernel
def t79431 : CertTree := (.conflictDup 3 6 7 10)
theorem t79431_ok : checkTreeNode 12 85 11 [1,2,0,8,4,10,0,7,9,6,5] [] [] t79431 = true := by
  decide +kernel
def t79430 : CertTree := (.conflictDup 1 4 8 11)
theorem t79430_ok : checkTreeNode 12 85 11 [1,2,10,8,4,0,0,7,9,6,5] [] [] t79430 = true := by
  decide +kernel
def t79429 : CertTree := (.dual 48 [(2,p 0x174c8314398834518828c2),(1,p 0x1344731431882c418820c2),(2,p 0x11447314318824418820c2),(3,p 0x89e318a1c318818c2),(1,p 0x1e318c)] [])
theorem t79429_ok : checkTreeNode 12 85 11 [1,2,0,8,4,0,0,7,9,6,5] [10] [] t79429 = true := by
  decide +kernel
def t79428 : CertTree := (.conflictDup 3 6 8 11)
theorem t79428_ok : checkTreeNode 12 85 11 [1,2,0,8,4,9,0,7,10,6,5] [] [] t79428 = true := by
  decide +kernel
def t79427 : CertTree := (.dual 12 [(1,p 0x172d2816938a4984a4a34618830c2)] [])
theorem t79427_ok : checkTreeNode 12 85 11 [1,2,0,8,4,9,10,7,0,6,5] [] [] t79427 = true := by
  decide +kernel
def t79426 : CertTree := (.conflictDup 0 3 4 6)
theorem t79426_ok : checkTreeNode 12 85 11 [1,2,10,8,4,9,0,7,0,6,5] [] [] t79426 = true := by
  decide +kernel
def t79425 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c834518828c2),(1,p 0x2e5a504c839839ca2c418820c2),(2,p 0x2e5a5044839839ca24418820c2),(3,p 0x2d292239cc1c318818c2),(1,p 0x39ce)] [])
theorem t79425_ok : checkTreeNode 12 85 11 [1,2,0,8,4,9,0,7,0,6,5] [10] [] t79425 = true := by
  decide +kernel
def t79424 : CertTree := (.conflictDup 4 6 8 10)
theorem t79424_ok : checkTreeNode 12 85 11 [1,2,0,0,4,10,7,9,8,6,5] [] [] t79424 = true := by
  decide +kernel
def t79423 : CertTree := (.conflictDup 3 5 8 10)
theorem t79423_ok : checkTreeNode 12 85 11 [1,2,0,10,4,0,7,9,8,6,5] [] [] t79423 = true := by
  decide +kernel
def t79422 : CertTree := (.dual 16 [(1,p 0x3c731458a41852082902),(4,p 0x3c63142908)] [])
theorem t79422_ok : checkTreeNode 12 85 11 [1,2,10,0,4,0,7,9,8,6,5] [] [] t79422 = true := by
  decide +kernel
def t79421 : CertTree := (.dual 48 [(2,p 0x990628f34518828c2),(1,p 0x88e628d2c418820c2),(2,p 0x88e628d24418820c2),(3,p 0x78c628b1c318818c2),(1,p 0x63182108)] [])
theorem t79421_ok : checkTreeNode 12 85 11 [1,2,0,0,4,0,7,9,8,6,5] [10] [] t79421 = true := by
  decide +kernel
def t79420 : CertTree := (.dual 5 [(1,p 0xd1c318818c2),(1,p 0x58e18c4)] [])
theorem t79420_ok : checkTreeNode 12 85 11 [1,2,0,0,4,9,7,10,8,6,5] [] [] t79420 = true := by
  decide +kernel
def t79419 : CertTree := (.conflictDup 3 5 8 10)
theorem t79419_ok : checkTreeNode 12 85 11 [1,2,0,10,4,9,7,0,8,6,5] [] [] t79419 = true := by
  decide +kernel
def t79418 : CertTree := (.conflictDup 0 3 4 6)
theorem t79418_ok : checkTreeNode 12 85 11 [1,2,10,0,4,9,7,0,8,6,5] [] [] t79418 = true := by
  decide +kernel
def t79417 : CertTree := (.dual 48 [(2,p 0x2e5a0e250610828f34518828c2),(1,p 0x17250710830d2c418820c2),(2,p 0x17210710830d24418820c2),(3,p 0x890838b1c318818c2),(1,p 0x84202108)] [])
theorem t79417_ok : checkTreeNode 12 85 11 [1,2,0,0,4,9,7,0,8,6,5] [10] [] t79417 = true := by
  decide +kernel
def t79416 : CertTree := (.dual 9 [(1,p 0x4c831439882c518828c2)] [])
theorem t79416_ok : checkTreeNode 12 85 11 [1,2,0,9,4,0,7,10,8,6,5] [] [] t79416 = true := by
  decide +kernel
def t79415 : CertTree := (.conflictDup 4 6 8 10)
theorem t79415_ok : checkTreeNode 12 85 11 [1,2,0,9,4,10,7,0,8,6,5] [] [] t79415 = true := by
  decide +kernel
def t79414 : CertTree := (.conflictDup 2 4 8 11)
theorem t79414_ok : checkTreeNode 12 85 11 [1,2,10,9,4,0,7,0,8,6,5] [] [] t79414 = true := by
  decide +kernel
def t79413 : CertTree := (.dual 48 [(2,p 0x2e5a0e4c8314398834518828c2),(1,p 0x2e4a0e44731431882c418820c2),(2,p 0x2e420e447314318824418820c2),(3,p 0x1121071e318a1c318818c2),(1,p 0x8420318c)] [])
theorem t79413_ok : checkTreeNode 12 85 11 [1,2,0,9,4,0,7,0,8,6,5] [10] [] t79413 = true := by
  decide +kernel
def t79412 : CertTree := (.conflictDup 5 7 8 10)
theorem t79412_ok : checkTreeNode 12 85 11 [1,2,0,0,4,9,7,8,10,6,5] [] [] t79412 = true := by
  decide +kernel
def t79411 : CertTree := (.dual 12 [(1,p 0x172d2816938a4984a4a34618830c2)] [])
theorem t79411_ok : checkTreeNode 12 85 11 [1,2,0,10,4,9,7,8,0,6,5] [] [] t79411 = true := by
  decide +kernel
def t79410 : CertTree := (.conflictDup 0 3 4 6)
theorem t79410_ok : checkTreeNode 12 85 11 [1,2,10,0,4,9,7,8,0,6,5] [] [] t79410 = true := by
  decide +kernel
def t79409 : CertTree := (.dual 48 [(2,p 0x2e5a502d2712930f34518828c2),(1,p 0x172d2812938d2c418820c2),(2,p 0xb96940d24418820c2),(3,p 0x16948b1c318818c2),(1,p 0x2108)] [])
theorem t79409_ok : checkTreeNode 12 85 11 [1,2,0,0,4,9,7,8,0,6,5] [10] [] t79409 = true := by
  decide +kernel
def t79408 : CertTree := (.conflictDup 6 8 8 10)
theorem t79408_ok : checkTreeNode 12 85 11 [1,2,0,0,4,8,7,9,10,6,5] [] [] t79408 = true := by
  decide +kernel
def t79407 : CertTree := (.dual 12 [(1,p 0x172d2816938a4984a4a34618830c2)] [])
theorem t79407_ok : checkTreeNode 12 85 11 [1,2,0,10,4,8,7,9,0,6,5] [] [] t79407 = true := by
  decide +kernel
def t79406 : CertTree := (.conflictDup 1 3 4 6)
theorem t79406_ok : checkTreeNode 12 85 11 [1,2,10,0,4,8,7,9,0,6,5] [] [] t79406 = true := by
  decide +kernel
def t79405 : CertTree := (.dual 48 [(2,p 0x2e5a502d2712930f34518828c2),(1,p 0x172d2812938d2c418820c2),(2,p 0xb96940d24418820c2),(3,p 0x16948b1c318818c2),(1,p 0x2108)] [])
theorem t79405_ok : checkTreeNode 12 85 11 [1,2,0,0,4,8,7,9,0,6,5] [10] [] t79405 = true := by
  decide +kernel
def t79404 : CertTree := (.conflictDup 3 6 8 11)
theorem t79404_ok : checkTreeNode 12 85 11 [1,2,0,9,4,8,7,0,10,6,5] [] [] t79404 = true := by
  decide +kernel
def t79403 : CertTree := (.dual 12 [(1,p 0x172d2816938a4984a4a34618830c2)] [])
theorem t79403_ok : checkTreeNode 12 85 11 [1,2,0,9,4,8,7,10,0,6,5] [] [] t79403 = true := by
  decide +kernel
def t79402 : CertTree := (.conflictDup 2 4 4 7)
theorem t79402_ok : checkTreeNode 12 85 11 [1,2,10,9,4,8,7,0,0,6,5] [] [] t79402 = true := by
  decide +kernel
def t79401 : CertTree := (.dual 48 [(2,p 0x2eb968389418420a34518828c2),(1,p 0x175c941c420c2c418820c2),(2,p 0x175c841c420c24418820c2),(3,p 0xba2420e1c318818c2),(1,p 0x4210)] [])
theorem t79401_ok : checkTreeNode 12 85 11 [1,2,0,9,4,8,7,0,0,6,5] [10] [] t79401 = true := by
  decide +kernel
def t79400 : CertTree := (.dual 9 [(1,p 0x4c831439882c518828c2)] [])
theorem t79400_ok : checkTreeNode 12 85 11 [1,2,0,8,4,0,7,10,9,6,5] [] [] t79400 = true := by
  decide +kernel
def t79399 : CertTree := (.advance 9 11 t117805)
theorem t79399_ok : checkTreeNode 12 85 11 [1,2,0,8,4,10,7,0,9,6,5] [] [] t79399 = true := by
  dsimp only [t79399, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t117805_ok]
  decide +kernel
def t79398 : CertTree := (.conflictDup 1 4 8 11)
theorem t79398_ok : checkTreeNode 12 85 11 [1,2,10,8,4,0,7,0,9,6,5] [] [] t79398 = true := by
  decide +kernel
def t79397 : CertTree := (.dual 48 [(2,p 0x2e5a0e4c8314398834518828c2),(1,p 0x2e4a0e44731431882c418820c2),(2,p 0x2e420e447314318824418820c2),(3,p 0x1121071e318a1c318818c2),(1,p 0x8420318c)] [])
theorem t79397_ok : checkTreeNode 12 85 11 [1,2,0,8,4,0,7,0,9,6,5] [10] [] t79397 = true := by
  decide +kernel
def t79396 : CertTree := (.conflictDup 3 6 8 11)
theorem t79396_ok : checkTreeNode 12 85 11 [1,2,0,8,4,9,7,0,10,6,5] [] [] t79396 = true := by
  decide +kernel
def t79395 : CertTree := (.dual 12 [(1,p 0x172d2816938a4984a4a34618830c2)] [])
theorem t79395_ok : checkTreeNode 12 85 11 [1,2,0,8,4,9,7,10,0,6,5] [] [] t79395 = true := by
  decide +kernel
def t79394 : CertTree := (.conflictDup 1 4 4 7)
theorem t79394_ok : checkTreeNode 12 85 11 [1,2,10,8,4,9,7,0,0,6,5] [] [] t79394 = true := by
  decide +kernel
def t79393 : CertTree := (.dual 48 [(2,p 0x2eb968389418420a34518828c2),(1,p 0x175c941c420c2c418820c2),(2,p 0x175c841c420c24418820c2),(3,p 0xba2420e1c318818c2),(1,p 0x4210)] [])
theorem t79393_ok : checkTreeNode 12 85 11 [1,2,0,8,4,9,7,0,0,6,5] [10] [] t79393 = true := by
  decide +kernel
def t43639 : CertTree := (.advance 4 6 t79521)
theorem t43639_ok : checkTreeNode 12 85 10 [1,2,0,0,6,4,0,8,9,5,7] [] [] t43639 = true := by
  dsimp only [t43639, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t79521_ok]
  decide +kernel
def t43638 : CertTree := (.dual 10006 [(556,p 0x5cb4a05a4e292612929134618830c2),(1111,p 0xa92940b1c318818c2)] [])
theorem t43638_ok : checkTreeNode 12 85 10 [1,2,0,0,6,4,9,8,0,5,7] [] [] t43638 = true := by
  decide +kernel
def t43637 : CertTree := (.dual 10000 [(556,p 0x5cb4a0b94730939441c834618830c2),(277,p 0x5cb4a0990730839439c834618830c2),(1389,p 0x4a52)] [])
theorem t43637_ok : checkTreeNode 12 85 10 [1,2,0,9,6,4,0,8,0,5,7] [] [] t43637 = true := by
  decide +kernel
def t43636 : CertTree := (.conflictDup 0 3 9 11)
theorem t43636_ok : checkTreeNode 12 85 10 [1,2,9,0,6,4,0,8,0,5,7] [] [] t43636 = true := by
  decide +kernel
def t43635 : CertTree := (.dual 48 [(2,p 0xb96941724e610728f34518828c2),(1,p 0xb96941320e60e728d2c418820c2),(2,p 0xb96941120e60e728d24418820c2),(3,p 0xb4a488e730b1c318818c2),(1,p 0x739c2108)] [])
theorem t43635_ok : checkTreeNode 12 85 10 [1,2,0,0,6,4,0,8,0,5,7] [9] [] t43635 = true := by
  decide +kernel
def t43634 : CertTree := (.dual 42 [(2,p 0x1728e622414834618830c2),(2,p 0x1320e61e314824418820c2),(1,p 0x1120e61a314824418820c2)] [])
theorem t43634_ok : checkTreeNode 12 85 10 [1,2,0,6,0,4,0,9,8,5,7] [] [] t43634 = true := by
  decide +kernel
def t43633 : CertTree := (.conflictDup 5 7 8 10)
theorem t43633_ok : checkTreeNode 12 85 10 [1,2,0,6,0,4,9,0,8,5,7] [] [] t43633 = true := by
  decide +kernel
def t43632 : CertTree := (.conflictDup 4 6 8 10)
theorem t43632_ok : checkTreeNode 12 85 10 [1,2,0,6,9,4,0,0,8,5,7] [] [] t43632 = true := by
  decide +kernel
def t43631 : CertTree := (.conflictDup 0 3 9 11)
theorem t43631_ok : checkTreeNode 12 85 10 [1,2,9,6,0,4,0,0,8,5,7] [] [] t43631 = true := by
  decide +kernel
def t43630 : CertTree := (.dual 48 [(2,p 0x5d724e622394834518828c2),(1,p 0x5d320e61e31482c418820c2),(2,p 0x5d120e61e314824418820c2),(3,p 0x4511ce61a29481c318818c2),(1,p 0x44739c294a)] [])
theorem t43630_ok : checkTreeNode 12 85 10 [1,2,0,6,0,4,0,0,8,5,7] [9] [] t43630 = true := by
  decide +kernel
def t43585 : CertTree := (.branch false t79481 [(2,t79482),(3,t79483),(5,t79484)])
theorem t43585_ok : checkTreeNode 12 85 10 [1,2,0,0,4,0,9,8,7,6,5] [] [] t43585 = true := by
  dsimp only [t43585, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t79481_ok,t79482_ok,t79483_ok,t79484_ok]
  decide +kernel
def t43584 : CertTree := (.conflictDup 4 6 8 10)
theorem t43584_ok : checkTreeNode 12 85 10 [1,2,0,0,4,9,0,8,7,6,5] [] [] t43584 = true := by
  decide +kernel
def t43583 : CertTree := (.conflictDup 3 5 8 10)
theorem t43583_ok : checkTreeNode 12 85 10 [1,2,0,9,4,0,0,8,7,6,5] [] [] t43583 = true := by
  decide +kernel
def t43582 : CertTree := (.conflictDup 1 3 9 11)
theorem t43582_ok : checkTreeNode 12 85 10 [1,2,9,0,4,0,0,8,7,6,5] [] [] t43582 = true := by
  decide +kernel
def t43581 : CertTree := (.dual 48 [(2,p 0x2e990628f34518828c2),(1,p 0x2688e628d2c418820c2),(2,p 0x2288e628d24418820c2),(3,p 0x2278c628b1c318818c2),(1,p 0x3c63182108)] [])
theorem t43581_ok : checkTreeNode 12 85 10 [1,2,0,0,4,0,0,8,7,6,5] [9] [] t43581 = true := by
  decide +kernel
def t43580 : CertTree := (.branch false t79477 [(2,t79478),(3,t79479),(5,t79480)])
theorem t43580_ok : checkTreeNode 12 85 10 [1,2,0,0,4,0,8,9,7,6,5] [] [] t43580 = true := by
  dsimp only [t43580, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t79477_ok,t79478_ok,t79479_ok,t79480_ok]
  decide +kernel
def t43579 : CertTree := (.conflictDup 4 6 8 10)
theorem t43579_ok : checkTreeNode 12 85 10 [1,2,0,0,4,9,8,0,7,6,5] [] [] t43579 = true := by
  decide +kernel
def t43578 : CertTree := (.conflictDup 3 5 8 10)
theorem t43578_ok : checkTreeNode 12 85 10 [1,2,0,9,4,0,8,0,7,6,5] [] [] t43578 = true := by
  decide +kernel
def t43577 : CertTree := (.conflictDup 1 3 9 11)
theorem t43577_ok : checkTreeNode 12 85 10 [1,2,9,0,4,0,8,0,7,6,5] [] [] t43577 = true := by
  decide +kernel
def t43576 : CertTree := (.dual 48 [(2,p 0x5cb41c990628f34518828c2),(1,p 0x5c941c88e628d2c418820c2),(2,p 0x5c841c88e628d24418820c2),(3,p 0x44841c78c628b1c318818c2),(1,p 0x1084063182108)] [])
theorem t43576_ok : checkTreeNode 12 85 10 [1,2,0,0,4,0,8,0,7,6,5] [9] [] t43576 = true := by
  decide +kernel
def t43575 : CertTree := (.branch false t79473 [(2,t79474),(3,t79475),(6,t79476)])
theorem t43575_ok : checkTreeNode 12 85 10 [1,2,0,0,4,8,0,9,7,6,5] [] [] t43575 = true := by
  dsimp only [t43575, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t79473_ok,t79474_ok,t79475_ok,t79476_ok]
  decide +kernel
def t43574 : CertTree := (.branch false t79469 [(2,t79470),(3,t79471),(7,t79472)])
theorem t43574_ok : checkTreeNode 12 85 10 [1,2,0,0,4,8,9,0,7,6,5] [] [] t43574 = true := by
  dsimp only [t43574, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t79469_ok,t79470_ok,t79471_ok,t79472_ok]
  decide +kernel
def t43573 : CertTree := (.conflictDup 3 5 8 10)
theorem t43573_ok : checkTreeNode 12 85 10 [1,2,0,9,4,8,0,0,7,6,5] [] [] t43573 = true := by
  decide +kernel
def t43572 : CertTree := (.conflictDup 1 3 9 11)
theorem t43572_ok : checkTreeNode 12 85 10 [1,2,9,0,4,8,0,0,7,6,5] [] [] t43572 = true := by
  decide +kernel
def t43571 : CertTree := (.dual 48 [(2,p 0x5d724e610728f34518828c2),(1,p 0x5d320e60e728d2c418820c2),(2,p 0x5d120e60e728d24418820c2),(3,p 0x2288e730b1c318818c2),(1,p 0x44739c2108)] [])
theorem t43571_ok : checkTreeNode 12 85 10 [1,2,0,0,4,8,0,0,7,6,5] [9] [] t43571 = true := by
  decide +kernel
def t43570 : CertTree := (.branch false t79465 [(2,t79466),(5,t79467),(6,t79468)])
theorem t43570_ok : checkTreeNode 12 85 10 [1,2,0,8,4,0,0,9,7,6,5] [] [] t43570 = true := by
  dsimp only [t43570, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t79465_ok,t79466_ok,t79467_ok,t79468_ok]
  decide +kernel
def t43569 : CertTree := (.branch false t79461 [(2,t79462),(5,t79463),(7,t79464)])
theorem t43569_ok : checkTreeNode 12 85 10 [1,2,0,8,4,0,9,0,7,6,5] [] [] t43569 = true := by
  dsimp only [t43569, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t79461_ok,t79462_ok,t79463_ok,t79464_ok]
  decide +kernel
def t43568 : CertTree := (.conflictDup 4 6 8 10)
theorem t43568_ok : checkTreeNode 12 85 10 [1,2,0,8,4,9,0,0,7,6,5] [] [] t43568 = true := by
  decide +kernel
def t43567 : CertTree := (.conflictDup 1 3 9 11)
theorem t43567_ok : checkTreeNode 12 85 10 [1,2,9,8,4,0,0,0,7,6,5] [] [] t43567 = true := by
  decide +kernel
def t43566 : CertTree := (.dual 48 [(2,p 0x5d74c8314398834518828c2),(1,p 0x5d344731431882c418820c2),(2,p 0x5d1447314318824418820c2),(3,p 0x2289e318a1c318818c2),(1,p 0x89e318c)] [])
theorem t43566_ok : checkTreeNode 12 85 10 [1,2,0,8,4,0,0,0,7,6,5] [9] [] t43566 = true := by
  decide +kernel
def t43565 : CertTree := (.branch false t79457 [(2,t79458),(3,t79459),(5,t79460)])
theorem t43565_ok : checkTreeNode 12 85 10 [1,2,0,0,4,0,9,7,8,6,5] [] [] t43565 = true := by
  dsimp only [t43565, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t79457_ok,t79458_ok,t79459_ok,t79460_ok]
  decide +kernel
def t43564 : CertTree := (.branch false t79453 [(2,t79454),(3,t79455),(6,t79456)])
theorem t43564_ok : checkTreeNode 12 85 10 [1,2,0,0,4,9,0,7,8,6,5] [] [] t43564 = true := by
  dsimp only [t43564, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t79453_ok,t79454_ok,t79455_ok,t79456_ok]
  decide +kernel
def t43563 : CertTree := (.branch false t79449 [(2,t79450),(5,t79451),(6,t79452)])
theorem t43563_ok : checkTreeNode 12 85 10 [1,2,0,9,4,0,0,7,8,6,5] [] [] t43563 = true := by
  dsimp only [t43563, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t79449_ok,t79450_ok,t79451_ok,t79452_ok]
  decide +kernel
def t43562 : CertTree := (.conflictDup 1 3 9 11)
theorem t43562_ok : checkTreeNode 12 85 10 [1,2,9,0,4,0,0,7,8,6,5] [] [] t43562 = true := by
  decide +kernel
def t43561 : CertTree := (.dual 48 [(2,p 0x2e990628f34518828c2),(1,p 0x2688e628d2c418820c2),(2,p 0x2288e628d24418820c2),(3,p 0x2278c628b1c318818c2),(1,p 0x3c63182108)] [])
theorem t43561_ok : checkTreeNode 12 85 10 [1,2,0,0,4,0,0,7,8,6,5] [9] [] t43561 = true := by
  decide +kernel
def t43560 : CertTree := (.conflictDup 6 8 8 10)
theorem t43560_ok : checkTreeNode 12 85 10 [1,2,0,0,4,0,8,7,9,6,5] [] [] t43560 = true := by
  decide +kernel
def t43559 : CertTree := (.branch false t79445 [(2,t79446),(3,t79447),(8,t79448)])
theorem t43559_ok : checkTreeNode 12 85 10 [1,2,0,0,4,9,8,7,0,6,5] [] [] t43559 = true := by
  dsimp only [t43559, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t79445_ok,t79446_ok,t79447_ok,t79448_ok]
  decide +kernel
def t43558 : CertTree := (.dual 10000 [(556,p 0x5cb4a05a4e4c831441882c518828c2),(555,p 0x5cb4a0524e44831439882c518828c2)] [])
theorem t43558_ok : checkTreeNode 12 85 10 [1,2,0,9,4,0,8,7,0,6,5] [] [] t43558 = true := by
  decide +kernel
def t43557 : CertTree := (.conflictDup 1 3 9 11)
theorem t43557_ok : checkTreeNode 12 85 10 [1,2,9,0,4,0,8,7,0,6,5] [] [] t43557 = true := by
  decide +kernel
def t43556 : CertTree := (.dual 48 [(2,p 0xb96940b49c990628f34518828c2),(1,p 0xb96940949c88e628d2c418820c2),(2,p 0x5cb4a088e628d24418820c2),(3,p 0xb4a478c628b1c318818c2),(1,p 0x63182108)] [])
theorem t43556_ok : checkTreeNode 12 85 10 [1,2,0,0,4,0,8,7,0,6,5] [9] [] t43556 = true := by
  decide +kernel
def t43555 : CertTree := (.branch false t79441 [(2,t79442),(3,t79443),(6,t79444)])
theorem t43555_ok : checkTreeNode 12 85 10 [1,2,0,0,4,8,0,7,9,6,5] [] [] t43555 = true := by
  dsimp only [t43555, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t79441_ok,t79442_ok,t79443_ok,t79444_ok]
  decide +kernel
def t43554 : CertTree := (.branch false t79437 [(2,t79438),(3,t79439),(8,t79440)])
theorem t43554_ok : checkTreeNode 12 85 10 [1,2,0,0,4,8,9,7,0,6,5] [] [] t43554 = true := by
  dsimp only [t43554, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t79437_ok,t79438_ok,t79439_ok,t79440_ok]
  decide +kernel
def t43553 : CertTree := (.branch false t79433 [(2,t79434),(6,t79435),(8,t79436)])
theorem t43553_ok : checkTreeNode 12 85 10 [1,2,0,9,4,8,0,7,0,6,5] [] [] t43553 = true := by
  dsimp only [t43553, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t79433_ok,t79434_ok,t79435_ok,t79436_ok]
  decide +kernel
def t43552 : CertTree := (.conflictDup 1 3 9 11)
theorem t43552_ok : checkTreeNode 12 85 10 [1,2,9,0,4,8,0,7,0,6,5] [] [] t43552 = true := by
  decide +kernel
def t43551 : CertTree := (.dual 48 [(2,p 0xb96941724e610728f34518828c2),(1,p 0xb96941320e60e728d2c418820c2),(2,p 0xb96941120e60e728d24418820c2),(3,p 0xb4a488e730b1c318818c2),(1,p 0x739c2108)] [])
theorem t43551_ok : checkTreeNode 12 85 10 [1,2,0,0,4,8,0,7,0,6,5] [9] [] t43551 = true := by
  decide +kernel
def t43550 : CertTree := (.branch false t79429 [(2,t79430),(5,t79431),(6,t79432)])
theorem t43550_ok : checkTreeNode 12 85 10 [1,2,0,8,4,0,0,7,9,6,5] [] [] t43550 = true := by
  dsimp only [t43550, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t79429_ok,t79430_ok,t79431_ok,t79432_ok]
  decide +kernel
def t43549 : CertTree := (.dual 10000 [(556,p 0x5cb4a05a4e4c831441882c518828c2),(555,p 0x5cb4a0524e44831439882c518828c2)] [])
theorem t43549_ok : checkTreeNode 12 85 10 [1,2,0,8,4,0,9,7,0,6,5] [] [] t43549 = true := by
  decide +kernel
def t43548 : CertTree := (.branch false t79425 [(2,t79426),(6,t79427),(8,t79428)])
theorem t43548_ok : checkTreeNode 12 85 10 [1,2,0,8,4,9,0,7,0,6,5] [] [] t43548 = true := by
  dsimp only [t43548, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t79425_ok,t79426_ok,t79427_ok,t79428_ok]
  decide +kernel
def t43547 : CertTree := (.conflictDup 1 3 9 11)
theorem t43547_ok : checkTreeNode 12 85 10 [1,2,9,8,4,0,0,7,0,6,5] [] [] t43547 = true := by
  decide +kernel
def t43546 : CertTree := (.dual 48 [(2,p 0xb9694174c8314398834518828c2),(1,p 0xb96941344731431882c418820c2),(2,p 0xb969411447314318824418820c2),(3,p 0xb4a489e318a1c318818c2),(1,p 0x1e318c)] [])
theorem t43546_ok : checkTreeNode 12 85 10 [1,2,0,8,4,0,0,7,0,6,5] [9] [] t43546 = true := by
  decide +kernel
def t43545 : CertTree := (.branch false t79421 [(2,t79422),(3,t79423),(5,t79424)])
theorem t43545_ok : checkTreeNode 12 85 10 [1,2,0,0,4,0,7,9,8,6,5] [] [] t43545 = true := by
  dsimp only [t43545, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t79421_ok,t79422_ok,t79423_ok,t79424_ok]
  decide +kernel
def t43544 : CertTree := (.branch false t79417 [(2,t79418),(3,t79419),(7,t79420)])
theorem t43544_ok : checkTreeNode 12 85 10 [1,2,0,0,4,9,7,0,8,6,5] [] [] t43544 = true := by
  dsimp only [t43544, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t79417_ok,t79418_ok,t79419_ok,t79420_ok]
  decide +kernel
def t43543 : CertTree := (.branch false t79413 [(2,t79414),(5,t79415),(7,t79416)])
theorem t43543_ok : checkTreeNode 12 85 10 [1,2,0,9,4,0,7,0,8,6,5] [] [] t43543 = true := by
  dsimp only [t43543, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t79413_ok,t79414_ok,t79415_ok,t79416_ok]
  decide +kernel
def t43542 : CertTree := (.conflictDup 1 3 9 11)
theorem t43542_ok : checkTreeNode 12 85 10 [1,2,9,0,4,0,7,0,8,6,5] [] [] t43542 = true := by
  decide +kernel
def t43541 : CertTree := (.dual 48 [(2,p 0x5cb41c990628f34518828c2),(1,p 0x5c941c88e628d2c418820c2),(2,p 0x5c841c88e628d24418820c2),(3,p 0x44841c78c628b1c318818c2),(1,p 0x1084063182108)] [])
theorem t43541_ok : checkTreeNode 12 85 10 [1,2,0,0,4,0,7,0,8,6,5] [9] [] t43541 = true := by
  decide +kernel
def t43540 : CertTree := (.conflictDup 6 8 8 10)
theorem t43540_ok : checkTreeNode 12 85 10 [1,2,0,0,4,0,7,8,9,6,5] [] [] t43540 = true := by
  decide +kernel
def t43539 : CertTree := (.branch false t79409 [(2,t79410),(3,t79411),(8,t79412)])
theorem t43539_ok : checkTreeNode 12 85 10 [1,2,0,0,4,9,7,8,0,6,5] [] [] t43539 = true := by
  dsimp only [t43539, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t79409_ok,t79410_ok,t79411_ok,t79412_ok]
  decide +kernel
def t43538 : CertTree := (.dual 10000 [(556,p 0x5cb4a05a4e4c831441882c518828c2),(555,p 0x5cb4a0524e44831439882c518828c2)] [])
theorem t43538_ok : checkTreeNode 12 85 10 [1,2,0,9,4,0,7,8,0,6,5] [] [] t43538 = true := by
  decide +kernel
def t43537 : CertTree := (.conflictDup 1 3 9 11)
theorem t43537_ok : checkTreeNode 12 85 10 [1,2,9,0,4,0,7,8,0,6,5] [] [] t43537 = true := by
  decide +kernel
def t43536 : CertTree := (.dual 48 [(2,p 0xb96940b49c990628f34518828c2),(1,p 0xb96940949c88e628d2c418820c2),(2,p 0x5cb4a088e628d24418820c2),(3,p 0xb4a478c628b1c318818c2),(1,p 0x63182108)] [])
theorem t43536_ok : checkTreeNode 12 85 10 [1,2,0,0,4,0,7,8,0,6,5] [9] [] t43536 = true := by
  decide +kernel
def t43535 : CertTree := (.conflictDup 5 7 8 10)
theorem t43535_ok : checkTreeNode 12 85 10 [1,2,0,0,4,8,7,0,9,6,5] [] [] t43535 = true := by
  decide +kernel
def t43534 : CertTree := (.branch false t79405 [(2,t79406),(3,t79407),(8,t79408)])
theorem t43534_ok : checkTreeNode 12 85 10 [1,2,0,0,4,8,7,9,0,6,5] [] [] t43534 = true := by
  dsimp only [t43534, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t79405_ok,t79406_ok,t79407_ok,t79408_ok]
  decide +kernel
def t43533 : CertTree := (.branch false t79401 [(2,t79402),(7,t79403),(8,t79404)])
theorem t43533_ok : checkTreeNode 12 85 10 [1,2,0,9,4,8,7,0,0,6,5] [] [] t43533 = true := by
  dsimp only [t43533, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t79401_ok,t79402_ok,t79403_ok,t79404_ok]
  decide +kernel
def t43532 : CertTree := (.conflictDup 1 3 9 11)
theorem t43532_ok : checkTreeNode 12 85 10 [1,2,9,0,4,8,7,0,0,6,5] [] [] t43532 = true := by
  decide +kernel
def t43531 : CertTree := (.dual 48 [(2,p 0xbae5a0e250610828f34518828c2),(1,p 0x5d7250710830d2c418820c2),(2,p 0x5d7210710830d24418820c2),(3,p 0x2e890838b1c318818c2),(1,p 0x84202108)] [])
theorem t43531_ok : checkTreeNode 12 85 10 [1,2,0,0,4,8,7,0,0,6,5] [9] [] t43531 = true := by
  decide +kernel
def t43530 : CertTree := (.branch false t79397 [(2,t79398),(5,t79399),(7,t79400)])
theorem t43530_ok : checkTreeNode 12 85 10 [1,2,0,8,4,0,7,0,9,6,5] [] [] t43530 = true := by
  dsimp only [t43530, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t79397_ok,t79398_ok,t79399_ok,t79400_ok]
  decide +kernel
def t43529 : CertTree := (.dual 10000 [(556,p 0x5cb4a05a4e4c831441882c518828c2),(555,p 0x5cb4a0524e44831439882c518828c2)] [])
theorem t43529_ok : checkTreeNode 12 85 10 [1,2,0,8,4,0,7,9,0,6,5] [] [] t43529 = true := by
  decide +kernel
def t43528 : CertTree := (.branch false t79393 [(2,t79394),(7,t79395),(8,t79396)])
theorem t43528_ok : checkTreeNode 12 85 10 [1,2,0,8,4,9,7,0,0,6,5] [] [] t43528 = true := by
  dsimp only [t43528, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t79393_ok,t79394_ok,t79395_ok,t79396_ok]
  decide +kernel
def t43527 : CertTree := (.conflictDup 1 3 9 11)
theorem t43527_ok : checkTreeNode 12 85 10 [1,2,9,8,4,0,7,0,0,6,5] [] [] t43527 = true := by
  decide +kernel
def t43526 : CertTree := (.dual 48 [(2,p 0xbae5a0e4c8314398834518828c2),(1,p 0xbae4a0e44731431882c418820c2),(2,p 0xbae420e447314318824418820c2),(3,p 0x5d121071e318a1c318818c2),(1,p 0x8420318c)] [])
theorem t43526_ok : checkTreeNode 12 85 10 [1,2,0,8,4,0,7,0,0,6,5] [9] [] t43526 = true := by
  decide +kernel
def t22022 : CertTree := (.dual 10003 [(417,p 0x5d524e610728f34618830c2),(1250,p 0x5511ce60e728d1c318818c2),(416,p 0x2678e730b1c318818c2)] [])
theorem t22022_ok : checkTreeNode 12 85 9 [1,2,0,0,6,4,0,0,8,5,7] [] [] t22022 = true := by
  decide +kernel
def t22021 : CertTree := (.branch false t43635 [(2,t43636),(3,t43637),(6,t43638),(8,t43639)])
theorem t22021_ok : checkTreeNode 12 85 9 [1,2,0,0,6,4,0,8,0,5,7] [] [] t22021 = true := by
  dsimp only [t22021, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t43635_ok,t43636_ok,t43637_ok,t43638_ok,t43639_ok]
  decide +kernel
def t22020 : CertTree := (.conflictDup 5 7 9 11)
theorem t22020_ok : checkTreeNode 12 85 9 [1,2,0,0,6,4,8,0,0,5,7] [] [] t22020 = true := by
  decide +kernel
def t22019 : CertTree := (.dual 9997 [(833,p 0xbaeb92730839441c834618830c2),(1667,p 0x4a52)] [])
theorem t22019_ok : checkTreeNode 12 85 9 [1,2,0,8,6,4,0,0,0,5,7] [] [] t22019 = true := by
  decide +kernel
def t22018 : CertTree := (.conflictDup 1 3 4 6)
theorem t22018_ok : checkTreeNode 12 85 9 [1,2,8,0,6,4,0,0,0,5,7] [] [] t22018 = true := by
  decide +kernel
def t22017 : CertTree := (.dual 48 [(2,p 0x175d724e610728f34518828c2),(1,p 0x175d320e60e728d2c418820c2),(2,p 0x175d120e60e728d24418820c2),(3,p 0xba288e730b1c318818c2),(1,p 0x44739c2108)] [])
theorem t22017_ok : checkTreeNode 12 85 9 [1,2,0,0,6,4,0,0,0,5,7] [8] [] t22017 = true := by
  decide +kernel
def t22016 : CertTree := (.branch false t43630 [(2,t43631),(4,t43632),(6,t43633),(7,t43634)])
theorem t22016_ok : checkTreeNode 12 85 9 [1,2,0,6,0,4,0,0,8,5,7] [] [] t22016 = true := by
  dsimp only [t22016, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t43630_ok,t43631_ok,t43632_ok,t43633_ok,t43634_ok]
  decide +kernel
def t22015 : CertTree := (.dual 10003 [(417,p 0xb96941728e622414834618830c2),(416,p 0xb96941320e61e314824418820c2),(417,p 0xb96941120e61e314824418820c2)] [])
theorem t22015_ok : checkTreeNode 12 85 9 [1,2,0,6,0,4,0,8,0,5,7] [] [] t22015 = true := by
  decide +kernel
def t22014 : CertTree := (.conflictDup 5 7 9 11)
theorem t22014_ok : checkTreeNode 12 85 9 [1,2,0,6,0,4,8,0,0,5,7] [] [] t22014 = true := by
  decide +kernel
def t22013 : CertTree := (.conflictDup 4 6 9 11)
theorem t22013_ok : checkTreeNode 12 85 9 [1,2,0,6,8,4,0,0,0,5,7] [] [] t22013 = true := by
  decide +kernel
def t22012 : CertTree := (.dual 48 [(2,p 0xbaeb9273111ca40c51852882942),(1,p 0x2eba641cc3c62902946),(2,p 0x175d120e61e3148),(3,p 0x174511ce61a2948),(1,p 0x44739c294a)] [])
theorem t22012_ok : checkTreeNode 12 85 9 [1,2,8,6,0,4,0,0,0,5,7] [] [] t22012 = true := by
  decide +kernel
def t22011 : CertTree := (.dual 48 [(2,p 0x175d724e622394834518828c2),(1,p 0x175d320e61e31482c418820c2),(2,p 0x175d120e61e314824418820c2),(3,p 0x174511ce61a29481c318818c2),(1,p 0x44739c294a)] [])
theorem t22011_ok : checkTreeNode 12 85 9 [1,2,0,6,0,4,0,0,0,5,7] [8] [] t22011 = true := by
  decide +kernel
def t21950 : CertTree := (.branch false t43581 [(2,t43582),(3,t43583),(5,t43584),(6,t43585)])
theorem t21950_ok : checkTreeNode 12 85 9 [1,2,0,0,4,0,0,8,7,6,5] [] [] t21950 = true := by
  dsimp only [t21950, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t43581_ok,t43582_ok,t43583_ok,t43584_ok,t43585_ok]
  decide +kernel
def t21949 : CertTree := (.branch false t43576 [(2,t43577),(3,t43578),(5,t43579),(7,t43580)])
theorem t21949_ok : checkTreeNode 12 85 9 [1,2,0,0,4,0,8,0,7,6,5] [] [] t21949 = true := by
  dsimp only [t21949, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t43576_ok,t43577_ok,t43578_ok,t43579_ok,t43580_ok]
  decide +kernel
def t21948 : CertTree := (.branch false t43571 [(2,t43572),(3,t43573),(6,t43574),(7,t43575)])
theorem t21948_ok : checkTreeNode 12 85 9 [1,2,0,0,4,8,0,0,7,6,5] [] [] t21948 = true := by
  dsimp only [t21948, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t43571_ok,t43572_ok,t43573_ok,t43574_ok,t43575_ok]
  decide +kernel
def t21947 : CertTree := (.branch false t43566 [(2,t43567),(5,t43568),(6,t43569),(7,t43570)])
theorem t21947_ok : checkTreeNode 12 85 9 [1,2,0,8,4,0,0,0,7,6,5] [] [] t21947 = true := by
  dsimp only [t21947, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t43566_ok,t43567_ok,t43568_ok,t43569_ok,t43570_ok]
  decide +kernel
def t21946 : CertTree := (.conflictDup 0 3 9 11)
theorem t21946_ok : checkTreeNode 12 85 9 [1,2,8,0,4,0,0,0,7,6,5] [] [] t21946 = true := by
  decide +kernel
def t21945 : CertTree := (.dual 48 [(2,p 0xbae990628f34518828c2),(1,p 0xba688e628d2c418820c2),(2,p 0xba288e628d24418820c2),(3,p 0x8a278c628b1c318818c2),(1,p 0x113c63182108)] [])
theorem t21945_ok : checkTreeNode 12 85 9 [1,2,0,0,4,0,0,0,7,6,5] [8] [] t21945 = true := by
  decide +kernel
def t21944 : CertTree := (.branch false t43561 [(2,t43562),(3,t43563),(5,t43564),(6,t43565)])
theorem t21944_ok : checkTreeNode 12 85 9 [1,2,0,0,4,0,0,7,8,6,5] [] [] t21944 = true := by
  dsimp only [t21944, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t43561_ok,t43562_ok,t43563_ok,t43564_ok,t43565_ok]
  decide +kernel
def t21943 : CertTree := (.branch false t43556 [(2,t43557),(3,t43558),(5,t43559),(8,t43560)])
theorem t21943_ok : checkTreeNode 12 85 9 [1,2,0,0,4,0,8,7,0,6,5] [] [] t21943 = true := by
  dsimp only [t21943, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t43556_ok,t43557_ok,t43558_ok,t43559_ok,t43560_ok]
  decide +kernel
def t21942 : CertTree := (.branch false t43551 [(2,t43552),(3,t43553),(6,t43554),(8,t43555)])
theorem t21942_ok : checkTreeNode 12 85 9 [1,2,0,0,4,8,0,7,0,6,5] [] [] t21942 = true := by
  dsimp only [t21942, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t43551_ok,t43552_ok,t43553_ok,t43554_ok,t43555_ok]
  decide +kernel
def t21941 : CertTree := (.branch false t43546 [(2,t43547),(5,t43548),(6,t43549),(8,t43550)])
theorem t21941_ok : checkTreeNode 12 85 9 [1,2,0,8,4,0,0,7,0,6,5] [] [] t21941 = true := by
  dsimp only [t21941, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t43546_ok,t43547_ok,t43548_ok,t43549_ok,t43550_ok]
  decide +kernel
def t21940 : CertTree := (.conflictDup 0 3 9 11)
theorem t21940_ok : checkTreeNode 12 85 9 [1,2,8,0,4,0,0,7,0,6,5] [] [] t21940 = true := by
  decide +kernel
def t21939 : CertTree := (.dual 48 [(2,p 0x172d282e990628f34518828c2),(1,p 0x172d282688e628d2c418820c2),(2,p 0x172d282288e628d24418820c2),(3,p 0x2d292278c628b1c318818c2),(1,p 0x3c63182108)] [])
theorem t21939_ok : checkTreeNode 12 85 9 [1,2,0,0,4,0,0,7,0,6,5] [8] [] t21939 = true := by
  decide +kernel
def t21938 : CertTree := (.branch false t43541 [(2,t43542),(3,t43543),(5,t43544),(7,t43545)])
theorem t21938_ok : checkTreeNode 12 85 9 [1,2,0,0,4,0,7,0,8,6,5] [] [] t21938 = true := by
  dsimp only [t21938, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t43541_ok,t43542_ok,t43543_ok,t43544_ok,t43545_ok]
  decide +kernel
def t21937 : CertTree := (.branch false t43536 [(2,t43537),(3,t43538),(5,t43539),(8,t43540)])
theorem t21937_ok : checkTreeNode 12 85 9 [1,2,0,0,4,0,7,8,0,6,5] [] [] t21937 = true := by
  dsimp only [t21937, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t43536_ok,t43537_ok,t43538_ok,t43539_ok,t43540_ok]
  decide +kernel
def t21936 : CertTree := (.branch false t43531 [(2,t43532),(3,t43533),(7,t43534),(8,t43535)])
theorem t21936_ok : checkTreeNode 12 85 9 [1,2,0,0,4,8,7,0,0,6,5] [] [] t21936 = true := by
  dsimp only [t21936, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t43531_ok,t43532_ok,t43533_ok,t43534_ok,t43535_ok]
  decide +kernel
def t21935 : CertTree := (.branch false t43526 [(2,t43527),(5,t43528),(7,t43529),(8,t43530)])
theorem t21935_ok : checkTreeNode 12 85 9 [1,2,0,8,4,0,7,0,0,6,5] [] [] t21935 = true := by
  dsimp only [t21935, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t43526_ok,t43527_ok,t43528_ok,t43529_ok,t43530_ok]
  decide +kernel
def t21934 : CertTree := (.conflictDup 0 3 9 11)
theorem t21934_ok : checkTreeNode 12 85 9 [1,2,8,0,4,0,7,0,0,6,5] [] [] t21934 = true := by
  decide +kernel
def t21933 : CertTree := (.dual 48 [(2,p 0x175cb41c990628f34518828c2),(1,p 0x175c941c88e628d2c418820c2),(2,p 0x175c841c88e628d24418820c2),(3,p 0x1744841c78c628b1c318818c2),(1,p 0x1084063182108)] [])
theorem t21933_ok : checkTreeNode 12 85 9 [1,2,0,0,4,0,7,0,0,6,5] [8] [] t21933 = true := by
  decide +kernel
def t10657 : CertTree := (.branch false t22017 [(2,t22018),(3,t22019),(6,t22020),(7,t22021),(8,t22022)])
theorem t10657_ok : checkTreeNode 12 85 8 [1,2,0,0,6,4,0,0,0,5,7] [] [] t10657 = true := by
  dsimp only [t10657, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t22017_ok,t22018_ok,t22019_ok,t22020_ok,t22021_ok,t22022_ok]
  decide +kernel
def t10656 : CertTree := (.dual 10003 [(435,p 0x5cb5a85ad25d728e614729134618830c2),(145,p 0x5cb5a85ad25d524e610728f34618830c2),(1014,p 0x2e5ad42d692678e730b1c318818c2)] [])
theorem t10656_ok : checkTreeNode 12 85 8 [1,2,0,0,6,4,0,0,7,5,0] [] [] t10656 = true := by
  decide +kernel
def t10655 : CertTree := (.dual 9998 [(649,p 0x5cb5a8b96941728e614728f34618830c2),(130,p 0x5cb5a8b96941320e610728d34618830c2),(650,p 0x16b5894a418c6)] [])
theorem t10655_ok : checkTreeNode 12 85 8 [1,2,0,0,6,4,0,7,0,5,0] [] [] t10655 = true := by
  decide +kernel
def t10654 : CertTree := (.dual 9997 [(294,p 0x5cb5a8bae5a0e29061482913c618830c2),(294,p 0x5cb5a8bae520e250612828f34618830c2),(294,p 0x172d6a2e990838d1c318818c2),(294,p 0x5cb5a8b92840d1c318818c2),(883,p 0x2e5ad44c842018c6),(882,p 0x5ad6)] [])
theorem t10654_ok : checkTreeNode 12 85 8 [1,2,0,0,6,4,7,0,0,5,0] [] [] t10654 = true := by
  decide +kernel
def t10653 : CertTree := (.dual 10002 [(161,p 0x5cb5a8baeb92730839439c834618830c2),(645,p 0x5cb5a8baeb92730839439c834518828c2),(162,p 0x5cb5a8bae990730739439c834518828c2),(806,p 0xb5ac4a52)] [])
theorem t10653_ok : checkTreeNode 12 85 8 [1,2,0,7,6,4,0,0,0,5,0] [] [] t10653 = true := by
  decide +kernel
def t10652 : CertTree := (.conflictDup 0 3 4 6)
theorem t10652_ok : checkTreeNode 12 85 8 [1,2,7,0,6,4,0,0,0,5,0] [] [] t10652 = true := by
  decide +kernel
def t10651 : CertTree := (.dual 48 [(2,p 0xb96b5175d724e610728f34518828c2),(1,p 0xb96b5175d320e60e728d2c418820c2),(2,p 0xb96b5175d120e60e728d24418820c2),(3,p 0x5cb5a8ba288e730b1c318818c2),(1,p 0x2e5ad444739c2108),(15,p 0x5ad6)] [])
theorem t10651_ok : checkTreeNode 12 85 8 [1,2,0,0,6,4,0,0,0,5,0] [7] [] t10651 = true := by
  decide +kernel
def t10650 : CertTree := (.branch false t22011 [(2,t22012),(4,t22013),(6,t22014),(7,t22015),(8,t22016)])
theorem t10650_ok : checkTreeNode 12 85 8 [1,2,0,6,0,4,0,0,0,5,7] [] [] t10650 = true := by
  dsimp only [t10650, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t22011_ok,t22012_ok,t22013_ok,t22014_ok,t22015_ok,t22016_ok]
  decide +kernel
def t10649 : CertTree := (.dual 9999 [(217,p 0x5cb5a85ad25d728e622394834618830c2),(218,p 0x5cb5a85ad25d524e622394834518828c2),(435,p 0x5cb5a85ad25d320e61e394824418820c2),(434,p 0x5cb5a85ad255120e61e314824418820c2)] [])
theorem t10649_ok : checkTreeNode 12 85 8 [1,2,0,6,0,4,0,0,7,5,0] [] [] t10649 = true := by
  decide +kernel
def t10648 : CertTree := (.dual 16 [(1,p 0x5cb5a8b96941724e622394834518828c2),(1,p 0x5cb5a8b96941120e61e314824418820c2)] [])
theorem t10648_ok : checkTreeNode 12 85 8 [1,2,0,6,0,4,0,7,0,5,0] [] [] t10648 = true := by
  decide +kernel
def t10647 : CertTree := (.dual 6 [(1,p 0x5cb5a8baa4a0e21061e394824418820c2)] [])
theorem t10647_ok : checkTreeNode 12 85 8 [1,2,0,6,0,4,7,0,0,5,0] [] [] t10647 = true := by
  decide +kernel
def t10646 : CertTree := (.dual 10002 [(161,p 0x5cb5a8baeb92730839439c834618830c2),(645,p 0x5cb5a8baeb92730839439c834518828c2),(162,p 0x5cb5a8bae990730739439c834518828c2),(806,p 0xb5ac4a52)] [])
theorem t10646_ok : checkTreeNode 12 85 8 [1,2,0,6,7,4,0,0,0,5,0] [] [] t10646 = true := by
  decide +kernel
def t10645 : CertTree := (.dual 48 [(2,p 0x5cb5a8baeb9273111ca40c51852882942),(1,p 0x172d6a2eba641cc3c62902946),(2,p 0xb96b5175d120e61e3148),(3,p 0xb96b5174511ce61a2948),(1,p 0x2e5ad444739c294a),(15,p 0x5ad6)] [])
theorem t10645_ok : checkTreeNode 12 85 8 [1,2,7,6,0,4,0,0,0,5,0] [] [] t10645 = true := by
  decide +kernel
def t10644 : CertTree := (.dual 48 [(2,p 0xb96b5175d724e622394834518828c2),(1,p 0xb96b5175d320e61e31482c418820c2),(2,p 0xb96b5175d120e61e314824418820c2),(3,p 0xb96b5174511ce61a29481c318818c2),(1,p 0x2e5ad444739c294a),(15,p 0x5ad6)] [])
theorem t10644_ok : checkTreeNode 12 85 8 [1,2,0,6,0,4,0,0,0,5,0] [7] [] t10644 = true := by
  decide +kernel
def t10601 : CertTree := (.branch false t21945 [(2,t21946),(3,t21947),(5,t21948),(6,t21949),(7,t21950)])
theorem t10601_ok : checkTreeNode 12 85 8 [1,2,0,0,4,0,0,0,7,6,5] [] [] t10601 = true := by
  dsimp only [t10601, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t21945_ok,t21946_ok,t21947_ok,t21948_ok,t21949_ok,t21950_ok]
  decide +kernel
def t10600 : CertTree := (.branch false t21939 [(2,t21940),(3,t21941),(5,t21942),(6,t21943),(8,t21944)])
theorem t10600_ok : checkTreeNode 12 85 8 [1,2,0,0,4,0,0,7,0,6,5] [] [] t10600 = true := by
  dsimp only [t10600, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t21939_ok,t21940_ok,t21941_ok,t21942_ok,t21943_ok,t21944_ok]
  decide +kernel
def t10599 : CertTree := (.branch false t21933 [(2,t21934),(3,t21935),(5,t21936),(7,t21937),(8,t21938)])
theorem t10599_ok : checkTreeNode 12 85 8 [1,2,0,0,4,0,7,0,0,6,5] [] [] t10599 = true := by
  dsimp only [t10599, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t21933_ok,t21934_ok,t21935_ok,t21936_ok,t21937_ok,t21938_ok]
  decide +kernel
def t10598 : CertTree := (.conflictDup 4 6 9 11)
theorem t10598_ok : checkTreeNode 12 85 8 [1,2,0,0,4,7,0,0,0,6,5] [] [] t10598 = true := by
  decide +kernel
def t10597 : CertTree := (.conflictDup 3 5 9 11)
theorem t10597_ok : checkTreeNode 12 85 8 [1,2,0,7,4,0,0,0,0,6,5] [] [] t10597 = true := by
  decide +kernel
def t10596 : CertTree := (.dual 10002 [(556,p 0x175d544831468a41852082902),(555,p 0x174d13c731468a41852082902),(3333,p 0x2689e318c)] [])
theorem t10596_ok : checkTreeNode 12 85 8 [1,2,7,0,4,0,0,0,0,6,5] [] [] t10596 = true := by
  decide +kernel
def t10595 : CertTree := (.dual 48 [(2,p 0x2ebae990628f34518828c2),(1,p 0x2eba688e628d2c418820c2),(2,p 0x2eba288e628d24418820c2),(3,p 0x2e8a278c628b1c318818c2),(1,p 0x113c63182108)] [])
theorem t10595_ok : checkTreeNode 12 85 8 [1,2,0,0,4,0,0,0,0,6,5] [7] [] t10595 = true := by
  decide +kernel
def t4367 : CertTree := (.branch false t10651 [(2,t10652),(3,t10653),(6,t10654),(7,t10655),(8,t10656),(10,t10657)])
theorem t4367_ok : checkTreeNode 12 85 7 [1,2,0,0,6,4,0,0,0,5,0] [] [] t4367 = true := by
  dsimp only [t4367, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t10651_ok,t10652_ok,t10653_ok,t10654_ok,t10655_ok,t10656_ok,t10657_ok]
  decide +kernel
def t4366 : CertTree := (.branch false t10644 [(2,t10645),(4,t10646),(6,t10647),(7,t10648),(8,t10649),(10,t10650)])
theorem t4366_ok : checkTreeNode 12 85 7 [1,2,0,6,0,4,0,0,0,5,0] [] [] t4366 = true := by
  dsimp only [t4366, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t10644_ok,t10645_ok,t10646_ok,t10647_ok,t10648_ok,t10649_ok,t10650_ok]
  decide +kernel
def t4365 : CertTree := (.dual 8 [(1,p 0xb96b5175d120e61e68841842082102),(1,p 0xb96b51544f1ce61a2108),(1,p 0xb96b5111ce7162108)] [])
theorem t4365_ok : checkTreeNode 12 85 7 [1,2,6,0,0,4,0,0,0,5,0] [] [] t4365 = true := by
  decide +kernel
def t4364 : CertTree := (.dual 48 [(2,p 0x172d6a2ebae49cc44f34518828c2),(1,p 0x172d6a2eba641cc3cd2c418820c2),(2,p 0x172d6a2eba241cc3cd24418820c2),(3,p 0x172d6a2e8a239cc34b1c318818c2),(1,p 0xb96b5111ce7162108),(15,p 0x5ad6)] [])
theorem t4364_ok : checkTreeNode 12 85 7 [1,2,0,0,0,4,0,0,0,5,0] [6] [] t4364 = true := by
  decide +kernel
def t4323 : CertTree := (.branch false t10595 [(2,t10596),(3,t10597),(5,t10598),(6,t10599),(7,t10600),(8,t10601)])
theorem t4323_ok : checkTreeNode 12 85 7 [1,2,0,0,4,0,0,0,0,6,5] [] [] t4323 = true := by
  dsimp only [t4323, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t10595_ok,t10596_ok,t10597_ok,t10598_ok,t10599_ok,t10600_ok,t10601_ok]
  decide +kernel
end Pure12L85
