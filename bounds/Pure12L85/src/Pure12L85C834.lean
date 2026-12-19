import Pure12L85C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000

namespace Pure12L85
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge
open LeapsInBounds.Golomb
def t209469 : CertTree := (.conflictDup 5 8 8 10)
theorem t209469_ok : checkTreeNode 12 85 16 [1,4,0,6,7,11,3,9,15,8,2] [] [] t209469 = true := by
  decide +kernel
def t209468 : CertTree := (.conflictDup 2 4 4 7)
theorem t209468_ok : checkTreeNode 12 85 16 [1,4,15,6,7,11,3,9,0,8,2] [] [] t209468 = true := by
  decide +kernel
def t209467 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t209467_ok : checkTreeNode 12 85 16 [1,4,0,6,7,11,3,9,0,8,2] [15] [] t209467 = true := by
  decide +kernel
def t209466 : CertTree := (.conflictDup 3 7 8 11)
theorem t209466_ok : checkTreeNode 12 85 16 [1,4,0,6,7,9,3,11,15,8,2] [] [] t209466 = true := by
  decide +kernel
def t209465 : CertTree := (.conflictDup 1 3 4 7)
theorem t209465_ok : checkTreeNode 12 85 16 [1,4,15,6,7,9,3,11,0,8,2] [] [] t209465 = true := by
  decide +kernel
def t209464 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t209464_ok : checkTreeNode 12 85 16 [1,4,0,6,7,9,3,11,0,8,2] [15] [] t209464 = true := by
  decide +kernel
def t205609 : CertTree := (.conflictDup 4 6 8 11)
theorem t205609_ok : checkTreeNode 12 85 15 [1,4,0,6,7,14,3,9,11,8,2] [] [] t205609 = true := by
  decide +kernel
def t205608 : CertTree := (.conflictDup 0 3 8 10)
theorem t205608_ok : checkTreeNode 12 85 15 [1,4,14,6,7,0,3,9,11,8,2] [] [] t205608 = true := by
  decide +kernel
def t205607 : CertTree := (.dual 48 [(2,p 0x4c8314398834518828c2),(1,p 0x44731431882c418820c2),(2,p 0x447314318824418820c2),(3,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t205607_ok : checkTreeNode 12 85 15 [1,4,0,6,7,0,3,9,11,8,2] [14] [] t205607 = true := by
  decide +kernel
def t205606 : CertTree := (.branch false t209467 [(2,t209468),(8,t209469)])
theorem t205606_ok : checkTreeNode 12 85 15 [1,4,0,6,7,11,3,9,0,8,2] [] [] t205606 = true := by
  dsimp only [t205606, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t209467_ok,t209468_ok,t209469_ok]
  decide +kernel
def t205605 : CertTree := (.branch false t209464 [(2,t209465),(8,t209466)])
theorem t205605_ok : checkTreeNode 12 85 15 [1,4,0,6,7,9,3,11,0,8,2] [] [] t205605 = true := by
  dsimp only [t205605, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t209464_ok,t209465_ok,t209466_ok]
  decide +kernel
def t205598 : CertTree := (.conflictDup 4 7 7 10)
theorem t205598_ok : checkTreeNode 12 85 15 [1,9,0,7,12,3,8,5,14,4,2] [] [] t205598 = true := by
  decide +kernel
def t205597 : CertTree := (.conflictDup 1 3 4 7)
theorem t205597_ok : checkTreeNode 12 85 15 [1,9,14,7,12,3,8,5,0,4,2] [] [] t205597 = true := by
  decide +kernel
def t205596 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t205596_ok : checkTreeNode 12 85 15 [1,9,0,7,12,3,8,5,0,4,2] [14] [] t205596 = true := by
  decide +kernel
def t205595 : CertTree := (.conflictDup 2 4 7 9)
theorem t205595_ok : checkTreeNode 12 85 15 [1,9,12,7,0,3,8,5,14,4,2] [] [] t205595 = true := by
  decide +kernel
def t205594 : CertTree := (.conflictDup 1 3 3 5)
theorem t205594_ok : checkTreeNode 12 85 15 [1,9,12,7,14,3,8,5,0,4,2] [] [] t205594 = true := by
  decide +kernel
def t205593 : CertTree := (.dual 48 [(2,p 0x2e5a502d271293111ca40c51852882942),(1,p 0x5cb4a04a4e3c62902946),(2,p 0x172d281e3148),(3,p 0x2d291a2948),(1,p 0x294a)] [])
theorem t205593_ok : checkTreeNode 12 85 15 [1,9,12,7,0,3,8,5,0,4,2] [14] [] t205593 = true := by
  decide +kernel
def t195451 : CertTree := (.conflictDup 3 5 8 11)
theorem t195451_ok : checkTreeNode 12 85 14 [1,4,0,6,13,7,3,12,8,9,2] [] [] t195451 = true := by
  decide +kernel
def t195450 : CertTree := (.conflictDup 2 4 8 11)
theorem t195450_ok : checkTreeNode 12 85 14 [1,4,13,6,0,7,3,12,8,9,2] [] [] t195450 = true := by
  decide +kernel
def t195449 : CertTree := (.dual 48 [(2,p 0x22394834518828c2),(1,p 0x1e31482c418820c2),(2,p 0x1e314824418820c2),(3,p 0x1a29481c318818c2),(1,p 0x294a)] [])
theorem t195449_ok : checkTreeNode 12 85 14 [1,4,0,6,0,7,3,12,8,9,2] [13] [] t195449 = true := by
  decide +kernel
def t195448 : CertTree := (.branch false t205607 [(2,t205608),(5,t205609)])
theorem t195448_ok : checkTreeNode 12 85 14 [1,4,0,6,7,0,3,9,11,8,2] [] [] t195448 = true := by
  dsimp only [t195448, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t205607_ok,t205608_ok,t205609_ok]
  decide +kernel
def t195447 : CertTree := (.advance 5 7 t205606)
theorem t195447_ok : checkTreeNode 12 85 14 [1,4,0,6,7,11,3,9,0,8,2] [] [] t195447 = true := by
  dsimp only [t195447, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t205606_ok]
  decide +kernel
def t195446 : CertTree := (.advance 6 8 t205605)
theorem t195446_ok : checkTreeNode 12 85 14 [1,4,0,6,7,9,3,11,0,8,2] [] [] t195446 = true := by
  dsimp only [t195446, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t205605_ok]
  decide +kernel
def t195433 : CertTree := (.conflictDup 6 8 8 10)
theorem t195433_ok : checkTreeNode 12 85 14 [1,8,0,11,7,3,12,5,13,4,2] [] [] t195433 = true := by
  decide +kernel
def t195432 : CertTree := (.conflictDup 0 3 4 7)
theorem t195432_ok : checkTreeNode 12 85 14 [1,8,13,11,7,3,12,5,0,4,2] [] [] t195432 = true := by
  decide +kernel
def t195431 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t195431_ok : checkTreeNode 12 85 14 [1,8,0,11,7,3,12,5,0,4,2] [13] [] t195431 = true := by
  decide +kernel
def t195430 : CertTree := (.conflictDup 6 8 8 11)
theorem t195430_ok : checkTreeNode 12 85 14 [1,8,11,0,7,3,13,5,12,4,2] [] [] t195430 = true := by
  decide +kernel
def t195429 : CertTree := (.conflictDup 3 6 7 11)
theorem t195429_ok : checkTreeNode 12 85 14 [1,8,11,13,7,3,0,5,12,4,2] [] [] t195429 = true := by
  decide +kernel
def t195428 : CertTree := (.dual 48 [(2,p 0xb92730839478c41852082902),(1,p 0x990730739468a41842082102),(2,p 0x890730739468841842082102),(3,p 0x4473982908),(1,p 0x739c2108)] [])
theorem t195428_ok : checkTreeNode 12 85 14 [1,8,11,0,7,3,0,5,12,4,2] [13] [] t195428 = true := by
  decide +kernel
def t195427 : CertTree := (.branch false t205596 [(2,t205597),(8,t205598)])
theorem t195427_ok : checkTreeNode 12 85 14 [1,9,0,7,12,3,8,5,0,4,2] [] [] t195427 = true := by
  dsimp only [t195427, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t205596_ok,t205597_ok,t205598_ok]
  decide +kernel
def t195426 : CertTree := (.branch false t205593 [(4,t205594),(8,t205595)])
theorem t195426_ok : checkTreeNode 12 85 14 [1,9,12,7,0,3,8,5,0,4,2] [] [] t195426 = true := by
  dsimp only [t195426, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t205593_ok,t205594_ok,t205595_ok]
  decide +kernel
def t195425 : CertTree := (.conflictDup 2 4 8 11)
theorem t195425_ok : checkTreeNode 12 85 14 [1,9,12,7,8,3,0,5,13,4,2] [] [] t195425 = true := by
  decide +kernel
def t195424 : CertTree := (.conflictDup 3 6 6 8)
theorem t195424_ok : checkTreeNode 12 85 14 [1,9,12,7,8,3,13,5,0,4,2] [] [] t195424 = true := by
  decide +kernel
def t195423 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c8),(1,p 0x2e5a504c839839ca),(2,p 0x2e5a5044839839ca),(3,p 0x2d292239cc),(1,p 0x39ce)] [])
theorem t195423_ok : checkTreeNode 12 85 14 [1,9,12,7,8,3,0,5,0,4,2] [13] [] t195423 = true := by
  decide +kernel
def t195422 : CertTree := (.conflictDup 0 3 8 11)
theorem t195422_ok : checkTreeNode 12 85 14 [1,10,8,7,0,3,9,5,13,4,2] [] [] t195422 = true := by
  decide +kernel
def t195421 : CertTree := (.conflictDup 1 4 4 7)
theorem t195421_ok : checkTreeNode 12 85 14 [1,10,8,7,13,3,9,5,0,4,2] [] [] t195421 = true := by
  decide +kernel
def t195420 : CertTree := (.dual 48 [(2,p 0x2e5a502d271293111ca40c51852882942),(1,p 0x5cb4a04a4e3c62902946),(2,p 0x172d281e3148),(3,p 0x2d291a2948),(1,p 0x294a)] [])
theorem t195420_ok : checkTreeNode 12 85 14 [1,10,8,7,0,3,9,5,0,4,2] [13] [] t195420 = true := by
  decide +kernel
def t174702 : CertTree := (.branch false t195449 [(2,t195450),(4,t195451)])
theorem t174702_ok : checkTreeNode 12 85 13 [1,4,0,6,0,7,3,12,8,9,2] [] [] t174702 = true := by
  dsimp only [t174702, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t195449_ok,t195450_ok,t195451_ok]
  decide +kernel
def t174701 : CertTree := (.conflictDup 4 6 8 11)
theorem t174701_ok : checkTreeNode 12 85 13 [1,4,0,6,12,7,3,0,8,9,2] [] [] t174701 = true := by
  decide +kernel
def t174700 : CertTree := (.conflictDup 0 3 8 10)
theorem t174700_ok : checkTreeNode 12 85 13 [1,4,12,6,0,7,3,0,8,9,2] [] [] t174700 = true := by
  decide +kernel
def t174699 : CertTree := (.dual 48 [(2,p 0x2e5a0e250622394834518828c2),(1,p 0x2e4a0e21061e31482c418820c2),(2,p 0x2e420e21061e314824418820c2),(3,p 0x1121071a29481c318818c2),(1,p 0x8420294a)] [])
theorem t174699_ok : checkTreeNode 12 85 13 [1,4,0,6,0,7,3,0,8,9,2] [12] [] t174699 = true := by
  decide +kernel
def t174698 : CertTree := (.conflictDup 3 6 8 10)
theorem t174698_ok : checkTreeNode 12 85 13 [1,4,0,6,8,7,3,0,12,9,2] [] [] t174698 = true := by
  decide +kernel
def t174697 : CertTree := (.conflictDup 4 6 6 8)
theorem t174697_ok : checkTreeNode 12 85 13 [1,4,0,6,8,7,3,12,0,9,2] [] [] t174697 = true := by
  decide +kernel
def t174696 : CertTree := (.conflictDup 2 4 4 7)
theorem t174696_ok : checkTreeNode 12 85 13 [1,4,12,6,8,7,3,0,0,9,2] [] [] t174696 = true := by
  decide +kernel
def t174695 : CertTree := (.dual 48 [(2,p 0x2eb968389418420a34518828c2),(1,p 0x175c941c420c2c418820c2),(2,p 0x175c841c420c24418820c2),(3,p 0xba2420e1c318818c2),(1,p 0x4210)] [])
theorem t174695_ok : checkTreeNode 12 85 13 [1,4,0,6,8,7,3,0,0,9,2] [12] [] t174695 = true := by
  decide +kernel
def t174694 : CertTree := (.conflictDup 4 6 8 11)
theorem t174694_ok : checkTreeNode 12 85 13 [1,4,0,6,7,12,3,11,9,8,2] [] [] t174694 = true := by
  decide +kernel
def t174693 : CertTree := (.conflictDup 0 3 8 10)
theorem t174693_ok : checkTreeNode 12 85 13 [1,4,12,6,7,0,3,11,9,8,2] [] [] t174693 = true := by
  decide +kernel
def t174692 : CertTree := (.dual 48 [(2,p 0x4c8314398834518828c2),(1,p 0x44731431882c418820c2),(2,p 0x447314318824418820c2),(3,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t174692_ok : checkTreeNode 12 85 13 [1,4,0,6,7,0,3,11,9,8,2] [12] [] t174692 = true := by
  decide +kernel
def t174691 : CertTree := (.conflictDup 4 7 7 9)
theorem t174691_ok : checkTreeNode 12 85 13 [1,4,0,6,7,11,3,12,9,8,2] [] [] t174691 = true := by
  decide +kernel
def t174690 : CertTree := (.conflictDup 0 3 8 10)
theorem t174690_ok : checkTreeNode 12 85 13 [1,4,12,6,7,11,3,0,9,8,2] [] [] t174690 = true := by
  decide +kernel
def t174689 : CertTree := (.dual 48 [(2,p 0xb968389418420a34518828c2),(1,p 0x5c941c420c2c418820c2),(2,p 0x5c841c420c24418820c2),(3,p 0x22420e1c318818c2),(1,p 0x4210)] [])
theorem t174689_ok : checkTreeNode 12 85 13 [1,4,0,6,7,11,3,0,9,8,2] [12] [] t174689 = true := by
  decide +kernel
def t174688 : CertTree := (.advance 3 5 t195448)
theorem t174688_ok : checkTreeNode 12 85 13 [1,4,0,6,7,0,3,9,11,8,2] [] [] t174688 = true := by
  dsimp only [t174688, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t195448_ok]
  decide +kernel
def t174687 : CertTree := (.advance 3 5 t195447)
theorem t174687_ok : checkTreeNode 12 85 13 [1,4,0,6,7,11,3,9,0,8,2] [] [] t174687 = true := by
  dsimp only [t174687, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t195447_ok]
  decide +kernel
def t174686 : CertTree := (.advance 3 5 t195446)
theorem t174686_ok : checkTreeNode 12 85 13 [1,4,0,6,7,9,3,11,0,8,2] [] [] t174686 = true := by
  dsimp only [t174686, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t195446_ok]
  decide +kernel
def t174674 : CertTree := (.conflictDup 6 8 8 11)
theorem t174674_ok : checkTreeNode 12 85 13 [1,8,0,0,7,3,12,5,11,4,2] [] [] t174674 = true := by
  decide +kernel
def t174673 : CertTree := (.conflictDup 3 6 7 11)
theorem t174673_ok : checkTreeNode 12 85 13 [1,8,0,12,7,3,0,5,11,4,2] [] [] t174673 = true := by
  decide +kernel
def t174672 : CertTree := (.conflictDup 1 3 7 10)
theorem t174672_ok : checkTreeNode 12 85 13 [1,8,12,0,7,3,0,5,11,4,2] [] [] t174672 = true := by
  decide +kernel
def t174671 : CertTree := (.dual 48 [(2,p 0x1724e610728f34518828c2),(1,p 0x1320e60e728d2c418820c2),(2,p 0x1120e60e728d24418820c2),(3,p 0x88e730b1c318818c2),(1,p 0x739c2108)] [])
theorem t174671_ok : checkTreeNode 12 85 13 [1,8,0,0,7,3,0,5,11,4,2] [12] [] t174671 = true := by
  decide +kernel
def t174670 : CertTree := (.conflictDup 6 8 8 10)
theorem t174670_ok : checkTreeNode 12 85 13 [1,8,0,0,7,3,11,5,12,4,2] [] [] t174670 = true := by
  decide +kernel
def t174669 : CertTree := (.conflictDup 3 5 5 8)
theorem t174669_ok : checkTreeNode 12 85 13 [1,8,0,12,7,3,11,5,0,4,2] [] [] t174669 = true := by
  decide +kernel
def t174668 : CertTree := (.conflictDup 0 3 4 7)
theorem t174668_ok : checkTreeNode 12 85 13 [1,8,12,0,7,3,11,5,0,4,2] [] [] t174668 = true := by
  decide +kernel
def t174667 : CertTree := (.dual 48 [(2,p 0x2e5a502d2712930f34518828c2),(1,p 0x172d2812938d2c418820c2),(2,p 0xb96940d24418820c2),(3,p 0x16948b1c318818c2),(1,p 0x2108)] [])
theorem t174667_ok : checkTreeNode 12 85 13 [1,8,0,0,7,3,11,5,0,4,2] [12] [] t174667 = true := by
  decide +kernel
def t174666 : CertTree := (.conflictDup 3 5 8 11)
theorem t174666_ok : checkTreeNode 12 85 13 [1,8,0,11,7,3,0,5,12,4,2] [] [] t174666 = true := by
  decide +kernel
def t174665 : CertTree := (.branch false t195431 [(2,t195432),(8,t195433)])
theorem t174665_ok : checkTreeNode 12 85 13 [1,8,0,11,7,3,12,5,0,4,2] [] [] t174665 = true := by
  dsimp only [t174665, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t195431_ok,t195432_ok,t195433_ok]
  decide +kernel
def t174664 : CertTree := (.conflictDup 0 3 3 6)
theorem t174664_ok : checkTreeNode 12 85 13 [1,8,12,11,7,3,0,5,0,4,2] [] [] t174664 = true := by
  decide +kernel
def t174663 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c834518828c2),(1,p 0x2e5a504c839839ca2c418820c2),(2,p 0x2e5a5044839839ca24418820c2),(3,p 0x2d292239cc1c318818c2),(1,p 0x39ce)] [])
theorem t174663_ok : checkTreeNode 12 85 13 [1,8,0,11,7,3,0,5,0,4,2] [12] [] t174663 = true := by
  decide +kernel
def t174662 : CertTree := (.branch false t195428 [(3,t195429),(6,t195430)])
theorem t174662_ok : checkTreeNode 12 85 13 [1,8,11,0,7,3,0,5,12,4,2] [] [] t174662 = true := by
  dsimp only [t174662, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t195428_ok,t195429_ok,t195430_ok]
  decide +kernel
def t174661 : CertTree := (.conflictDup 0 3 5 8)
theorem t174661_ok : checkTreeNode 12 85 13 [1,8,11,0,7,3,12,5,0,4,2] [] [] t174661 = true := by
  decide +kernel
def t174660 : CertTree := (.conflictDup 1 3 3 5)
theorem t174660_ok : checkTreeNode 12 85 13 [1,8,11,12,7,3,0,5,0,4,2] [] [] t174660 = true := by
  decide +kernel
def t174659 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839478c41852082902),(1,p 0x5cb4a0990730739468a41842082102),(2,p 0x5cb4a0890730739468841842082102),(3,p 0x5a524473982908),(1,p 0x739c2108)] [])
theorem t174659_ok : checkTreeNode 12 85 13 [1,8,11,0,7,3,0,5,0,4,2] [12] [] t174659 = true := by
  decide +kernel
def t174658 : CertTree := (.conflictDup 5 8 8 10)
theorem t174658_ok : checkTreeNode 12 85 13 [1,9,0,7,0,3,8,5,12,4,2] [] [] t174658 = true := by
  decide +kernel
def t174657 : CertTree := (.advance 6 8 t195427)
theorem t174657_ok : checkTreeNode 12 85 13 [1,9,0,7,12,3,8,5,0,4,2] [] [] t174657 = true := by
  dsimp only [t174657, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t195427_ok]
  decide +kernel
def t174656 : CertTree := (.advance 6 8 t195426)
theorem t174656_ok : checkTreeNode 12 85 13 [1,9,12,7,0,3,8,5,0,4,2] [] [] t174656 = true := by
  dsimp only [t174656, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t195426_ok]
  decide +kernel
def t174655 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e252622394834518828c2),(1,p 0x2e5a5025271e31482c418820c2),(2,p 0x172d281e314824418820c2),(3,p 0x2d291a29481c318818c2),(1,p 0x294a)] [])
theorem t174655_ok : checkTreeNode 12 85 13 [1,9,0,7,0,3,8,5,0,4,2] [12] [] t174655 = true := by
  decide +kernel
def t174654 : CertTree := (.conflictDup 3 6 8 11)
theorem t174654_ok : checkTreeNode 12 85 13 [1,9,0,7,8,3,0,5,12,4,2] [] [] t174654 = true := by
  decide +kernel
def t174653 : CertTree := (.conflictDup 3 5 5 7)
theorem t174653_ok : checkTreeNode 12 85 13 [1,9,0,7,8,3,12,5,0,4,2] [] [] t174653 = true := by
  decide +kernel
def t174652 : CertTree := (.branch false t195423 [(6,t195424),(8,t195425)])
theorem t174652_ok : checkTreeNode 12 85 13 [1,9,12,7,8,3,0,5,0,4,2] [] [] t174652 = true := by
  dsimp only [t174652, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t195423_ok,t195424_ok,t195425_ok]
  decide +kernel
def t174651 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c834518828c2),(1,p 0x2e5a504c839839ca2c418820c2),(2,p 0x2e5a5044839839ca24418820c2),(3,p 0x2d292239cc1c318818c2),(1,p 0x39ce)] [])
theorem t174651_ok : checkTreeNode 12 85 13 [1,9,0,7,8,3,0,5,0,4,2] [12] [] t174651 = true := by
  decide +kernel
def t174650 : CertTree := (.branch false t195420 [(4,t195421),(8,t195422)])
theorem t174650_ok : checkTreeNode 12 85 13 [1,10,8,7,0,3,9,5,0,4,2] [] [] t174650 = true := by
  dsimp only [t174650, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t195420_ok,t195421_ok,t195422_ok]
  decide +kernel
def t174649 : CertTree := (.conflictDup 0 3 8 11)
theorem t174649_ok : checkTreeNode 12 85 13 [1,9,8,7,0,3,11,5,12,4,2] [] [] t174649 = true := by
  decide +kernel
def t174648 : CertTree := (.conflictDup 3 5 5 8)
theorem t174648_ok : checkTreeNode 12 85 13 [1,9,8,7,12,3,11,5,0,4,2] [] [] t174648 = true := by
  decide +kernel
def t174647 : CertTree := (.dual 48 [(2,p 0x2e5a502d271293111ca40c51852882942),(1,p 0x5cb4a04a4e3c62902946),(2,p 0x172d281e3148),(3,p 0x2d291a2948),(1,p 0x294a)] [])
theorem t174647_ok : checkTreeNode 12 85 13 [1,9,8,7,0,3,11,5,0,4,2] [12] [] t174647 = true := by
  decide +kernel
def t174646 : CertTree := (.conflictDup 6 8 8 10)
theorem t174646_ok : checkTreeNode 12 85 13 [1,8,0,7,10,3,11,5,12,4,2] [] [] t174646 = true := by
  decide +kernel
def t174645 : CertTree := (.conflictDup 2 4 5 8)
theorem t174645_ok : checkTreeNode 12 85 13 [1,8,12,7,10,3,11,5,0,4,2] [] [] t174645 = true := by
  decide +kernel
def t174644 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t174644_ok : checkTreeNode 12 85 13 [1,8,0,7,10,3,11,5,0,4,2] [12] [] t174644 = true := by
  decide +kernel
def t140953 : CertTree := (.branch false t174699 [(2,t174700),(4,t174701),(7,t174702)])
theorem t140953_ok : checkTreeNode 12 85 12 [1,4,0,6,0,7,3,0,8,9,2] [] [] t140953 = true := by
  dsimp only [t140953, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t174699_ok,t174700_ok,t174701_ok,t174702_ok]
  decide +kernel
def t140952 : CertTree := (.conflictDup 4 7 8 10)
theorem t140952_ok : checkTreeNode 12 85 12 [1,4,0,6,9,7,3,0,8,11,2] [] [] t140952 = true := by
  decide +kernel
def t140951 : CertTree := (.conflictDup 4 7 7 9)
theorem t140951_ok : checkTreeNode 12 85 12 [1,4,0,6,9,7,3,11,8,0,2] [] [] t140951 = true := by
  decide +kernel
def t140950 : CertTree := (.conflictDup 0 3 4 6)
theorem t140950_ok : checkTreeNode 12 85 12 [1,4,11,6,9,7,3,0,8,0,2] [] [] t140950 = true := by
  decide +kernel
def t140949 : CertTree := (.dual 48 [(2,p 0x5cb524b968389418420a34518828c2),(1,p 0x2e5a925c941c420c2c418820c2),(2,p 0x2e5a925c841c420c24418820c2),(3,p 0x172d4922420e1c318818c2),(1,p 0xb5284210)] [])
theorem t140949_ok : checkTreeNode 12 85 12 [1,4,0,6,9,7,3,0,8,0,2] [11] [] t140949 = true := by
  decide +kernel
def t140948 : CertTree := (.branch false t174695 [(2,t174696),(7,t174697),(8,t174698)])
theorem t140948_ok : checkTreeNode 12 85 12 [1,4,0,6,8,7,3,0,0,9,2] [] [] t140948 = true := by
  dsimp only [t140948, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t174695_ok,t174696_ok,t174697_ok,t174698_ok]
  decide +kernel
def t140947 : CertTree := (.branch false t174692 [(2,t174693),(5,t174694)])
theorem t140947_ok : checkTreeNode 12 85 12 [1,4,0,6,7,0,3,11,9,8,2] [] [] t140947 = true := by
  dsimp only [t140947, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t174692_ok,t174693_ok,t174694_ok]
  decide +kernel
def t140946 : CertTree := (.branch false t174689 [(2,t174690),(7,t174691)])
theorem t140946_ok : checkTreeNode 12 85 12 [1,4,0,6,7,11,3,0,9,8,2] [] [] t140946 = true := by
  dsimp only [t140946, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t174689_ok,t174690_ok,t174691_ok]
  decide +kernel
def t140945 : CertTree := (.conflictDup 2 4 8 10)
theorem t140945_ok : checkTreeNode 12 85 12 [1,4,11,6,7,0,3,0,9,8,2] [] [] t140945 = true := by
  decide +kernel
def t140944 : CertTree := (.dual 48 [(2,p 0x2e5a0e4c8314398834518828c2),(1,p 0x2e4a0e44731431882c418820c2),(2,p 0x2e420e447314318824418820c2),(3,p 0x1121071e318a1c318818c2),(1,p 0x8420318c)] [])
theorem t140944_ok : checkTreeNode 12 85 12 [1,4,0,6,7,0,3,0,9,8,2] [11] [] t140944 = true := by
  decide +kernel
def t140943 : CertTree := (.advance 6 8 t174688)
theorem t140943_ok : checkTreeNode 12 85 12 [1,4,0,6,7,0,3,9,11,8,2] [] [] t140943 = true := by
  dsimp only [t140943, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t174688_ok]
  decide +kernel
def t140942 : CertTree := (.advance 6 8 t174687)
theorem t140942_ok : checkTreeNode 12 85 12 [1,4,0,6,7,11,3,9,0,8,2] [] [] t140942 = true := by
  dsimp only [t140942, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t174687_ok]
  decide +kernel
def t140941 : CertTree := (.dual 10000 [(833,p 0x5cb4a05a4e4483143988),(417,p 0x5ca4a04a4e4483143988)] [])
theorem t140941_ok : checkTreeNode 12 85 12 [1,4,11,6,7,0,3,9,0,8,2] [] [] t140941 = true := by
  decide +kernel
def t140940 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e4c8314398834518828c2),(1,p 0x5cb4a04a4e44731431882c418820c2),(2,p 0x2e5a50447314318824418820c2),(3,p 0x2d291e318a1c318818c2),(1,p 0x318c)] [])
theorem t140940_ok : checkTreeNode 12 85 12 [1,4,0,6,7,0,3,9,0,8,2] [11] [] t140940 = true := by
  decide +kernel
def t140939 : CertTree := (.conflictDup 4 7 8 10)
theorem t140939_ok : checkTreeNode 12 85 12 [1,4,0,6,7,9,3,0,11,8,2] [] [] t140939 = true := by
  decide +kernel
def t140938 : CertTree := (.advance 5 7 t174686)
theorem t140938_ok : checkTreeNode 12 85 12 [1,4,0,6,7,9,3,11,0,8,2] [] [] t140938 = true := by
  dsimp only [t140938, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t174686_ok]
  decide +kernel
def t140937 : CertTree := (.conflictDup 0 3 4 6)
theorem t140937_ok : checkTreeNode 12 85 12 [1,4,11,6,7,9,3,0,0,8,2] [] [] t140937 = true := by
  decide +kernel
def t140936 : CertTree := (.dual 48 [(2,p 0x2eb968389418420a34518828c2),(1,p 0x175c941c420c2c418820c2),(2,p 0x175c841c420c24418820c2),(3,p 0xba2420e1c318818c2),(1,p 0x4210)] [])
theorem t140936_ok : checkTreeNode 12 85 12 [1,4,0,6,7,9,3,0,0,8,2] [11] [] t140936 = true := by
  decide +kernel
def t140930 : CertTree := (.branch false t174671 [(2,t174672),(3,t174673),(6,t174674)])
theorem t140930_ok : checkTreeNode 12 85 12 [1,8,0,0,7,3,0,5,11,4,2] [] [] t140930 = true := by
  dsimp only [t140930, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t174671_ok,t174672_ok,t174673_ok,t174674_ok]
  decide +kernel
def t140929 : CertTree := (.branch false t174667 [(2,t174668),(3,t174669),(8,t174670)])
theorem t140929_ok : checkTreeNode 12 85 12 [1,8,0,0,7,3,11,5,0,4,2] [] [] t140929 = true := by
  dsimp only [t140929, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t174667_ok,t174668_ok,t174669_ok,t174670_ok]
  decide +kernel
def t140928 : CertTree := (.branch false t174663 [(2,t174664),(6,t174665),(8,t174666)])
theorem t140928_ok : checkTreeNode 12 85 12 [1,8,0,11,7,3,0,5,0,4,2] [] [] t140928 = true := by
  dsimp only [t140928, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t174663_ok,t174664_ok,t174665_ok,t174666_ok]
  decide +kernel
def t140927 : CertTree := (.branch false t174659 [(3,t174660),(6,t174661),(8,t174662)])
theorem t140927_ok : checkTreeNode 12 85 12 [1,8,11,0,7,3,0,5,0,4,2] [] [] t140927 = true := by
  dsimp only [t140927, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t174659_ok,t174660_ok,t174661_ok,t174662_ok]
  decide +kernel
def t140926 : CertTree := (.dual 48 [(2,p 0xb96941724e610728f34518828c2),(1,p 0xb96941320e60e728d2c418820c2),(2,p 0xb96941120e60e728d24418820c2),(3,p 0xb4a488e730b1c318818c2),(1,p 0x739c2108)] [])
theorem t140926_ok : checkTreeNode 12 85 12 [1,8,0,0,7,3,0,5,0,4,2] [11] [] t140926 = true := by
  decide +kernel
def t140925 : CertTree := (.branch false t174655 [(2,t174656),(4,t174657),(8,t174658)])
theorem t140925_ok : checkTreeNode 12 85 12 [1,9,0,7,0,3,8,5,0,4,2] [] [] t140925 = true := by
  dsimp only [t140925, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t174655_ok,t174656_ok,t174657_ok,t174658_ok]
  decide +kernel
def t140924 : CertTree := (.branch false t174651 [(2,t174652),(6,t174653),(8,t174654)])
theorem t140924_ok : checkTreeNode 12 85 12 [1,9,0,7,8,3,0,5,0,4,2] [] [] t140924 = true := by
  dsimp only [t140924, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t174651_ok,t174652_ok,t174653_ok,t174654_ok]
  decide +kernel
def t140923 : CertTree := (.advance 5 7 t174650)
theorem t140923_ok : checkTreeNode 12 85 12 [1,10,8,7,0,3,9,5,0,4,2] [] [] t140923 = true := by
  dsimp only [t140923, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t174650_ok]
  decide +kernel
def t140922 : CertTree := (.conflictDup 1 3 8 11)
theorem t140922_ok : checkTreeNode 12 85 12 [1,9,8,7,0,3,0,5,11,4,2] [] [] t140922 = true := by
  decide +kernel
def t140921 : CertTree := (.branch false t174647 [(4,t174648),(8,t174649)])
theorem t140921_ok : checkTreeNode 12 85 12 [1,9,8,7,0,3,11,5,0,4,2] [] [] t140921 = true := by
  dsimp only [t140921, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t174647_ok,t174648_ok,t174649_ok]
  decide +kernel
def t140920 : CertTree := (.conflictDup 0 3 3 5)
theorem t140920_ok : checkTreeNode 12 85 12 [1,9,8,7,11,3,0,5,0,4,2] [] [] t140920 = true := by
  decide +kernel
def t140919 : CertTree := (.dual 48 [(2,p 0x5cb4a0b9273111ca40c51852882942),(1,p 0x172d282641cc3c62902946),(2,p 0xb96941120e61e3148),(3,p 0x1694911ce61a2948),(1,p 0x739c294a)] [])
theorem t140919_ok : checkTreeNode 12 85 12 [1,9,8,7,0,3,0,5,0,4,2] [11] [] t140919 = true := by
  decide +kernel
def t140918 : CertTree := (.conflictDup 6 8 8 10)
theorem t140918_ok : checkTreeNode 12 85 12 [1,8,0,7,0,3,10,5,11,4,2] [] [] t140918 = true := by
  decide +kernel
def t140917 : CertTree := (.conflictDup 3 5 5 8)
theorem t140917_ok : checkTreeNode 12 85 12 [1,8,0,7,11,3,10,5,0,4,2] [] [] t140917 = true := by
  decide +kernel
def t140916 : CertTree := (.conflictDup 2 4 5 8)
theorem t140916_ok : checkTreeNode 12 85 12 [1,8,11,7,0,3,10,5,0,4,2] [] [] t140916 = true := by
  decide +kernel
def t140915 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e252622394834518828c2),(1,p 0x2e5a5025271e31482c418820c2),(2,p 0x172d281e314824418820c2),(3,p 0x2d291a29481c318818c2),(1,p 0x294a)] [])
theorem t140915_ok : checkTreeNode 12 85 12 [1,8,0,7,0,3,10,5,0,4,2] [11] [] t140915 = true := by
  decide +kernel
def t140914 : CertTree := (.conflictDup 3 5 8 11)
theorem t140914_ok : checkTreeNode 12 85 12 [1,8,0,7,10,3,0,5,11,4,2] [] [] t140914 = true := by
  decide +kernel
def t140913 : CertTree := (.branch false t174644 [(2,t174645),(8,t174646)])
theorem t140913_ok : checkTreeNode 12 85 12 [1,8,0,7,10,3,11,5,0,4,2] [] [] t140913 = true := by
  dsimp only [t140913, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t174644_ok,t174645_ok,t174646_ok]
  decide +kernel
def t140912 : CertTree := (.conflictDup 0 3 3 6)
theorem t140912_ok : checkTreeNode 12 85 12 [1,8,11,7,10,3,0,5,0,4,2] [] [] t140912 = true := by
  decide +kernel
def t140911 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c834518828c2),(1,p 0x2e5a504c839839ca2c418820c2),(2,p 0x2e5a5044839839ca24418820c2),(3,p 0x2d292239cc1c318818c2),(1,p 0x39ce)] [])
theorem t140911_ok : checkTreeNode 12 85 12 [1,8,0,7,10,3,0,5,0,4,2] [11] [] t140911 = true := by
  decide +kernel
def t140910 : CertTree := (.conflictDup 2 4 8 11)
theorem t140910_ok : checkTreeNode 12 85 12 [1,8,10,7,0,3,0,5,11,4,2] [] [] t140910 = true := by
  decide +kernel
def t140909 : CertTree := (.conflictDup 0 3 5 8)
theorem t140909_ok : checkTreeNode 12 85 12 [1,8,10,7,0,3,11,5,0,4,2] [] [] t140909 = true := by
  decide +kernel
def t140908 : CertTree := (.conflictDup 1 3 3 5)
theorem t140908_ok : checkTreeNode 12 85 12 [1,8,10,7,11,3,0,5,0,4,2] [] [] t140908 = true := by
  decide +kernel
def t140907 : CertTree := (.dual 48 [(2,p 0x5cb4a0b9273111ca40c51852882942),(1,p 0x172d282641cc3c62902946),(2,p 0xb96941120e61e3148),(3,p 0x1694911ce61a2948),(1,p 0x739c294a)] [])
theorem t140907_ok : checkTreeNode 12 85 12 [1,8,10,7,0,3,0,5,0,4,2] [11] [] t140907 = true := by
  decide +kernel
def t102036 : CertTree := (.advance 9 11 t140953)
theorem t102036_ok : checkTreeNode 12 85 11 [1,4,0,6,0,7,3,0,8,9,2] [] [] t102036 = true := by
  dsimp only [t102036, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t140953_ok]
  decide +kernel
def t102035 : CertTree := (.branch false t140949 [(2,t140950),(7,t140951),(9,t140952)])
theorem t102035_ok : checkTreeNode 12 85 11 [1,4,0,6,9,7,3,0,8,0,2] [] [] t102035 = true := by
  dsimp only [t102035, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t140949_ok,t140950_ok,t140951_ok,t140952_ok]
  decide +kernel
def t102034 : CertTree := (.advance 9 11 t140948)
theorem t102034_ok : checkTreeNode 12 85 11 [1,4,0,6,8,7,3,0,0,9,2] [] [] t102034 = true := by
  dsimp only [t102034, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t140948_ok]
  decide +kernel
def t102033 : CertTree := (.branch false t140944 [(2,t140945),(5,t140946),(7,t140947)])
theorem t102033_ok : checkTreeNode 12 85 11 [1,4,0,6,7,0,3,0,9,8,2] [] [] t102033 = true := by
  dsimp only [t102033, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t140944_ok,t140945_ok,t140946_ok,t140947_ok]
  decide +kernel
def t102032 : CertTree := (.branch false t140940 [(2,t140941),(5,t140942),(8,t140943)])
theorem t102032_ok : checkTreeNode 12 85 11 [1,4,0,6,7,0,3,9,0,8,2] [] [] t102032 = true := by
  dsimp only [t102032, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t140940_ok,t140941_ok,t140942_ok,t140943_ok]
  decide +kernel
def t102031 : CertTree := (.branch false t140936 [(2,t140937),(7,t140938),(8,t140939)])
theorem t102031_ok : checkTreeNode 12 85 11 [1,4,0,6,7,9,3,0,0,8,2] [] [] t102031 = true := by
  dsimp only [t102031, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t140936_ok,t140937_ok,t140938_ok,t140939_ok]
  decide +kernel
def t102030 : CertTree := (.conflictDup 3 5 6 8)
theorem t102030_ok : checkTreeNode 12 85 11 [1,4,0,6,7,0,3,10,8,9,2] [] [] t102030 = true := by
  decide +kernel
def t102029 : CertTree := (.conflictDup 4 6 8 10)
theorem t102029_ok : checkTreeNode 12 85 11 [1,4,0,6,7,10,3,0,8,9,2] [] [] t102029 = true := by
  decide +kernel
def t102028 : CertTree := (.dual 11 [(1,p 0x2e4a0e4473143188),(1,p 0x26420e3c73143188)] [])
theorem t102028_ok : checkTreeNode 12 85 11 [1,4,10,6,7,0,3,0,8,9,2] [] [] t102028 = true := by
  decide +kernel
def t102027 : CertTree := (.dual 48 [(2,p 0x2e5a0e4c8314398834518828c2),(1,p 0x2e4a0e44731431882c418820c2),(2,p 0x2e420e447314318824418820c2),(3,p 0x1121071e318a1c318818c2),(1,p 0x8420318c)] [])
theorem t102027_ok : checkTreeNode 12 85 11 [1,4,0,6,7,0,3,0,8,9,2] [10] [] t102027 = true := by
  decide +kernel
def t102026 : CertTree := (.conflictDup 5 7 9 11)
theorem t102026_ok : checkTreeNode 12 85 11 [1,4,0,6,7,9,3,0,8,10,2] [] [] t102026 = true := by
  decide +kernel
def t102025 : CertTree := (.conflictDup 3 5 6 8)
theorem t102025_ok : checkTreeNode 12 85 11 [1,4,0,6,7,9,3,10,8,0,2] [] [] t102025 = true := by
  decide +kernel
def t102024 : CertTree := (.conflictDup 2 4 4 6)
theorem t102024_ok : checkTreeNode 12 85 11 [1,4,10,6,7,9,3,0,8,0,2] [] [] t102024 = true := by
  decide +kernel
def t102023 : CertTree := (.dual 48 [(2,p 0x5cb524b968389418420a34518828c2),(1,p 0x2e5a925c941c420c2c418820c2),(2,p 0x2e5a925c841c420c24418820c2),(3,p 0x172d4922420e1c318818c2),(1,p 0xb5284210)] [])
theorem t102023_ok : checkTreeNode 12 85 11 [1,4,0,6,7,9,3,0,8,0,2] [10] [] t102023 = true := by
  decide +kernel
def t102022 : CertTree := (.conflictDup 3 6 8 11)
theorem t102022_ok : checkTreeNode 12 85 11 [1,4,0,6,7,8,3,0,9,10,2] [] [] t102022 = true := by
  decide +kernel
def t102021 : CertTree := (.conflictDup 3 5 6 8)
theorem t102021_ok : checkTreeNode 12 85 11 [1,4,0,6,7,8,3,10,9,0,2] [] [] t102021 = true := by
  decide +kernel
def t102020 : CertTree := (.conflictDup 0 3 4 6)
theorem t102020_ok : checkTreeNode 12 85 11 [1,4,10,6,7,8,3,0,9,0,2] [] [] t102020 = true := by
  decide +kernel
def t102019 : CertTree := (.dual 48 [(2,p 0x5cb524b968389418420a34518828c2),(1,p 0x2e5a925c941c420c2c418820c2),(2,p 0x2e5a925c841c420c24418820c2),(3,p 0x172d4922420e1c318818c2),(1,p 0xb5284210)] [])
theorem t102019_ok : checkTreeNode 12 85 11 [1,4,0,6,7,8,3,0,9,0,2] [10] [] t102019 = true := by
  decide +kernel
def t102005 : CertTree := (.branch false t140926 [(2,t140927),(3,t140928),(6,t140929),(8,t140930)])
theorem t102005_ok : checkTreeNode 12 85 11 [1,8,0,0,7,3,0,5,0,4,2] [] [] t102005 = true := by
  dsimp only [t102005, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t140926_ok,t140927_ok,t140928_ok,t140929_ok,t140930_ok]
  decide +kernel
def t102004 : CertTree := (.advance 5 7 t140925)
theorem t102004_ok : checkTreeNode 12 85 11 [1,9,0,7,0,3,8,5,0,4,2] [] [] t102004 = true := by
  dsimp only [t102004, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t140925_ok]
  decide +kernel
def t102003 : CertTree := (.advance 4 6 t140924)
theorem t102003_ok : checkTreeNode 12 85 11 [1,9,0,7,8,3,0,5,0,4,2] [] [] t102003 = true := by
  dsimp only [t102003, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t140924_ok]
  decide +kernel
def t102002 : CertTree := (.conflictDup 6 8 8 10)
theorem t102002_ok : checkTreeNode 12 85 11 [1,0,8,7,0,3,9,5,10,4,2] [] [] t102002 = true := by
  decide +kernel
def t102001 : CertTree := (.conflictDup 3 5 5 8)
theorem t102001_ok : checkTreeNode 12 85 11 [1,0,8,7,10,3,9,5,0,4,2] [] [] t102001 = true := by
  decide +kernel
def t102000 : CertTree := (.advance 0 2 t140923)
theorem t102000_ok : checkTreeNode 12 85 11 [1,10,8,7,0,3,9,5,0,4,2] [] [] t102000 = true := by
  dsimp only [t102000, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t140923_ok]
  decide +kernel
def t101999 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e252622394818a3162882),(1,p 0x2e5a5025271e314814a3122082),(2,p 0xb96940f18a4122082),(3,p 0x16948d14a40e1882),(1,p 0x14a50a1082)] [])
theorem t101999_ok : checkTreeNode 12 85 11 [1,0,8,7,0,3,9,5,0,4,2] [10] [] t101999 = true := by
  decide +kernel
def t101998 : CertTree := (.branch false t140919 [(4,t140920),(6,t140921),(8,t140922)])
theorem t101998_ok : checkTreeNode 12 85 11 [1,9,8,7,0,3,0,5,0,4,2] [] [] t101998 = true := by
  dsimp only [t101998, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t140919_ok,t140920_ok,t140921_ok,t140922_ok]
  decide +kernel
def t101997 : CertTree := (.dual 4 [(1,p 0x1120e61a314824318818c2)] [])
theorem t101997_ok : checkTreeNode 12 85 11 [1,8,0,7,0,3,0,5,10,4,2] [] [] t101997 = true := by
  decide +kernel
def t101996 : CertTree := (.branch false t140915 [(2,t140916),(4,t140917),(8,t140918)])
theorem t101996_ok : checkTreeNode 12 85 11 [1,8,0,7,0,3,10,5,0,4,2] [] [] t101996 = true := by
  dsimp only [t101996, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t140915_ok,t140916_ok,t140917_ok,t140918_ok]
  decide +kernel
def t101995 : CertTree := (.branch false t140911 [(2,t140912),(6,t140913),(8,t140914)])
theorem t101995_ok : checkTreeNode 12 85 11 [1,8,0,7,10,3,0,5,0,4,2] [] [] t101995 = true := by
  dsimp only [t101995, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t140911_ok,t140912_ok,t140913_ok,t140914_ok]
  decide +kernel
def t101994 : CertTree := (.branch false t140907 [(4,t140908),(6,t140909),(8,t140910)])
theorem t101994_ok : checkTreeNode 12 85 11 [1,8,10,7,0,3,0,5,0,4,2] [] [] t101994 = true := by
  dsimp only [t101994, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t140907_ok,t140908_ok,t140909_ok,t140910_ok]
  decide +kernel
def t101993 : CertTree := (.dual 48 [(2,p 0xb96941724e622394834518828c2),(1,p 0xb96941320e61e31482c418820c2),(2,p 0xb96941120e61e314824418820c2),(3,p 0x1694911ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t101993_ok : checkTreeNode 12 85 11 [1,8,0,7,0,3,0,5,0,4,2] [10] [] t101993 = true := by
  decide +kernel
def t64060 : CertTree := (.conflictDup 5 7 9 11)
theorem t64060_ok : checkTreeNode 12 85 10 [1,4,0,6,0,8,3,7,0,9,2] [] [] t64060 = true := by
  decide +kernel
def t64059 : CertTree := (.dual 7 [(1,p 0x5cb5245a9029471e39482c418820c2)] [])
theorem t64059_ok : checkTreeNode 12 85 10 [1,4,0,6,0,8,3,7,9,0,2] [] [] t64059 = true := by
  decide +kernel
def t64058 : CertTree := (.dual 40 [(2,p 0xbae5a502d271693094944a483c718838c2),(1,p 0xbae4a5024418820c2),(4,p 0x5c94a418c6),(4,p 0x2e4a52)] [])
theorem t64058_ok : checkTreeNode 12 85 10 [1,4,0,6,9,8,3,7,0,0,2] [] [] t64058 = true := by
  decide +kernel
def t64057 : CertTree := (.dual 9999 [(714,p 0xbae5a502d271293111ca40c51852882942),(953,p 0x2e992940949c294a),(1190,p 0xb528294a)] [])
theorem t64057_ok : checkTreeNode 12 85 10 [1,4,9,6,0,8,3,7,0,0,2] [] [] t64057 = true := by
  decide +kernel
def t64056 : CertTree := (.dual 48 [(2,p 0x175cb4a05a4e252622394834518828c2),(1,p 0xbae5a5025271e31482c418820c2),(2,p 0x5d72d281e314824418820c2),(3,p 0x172d291a29481c318818c2),(1,p 0xb528294a)] [])
theorem t64056_ok : checkTreeNode 12 85 10 [1,4,0,6,0,8,3,7,0,0,2] [9] [] t64056 = true := by
  decide +kernel
def t64055 : CertTree := (.advance 5 7 t102036)
theorem t64055_ok : checkTreeNode 12 85 10 [1,4,0,6,0,7,3,0,8,9,2] [] [] t64055 = true := by
  dsimp only [t64055, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t102036_ok]
  decide +kernel
def t64054 : CertTree := (.dual 7 [(1,p 0x5cb5245a9029471e39482c418820c2)] [])
theorem t64054_ok : checkTreeNode 12 85 10 [1,4,0,6,0,7,3,9,8,0,2] [] [] t64054 = true := by
  decide +kernel
def t64053 : CertTree := (.advance 5 7 t102035)
theorem t64053_ok : checkTreeNode 12 85 10 [1,4,0,6,9,7,3,0,8,0,2] [] [] t64053 = true := by
  dsimp only [t64053, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t102035_ok]
  decide +kernel
def t64052 : CertTree := (.dual 5 [(1,p 0x172d49264a0e21061e3148)] [])
theorem t64052_ok : checkTreeNode 12 85 10 [1,4,9,6,0,7,3,0,8,0,2] [] [] t64052 = true := by
  decide +kernel
def t64051 : CertTree := (.dual 48 [(2,p 0x172d492e5a0e250622394834518828c2),(1,p 0x172d492e4a0e21061e31482c418820c2),(2,p 0x172d492e420e21061e314824418820c2),(3,p 0xb96a49121071a29481c318818c2),(1,p 0x16a508420294a)] [])
theorem t64051_ok : checkTreeNode 12 85 10 [1,4,0,6,0,7,3,0,8,0,2] [9] [] t64051 = true := by
  decide +kernel
def t64050 : CertTree := (.conflictDup 6 8 9 11)
theorem t64050_ok : checkTreeNode 12 85 10 [1,4,0,6,0,7,3,8,0,9,2] [] [] t64050 = true := by
  decide +kernel
def t64049 : CertTree := (.dual 7 [(1,p 0x5cb5245a9029471e39482c418820c2)] [])
theorem t64049_ok : checkTreeNode 12 85 10 [1,4,0,6,0,7,3,8,9,0,2] [] [] t64049 = true := by
  decide +kernel
def t64048 : CertTree := (.dual 40 [(2,p 0xbae5a502d271693094944a483c718838c2),(1,p 0xbae4a5024418820c2),(4,p 0x5c94a418c6),(4,p 0x2e4a52)] [])
theorem t64048_ok : checkTreeNode 12 85 10 [1,4,0,6,9,7,3,8,0,0,2] [] [] t64048 = true := by
  decide +kernel
def t64047 : CertTree := (.dual 5 [(1,p 0xbae4a5025271e3148)] [])
theorem t64047_ok : checkTreeNode 12 85 10 [1,4,9,6,0,7,3,8,0,0,2] [] [] t64047 = true := by
  decide +kernel
def t64046 : CertTree := (.dual 48 [(2,p 0x175cb4a05a4e252622394834518828c2),(1,p 0xbae5a5025271e31482c418820c2),(2,p 0x5d72d281e314824418820c2),(3,p 0x172d291a29481c318818c2),(1,p 0xb528294a)] [])
theorem t64046_ok : checkTreeNode 12 85 10 [1,4,0,6,0,7,3,8,0,0,2] [9] [] t64046 = true := by
  decide +kernel
def t64045 : CertTree := (.advance 5 7 t102034)
theorem t64045_ok : checkTreeNode 12 85 10 [1,4,0,6,8,7,3,0,0,9,2] [] [] t64045 = true := by
  dsimp only [t64045, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t102034_ok]
  decide +kernel
def t64044 : CertTree := (.dual 10005 [(333,p 0xb96a4972d0716830a4144a083c718838c2),(334,p 0xb96a4972d0712830941442083c718838c2),(3666,p 0x5294)] [])
theorem t64044_ok : checkTreeNode 12 85 10 [1,4,0,6,8,7,3,0,9,0,2] [] [] t64044 = true := by
  decide +kernel
def t64043 : CertTree := (.dual 40 [(2,p 0xbae5a502d271693094944a483c718838c2),(1,p 0xbae4a5024418820c2),(4,p 0x5c94a418c6),(4,p 0x2e4a52)] [])
theorem t64043_ok : checkTreeNode 12 85 10 [1,4,0,6,8,7,3,9,0,0,2] [] [] t64043 = true := by
  decide +kernel
def t64042 : CertTree := (.conflictDup 2 4 4 6)
theorem t64042_ok : checkTreeNode 12 85 10 [1,4,9,6,8,7,3,0,0,0,2] [] [] t64042 = true := by
  decide +kernel
def t64041 : CertTree := (.dual 48 [(2,p 0xbaeb968389418420a34518828c2),(1,p 0x5d75c941c420c2c418820c2),(2,p 0x5d75c841c420c24418820c2),(3,p 0x2eba2420e1c318818c2),(1,p 0xb5284210)] [])
theorem t64041_ok : checkTreeNode 12 85 10 [1,4,0,6,8,7,3,0,0,0,2] [9] [] t64041 = true := by
  decide +kernel
def t64040 : CertTree := (.advance 9 11 t102033)
theorem t64040_ok : checkTreeNode 12 85 10 [1,4,0,6,7,0,3,0,9,8,2] [] [] t64040 = true := by
  dsimp only [t64040, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t102033_ok]
  decide +kernel
def t64039 : CertTree := (.advance 9 11 t102032)
theorem t64039_ok : checkTreeNode 12 85 10 [1,4,0,6,7,0,3,9,0,8,2] [] [] t64039 = true := by
  dsimp only [t64039, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t102032_ok]
  decide +kernel
def t64038 : CertTree := (.advance 9 11 t102031)
theorem t64038_ok : checkTreeNode 12 85 10 [1,4,0,6,7,9,3,0,0,8,2] [] [] t64038 = true := by
  dsimp only [t64038, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t102031_ok]
  decide +kernel
def t64037 : CertTree := (.conflictDup 1 3 3 5)
theorem t64037_ok : checkTreeNode 12 85 10 [1,4,9,6,7,0,3,0,0,8,2] [] [] t64037 = true := by
  decide +kernel
def t64036 : CertTree := (.dual 48 [(2,p 0xbae5a0e4c8314398834518828c2),(1,p 0xbae4a0e44731431882c418820c2),(2,p 0xbae420e447314318824418820c2),(3,p 0x5d121071e318a1c318818c2),(1,p 0x8420318c)] [])
theorem t64036_ok : checkTreeNode 12 85 10 [1,4,0,6,7,0,3,0,0,8,2] [9] [] t64036 = true := by
  decide +kernel
def t64035 : CertTree := (.branch false t102027 [(2,t102028),(5,t102029),(7,t102030)])
theorem t64035_ok : checkTreeNode 12 85 10 [1,4,0,6,7,0,3,0,8,9,2] [] [] t64035 = true := by
  dsimp only [t64035, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t102027_ok,t102028_ok,t102029_ok,t102030_ok]
  decide +kernel
def t64034 : CertTree := (.dual 9 [(1,p 0xb96a48b5205a8e4c831439882c518828c2),(1,p 0x5294)] [])
theorem t64034_ok : checkTreeNode 12 85 10 [1,4,0,6,7,0,3,9,8,0,2] [] [] t64034 = true := by
  decide +kernel
def t64033 : CertTree := (.branch false t102023 [(2,t102024),(7,t102025),(9,t102026)])
theorem t64033_ok : checkTreeNode 12 85 10 [1,4,0,6,7,9,3,0,8,0,2] [] [] t64033 = true := by
  dsimp only [t64033, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t102023_ok,t102024_ok,t102025_ok,t102026_ok]
  decide +kernel
def t64032 : CertTree := (.conflictDup 1 3 3 5)
theorem t64032_ok : checkTreeNode 12 85 10 [1,4,9,6,7,0,3,0,8,0,2] [] [] t64032 = true := by
  decide +kernel
def t64031 : CertTree := (.dual 48 [(2,p 0x172d492e5a0e4c8314398834518828c2),(1,p 0x172d492e4a0e44731431882c418820c2),(2,p 0x172d492e420e447314318824418820c2),(3,p 0xb96a49121071e318a1c318818c2),(1,p 0x16a508420318c)] [])
theorem t64031_ok : checkTreeNode 12 85 10 [1,4,0,6,7,0,3,0,8,0,2] [9] [] t64031 = true := by
  decide +kernel
def t64030 : CertTree := (.conflictDup 5 7 9 11)
theorem t64030_ok : checkTreeNode 12 85 10 [1,4,0,6,7,8,3,0,0,9,2] [] [] t64030 = true := by
  decide +kernel
def t64029 : CertTree := (.branch false t102019 [(2,t102020),(7,t102021),(9,t102022)])
theorem t64029_ok : checkTreeNode 12 85 10 [1,4,0,6,7,8,3,0,9,0,2] [] [] t64029 = true := by
  dsimp only [t64029, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t102019_ok,t102020_ok,t102021_ok,t102022_ok]
  decide +kernel
def t64028 : CertTree := (.dual 40 [(2,p 0xbae5a502d271693094944a483c718838c2),(1,p 0xbae4a5024418820c2),(4,p 0x5c94a418c6),(4,p 0x2e4a52)] [])
theorem t64028_ok : checkTreeNode 12 85 10 [1,4,0,6,7,8,3,9,0,0,2] [] [] t64028 = true := by
  decide +kernel
def t64027 : CertTree := (.conflictDup 2 4 4 6)
theorem t64027_ok : checkTreeNode 12 85 10 [1,4,9,6,7,8,3,0,0,0,2] [] [] t64027 = true := by
  decide +kernel
def t64026 : CertTree := (.dual 48 [(2,p 0xbaeb968389418420a34518828c2),(1,p 0x5d75c941c420c2c418820c2),(2,p 0x5d75c841c420c24418820c2),(3,p 0x2eba2420e1c318818c2),(1,p 0xb5284210)] [])
theorem t64026_ok : checkTreeNode 12 85 10 [1,4,0,6,7,8,3,0,0,0,2] [9] [] t64026 = true := by
  decide +kernel
def t64013 : CertTree := (.conflictDup 5 8 8 11)
theorem t64013_ok : checkTreeNode 12 85 10 [1,0,8,0,0,3,7,5,9,4,2] [] [] t64013 = true := by
  decide +kernel
def t64012 : CertTree := (.conflictDup 4 6 6 8)
theorem t64012_ok : checkTreeNode 12 85 10 [1,0,8,0,9,3,7,5,0,4,2] [] [] t64012 = true := by
  decide +kernel
def t64011 : CertTree := (.dual 9996 [(208,p 0x5cb4a05a4e2d262241481ca31a3082),(625,p 0x5cb4a05a4e2d262241481ca3122082),(1667,p 0xa1082)] [])
theorem t64011_ok : checkTreeNode 12 85 10 [1,0,8,9,0,3,7,5,0,4,2] [] [] t64011 = true := by
  decide +kernel
def t64010 : CertTree := (.conflictDup 0 2 5 7)
theorem t64010_ok : checkTreeNode 12 85 10 [1,9,8,0,0,3,7,5,0,4,2] [] [] t64010 = true := by
  decide +kernel
def t64009 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c44f1883162882),(1,p 0x5cb4a04a4e3cd1483122082),(2,p 0x2e5a503cd1083122082),(3,p 0x16948d14840e1882),(1,p 0xb10840a1082)] [])
theorem t64009_ok : checkTreeNode 12 85 10 [1,0,8,0,0,3,7,5,0,4,2] [9] [] t64009 = true := by
  decide +kernel
def t64008 : CertTree := (.conflictDup 3 5 8 11)
theorem t64008_ok : checkTreeNode 12 85 10 [1,0,0,8,7,3,0,5,9,4,2] [] [] t64008 = true := by
  decide +kernel
def t64007 : CertTree := (.dual 9996 [(208,p 0x172d2816938b49879a3082),(625,p 0x172d2816938b4987922082),(1667,p 0x38a1082)] [])
theorem t64007_ok : checkTreeNode 12 85 10 [1,0,0,8,7,3,9,5,0,4,2] [] [] t64007 = true := by
  decide +kernel
def t64006 : CertTree := (.dual 10003 [(556,p 0x2e5a5044839841ca20e4122082),(1111,p 0x172d282241cc1ce5122082)] [])
theorem t64006_ok : checkTreeNode 12 85 10 [1,0,9,8,7,3,0,5,0,4,2] [] [] t64006 = true := by
  decide +kernel
def t64005 : CertTree := (.conflictDup 0 2 4 6)
theorem t64005_ok : checkTreeNode 12 85 10 [1,9,0,8,7,3,0,5,0,4,2] [] [] t64005 = true := by
  decide +kernel
def t64004 : CertTree := (.dual 48 [(2,p 0xb96941724e61072873906962882),(1,p 0x5cb4a099073073945922082),(2,p 0x5cb4a089073073944922082),(3,p 0x5a5244739838e1882),(1,p 0x1ce70a1082)] [])
theorem t64004_ok : checkTreeNode 12 85 10 [1,0,0,8,7,3,0,5,0,4,2] [9] [] t64004 = true := by
  decide +kernel
def t64003 : CertTree := (.dual 10 [(2,p 0x1120e60e728d14830e1882),(1,p 0xa1082)] [])
theorem t64003_ok : checkTreeNode 12 85 10 [1,0,8,0,7,3,0,5,9,4,2] [] [] t64003 = true := by
  decide +kernel
def t64002 : CertTree := (.dual 10000 [(577,p 0x5cb4a05a4e2d2616929120831a3082),(192,p 0x172d2812938d10830e1882),(1731,p 0xa1082)] [])
theorem t64002_ok : checkTreeNode 12 85 10 [1,0,8,0,7,3,9,5,0,4,2] [] [] t64002 = true := by
  decide +kernel
def t64001 : CertTree := (.dual 10003 [(556,p 0x2e5a5044839841ca20e4122082),(1111,p 0x172d282241cc1ce5122082)] [])
theorem t64001_ok : checkTreeNode 12 85 10 [1,0,8,9,7,3,0,5,0,4,2] [] [] t64001 = true := by
  decide +kernel
def t64000 : CertTree := (.conflictDup 0 2 4 6)
theorem t64000_ok : checkTreeNode 12 85 10 [1,9,8,0,7,3,0,5,0,4,2] [] [] t64000 = true := by
  decide +kernel
def t63999 : CertTree := (.dual 48 [(2,p 0xb96941724e610728f1883162882),(1,p 0xb96941320e60e728d1483122082),(2,p 0xb96941120e60e728d1083122082),(3,p 0x2d292239cc14840e1882),(1,p 0x39ce10840a1082)] [])
theorem t63999_ok : checkTreeNode 12 85 10 [1,0,8,0,7,3,0,5,0,4,2] [9] [] t63999 = true := by
  decide +kernel
def t63998 : CertTree := (.advance 4 6 t102005)
theorem t63998_ok : checkTreeNode 12 85 10 [1,8,0,0,7,3,0,5,0,4,2] [] [] t63998 = true := by
  dsimp only [t63998, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t102005_ok]
  decide +kernel
def t63997 : CertTree := (.conflictDup 6 8 8 10)
theorem t63997_ok : checkTreeNode 12 85 10 [1,0,0,7,0,3,8,5,9,4,2] [] [] t63997 = true := by
  decide +kernel
def t63996 : CertTree := (.conflictDup 3 5 5 8)
theorem t63996_ok : checkTreeNode 12 85 10 [1,0,0,7,9,3,8,5,0,4,2] [] [] t63996 = true := by
  decide +kernel
def t63995 : CertTree := (.conflictDup 2 4 5 8)
theorem t63995_ok : checkTreeNode 12 85 10 [1,0,9,7,0,3,8,5,0,4,2] [] [] t63995 = true := by
  decide +kernel
def t63994 : CertTree := (.advance 0 2 t102004)
theorem t63994_ok : checkTreeNode 12 85 10 [1,9,0,7,0,3,8,5,0,4,2] [] [] t63994 = true := by
  dsimp only [t63994, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t102004_ok]
  decide +kernel
def t63993 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c4472906962882),(1,p 0x5cb4a04a4e3c62905922082),(2,p 0x2e5a503c62904922082),(3,p 0x5a5234529038e1882),(1,p 0x14a50a1082)] [])
theorem t63993_ok : checkTreeNode 12 85 10 [1,0,0,7,0,3,8,5,0,4,2] [9] [] t63993 = true := by
  decide +kernel
def t63992 : CertTree := (.conflictDup 3 5 8 11)
theorem t63992_ok : checkTreeNode 12 85 10 [1,0,0,7,8,3,0,5,9,4,2] [] [] t63992 = true := by
  decide +kernel
def t63991 : CertTree := (.dual 9996 [(208,p 0x172d2816938b49879a3082),(625,p 0x172d2816938b4987922082),(1667,p 0x38a1082)] [])
theorem t63991_ok : checkTreeNode 12 85 10 [1,0,0,7,8,3,9,5,0,4,2] [] [] t63991 = true := by
  decide +kernel
def t63990 : CertTree := (.dual 10003 [(556,p 0x2e5a5044839841ca20e4122082),(1111,p 0x172d282241cc1ce5122082)] [])
theorem t63990_ok : checkTreeNode 12 85 10 [1,0,9,7,8,3,0,5,0,4,2] [] [] t63990 = true := by
  decide +kernel
def t63989 : CertTree := (.advance 0 2 t102003)
theorem t63989_ok : checkTreeNode 12 85 10 [1,9,0,7,8,3,0,5,0,4,2] [] [] t63989 = true := by
  dsimp only [t63989, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t102003_ok]
  decide +kernel
def t63988 : CertTree := (.dual 48 [(2,p 0xb96941724e61072873906962882),(1,p 0x5cb4a099073073945922082),(2,p 0x5cb4a089073073944922082),(3,p 0x5a5244739838e1882),(1,p 0x1ce70a1082)] [])
theorem t63988_ok : checkTreeNode 12 85 10 [1,0,0,7,8,3,0,5,0,4,2] [9] [] t63988 = true := by
  decide +kernel
def t63987 : CertTree := (.conflictDup 2 4 8 11)
theorem t63987_ok : checkTreeNode 12 85 10 [1,0,8,7,0,3,0,5,9,4,2] [] [] t63987 = true := by
  decide +kernel
def t63986 : CertTree := (.branch false t101999 [(1,t102000),(4,t102001),(8,t102002)])
theorem t63986_ok : checkTreeNode 12 85 10 [1,0,8,7,0,3,9,5,0,4,2] [] [] t63986 = true := by
  dsimp only [t63986, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t101999_ok,t102000_ok,t102001_ok,t102002_ok]
  decide +kernel
def t63985 : CertTree := (.dual 10003 [(556,p 0x2e5a5044839841ca20e4122082),(1111,p 0x172d282241cc1ce5122082)] [])
theorem t63985_ok : checkTreeNode 12 85 10 [1,0,8,7,9,3,0,5,0,4,2] [] [] t63985 = true := by
  decide +kernel
def t63984 : CertTree := (.advance 0 2 t101998)
theorem t63984_ok : checkTreeNode 12 85 10 [1,9,8,7,0,3,0,5,0,4,2] [] [] t63984 = true := by
  dsimp only [t63984, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t101998_ok]
  decide +kernel
def t63983 : CertTree := (.dual 48 [(2,p 0xb96941724e622394818a3162882),(1,p 0xb96941320e61e314814a3122082),(2,p 0x5cb4a0890730f18a4122082),(3,p 0xb4a488e730d14a40e1882),(1,p 0x39ce14a50a1082)] [])
theorem t63983_ok : checkTreeNode 12 85 10 [1,0,8,7,0,3,0,5,0,4,2] [9] [] t63983 = true := by
  decide +kernel
def t63982 : CertTree := (.branch false t101993 [(2,t101994),(4,t101995),(6,t101996),(8,t101997)])
theorem t63982_ok : checkTreeNode 12 85 10 [1,8,0,7,0,3,0,5,0,4,2] [] [] t63982 = true := by
  dsimp only [t63982, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t101993_ok,t101994_ok,t101995_ok,t101996_ok,t101997_ok]
  decide +kernel
def t34200 : CertTree := (.conflictDup 6 8 9 11)
theorem t34200_ok : checkTreeNode 12 85 9 [1,4,0,6,0,0,3,7,0,8,2] [] [] t34200 = true := by
  decide +kernel
def t34199 : CertTree := (.dual 16 [(1,p 0x172d4916a40b51c9a239482c518828c2),(1,p 0x172d4916a40b51c99e31482c418820c2)] [])
theorem t34199_ok : checkTreeNode 12 85 9 [1,4,0,6,0,0,3,7,8,0,2] [] [] t34199 = true := by
  decide +kernel
def t34198 : CertTree := (.branch false t64056 [(2,t64057),(4,t64058),(8,t64059),(9,t64060)])
theorem t34198_ok : checkTreeNode 12 85 9 [1,4,0,6,0,8,3,7,0,0,2] [] [] t34198 = true := by
  dsimp only [t34198, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t64056_ok,t64057_ok,t64058_ok,t64059_ok,t64060_ok]
  decide +kernel
def t34197 : CertTree := (.dual 9 [(1,p 0x175cb4a05a4e44831441882c518828c2)] [])
theorem t34197_ok : checkTreeNode 12 85 9 [1,4,0,6,8,0,3,7,0,0,2] [] [] t34197 = true := by
  decide +kernel
def t34196 : CertTree := (.dual 2 [(1,p 0x174c94a07962948)] [])
theorem t34196_ok : checkTreeNode 12 85 9 [1,4,8,6,0,0,3,7,0,0,2] [] [] t34196 = true := by
  decide +kernel
def t34195 : CertTree := (.dual 48 [(2,p 0x2eb96940b49c9a2394834518828c2),(1,p 0x2eb96940949c89e31482c418820c2),(2,p 0x175cb4a089e314824418820c2),(3,p 0x5cb4a479a29481c318818c2),(1,p 0x2d4a1a294a)] [])
theorem t34195_ok : checkTreeNode 12 85 9 [1,4,0,6,0,0,3,7,0,0,2] [8] [] t34195 = true := by
  decide +kernel
def t34194 : CertTree := (.conflictDup 5 7 9 11)
theorem t34194_ok : checkTreeNode 12 85 9 [1,4,0,6,0,7,3,0,0,8,2] [] [] t34194 = true := by
  decide +kernel
def t34193 : CertTree := (.branch false t64051 [(2,t64052),(4,t64053),(7,t64054),(9,t64055)])
theorem t34193_ok : checkTreeNode 12 85 9 [1,4,0,6,0,7,3,0,8,0,2] [] [] t34193 = true := by
  dsimp only [t34193, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t64051_ok,t64052_ok,t64053_ok,t64054_ok,t64055_ok]
  decide +kernel
def t34192 : CertTree := (.branch false t64046 [(2,t64047),(4,t64048),(8,t64049),(9,t64050)])
theorem t34192_ok : checkTreeNode 12 85 9 [1,4,0,6,0,7,3,8,0,0,2] [] [] t34192 = true := by
  dsimp only [t34192, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t64046_ok,t64047_ok,t64048_ok,t64049_ok,t64050_ok]
  decide +kernel
def t34191 : CertTree := (.branch false t64041 [(2,t64042),(7,t64043),(8,t64044),(9,t64045)])
theorem t34191_ok : checkTreeNode 12 85 9 [1,4,0,6,8,7,3,0,0,0,2] [] [] t34191 = true := by
  dsimp only [t34191, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t64041_ok,t64042_ok,t64043_ok,t64044_ok,t64045_ok]
  decide +kernel
def t34190 : CertTree := (.dual 10001 [(1429,p 0x2eba64a0e21061e3148),(714,p 0x175d121071a2948),(714,p 0x5d344841c294a)] [])
theorem t34190_ok : checkTreeNode 12 85 9 [1,4,8,6,0,7,3,0,0,0,2] [] [] t34190 = true := by
  decide +kernel
def t34189 : CertTree := (.dual 48 [(2,p 0x2ebae5a0e250622394834518828c2),(1,p 0x2ebae4a0e21061e31482c418820c2),(2,p 0x2ebae420e21061e314824418820c2),(3,p 0x175d121071a29481c318818c2),(1,p 0x16a508420294a)] [])
theorem t34189_ok : checkTreeNode 12 85 9 [1,4,0,6,0,7,3,0,0,0,2] [8] [] t34189 = true := by
  decide +kernel
def t34188 : CertTree := (.branch false t64036 [(2,t64037),(5,t64038),(7,t64039),(8,t64040)])
theorem t34188_ok : checkTreeNode 12 85 9 [1,4,0,6,7,0,3,0,0,8,2] [] [] t34188 = true := by
  dsimp only [t34188, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t64036_ok,t64037_ok,t64038_ok,t64039_ok,t64040_ok]
  decide +kernel
def t34187 : CertTree := (.branch false t64031 [(2,t64032),(5,t64033),(7,t64034),(9,t64035)])
theorem t34187_ok : checkTreeNode 12 85 9 [1,4,0,6,7,0,3,0,8,0,2] [] [] t34187 = true := by
  dsimp only [t34187, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t64031_ok,t64032_ok,t64033_ok,t64034_ok,t64035_ok]
  decide +kernel
def t34186 : CertTree := (.dual 9 [(1,p 0x175cb4a05a4e44831441882c518828c2)] [])
theorem t34186_ok : checkTreeNode 12 85 9 [1,4,0,6,7,0,3,8,0,0,2] [] [] t34186 = true := by
  decide +kernel
def t34185 : CertTree := (.branch false t64026 [(2,t64027),(7,t64028),(8,t64029),(9,t64030)])
theorem t34185_ok : checkTreeNode 12 85 9 [1,4,0,6,7,8,3,0,0,0,2] [] [] t34185 = true := by
  dsimp only [t34185, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t64026_ok,t64027_ok,t64028_ok,t64029_ok,t64030_ok]
  decide +kernel
def t34184 : CertTree := (.conflictDup 0 3 3 5)
theorem t34184_ok : checkTreeNode 12 85 9 [1,4,8,6,7,0,3,0,0,0,2] [] [] t34184 = true := by
  decide +kernel
def t34183 : CertTree := (.dual 48 [(2,p 0x2ebae5a0e4c8314398834518828c2),(1,p 0x2ebae4a0e44731431882c418820c2),(2,p 0x2ebae420e447314318824418820c2),(3,p 0x175d121071e318a1c318818c2),(1,p 0x16a508420318c)] [])
theorem t34183_ok : checkTreeNode 12 85 9 [1,4,0,6,7,0,3,0,0,0,2] [8] [] t34183 = true := by
  decide +kernel
def t34158 : CertTree := (.conflictDup 6 8 8 10)
theorem t34158_ok : checkTreeNode 12 85 9 [1,0,0,0,0,3,7,5,8,4,2] [] [] t34158 = true := by
  decide +kernel
def t34157 : CertTree := (.dual 9998 [(385,p 0xb96940b49c5a4c2525227962882),(384,p 0xb96940b49c5a4c2525226962882),(385,p 0x1238a1082),(1538,p 0x38a1082)] [])
theorem t34157_ok : checkTreeNode 12 85 9 [1,0,0,0,8,3,7,5,0,4,2] [] [] t34157 = true := by
  decide +kernel
def t34156 : CertTree := (.dual 10000 [(417,p 0xb96940b49c5a4c4482907962882),(416,p 0xb96940b49c5a4c4482906922082),(417,p 0x529438a1082),(1667,p 0x38a1082)] [])
theorem t34156_ok : checkTreeNode 12 85 9 [1,0,0,8,0,3,7,5,0,4,2] [] [] t34156 = true := by
  decide +kernel
def t34155 : CertTree := (.branch false t64009 [(1,t64010),(3,t64011),(4,t64012),(8,t64013)])
theorem t34155_ok : checkTreeNode 12 85 9 [1,0,8,0,0,3,7,5,0,4,2] [] [] t34155 = true := by
  dsimp only [t34155, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t64009_ok,t64010_ok,t64011_ok,t64012_ok,t64013_ok]
  decide +kernel
def t34154 : CertTree := (.dual 9998 [(833,p 0xb96940b49c5a4c44f2c418820c2),(3334,p 0x59218c6),(833,p 0x18c6)] [])
theorem t34154_ok : checkTreeNode 12 85 9 [1,8,0,0,0,3,7,5,0,4,2] [] [] t34154 = true := by
  decide +kernel
def t34153 : CertTree := (.dual 48 [(2,p 0x172d2816938949889e6962882),(1,p 0xb96940949c79a5922082),(2,p 0x5cb4a079a4922082),(3,p 0xb4a469638e1882),(1,p 0xb10840a1082)] [])
theorem t34153_ok : checkTreeNode 12 85 9 [1,0,0,0,0,3,7,5,0,4,2] [8] [] t34153 = true := by
  decide +kernel
def t34152 : CertTree := (.dual 4 [(1,p 0x2239cc1ce51a48e1882)] [])
theorem t34152_ok : checkTreeNode 12 85 9 [1,0,0,0,7,3,0,5,8,4,2] [] [] t34152 = true := by
  decide +kernel
def t34151 : CertTree := (.dual 9998 [(385,p 0xb96940b49c5a4c2525227962882),(384,p 0xb96940b49c5a4c2525226962882),(385,p 0x1238a1082),(1538,p 0x38a1082)] [])
theorem t34151_ok : checkTreeNode 12 85 9 [1,0,0,0,7,3,8,5,0,4,2] [] [] t34151 = true := by
  decide +kernel
def t34150 : CertTree := (.branch false t64004 [(1,t64005),(2,t64006),(6,t64007),(8,t64008)])
theorem t34150_ok : checkTreeNode 12 85 9 [1,0,0,8,7,3,0,5,0,4,2] [] [] t34150 = true := by
  dsimp only [t34150, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t64004_ok,t64005_ok,t64006_ok,t64007_ok,t64008_ok]
  decide +kernel
def t34149 : CertTree := (.branch false t63999 [(1,t64000),(3,t64001),(6,t64002),(8,t64003)])
theorem t34149_ok : checkTreeNode 12 85 9 [1,0,8,0,7,3,0,5,0,4,2] [] [] t34149 = true := by
  dsimp only [t34149, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t63999_ok,t64000_ok,t64001_ok,t64002_ok,t64003_ok]
  decide +kernel
def t34148 : CertTree := (.advance 0 2 t63998)
theorem t34148_ok : checkTreeNode 12 85 9 [1,8,0,0,7,3,0,5,0,4,2] [] [] t34148 = true := by
  dsimp only [t34148, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t63998_ok]
  decide +kernel
def t34147 : CertTree := (.dual 48 [(2,p 0x172d282e49cc20e51e6962882),(1,p 0x172d282641cc1ce51a5922082),(2,p 0x172d282241cc1ce51a4922082),(3,p 0x1694911ce61638e1882),(1,p 0x39ce10840a1082)] [])
theorem t34147_ok : checkTreeNode 12 85 9 [1,0,0,0,7,3,0,5,0,4,2] [8] [] t34147 = true := by
  decide +kernel
def t34146 : CertTree := (.dual 8 [(1,p 0x2641cc3462904922082),(1,p 0x2239cc34629048a1082)] [])
theorem t34146_ok : checkTreeNode 12 85 9 [1,0,0,7,0,3,0,5,8,4,2] [] [] t34146 = true := by
  decide +kernel
def t34145 : CertTree := (.branch false t63993 [(1,t63994),(2,t63995),(4,t63996),(8,t63997)])
theorem t34145_ok : checkTreeNode 12 85 9 [1,0,0,7,0,3,8,5,0,4,2] [] [] t34145 = true := by
  dsimp only [t34145, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t63993_ok,t63994_ok,t63995_ok,t63996_ok,t63997_ok]
  decide +kernel
def t34144 : CertTree := (.branch false t63988 [(1,t63989),(2,t63990),(6,t63991),(8,t63992)])
theorem t34144_ok : checkTreeNode 12 85 9 [1,0,0,7,8,3,0,5,0,4,2] [] [] t34144 = true := by
  dsimp only [t34144, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t63988_ok,t63989_ok,t63990_ok,t63991_ok,t63992_ok]
  decide +kernel
def t34143 : CertTree := (.branch false t63983 [(1,t63984),(4,t63985),(6,t63986),(8,t63987)])
theorem t34143_ok : checkTreeNode 12 85 9 [1,0,8,7,0,3,0,5,0,4,2] [] [] t34143 = true := by
  dsimp only [t34143, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t63983_ok,t63984_ok,t63985_ok,t63986_ok,t63987_ok]
  decide +kernel
def t34142 : CertTree := (.advance 0 2 t63982)
theorem t34142_ok : checkTreeNode 12 85 9 [1,8,0,7,0,3,0,5,0,4,2] [] [] t34142 = true := by
  dsimp only [t34142, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t63982_ok]
  decide +kernel
def t34141 : CertTree := (.dual 48 [(2,p 0x172d282e49cc4472906962882),(1,p 0x172d282641cc3c62905922082),(2,p 0x172d282241cc3c62904922082),(3,p 0x2d292239cc34529038e1882),(1,p 0x39ce14a50a1082)] [])
theorem t34141_ok : checkTreeNode 12 85 9 [1,0,0,7,0,3,0,5,0,4,2] [8] [] t34141 = true := by
  decide +kernel
def t17253 : CertTree := (.branch false t34195 [(2,t34196),(4,t34197),(5,t34198),(8,t34199),(9,t34200)])
theorem t17253_ok : checkTreeNode 12 85 8 [1,4,0,6,0,0,3,7,0,0,2] [] [] t17253 = true := by
  dsimp only [t17253, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t34195_ok,t34196_ok,t34197_ok,t34198_ok,t34199_ok,t34200_ok]
  decide +kernel
def t17252 : CertTree := (.branch false t34189 [(2,t34190),(4,t34191),(7,t34192),(8,t34193),(9,t34194)])
theorem t17252_ok : checkTreeNode 12 85 8 [1,4,0,6,0,7,3,0,0,0,2] [] [] t17252 = true := by
  dsimp only [t17252, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t34189_ok,t34190_ok,t34191_ok,t34192_ok,t34193_ok,t34194_ok]
  decide +kernel
def t17251 : CertTree := (.branch false t34183 [(2,t34184),(5,t34185),(7,t34186),(8,t34187),(9,t34188)])
theorem t17251_ok : checkTreeNode 12 85 8 [1,4,0,6,7,0,3,0,0,0,2] [] [] t17251 = true := by
  dsimp only [t17251, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t34183_ok,t34184_ok,t34185_ok,t34186_ok,t34187_ok,t34188_ok]
  decide +kernel
def t17250 : CertTree := (.dual 2 [(1,p 0x5d344841c7962948)] [])
theorem t17250_ok : checkTreeNode 12 85 8 [1,4,7,6,0,0,3,0,0,0,2] [] [] t17250 = true := by
  decide +kernel
def t17249 : CertTree := (.dual 48 [(2,p 0x5d75cb41c9a2394834518828c2),(1,p 0x5d75c941c89e31482c418820c2),(2,p 0x5d75c841c89e314824418820c2),(3,p 0x5d744841c79a29481c318818c2),(1,p 0x5a9421081a294a)] [])
theorem t17249_ok : checkTreeNode 12 85 8 [1,4,0,6,0,0,3,0,0,0,2] [7] [] t17249 = true := by
  decide +kernel
def t17234 : CertTree := (.dual 10001 [(1667,p 0x4c839869a48e1882),(833,p 0x3c739869a48e1882)] [])
theorem t17234_ok : checkTreeNode 12 85 8 [1,0,0,0,0,3,0,5,7,4,2] [] [] t17234 = true := by
  decide +kernel
def t17233 : CertTree := (.branch false t34153 [(1,t34154),(2,t34155),(3,t34156),(4,t34157),(8,t34158)])
theorem t17233_ok : checkTreeNode 12 85 8 [1,0,0,0,0,3,7,5,0,4,2] [] [] t17233 = true := by
  dsimp only [t17233, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t34153_ok,t34154_ok,t34155_ok,t34156_ok,t34157_ok,t34158_ok]
  decide +kernel
def t17232 : CertTree := (.branch false t34147 [(1,t34148),(2,t34149),(3,t34150),(6,t34151),(8,t34152)])
theorem t17232_ok : checkTreeNode 12 85 8 [1,0,0,0,7,3,0,5,0,4,2] [] [] t17232 = true := by
  dsimp only [t17232, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t34147_ok,t34148_ok,t34149_ok,t34150_ok,t34151_ok,t34152_ok]
  decide +kernel
def t17231 : CertTree := (.branch false t34141 [(1,t34142),(2,t34143),(4,t34144),(6,t34145),(8,t34146)])
theorem t17231_ok : checkTreeNode 12 85 8 [1,0,0,7,0,3,0,5,0,4,2] [] [] t17231 = true := by
  dsimp only [t17231, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t34141_ok,t34142_ok,t34143_ok,t34144_ok,t34145_ok,t34146_ok]
  decide +kernel
end Pure12L85
