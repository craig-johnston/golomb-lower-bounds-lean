import Pure12L85C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000

namespace Pure12L85
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge
open LeapsInBounds.Golomb
def t206686 : CertTree := (.conflictDup 3 6 7 10)
theorem t206686_ok : checkTreeNode 12 85 15 [1,9,0,8,4,11,7,6,14,3,2] [] [] t206686 = true := by
  decide +kernel
def t206685 : CertTree := (.conflictDup 0 3 5 8)
theorem t206685_ok : checkTreeNode 12 85 15 [1,9,14,8,4,11,7,6,0,3,2] [] [] t206685 = true := by
  decide +kernel
def t206684 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t206684_ok : checkTreeNode 12 85 15 [1,9,0,8,4,11,7,6,0,3,2] [14] [] t206684 = true := by
  decide +kernel
def t206683 : CertTree := (.conflictDup 2 4 8 11)
theorem t206683_ok : checkTreeNode 12 85 15 [1,9,11,8,4,0,7,6,14,3,2] [] [] t206683 = true := by
  decide +kernel
def t206682 : CertTree := (.conflictDup 0 3 5 7)
theorem t206682_ok : checkTreeNode 12 85 15 [1,9,11,8,4,14,7,6,0,3,2] [] [] t206682 = true := by
  decide +kernel
def t206681 : CertTree := (.dual 48 [(2,p 0xb96940b49c99062873103186),(1,p 0x5cb4a04a4e4473143188),(2,p 0x2e5a504473143188),(3,p 0x2d291e318a),(1,p 0x318c)] [])
theorem t206681_ok : checkTreeNode 12 85 15 [1,9,11,8,4,0,7,6,0,3,2] [14] [] t206681 = true := by
  decide +kernel
def t206680 : CertTree := (.conflictDup 3 6 8 11)
theorem t206680_ok : checkTreeNode 12 85 15 [1,9,13,8,4,7,0,6,14,3,2] [] [] t206680 = true := by
  decide +kernel
def t206679 : CertTree := (.conflictDup 2 4 5 7)
theorem t206679_ok : checkTreeNode 12 85 15 [1,9,13,8,4,7,14,6,0,3,2] [] [] t206679 = true := by
  decide +kernel
def t206678 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c8),(1,p 0x2e5a504c839839ca),(2,p 0x2e5a5044839839ca),(3,p 0x2d292239cc),(1,p 0x39ce)] [])
theorem t206678_ok : checkTreeNode 12 85 15 [1,9,13,8,4,7,0,6,0,3,2] [14] [] t206678 = true := by
  decide +kernel
def t206677 : CertTree := (.conflictDup 3 6 8 11)
theorem t206677_ok : checkTreeNode 12 85 15 [1,9,13,7,4,8,0,6,14,3,2] [] [] t206677 = true := by
  decide +kernel
def t206676 : CertTree := (.conflictDup 2 4 6 8)
theorem t206676_ok : checkTreeNode 12 85 15 [1,9,13,7,4,8,14,6,0,3,2] [] [] t206676 = true := by
  decide +kernel
def t206675 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c8),(1,p 0x2e5a504c839839ca),(2,p 0x2e5a5044839839ca),(3,p 0x2d292239cc),(1,p 0x39ce)] [])
theorem t206675_ok : checkTreeNode 12 85 15 [1,9,13,7,4,8,0,6,0,3,2] [14] [] t206675 = true := by
  decide +kernel
def t206674 : CertTree := (.conflictDup 4 6 6 8)
theorem t206674_ok : checkTreeNode 12 85 15 [1,8,0,7,4,14,12,6,10,3,2] [] [] t206674 = true := by
  decide +kernel
def t206673 : CertTree := (.conflictDup 2 4 7 11)
theorem t206673_ok : checkTreeNode 12 85 15 [1,8,14,7,4,0,12,6,10,3,2] [] [] t206673 = true := by
  decide +kernel
def t206672 : CertTree := (.dual 48 [(2,p 0x4c8314398834518828c2),(1,p 0x44731431882c418820c2),(2,p 0x447314318824418820c2),(3,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t206672_ok : checkTreeNode 12 85 15 [1,8,0,7,4,0,12,6,10,3,2] [14] [] t206672 = true := by
  decide +kernel
def t197602 : CertTree := (.branch false t206684 [(2,t206685),(8,t206686)])
theorem t197602_ok : checkTreeNode 12 85 14 [1,9,0,8,4,11,7,6,0,3,2] [] [] t197602 = true := by
  dsimp only [t197602, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t206684_ok,t206685_ok,t206686_ok]
  decide +kernel
def t197601 : CertTree := (.branch false t206681 [(5,t206682),(8,t206683)])
theorem t197601_ok : checkTreeNode 12 85 14 [1,9,11,8,4,0,7,6,0,3,2] [] [] t197601 = true := by
  dsimp only [t197601, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t206681_ok,t206682_ok,t206683_ok]
  decide +kernel
def t197600 : CertTree := (.conflictDup 3 5 8 10)
theorem t197600_ok : checkTreeNode 12 85 14 [1,9,0,12,4,7,8,6,13,3,2] [] [] t197600 = true := by
  decide +kernel
def t197599 : CertTree := (.conflictDup 2 4 4 8)
theorem t197599_ok : checkTreeNode 12 85 14 [1,9,13,12,4,7,8,6,0,3,2] [] [] t197599 = true := by
  decide +kernel
def t197598 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t197598_ok : checkTreeNode 12 85 14 [1,9,0,12,4,7,8,6,0,3,2] [13] [] t197598 = true := by
  decide +kernel
def t197597 : CertTree := (.conflictDup 3 6 7 9)
theorem t197597_ok : checkTreeNode 12 85 14 [1,9,0,8,4,7,0,6,13,3,2] [] [] t197597 = true := by
  decide +kernel
def t197596 : CertTree := (.conflictDup 3 6 6 8)
theorem t197596_ok : checkTreeNode 12 85 14 [1,9,0,8,4,7,13,6,0,3,2] [] [] t197596 = true := by
  decide +kernel
def t197595 : CertTree := (.branch false t206678 [(6,t206679),(8,t206680)])
theorem t197595_ok : checkTreeNode 12 85 14 [1,9,13,8,4,7,0,6,0,3,2] [] [] t197595 = true := by
  dsimp only [t197595, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t206678_ok,t206679_ok,t206680_ok]
  decide +kernel
def t197594 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c834518828c2),(1,p 0x2e5a504c839839ca2c418820c2),(2,p 0x2e5a5044839839ca24418820c2),(3,p 0x2d292239cc1c318818c2),(1,p 0x39ce)] [])
theorem t197594_ok : checkTreeNode 12 85 14 [1,9,0,8,4,7,0,6,0,3,2] [13] [] t197594 = true := by
  decide +kernel
def t197593 : CertTree := (.conflictDup 0 3 8 11)
theorem t197593_ok : checkTreeNode 12 85 14 [1,9,8,12,4,7,0,6,13,3,2] [] [] t197593 = true := by
  decide +kernel
def t197592 : CertTree := (.conflictDup 2 4 5 7)
theorem t197592_ok : checkTreeNode 12 85 14 [1,9,8,12,4,7,13,6,0,3,2] [] [] t197592 = true := by
  decide +kernel
def t197591 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c8),(1,p 0x2e5a504c839839ca),(2,p 0x2e5a5044839839ca),(3,p 0x2d292239cc),(1,p 0x39ce)] [])
theorem t197591_ok : checkTreeNode 12 85 14 [1,9,8,12,4,7,0,6,0,3,2] [13] [] t197591 = true := by
  decide +kernel
def t197590 : CertTree := (.conflictDup 6 8 8 11)
theorem t197590_ok : checkTreeNode 12 85 14 [1,8,0,10,4,7,12,6,13,3,2] [] [] t197590 = true := by
  decide +kernel
def t197589 : CertTree := (.conflictDup 2 4 4 7)
theorem t197589_ok : checkTreeNode 12 85 14 [1,8,13,10,4,7,12,6,0,3,2] [] [] t197589 = true := by
  decide +kernel
def t197588 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t197588_ok : checkTreeNode 12 85 14 [1,8,0,10,4,7,12,6,0,3,2] [13] [] t197588 = true := by
  decide +kernel
def t197587 : CertTree := (.conflictDup 1 3 8 11)
theorem t197587_ok : checkTreeNode 12 85 14 [1,8,10,12,4,7,0,6,13,3,2] [] [] t197587 = true := by
  decide +kernel
def t197586 : CertTree := (.conflictDup 0 3 6 8)
theorem t197586_ok : checkTreeNode 12 85 14 [1,8,10,12,4,7,13,6,0,3,2] [] [] t197586 = true := by
  decide +kernel
def t197585 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c8),(1,p 0x2e5a504c839839ca),(2,p 0x2e5a5044839839ca),(3,p 0x2d292239cc),(1,p 0x39ce)] [])
theorem t197585_ok : checkTreeNode 12 85 14 [1,8,10,12,4,7,0,6,0,3,2] [13] [] t197585 = true := by
  decide +kernel
def t197584 : CertTree := (.conflictDup 4 6 8 11)
theorem t197584_ok : checkTreeNode 12 85 14 [1,9,0,7,4,13,8,6,12,3,2] [] [] t197584 = true := by
  decide +kernel
def t197583 : CertTree := (.conflictDup 0 3 7 11)
theorem t197583_ok : checkTreeNode 12 85 14 [1,9,13,7,4,0,8,6,12,3,2] [] [] t197583 = true := by
  decide +kernel
def t197582 : CertTree := (.dual 48 [(2,p 0x4c8314398834518828c2),(1,p 0x44731431882c418820c2),(2,p 0x447314318824418820c2),(3,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t197582_ok : checkTreeNode 12 85 14 [1,9,0,7,4,0,8,6,12,3,2] [13] [] t197582 = true := by
  decide +kernel
def t197581 : CertTree := (.conflictDup 4 6 8 10)
theorem t197581_ok : checkTreeNode 12 85 14 [1,9,0,7,4,12,8,6,13,3,2] [] [] t197581 = true := by
  decide +kernel
def t197580 : CertTree := (.conflictDup 2 4 5 7)
theorem t197580_ok : checkTreeNode 12 85 14 [1,9,13,7,4,12,8,6,0,3,2] [] [] t197580 = true := by
  decide +kernel
def t197579 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t197579_ok : checkTreeNode 12 85 14 [1,9,0,7,4,12,8,6,0,3,2] [13] [] t197579 = true := by
  decide +kernel
def t197578 : CertTree := (.conflictDup 0 3 7 10)
theorem t197578_ok : checkTreeNode 12 85 14 [1,9,12,7,4,0,8,6,13,3,2] [] [] t197578 = true := by
  decide +kernel
def t197577 : CertTree := (.conflictDup 1 3 5 7)
theorem t197577_ok : checkTreeNode 12 85 14 [1,9,12,7,4,13,8,6,0,3,2] [] [] t197577 = true := by
  decide +kernel
def t197576 : CertTree := (.dual 48 [(2,p 0xb96940b49c99062873103186),(1,p 0x5cb4a04a4e4473143188),(2,p 0x2e5a504473143188),(3,p 0x2d291e318a),(1,p 0x318c)] [])
theorem t197576_ok : checkTreeNode 12 85 14 [1,9,12,7,4,0,8,6,0,3,2] [13] [] t197576 = true := by
  decide +kernel
def t197575 : CertTree := (.conflictDup 3 6 7 9)
theorem t197575_ok : checkTreeNode 12 85 14 [1,9,0,7,4,8,0,6,13,3,2] [] [] t197575 = true := by
  decide +kernel
def t197574 : CertTree := (.conflictDup 3 6 6 8)
theorem t197574_ok : checkTreeNode 12 85 14 [1,9,0,7,4,8,13,6,0,3,2] [] [] t197574 = true := by
  decide +kernel
def t197573 : CertTree := (.branch false t206675 [(6,t206676),(8,t206677)])
theorem t197573_ok : checkTreeNode 12 85 14 [1,9,13,7,4,8,0,6,0,3,2] [] [] t197573 = true := by
  dsimp only [t197573, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t206675_ok,t206676_ok,t206677_ok]
  decide +kernel
def t197572 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c834518828c2),(1,p 0x2e5a504c839839ca2c418820c2),(2,p 0x2e5a5044839839ca24418820c2),(3,p 0x2d292239cc1c318818c2),(1,p 0x39ce)] [])
theorem t197572_ok : checkTreeNode 12 85 14 [1,9,0,7,4,8,0,6,0,3,2] [13] [] t197572 = true := by
  decide +kernel
def t197571 : CertTree := (.branch false t206672 [(2,t206673),(5,t206674)])
theorem t197571_ok : checkTreeNode 12 85 14 [1,8,0,7,4,0,12,6,10,3,2] [] [] t197571 = true := by
  dsimp only [t197571, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t206672_ok,t206673_ok,t206674_ok]
  decide +kernel
def t197570 : CertTree := (.conflictDup 4 6 8 11)
theorem t197570_ok : checkTreeNode 12 85 14 [1,8,0,7,4,13,10,6,12,3,2] [] [] t197570 = true := by
  decide +kernel
def t197569 : CertTree := (.conflictDup 1 3 7 10)
theorem t197569_ok : checkTreeNode 12 85 14 [1,8,13,7,4,0,10,6,12,3,2] [] [] t197569 = true := by
  decide +kernel
def t197568 : CertTree := (.dual 48 [(2,p 0x4c8314398834518828c2),(1,p 0x44731431882c418820c2),(2,p 0x447314318824418820c2),(3,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t197568_ok : checkTreeNode 12 85 14 [1,8,0,7,4,0,10,6,12,3,2] [13] [] t197568 = true := by
  decide +kernel
def t197567 : CertTree := (.conflictDup 6 8 8 10)
theorem t197567_ok : checkTreeNode 12 85 14 [1,8,12,7,4,0,10,6,13,3,2] [] [] t197567 = true := by
  decide +kernel
def t197566 : CertTree := (.conflictDup 2 5 5 7)
theorem t197566_ok : checkTreeNode 12 85 14 [1,8,12,7,4,13,10,6,0,3,2] [] [] t197566 = true := by
  decide +kernel
def t197565 : CertTree := (.dual 48 [(2,p 0xb96940b49c99062873103186),(1,p 0x5cb4a04a4e4473143188),(2,p 0x2e5a504473143188),(3,p 0x2d291e318a),(1,p 0x318c)] [])
theorem t197565_ok : checkTreeNode 12 85 14 [1,8,12,7,4,0,10,6,0,3,2] [13] [] t197565 = true := by
  decide +kernel
def t197564 : CertTree := (.conflictDup 6 8 8 11)
theorem t197564_ok : checkTreeNode 12 85 14 [1,8,0,7,4,10,12,6,13,3,2] [] [] t197564 = true := by
  decide +kernel
def t197563 : CertTree := (.conflictDup 1 4 5 8)
theorem t197563_ok : checkTreeNode 12 85 14 [1,8,13,7,4,10,12,6,0,3,2] [] [] t197563 = true := by
  decide +kernel
def t197562 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t197562_ok : checkTreeNode 12 85 14 [1,8,0,7,4,10,12,6,0,3,2] [13] [] t197562 = true := by
  decide +kernel
def t178032 : CertTree := (.advance 6 8 t197602)
theorem t178032_ok : checkTreeNode 12 85 13 [1,9,0,8,4,11,7,6,0,3,2] [] [] t178032 = true := by
  dsimp only [t178032, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t197602_ok]
  decide +kernel
def t178031 : CertTree := (.advance 6 8 t197601)
theorem t178031_ok : checkTreeNode 12 85 13 [1,9,11,8,4,0,7,6,0,3,2] [] [] t178031 = true := by
  dsimp only [t178031, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t197601_ok]
  decide +kernel
def t178030 : CertTree := (.conflictDup 1 3 8 11)
theorem t178030_ok : checkTreeNode 12 85 13 [1,9,8,11,4,0,7,6,12,3,2] [] [] t178030 = true := by
  decide +kernel
def t178029 : CertTree := (.conflictDup 2 4 5 7)
theorem t178029_ok : checkTreeNode 12 85 13 [1,9,8,11,4,12,7,6,0,3,2] [] [] t178029 = true := by
  decide +kernel
def t178028 : CertTree := (.dual 48 [(2,p 0xb96940b49c99062873103186),(1,p 0x5cb4a04a4e4473143188),(2,p 0x2e5a504473143188),(3,p 0x2d291e318a),(1,p 0x318c)] [])
theorem t178028_ok : checkTreeNode 12 85 13 [1,9,8,11,4,0,7,6,0,3,2] [12] [] t178028 = true := by
  decide +kernel
def t178027 : CertTree := (.conflictDup 5 7 8 11)
theorem t178027_ok : checkTreeNode 12 85 13 [1,8,0,11,4,10,7,6,12,3,2] [] [] t178027 = true := by
  decide +kernel
def t178026 : CertTree := (.conflictDup 2 4 5 8)
theorem t178026_ok : checkTreeNode 12 85 13 [1,8,12,11,4,10,7,6,0,3,2] [] [] t178026 = true := by
  decide +kernel
def t178025 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t178025_ok : checkTreeNode 12 85 13 [1,8,0,11,4,10,7,6,0,3,2] [12] [] t178025 = true := by
  decide +kernel
def t178024 : CertTree := (.conflictDup 5 7 8 11)
theorem t178024_ok : checkTreeNode 12 85 13 [1,8,11,0,4,10,7,6,12,3,2] [] [] t178024 = true := by
  decide +kernel
def t178023 : CertTree := (.conflictDup 2 4 5 8)
theorem t178023_ok : checkTreeNode 12 85 13 [1,8,11,12,4,10,7,6,0,3,2] [] [] t178023 = true := by
  decide +kernel
def t178022 : CertTree := (.dual 48 [(2,p 0x172d2816938949878c41852082902),(1,p 0xb96940949c68a41842082102),(2,p 0x5cb4a068841842082102),(3,p 0xb4a42908),(1,p 0x2108)] [])
theorem t178022_ok : checkTreeNode 12 85 13 [1,8,11,0,4,10,7,6,0,3,2] [12] [] t178022 = true := by
  decide +kernel
def t178021 : CertTree := (.conflictDup 4 6 8 10)
theorem t178021_ok : checkTreeNode 12 85 13 [1,8,0,10,4,11,7,6,12,3,2] [] [] t178021 = true := by
  decide +kernel
def t178020 : CertTree := (.conflictDup 2 4 4 7)
theorem t178020_ok : checkTreeNode 12 85 13 [1,8,12,10,4,11,7,6,0,3,2] [] [] t178020 = true := by
  decide +kernel
def t178019 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t178019_ok : checkTreeNode 12 85 13 [1,8,0,10,4,11,7,6,0,3,2] [12] [] t178019 = true := by
  decide +kernel
def t178018 : CertTree := (.conflictDup 2 4 7 10)
theorem t178018_ok : checkTreeNode 12 85 13 [1,8,11,10,4,0,7,6,12,3,2] [] [] t178018 = true := by
  decide +kernel
def t178017 : CertTree := (.conflictDup 2 5 5 8)
theorem t178017_ok : checkTreeNode 12 85 13 [1,8,11,10,4,12,7,6,0,3,2] [] [] t178017 = true := by
  decide +kernel
def t178016 : CertTree := (.dual 48 [(2,p 0xb96940b49c99062873103186),(1,p 0x5cb4a04a4e4473143188),(2,p 0x2e5a504473143188),(3,p 0x2d291e318a),(1,p 0x318c)] [])
theorem t178016_ok : checkTreeNode 12 85 13 [1,8,11,10,4,0,7,6,0,3,2] [12] [] t178016 = true := by
  decide +kernel
def t178015 : CertTree := (.conflictDup 3 5 8 10)
theorem t178015_ok : checkTreeNode 12 85 13 [1,8,10,11,4,0,7,6,12,3,2] [] [] t178015 = true := by
  decide +kernel
def t178014 : CertTree := (.conflictDup 2 5 5 8)
theorem t178014_ok : checkTreeNode 12 85 13 [1,8,10,11,4,12,7,6,0,3,2] [] [] t178014 = true := by
  decide +kernel
def t178013 : CertTree := (.dual 48 [(2,p 0xb96940b49c99062873103186),(1,p 0x5cb4a04a4e4473143188),(2,p 0x2e5a504473143188),(3,p 0x2d291e318a),(1,p 0x318c)] [])
theorem t178013_ok : checkTreeNode 12 85 13 [1,8,10,11,4,0,7,6,0,3,2] [12] [] t178013 = true := by
  decide +kernel
def t178012 : CertTree := (.conflictDup 5 7 8 10)
theorem t178012_ok : checkTreeNode 12 85 13 [1,9,0,0,4,7,8,6,12,3,2] [] [] t178012 = true := by
  decide +kernel
def t178011 : CertTree := (.branch false t197598 [(2,t197599),(8,t197600)])
theorem t178011_ok : checkTreeNode 12 85 13 [1,9,0,12,4,7,8,6,0,3,2] [] [] t178011 = true := by
  dsimp only [t178011, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t197598_ok,t197599_ok,t197600_ok]
  decide +kernel
def t178010 : CertTree := (.conflictDup 1 3 5 8)
theorem t178010_ok : checkTreeNode 12 85 13 [1,9,12,0,4,7,8,6,0,3,2] [] [] t178010 = true := by
  decide +kernel
def t178009 : CertTree := (.dual 48 [(2,p 0x2e5a502d2712930f34518828c2),(1,p 0x172d2812938d2c418820c2),(2,p 0xb96940d24418820c2),(3,p 0x16948b1c318818c2),(1,p 0x2108)] [])
theorem t178009_ok : checkTreeNode 12 85 13 [1,9,0,0,4,7,8,6,0,3,2] [12] [] t178009 = true := by
  decide +kernel
def t178008 : CertTree := (.branch false t197594 [(2,t197595),(6,t197596),(8,t197597)])
theorem t178008_ok : checkTreeNode 12 85 13 [1,9,0,8,4,7,0,6,0,3,2] [] [] t178008 = true := by
  dsimp only [t178008, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t197594_ok,t197595_ok,t197596_ok,t197597_ok]
  decide +kernel
def t178007 : CertTree := (.conflictDup 1 3 8 11)
theorem t178007_ok : checkTreeNode 12 85 13 [1,9,8,0,4,7,0,6,12,3,2] [] [] t178007 = true := by
  decide +kernel
def t178006 : CertTree := (.conflictDup 0 3 6 8)
theorem t178006_ok : checkTreeNode 12 85 13 [1,9,8,0,4,7,12,6,0,3,2] [] [] t178006 = true := by
  decide +kernel
def t178005 : CertTree := (.branch false t197591 [(6,t197592),(8,t197593)])
theorem t178005_ok : checkTreeNode 12 85 13 [1,9,8,12,4,7,0,6,0,3,2] [] [] t178005 = true := by
  dsimp only [t178005, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t197591_ok,t197592_ok,t197593_ok]
  decide +kernel
def t178004 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839478c41852082902),(1,p 0x5cb4a0990730739468a41842082102),(2,p 0x5cb4a0890730739468841842082102),(3,p 0x5a524473982908),(1,p 0x739c2108)] [])
theorem t178004_ok : checkTreeNode 12 85 13 [1,9,8,0,4,7,0,6,0,3,2] [12] [] t178004 = true := by
  decide +kernel
def t178003 : CertTree := (.conflictDup 5 7 8 11)
theorem t178003_ok : checkTreeNode 12 85 13 [1,8,0,0,4,7,10,6,12,3,2] [] [] t178003 = true := by
  decide +kernel
def t178002 : CertTree := (.conflictDup 3 5 6 8)
theorem t178002_ok : checkTreeNode 12 85 13 [1,8,0,12,4,7,10,6,0,3,2] [] [] t178002 = true := by
  decide +kernel
def t178001 : CertTree := (.conflictDup 0 3 4 7)
theorem t178001_ok : checkTreeNode 12 85 13 [1,8,12,0,4,7,10,6,0,3,2] [] [] t178001 = true := by
  decide +kernel
def t178000 : CertTree := (.dual 48 [(2,p 0x2e5a502d2712930f34518828c2),(1,p 0x172d2812938d2c418820c2),(2,p 0xb96940d24418820c2),(3,p 0x16948b1c318818c2),(1,p 0x2108)] [])
theorem t178000_ok : checkTreeNode 12 85 13 [1,8,0,0,4,7,10,6,0,3,2] [12] [] t178000 = true := by
  decide +kernel
def t177999 : CertTree := (.conflictDup 3 6 7 10)
theorem t177999_ok : checkTreeNode 12 85 13 [1,8,0,10,4,7,0,6,12,3,2] [] [] t177999 = true := by
  decide +kernel
def t177998 : CertTree := (.branch false t197588 [(2,t197589),(8,t197590)])
theorem t177998_ok : checkTreeNode 12 85 13 [1,8,0,10,4,7,12,6,0,3,2] [] [] t177998 = true := by
  dsimp only [t177998, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t197588_ok,t197589_ok,t197590_ok]
  decide +kernel
def t177997 : CertTree := (.conflictDup 0 3 3 6)
theorem t177997_ok : checkTreeNode 12 85 13 [1,8,12,10,4,7,0,6,0,3,2] [] [] t177997 = true := by
  decide +kernel
def t177996 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c834518828c2),(1,p 0x2e5a504c839839ca2c418820c2),(2,p 0x2e5a5044839839ca24418820c2),(3,p 0x2d292239cc1c318818c2),(1,p 0x39ce)] [])
theorem t177996_ok : checkTreeNode 12 85 13 [1,8,0,10,4,7,0,6,0,3,2] [12] [] t177996 = true := by
  decide +kernel
def t177995 : CertTree := (.conflictDup 1 3 7 9)
theorem t177995_ok : checkTreeNode 12 85 13 [1,8,10,0,4,7,0,6,12,3,2] [] [] t177995 = true := by
  decide +kernel
def t177994 : CertTree := (.conflictDup 1 3 6 8)
theorem t177994_ok : checkTreeNode 12 85 13 [1,8,10,0,4,7,12,6,0,3,2] [] [] t177994 = true := by
  decide +kernel
def t177993 : CertTree := (.branch false t197585 [(6,t197586),(8,t197587)])
theorem t177993_ok : checkTreeNode 12 85 13 [1,8,10,12,4,7,0,6,0,3,2] [] [] t177993 = true := by
  dsimp only [t177993, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t197585_ok,t197586_ok,t197587_ok]
  decide +kernel
def t177992 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839478c41852082902),(1,p 0x5cb4a0990730739468a41842082102),(2,p 0x5cb4a0890730739468841842082102),(3,p 0x5a524473982908),(1,p 0x739c2108)] [])
theorem t177992_ok : checkTreeNode 12 85 13 [1,8,10,0,4,7,0,6,0,3,2] [12] [] t177992 = true := by
  decide +kernel
def t177991 : CertTree := (.branch false t197582 [(2,t197583),(5,t197584)])
theorem t177991_ok : checkTreeNode 12 85 13 [1,9,0,7,4,0,8,6,12,3,2] [] [] t177991 = true := by
  dsimp only [t177991, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t197582_ok,t197583_ok,t197584_ok]
  decide +kernel
def t177990 : CertTree := (.branch false t197579 [(2,t197580),(8,t197581)])
theorem t177990_ok : checkTreeNode 12 85 13 [1,9,0,7,4,12,8,6,0,3,2] [] [] t177990 = true := by
  dsimp only [t177990, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t197579_ok,t197580_ok,t197581_ok]
  decide +kernel
def t177989 : CertTree := (.branch false t197576 [(5,t197577),(8,t197578)])
theorem t177989_ok : checkTreeNode 12 85 13 [1,9,12,7,4,0,8,6,0,3,2] [] [] t177989 = true := by
  dsimp only [t177989, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t197576_ok,t197577_ok,t197578_ok]
  decide +kernel
def t177988 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e4c8314398834518828c2),(1,p 0x5cb4a04a4e44731431882c418820c2),(2,p 0x2e5a50447314318824418820c2),(3,p 0x2d291e318a1c318818c2),(1,p 0x318c)] [])
theorem t177988_ok : checkTreeNode 12 85 13 [1,9,0,7,4,0,8,6,0,3,2] [12] [] t177988 = true := by
  decide +kernel
def t177987 : CertTree := (.branch false t197572 [(2,t197573),(6,t197574),(8,t197575)])
theorem t177987_ok : checkTreeNode 12 85 13 [1,9,0,7,4,8,0,6,0,3,2] [] [] t177987 = true := by
  dsimp only [t177987, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t197572_ok,t197573_ok,t197574_ok,t197575_ok]
  decide +kernel
def t177986 : CertTree := (.advance 8 10 t197571)
theorem t177986_ok : checkTreeNode 12 85 13 [1,8,0,7,4,0,12,6,10,3,2] [] [] t177986 = true := by
  dsimp only [t177986, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t197571_ok]
  decide +kernel
def t177985 : CertTree := (.conflictDup 4 6 7 9)
theorem t177985_ok : checkTreeNode 12 85 13 [1,8,0,7,4,12,0,6,10,3,2] [] [] t177985 = true := by
  decide +kernel
def t177984 : CertTree := (.conflictDup 0 3 7 11)
theorem t177984_ok : checkTreeNode 12 85 13 [1,8,12,7,4,0,0,6,10,3,2] [] [] t177984 = true := by
  decide +kernel
def t177983 : CertTree := (.dual 48 [(2,p 0x174c8314398834518828c2),(1,p 0x1344731431882c418820c2),(2,p 0x11447314318824418820c2),(3,p 0x89e318a1c318818c2),(1,p 0x1e318c)] [])
theorem t177983_ok : checkTreeNode 12 85 13 [1,8,0,7,4,0,0,6,10,3,2] [12] [] t177983 = true := by
  decide +kernel
def t177982 : CertTree := (.branch false t197568 [(2,t197569),(5,t197570)])
theorem t177982_ok : checkTreeNode 12 85 13 [1,8,0,7,4,0,10,6,12,3,2] [] [] t177982 = true := by
  dsimp only [t177982, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t197568_ok,t197569_ok,t197570_ok]
  decide +kernel
def t177981 : CertTree := (.conflictDup 4 6 6 8)
theorem t177981_ok : checkTreeNode 12 85 13 [1,8,0,7,4,12,10,6,0,3,2] [] [] t177981 = true := by
  decide +kernel
def t177980 : CertTree := (.branch false t197565 [(5,t197566),(8,t197567)])
theorem t177980_ok : checkTreeNode 12 85 13 [1,8,12,7,4,0,10,6,0,3,2] [] [] t177980 = true := by
  dsimp only [t177980, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t197565_ok,t197566_ok,t197567_ok]
  decide +kernel
def t177979 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e4c8314398834518828c2),(1,p 0x5cb4a04a4e44731431882c418820c2),(2,p 0x2e5a50447314318824418820c2),(3,p 0x2d291e318a1c318818c2),(1,p 0x318c)] [])
theorem t177979_ok : checkTreeNode 12 85 13 [1,8,0,7,4,0,10,6,0,3,2] [12] [] t177979 = true := by
  decide +kernel
def t177978 : CertTree := (.conflictDup 3 6 7 10)
theorem t177978_ok : checkTreeNode 12 85 13 [1,8,0,7,4,10,0,6,12,3,2] [] [] t177978 = true := by
  decide +kernel
def t177977 : CertTree := (.branch false t197562 [(2,t197563),(8,t197564)])
theorem t177977_ok : checkTreeNode 12 85 13 [1,8,0,7,4,10,12,6,0,3,2] [] [] t177977 = true := by
  dsimp only [t177977, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t197562_ok,t197563_ok,t197564_ok]
  decide +kernel
def t177976 : CertTree := (.conflictDup 0 3 3 6)
theorem t177976_ok : checkTreeNode 12 85 13 [1,8,12,7,4,10,0,6,0,3,2] [] [] t177976 = true := by
  decide +kernel
def t177975 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c834518828c2),(1,p 0x2e5a504c839839ca2c418820c2),(2,p 0x2e5a5044839839ca24418820c2),(3,p 0x2d292239cc1c318818c2),(1,p 0x39ce)] [])
theorem t177975_ok : checkTreeNode 12 85 13 [1,8,0,7,4,10,0,6,0,3,2] [12] [] t177975 = true := by
  decide +kernel
def t177974 : CertTree := (.conflictDup 2 4 8 11)
theorem t177974_ok : checkTreeNode 12 85 13 [1,8,10,7,4,0,0,6,12,3,2] [] [] t177974 = true := by
  decide +kernel
def t177973 : CertTree := (.conflictDup 1 3 6 8)
theorem t177973_ok : checkTreeNode 12 85 13 [1,8,10,7,4,0,12,6,0,3,2] [] [] t177973 = true := by
  decide +kernel
def t177972 : CertTree := (.dual 6 [(1,p 0x2e5a5044839839ca)] [])
theorem t177972_ok : checkTreeNode 12 85 13 [1,8,10,7,4,12,0,6,0,3,2] [] [] t177972 = true := by
  decide +kernel
def t177971 : CertTree := (.dual 48 [(2,p 0x172d282e99062873103186),(1,p 0xb9694134473143188),(2,p 0xb9694114473143188),(3,p 0xb4a489e318a),(1,p 0x1e318c)] [])
theorem t177971_ok : checkTreeNode 12 85 13 [1,8,10,7,4,0,0,6,0,3,2] [12] [] t177971 = true := by
  decide +kernel
def t145158 : CertTree := (.dual 48 [(2,p 0xf34518828c2),(1,p 0xd2c418820c2),(2,p 0xd24418820c2),(3,p 0xb1c318818c2),(1,p 0x2108)] [])
theorem t145158_ok : checkTreeNode 12 85 12 [1,9,0,0,4,8,7,6,11,3,2] [] [] t145158 = true := by
  decide +kernel
def t145157 : CertTree := (.conflictDup 3 5 5 7)
theorem t145157_ok : checkTreeNode 12 85 12 [1,9,0,11,4,8,7,6,0,3,2] [] [] t145157 = true := by
  decide +kernel
def t145156 : CertTree := (.conflictDup 0 3 5 8)
theorem t145156_ok : checkTreeNode 12 85 12 [1,9,11,0,4,8,7,6,0,3,2] [] [] t145156 = true := by
  decide +kernel
def t145155 : CertTree := (.dual 48 [(2,p 0x2e5a502d2712930f34518828c2),(1,p 0x172d2812938d2c418820c2),(2,p 0xb96940d24418820c2),(3,p 0x16948b1c318818c2),(1,p 0x2108)] [])
theorem t145155_ok : checkTreeNode 12 85 12 [1,9,0,0,4,8,7,6,0,3,2] [11] [] t145155 = true := by
  decide +kernel
def t145154 : CertTree := (.dual 16 [(1,p 0x44831439882c518828c2),(1,p 0x44831439882c418820c2)] [])
theorem t145154_ok : checkTreeNode 12 85 12 [1,9,0,8,4,0,7,6,11,3,2] [] [] t145154 = true := by
  decide +kernel
def t145153 : CertTree := (.advance 3 5 t178032)
theorem t145153_ok : checkTreeNode 12 85 12 [1,9,0,8,4,11,7,6,0,3,2] [] [] t145153 = true := by
  dsimp only [t145153, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t178032_ok]
  decide +kernel
def t145152 : CertTree := (.advance 3 5 t178031)
theorem t145152_ok : checkTreeNode 12 85 12 [1,9,11,8,4,0,7,6,0,3,2] [] [] t145152 = true := by
  dsimp only [t145152, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t178031_ok]
  decide +kernel
def t145151 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e4c8314398834518828c2),(1,p 0x5cb4a04a4e44731431882c418820c2),(2,p 0x2e5a50447314318824418820c2),(3,p 0x2d291e318a1c318818c2),(1,p 0x318c)] [])
theorem t145151_ok : checkTreeNode 12 85 12 [1,9,0,8,4,0,7,6,0,3,2] [11] [] t145151 = true := by
  decide +kernel
def t145150 : CertTree := (.conflictDup 1 3 7 9)
theorem t145150_ok : checkTreeNode 12 85 12 [1,9,8,0,4,0,7,6,11,3,2] [] [] t145150 = true := by
  decide +kernel
def t145149 : CertTree := (.conflictDup 0 3 5 7)
theorem t145149_ok : checkTreeNode 12 85 12 [1,9,8,0,4,11,7,6,0,3,2] [] [] t145149 = true := by
  decide +kernel
def t145148 : CertTree := (.branch false t178028 [(5,t178029),(8,t178030)])
theorem t145148_ok : checkTreeNode 12 85 12 [1,9,8,11,4,0,7,6,0,3,2] [] [] t145148 = true := by
  dsimp only [t145148, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t178028_ok,t178029_ok,t178030_ok]
  decide +kernel
def t145147 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e4c831478c41852082902),(1,p 0x5cb4a04a4e44731468a41842082102),(2,p 0x2e5a5044731468841842082102),(3,p 0x5a523c63142908),(1,p 0x63182108)] [])
theorem t145147_ok : checkTreeNode 12 85 12 [1,9,8,0,4,0,7,6,0,3,2] [11] [] t145147 = true := by
  decide +kernel
def t145146 : CertTree := (.conflictDup 4 6 8 10)
theorem t145146_ok : checkTreeNode 12 85 12 [1,8,0,0,4,10,7,6,11,3,2] [] [] t145146 = true := by
  decide +kernel
def t145145 : CertTree := (.branch false t178025 [(2,t178026),(8,t178027)])
theorem t145145_ok : checkTreeNode 12 85 12 [1,8,0,11,4,10,7,6,0,3,2] [] [] t145145 = true := by
  dsimp only [t145145, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t178025_ok,t178026_ok,t178027_ok]
  decide +kernel
def t145144 : CertTree := (.branch false t178022 [(3,t178023),(8,t178024)])
theorem t145144_ok : checkTreeNode 12 85 12 [1,8,11,0,4,10,7,6,0,3,2] [] [] t145144 = true := by
  dsimp only [t145144, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t178022_ok,t178023_ok,t178024_ok]
  decide +kernel
def t145143 : CertTree := (.dual 48 [(2,p 0x2e5a502d2712930f34518828c2),(1,p 0x172d2812938d2c418820c2),(2,p 0xb96940d24418820c2),(3,p 0x16948b1c318818c2),(1,p 0x2108)] [])
theorem t145143_ok : checkTreeNode 12 85 12 [1,8,0,0,4,10,7,6,0,3,2] [11] [] t145143 = true := by
  decide +kernel
def t145142 : CertTree := (.conflictDup 3 5 8 10)
theorem t145142_ok : checkTreeNode 12 85 12 [1,8,0,10,4,0,7,6,11,3,2] [] [] t145142 = true := by
  decide +kernel
def t145141 : CertTree := (.branch false t178019 [(2,t178020),(8,t178021)])
theorem t145141_ok : checkTreeNode 12 85 12 [1,8,0,10,4,11,7,6,0,3,2] [] [] t145141 = true := by
  dsimp only [t145141, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t178019_ok,t178020_ok,t178021_ok]
  decide +kernel
def t145140 : CertTree := (.branch false t178016 [(5,t178017),(8,t178018)])
theorem t145140_ok : checkTreeNode 12 85 12 [1,8,11,10,4,0,7,6,0,3,2] [] [] t145140 = true := by
  dsimp only [t145140, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t178016_ok,t178017_ok,t178018_ok]
  decide +kernel
def t145139 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e4c8314398834518828c2),(1,p 0x5cb4a04a4e44731431882c418820c2),(2,p 0x2e5a50447314318824418820c2),(3,p 0x2d291e318a1c318818c2),(1,p 0x318c)] [])
theorem t145139_ok : checkTreeNode 12 85 12 [1,8,0,10,4,0,7,6,0,3,2] [11] [] t145139 = true := by
  decide +kernel
def t145138 : CertTree := (.dual 3 [(1,p 0xf18c5162106)] [])
theorem t145138_ok : checkTreeNode 12 85 12 [1,8,10,0,4,0,7,6,11,3,2] [] [] t145138 = true := by
  decide +kernel
def t145137 : CertTree := (.conflictDup 1 3 5 7)
theorem t145137_ok : checkTreeNode 12 85 12 [1,8,10,0,4,11,7,6,0,3,2] [] [] t145137 = true := by
  decide +kernel
def t145136 : CertTree := (.branch false t178013 [(5,t178014),(8,t178015)])
theorem t145136_ok : checkTreeNode 12 85 12 [1,8,10,11,4,0,7,6,0,3,2] [] [] t145136 = true := by
  dsimp only [t145136, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t178013_ok,t178014_ok,t178015_ok]
  decide +kernel
def t145135 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e4c831478c41852082902),(1,p 0x5cb4a04a4e44731468a41842082102),(2,p 0x2e5a5044731468841842082102),(3,p 0x5a523c63142908),(1,p 0x63182108)] [])
theorem t145135_ok : checkTreeNode 12 85 12 [1,8,10,0,4,0,7,6,0,3,2] [11] [] t145135 = true := by
  decide +kernel
def t145134 : CertTree := (.branch false t178009 [(2,t178010),(3,t178011),(8,t178012)])
theorem t145134_ok : checkTreeNode 12 85 12 [1,9,0,0,4,7,8,6,0,3,2] [] [] t145134 = true := by
  dsimp only [t145134, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t178009_ok,t178010_ok,t178011_ok,t178012_ok]
  decide +kernel
def t145133 : CertTree := (.advance 3 5 t178008)
theorem t145133_ok : checkTreeNode 12 85 12 [1,9,0,8,4,7,0,6,0,3,2] [] [] t145133 = true := by
  dsimp only [t145133, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t178008_ok]
  decide +kernel
def t145132 : CertTree := (.branch false t178004 [(3,t178005),(6,t178006),(8,t178007)])
theorem t145132_ok : checkTreeNode 12 85 12 [1,9,8,0,4,7,0,6,0,3,2] [] [] t145132 = true := by
  dsimp only [t145132, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t178004_ok,t178005_ok,t178006_ok,t178007_ok]
  decide +kernel
def t145131 : CertTree := (.branch false t178000 [(2,t178001),(3,t178002),(8,t178003)])
theorem t145131_ok : checkTreeNode 12 85 12 [1,8,0,0,4,7,10,6,0,3,2] [] [] t145131 = true := by
  dsimp only [t145131, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t178000_ok,t178001_ok,t178002_ok,t178003_ok]
  decide +kernel
def t145130 : CertTree := (.branch false t177996 [(2,t177997),(6,t177998),(8,t177999)])
theorem t145130_ok : checkTreeNode 12 85 12 [1,8,0,10,4,7,0,6,0,3,2] [] [] t145130 = true := by
  dsimp only [t145130, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t177996_ok,t177997_ok,t177998_ok,t177999_ok]
  decide +kernel
def t145129 : CertTree := (.branch false t177992 [(3,t177993),(6,t177994),(8,t177995)])
theorem t145129_ok : checkTreeNode 12 85 12 [1,8,10,0,4,7,0,6,0,3,2] [] [] t145129 = true := by
  dsimp only [t145129, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t177992_ok,t177993_ok,t177994_ok,t177995_ok]
  decide +kernel
def t145128 : CertTree := (.branch false t177988 [(2,t177989),(5,t177990),(8,t177991)])
theorem t145128_ok : checkTreeNode 12 85 12 [1,9,0,7,4,0,8,6,0,3,2] [] [] t145128 = true := by
  dsimp only [t145128, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t177988_ok,t177989_ok,t177990_ok,t177991_ok]
  decide +kernel
def t145127 : CertTree := (.advance 4 6 t177987)
theorem t145127_ok : checkTreeNode 12 85 12 [1,9,0,7,4,8,0,6,0,3,2] [] [] t145127 = true := by
  dsimp only [t145127, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t177987_ok]
  decide +kernel
def t145126 : CertTree := (.branch false t177983 [(2,t177984),(5,t177985),(6,t177986)])
theorem t145126_ok : checkTreeNode 12 85 12 [1,8,0,7,4,0,0,6,10,3,2] [] [] t145126 = true := by
  dsimp only [t145126, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t177983_ok,t177984_ok,t177985_ok,t177986_ok]
  decide +kernel
def t145125 : CertTree := (.branch false t177979 [(2,t177980),(5,t177981),(8,t177982)])
theorem t145125_ok : checkTreeNode 12 85 12 [1,8,0,7,4,0,10,6,0,3,2] [] [] t145125 = true := by
  dsimp only [t145125, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t177979_ok,t177980_ok,t177981_ok,t177982_ok]
  decide +kernel
def t145124 : CertTree := (.branch false t177975 [(2,t177976),(6,t177977),(8,t177978)])
theorem t145124_ok : checkTreeNode 12 85 12 [1,8,0,7,4,10,0,6,0,3,2] [] [] t145124 = true := by
  dsimp only [t145124, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t177975_ok,t177976_ok,t177977_ok,t177978_ok]
  decide +kernel
def t145123 : CertTree := (.branch false t177971 [(5,t177972),(6,t177973),(8,t177974)])
theorem t145123_ok : checkTreeNode 12 85 12 [1,8,10,7,4,0,0,6,0,3,2] [] [] t145123 = true := by
  dsimp only [t145123, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t177971_ok,t177972_ok,t177973_ok,t177974_ok]
  decide +kernel
def t105821 : CertTree := (.conflictDup 5 7 8 11)
theorem t105821_ok : checkTreeNode 12 85 11 [1,0,9,0,4,8,7,6,10,3,2] [] [] t105821 = true := by
  decide +kernel
def t105820 : CertTree := (.conflictDup 2 4 4 7)
theorem t105820_ok : checkTreeNode 12 85 11 [1,0,9,10,4,8,7,6,0,3,2] [] [] t105820 = true := by
  decide +kernel
def t105819 : CertTree := (.conflictDup 1 3 4 7)
theorem t105819_ok : checkTreeNode 12 85 11 [1,10,9,0,4,8,7,6,0,3,2] [] [] t105819 = true := by
  decide +kernel
def t105818 : CertTree := (.dual 48 [(2,p 0x2e5a502d2712930f1883162882),(1,p 0x172d2812938d1483122082),(2,p 0xb96940d1083122082),(3,p 0x5a5214840e1882),(1,p 0x10840a1082)] [])
theorem t105818_ok : checkTreeNode 12 85 11 [1,0,9,0,4,8,7,6,0,3,2] [10] [] t105818 = true := by
  decide +kernel
def t105817 : CertTree := (.branch false t145155 [(2,t145156),(3,t145157),(8,t145158)])
theorem t105817_ok : checkTreeNode 12 85 11 [1,9,0,0,4,8,7,6,0,3,2] [] [] t105817 = true := by
  dsimp only [t105817, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t145155_ok,t145156_ok,t145157_ok,t145158_ok]
  decide +kernel
def t105816 : CertTree := (.branch false t145151 [(2,t145152),(5,t145153),(8,t145154)])
theorem t105816_ok : checkTreeNode 12 85 11 [1,9,0,8,4,0,7,6,0,3,2] [] [] t105816 = true := by
  dsimp only [t105816, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t145151_ok,t145152_ok,t145153_ok,t145154_ok]
  decide +kernel
def t105815 : CertTree := (.branch false t145147 [(3,t145148),(5,t145149),(8,t145150)])
theorem t105815_ok : checkTreeNode 12 85 11 [1,9,8,0,4,0,7,6,0,3,2] [] [] t105815 = true := by
  dsimp only [t105815, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t145147_ok,t145148_ok,t145149_ok,t145150_ok]
  decide +kernel
def t105814 : CertTree := (.conflictDup 6 8 8 10)
theorem t105814_ok : checkTreeNode 12 85 11 [1,8,0,0,4,0,7,6,10,3,2] [] [] t105814 = true := by
  decide +kernel
def t105813 : CertTree := (.branch false t145143 [(2,t145144),(3,t145145),(8,t145146)])
theorem t105813_ok : checkTreeNode 12 85 11 [1,8,0,0,4,10,7,6,0,3,2] [] [] t105813 = true := by
  dsimp only [t105813, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t145143_ok,t145144_ok,t145145_ok,t145146_ok]
  decide +kernel
def t105812 : CertTree := (.branch false t145139 [(2,t145140),(5,t145141),(8,t145142)])
theorem t105812_ok : checkTreeNode 12 85 11 [1,8,0,10,4,0,7,6,0,3,2] [] [] t105812 = true := by
  dsimp only [t105812, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t145139_ok,t145140_ok,t145141_ok,t145142_ok]
  decide +kernel
def t105811 : CertTree := (.branch false t145135 [(3,t145136),(5,t145137),(8,t145138)])
theorem t105811_ok : checkTreeNode 12 85 11 [1,8,10,0,4,0,7,6,0,3,2] [] [] t105811 = true := by
  dsimp only [t105811, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t145135_ok,t145136_ok,t145137_ok,t145138_ok]
  decide +kernel
def t105810 : CertTree := (.dual 48 [(2,p 0xb96940b49c990628f34518828c2),(1,p 0xb96940949c88e628d2c418820c2),(2,p 0x5cb4a088e628d24418820c2),(3,p 0xb4a478c628b1c318818c2),(1,p 0x63182108)] [])
theorem t105810_ok : checkTreeNode 12 85 11 [1,8,0,0,4,0,7,6,0,3,2] [10] [] t105810 = true := by
  decide +kernel
def t105809 : CertTree := (.conflictDup 5 7 8 11)
theorem t105809_ok : checkTreeNode 12 85 11 [1,0,9,0,4,7,8,6,10,3,2] [] [] t105809 = true := by
  decide +kernel
def t105808 : CertTree := (.conflictDup 3 5 6 8)
theorem t105808_ok : checkTreeNode 12 85 11 [1,0,9,10,4,7,8,6,0,3,2] [] [] t105808 = true := by
  decide +kernel
def t105807 : CertTree := (.conflictDup 1 3 4 7)
theorem t105807_ok : checkTreeNode 12 85 11 [1,10,9,0,4,7,8,6,0,3,2] [] [] t105807 = true := by
  decide +kernel
def t105806 : CertTree := (.dual 48 [(2,p 0x2e5a502d2712930f1883162882),(1,p 0x172d2812938d1483122082),(2,p 0xb96940d1083122082),(3,p 0x5a5214840e1882),(1,p 0x10840a1082)] [])
theorem t105806_ok : checkTreeNode 12 85 11 [1,0,9,0,4,7,8,6,0,3,2] [10] [] t105806 = true := by
  decide +kernel
def t105805 : CertTree := (.advance 4 6 t145134)
theorem t105805_ok : checkTreeNode 12 85 11 [1,9,0,0,4,7,8,6,0,3,2] [] [] t105805 = true := by
  dsimp only [t105805, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t145134_ok]
  decide +kernel
def t105804 : CertTree := (.advance 4 6 t145133)
theorem t105804_ok : checkTreeNode 12 85 11 [1,9,0,8,4,7,0,6,0,3,2] [] [] t105804 = true := by
  dsimp only [t105804, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t145133_ok]
  decide +kernel
def t105803 : CertTree := (.conflictDup 6 8 8 11)
theorem t105803_ok : checkTreeNode 12 85 11 [1,0,8,0,4,7,9,6,10,3,2] [] [] t105803 = true := by
  decide +kernel
def t105802 : CertTree := (.conflictDup 2 5 5 8)
theorem t105802_ok : checkTreeNode 12 85 11 [1,0,8,10,4,7,9,6,0,3,2] [] [] t105802 = true := by
  decide +kernel
def t105801 : CertTree := (.conflictDup 0 2 4 6)
theorem t105801_ok : checkTreeNode 12 85 11 [1,10,8,0,4,7,9,6,0,3,2] [] [] t105801 = true := by
  decide +kernel
def t105800 : CertTree := (.dual 48 [(2,p 0x2e5a502d2712930f1883162882),(1,p 0x172d2812938d1483122082),(2,p 0xb96940d1083122082),(3,p 0x5a5214840e1882),(1,p 0x10840a1082)] [])
theorem t105800_ok : checkTreeNode 12 85 11 [1,0,8,0,4,7,9,6,0,3,2] [10] [] t105800 = true := by
  decide +kernel
def t105799 : CertTree := (.advance 4 6 t145132)
theorem t105799_ok : checkTreeNode 12 85 11 [1,9,8,0,4,7,0,6,0,3,2] [] [] t105799 = true := by
  dsimp only [t105799, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t145132_ok]
  decide +kernel
def t105798 : CertTree := (.dual 4 [(1,p 0x88e730b1c318818c2),(1,p 0x1ce71618c6)] [])
theorem t105798_ok : checkTreeNode 12 85 11 [1,8,0,0,4,7,0,6,10,3,2] [] [] t105798 = true := by
  decide +kernel
def t105797 : CertTree := (.advance 4 6 t145131)
theorem t105797_ok : checkTreeNode 12 85 11 [1,8,0,0,4,7,10,6,0,3,2] [] [] t105797 = true := by
  dsimp only [t105797, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t145131_ok]
  decide +kernel
def t105796 : CertTree := (.advance 4 6 t145130)
theorem t105796_ok : checkTreeNode 12 85 11 [1,8,0,10,4,7,0,6,0,3,2] [] [] t105796 = true := by
  dsimp only [t105796, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t145130_ok]
  decide +kernel
def t105795 : CertTree := (.advance 4 6 t145129)
theorem t105795_ok : checkTreeNode 12 85 11 [1,8,10,0,4,7,0,6,0,3,2] [] [] t105795 = true := by
  dsimp only [t105795, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t145129_ok]
  decide +kernel
def t105794 : CertTree := (.dual 48 [(2,p 0xb96941724e610728f34518828c2),(1,p 0xb96941320e60e728d2c418820c2),(2,p 0xb96941120e60e728d24418820c2),(3,p 0xb4a488e730b1c318818c2),(1,p 0x739c2108)] [])
theorem t105794_ok : checkTreeNode 12 85 11 [1,8,0,0,4,7,0,6,0,3,2] [10] [] t105794 = true := by
  decide +kernel
def t105793 : CertTree := (.advance 3 5 t145128)
theorem t105793_ok : checkTreeNode 12 85 11 [1,9,0,7,4,0,8,6,0,3,2] [] [] t105793 = true := by
  dsimp only [t105793, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t145128_ok]
  decide +kernel
def t105792 : CertTree := (.advance 3 5 t145127)
theorem t105792_ok : checkTreeNode 12 85 11 [1,9,0,7,4,8,0,6,0,3,2] [] [] t105792 = true := by
  dsimp only [t105792, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t145127_ok]
  decide +kernel
def t105791 : CertTree := (.advance 3 5 t145126)
theorem t105791_ok : checkTreeNode 12 85 11 [1,8,0,7,4,0,0,6,10,3,2] [] [] t105791 = true := by
  dsimp only [t105791, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t145126_ok]
  decide +kernel
def t105790 : CertTree := (.advance 3 5 t145125)
theorem t105790_ok : checkTreeNode 12 85 11 [1,8,0,7,4,0,10,6,0,3,2] [] [] t105790 = true := by
  dsimp only [t105790, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t145125_ok]
  decide +kernel
def t105789 : CertTree := (.advance 3 5 t145124)
theorem t105789_ok : checkTreeNode 12 85 11 [1,8,0,7,4,10,0,6,0,3,2] [] [] t105789 = true := by
  dsimp only [t105789, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t145124_ok]
  decide +kernel
def t105788 : CertTree := (.advance 3 5 t145123)
theorem t105788_ok : checkTreeNode 12 85 11 [1,8,10,7,4,0,0,6,0,3,2] [] [] t105788 = true := by
  dsimp only [t105788, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t145123_ok]
  decide +kernel
def t105787 : CertTree := (.dual 48 [(2,p 0xb9694174c8314398834518828c2),(1,p 0xb96941344731431882c418820c2),(2,p 0xb969411447314318824418820c2),(3,p 0xb4a489e318a1c318818c2),(1,p 0x1e318c)] [])
theorem t105787_ok : checkTreeNode 12 85 11 [1,8,0,7,4,0,0,6,0,3,2] [10] [] t105787 = true := by
  decide +kernel
def t67976 : CertTree := (.conflictDup 4 6 8 10)
theorem t67976_ok : checkTreeNode 12 85 10 [1,0,0,0,4,8,7,6,9,3,2] [] [] t67976 = true := by
  decide +kernel
def t67975 : CertTree := (.conflictDup 3 5 6 8)
theorem t67975_ok : checkTreeNode 12 85 10 [1,0,0,9,4,8,7,6,0,3,2] [] [] t67975 = true := by
  decide +kernel
def t67974 : CertTree := (.branch false t105818 [(1,t105819),(3,t105820),(8,t105821)])
theorem t67974_ok : checkTreeNode 12 85 10 [1,0,9,0,4,8,7,6,0,3,2] [] [] t67974 = true := by
  dsimp only [t67974, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t105818_ok,t105819_ok,t105820_ok,t105821_ok]
  decide +kernel
def t67973 : CertTree := (.advance 0 2 t105817)
theorem t67973_ok : checkTreeNode 12 85 10 [1,9,0,0,4,8,7,6,0,3,2] [] [] t67973 = true := by
  dsimp only [t67973, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t105817_ok]
  decide +kernel
def t67972 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e25261e6962882),(1,p 0x2e5a5025271a5922082),(2,p 0x172d281a4922082),(3,p 0x2d291638e1882),(1,p 0x10840a1082)] [])
theorem t67972_ok : checkTreeNode 12 85 10 [1,0,0,0,4,8,7,6,0,3,2] [9] [] t67972 = true := by
  decide +kernel
def t67971 : CertTree := (.conflictDup 3 5 8 10)
theorem t67971_ok : checkTreeNode 12 85 10 [1,0,0,8,4,0,7,6,9,3,2] [] [] t67971 = true := by
  decide +kernel
def t67970 : CertTree := (.conflictDup 4 6 6 8)
theorem t67970_ok : checkTreeNode 12 85 10 [1,0,0,8,4,9,7,6,0,3,2] [] [] t67970 = true := by
  decide +kernel
def t67969 : CertTree := (.dual 9 [(1,p 0x5cb4a05a4e448314398818c3162882)] [])
theorem t67969_ok : checkTreeNode 12 85 10 [1,0,9,8,4,0,7,6,0,3,2] [] [] t67969 = true := by
  decide +kernel
def t67968 : CertTree := (.advance 0 2 t105816)
theorem t67968_ok : checkTreeNode 12 85 10 [1,9,0,8,4,0,7,6,0,3,2] [] [] t67968 = true := by
  dsimp only [t67968, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t105816_ok]
  decide +kernel
def t67967 : CertTree := (.dual 48 [(2,p 0xb96940b49c99062873106962882),(1,p 0xb96940949c88e62863105922082),(2,p 0x5cb4a088e62863104922082),(3,p 0x5a523c631438e1882),(1,p 0x18c60a1082)] [])
theorem t67967_ok : checkTreeNode 12 85 10 [1,0,0,8,4,0,7,6,0,3,2] [9] [] t67967 = true := by
  decide +kernel
def t67966 : CertTree := (.dual 48 [(2,p 0x990628f1883162882),(1,p 0x88e628d1483122082),(2,p 0x88e628d1083122082),(3,p 0x1e318a14840e1882),(1,p 0x318c10840a1082)] [])
theorem t67966_ok : checkTreeNode 12 85 10 [1,0,8,0,4,0,7,6,9,3,2] [] [] t67966 = true := by
  decide +kernel
def t67965 : CertTree := (.conflictDup 4 6 6 8)
theorem t67965_ok : checkTreeNode 12 85 10 [1,0,8,0,4,9,7,6,0,3,2] [] [] t67965 = true := by
  decide +kernel
def t67964 : CertTree := (.conflictDup 3 5 6 8)
theorem t67964_ok : checkTreeNode 12 85 10 [1,0,8,9,4,0,7,6,0,3,2] [] [] t67964 = true := by
  decide +kernel
def t67963 : CertTree := (.advance 0 2 t105815)
theorem t67963_ok : checkTreeNode 12 85 10 [1,9,8,0,4,0,7,6,0,3,2] [] [] t67963 = true := by
  dsimp only [t67963, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t105815_ok]
  decide +kernel
def t67962 : CertTree := (.dual 48 [(2,p 0xb96940b49c990628f1883162882),(1,p 0xb96940949c88e628d1483122082),(2,p 0x5cb4a088e628d1083122082),(3,p 0x2d291e318a14840e1882),(1,p 0x318c10840a1082)] [])
theorem t67962_ok : checkTreeNode 12 85 10 [1,0,8,0,4,0,7,6,0,3,2] [9] [] t67962 = true := by
  decide +kernel
def t67961 : CertTree := (.branch false t105810 [(2,t105811),(3,t105812),(5,t105813),(8,t105814)])
theorem t67961_ok : checkTreeNode 12 85 10 [1,8,0,0,4,0,7,6,0,3,2] [] [] t67961 = true := by
  dsimp only [t67961, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t105810_ok,t105811_ok,t105812_ok,t105813_ok,t105814_ok]
  decide +kernel
def t67960 : CertTree := (.conflictDup 6 8 8 11)
theorem t67960_ok : checkTreeNode 12 85 10 [1,0,0,0,4,7,8,6,9,3,2] [] [] t67960 = true := by
  decide +kernel
def t67959 : CertTree := (.dual 13 [(1,p 0x2e5a502d2716930949479a3082)] [])
theorem t67959_ok : checkTreeNode 12 85 10 [1,0,0,9,4,7,8,6,0,3,2] [] [] t67959 = true := by
  decide +kernel
def t67958 : CertTree := (.branch false t105806 [(1,t105807),(3,t105808),(8,t105809)])
theorem t67958_ok : checkTreeNode 12 85 10 [1,0,9,0,4,7,8,6,0,3,2] [] [] t67958 = true := by
  dsimp only [t67958, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t105806_ok,t105807_ok,t105808_ok,t105809_ok]
  decide +kernel
def t67957 : CertTree := (.advance 0 2 t105805)
theorem t67957_ok : checkTreeNode 12 85 10 [1,9,0,0,4,7,8,6,0,3,2] [] [] t67957 = true := by
  dsimp only [t67957, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t105805_ok]
  decide +kernel
def t67956 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e25261e6962882),(1,p 0x2e5a5025271a5922082),(2,p 0x172d281a4922082),(3,p 0x2d291638e1882),(1,p 0x10840a1082)] [])
theorem t67956_ok : checkTreeNode 12 85 10 [1,0,0,0,4,7,8,6,0,3,2] [9] [] t67956 = true := by
  decide +kernel
def t67955 : CertTree := (.conflictDup 3 5 8 10)
theorem t67955_ok : checkTreeNode 12 85 10 [1,0,0,8,4,7,0,6,9,3,2] [] [] t67955 = true := by
  decide +kernel
def t67954 : CertTree := (.dual 13 [(1,p 0x2e5a502d2716930949479a3082)] [])
theorem t67954_ok : checkTreeNode 12 85 10 [1,0,0,8,4,7,9,6,0,3,2] [] [] t67954 = true := by
  decide +kernel
def t67953 : CertTree := (.dual 10002 [(714,p 0x2e5a5054839841ca1ce4162882),(715,p 0x172d282241cc1ce5122082)] [])
theorem t67953_ok : checkTreeNode 12 85 10 [1,0,9,8,4,7,0,6,0,3,2] [] [] t67953 = true := by
  decide +kernel
def t67952 : CertTree := (.advance 0 2 t105804)
theorem t67952_ok : checkTreeNode 12 85 10 [1,9,0,8,4,7,0,6,0,3,2] [] [] t67952 = true := by
  dsimp only [t67952, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t105804_ok]
  decide +kernel
def t67951 : CertTree := (.dual 48 [(2,p 0xb96941724e61072873906962882),(1,p 0x5cb4a099073073945922082),(2,p 0x5cb4a089073073944922082),(3,p 0x5a5244739838e1882),(1,p 0x1ce70a1082)] [])
theorem t67951_ok : checkTreeNode 12 85 10 [1,0,0,8,4,7,0,6,0,3,2] [9] [] t67951 = true := by
  decide +kernel
def t67950 : CertTree := (.dual 16 [(1,p 0x1320e60e728d14830e1882),(1,p 0x111ce60e728b14830e1882),(1,p 0x88e730b14830e1882),(1,p 0x88e730b10830e1882)] [])
theorem t67950_ok : checkTreeNode 12 85 10 [1,0,8,0,4,7,0,6,9,3,2] [] [] t67950 = true := by
  decide +kernel
def t67949 : CertTree := (.branch false t105800 [(1,t105801),(3,t105802),(8,t105803)])
theorem t67949_ok : checkTreeNode 12 85 10 [1,0,8,0,4,7,9,6,0,3,2] [] [] t67949 = true := by
  dsimp only [t67949, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t105800_ok,t105801_ok,t105802_ok,t105803_ok]
  decide +kernel
def t67948 : CertTree := (.dual 6 [(1,p 0x172d282241cc20e5122082)] [])
theorem t67948_ok : checkTreeNode 12 85 10 [1,0,8,9,4,7,0,6,0,3,2] [] [] t67948 = true := by
  decide +kernel
def t67947 : CertTree := (.advance 0 2 t105799)
theorem t67947_ok : checkTreeNode 12 85 10 [1,9,8,0,4,7,0,6,0,3,2] [] [] t67947 = true := by
  dsimp only [t67947, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t105799_ok]
  decide +kernel
def t67946 : CertTree := (.dual 48 [(2,p 0xb96941724e610728f1883162882),(1,p 0xb96941320e60e728d1483122082),(2,p 0xb96941120e60e728d1083122082),(3,p 0x2d292239cc14840e1882),(1,p 0x39ce10840a1082)] [])
theorem t67946_ok : checkTreeNode 12 85 10 [1,0,8,0,4,7,0,6,0,3,2] [9] [] t67946 = true := by
  decide +kernel
def t67945 : CertTree := (.branch false t105794 [(2,t105795),(3,t105796),(6,t105797),(8,t105798)])
theorem t67945_ok : checkTreeNode 12 85 10 [1,8,0,0,4,7,0,6,0,3,2] [] [] t67945 = true := by
  dsimp only [t67945, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t105794_ok,t105795_ok,t105796_ok,t105797_ok,t105798_ok]
  decide +kernel
def t67944 : CertTree := (.conflictDup 6 8 8 11)
theorem t67944_ok : checkTreeNode 12 85 10 [1,0,0,7,4,0,8,6,9,3,2] [] [] t67944 = true := by
  decide +kernel
def t67943 : CertTree := (.dual 10 [(1,p 0x172d281693894986962882),(1,p 0xa1082)] [])
theorem t67943_ok : checkTreeNode 12 85 10 [1,0,0,7,4,9,8,6,0,3,2] [] [] t67943 = true := by
  decide +kernel
def t67942 : CertTree := (.dual 9 [(1,p 0x5cb4a05a4e448314398818c3162882)] [])
theorem t67942_ok : checkTreeNode 12 85 10 [1,0,9,7,4,0,8,6,0,3,2] [] [] t67942 = true := by
  decide +kernel
def t67941 : CertTree := (.advance 0 2 t105793)
theorem t67941_ok : checkTreeNode 12 85 10 [1,9,0,7,4,0,8,6,0,3,2] [] [] t67941 = true := by
  dsimp only [t67941, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t105793_ok]
  decide +kernel
def t67940 : CertTree := (.dual 48 [(2,p 0xb96940b49c99062873106962882),(1,p 0xb96940949c88e62863105922082),(2,p 0x5cb4a088e62863104922082),(3,p 0x5a523c631438e1882),(1,p 0x18c60a1082)] [])
theorem t67940_ok : checkTreeNode 12 85 10 [1,0,0,7,4,0,8,6,0,3,2] [9] [] t67940 = true := by
  decide +kernel
def t67939 : CertTree := (.conflictDup 4 6 8 10)
theorem t67939_ok : checkTreeNode 12 85 10 [1,0,0,7,4,8,0,6,9,3,2] [] [] t67939 = true := by
  decide +kernel
def t67938 : CertTree := (.dual 10 [(1,p 0x172d281693894986962882),(1,p 0xa1082)] [])
theorem t67938_ok : checkTreeNode 12 85 10 [1,0,0,7,4,8,9,6,0,3,2] [] [] t67938 = true := by
  decide +kernel
def t67937 : CertTree := (.dual 10002 [(714,p 0x2e5a5054839841ca1ce4162882),(715,p 0x172d282241cc1ce5122082)] [])
theorem t67937_ok : checkTreeNode 12 85 10 [1,0,9,7,4,8,0,6,0,3,2] [] [] t67937 = true := by
  decide +kernel
def t67936 : CertTree := (.advance 0 2 t105792)
theorem t67936_ok : checkTreeNode 12 85 10 [1,9,0,7,4,8,0,6,0,3,2] [] [] t67936 = true := by
  dsimp only [t67936, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t105792_ok]
  decide +kernel
def t67935 : CertTree := (.dual 48 [(2,p 0xb96941724e61072873906962882),(1,p 0x5cb4a099073073945922082),(2,p 0x5cb4a089073073944922082),(3,p 0x5a5244739838e1882),(1,p 0x1ce70a1082)] [])
theorem t67935_ok : checkTreeNode 12 85 10 [1,0,0,7,4,8,0,6,0,3,2] [9] [] t67935 = true := by
  decide +kernel
def t67934 : CertTree := (.branch false t105787 [(2,t105788),(5,t105789),(6,t105790),(8,t105791)])
theorem t67934_ok : checkTreeNode 12 85 10 [1,8,0,7,4,0,0,6,0,3,2] [] [] t67934 = true := by
  dsimp only [t67934, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t105787_ok,t105788_ok,t105789_ok,t105790_ok,t105791_ok]
  decide +kernel
def t36519 : CertTree := (.conflictDup 6 8 8 11)
theorem t36519_ok : checkTreeNode 12 85 9 [1,0,0,0,4,0,7,6,8,3,2] [] [] t36519 = true := by
  decide +kernel
def t36518 : CertTree := (.branch false t67972 [(1,t67973),(2,t67974),(3,t67975),(8,t67976)])
theorem t36518_ok : checkTreeNode 12 85 9 [1,0,0,0,4,8,7,6,0,3,2] [] [] t36518 = true := by
  dsimp only [t36518, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t67972_ok,t67973_ok,t67974_ok,t67975_ok,t67976_ok]
  decide +kernel
def t36517 : CertTree := (.branch false t67967 [(1,t67968),(2,t67969),(5,t67970),(8,t67971)])
theorem t36517_ok : checkTreeNode 12 85 9 [1,0,0,8,4,0,7,6,0,3,2] [] [] t36517 = true := by
  dsimp only [t36517, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t67967_ok,t67968_ok,t67969_ok,t67970_ok,t67971_ok]
  decide +kernel
def t36516 : CertTree := (.branch false t67962 [(1,t67963),(3,t67964),(5,t67965),(8,t67966)])
theorem t36516_ok : checkTreeNode 12 85 9 [1,0,8,0,4,0,7,6,0,3,2] [] [] t36516 = true := by
  dsimp only [t36516, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t67962_ok,t67963_ok,t67964_ok,t67965_ok,t67966_ok]
  decide +kernel
def t36515 : CertTree := (.advance 0 2 t67961)
theorem t36515_ok : checkTreeNode 12 85 9 [1,8,0,0,4,0,7,6,0,3,2] [] [] t36515 = true := by
  dsimp only [t36515, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t67961_ok]
  decide +kernel
def t36514 : CertTree := (.dual 48 [(2,p 0x172d2816939320c51e6962882),(1,p 0x172d281293911cc51a5922082),(2,p 0xb9694111cc51a4922082),(3,p 0x16948f18c51638e1882),(1,p 0x318c10840a1082)] [])
theorem t36514_ok : checkTreeNode 12 85 9 [1,0,0,0,4,0,7,6,0,3,2] [8] [] t36514 = true := by
  decide +kernel
def t36513 : CertTree := (.conflictDup 4 6 8 10)
theorem t36513_ok : checkTreeNode 12 85 9 [1,0,0,0,4,7,0,6,8,3,2] [] [] t36513 = true := by
  decide +kernel
def t36512 : CertTree := (.branch false t67956 [(1,t67957),(2,t67958),(3,t67959),(8,t67960)])
theorem t36512_ok : checkTreeNode 12 85 9 [1,0,0,0,4,7,8,6,0,3,2] [] [] t36512 = true := by
  dsimp only [t36512, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t67956_ok,t67957_ok,t67958_ok,t67959_ok,t67960_ok]
  decide +kernel
def t36511 : CertTree := (.branch false t67951 [(1,t67952),(2,t67953),(6,t67954),(8,t67955)])
theorem t36511_ok : checkTreeNode 12 85 9 [1,0,0,8,4,7,0,6,0,3,2] [] [] t36511 = true := by
  dsimp only [t36511, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t67951_ok,t67952_ok,t67953_ok,t67954_ok,t67955_ok]
  decide +kernel
def t36510 : CertTree := (.branch false t67946 [(1,t67947),(3,t67948),(6,t67949),(8,t67950)])
theorem t36510_ok : checkTreeNode 12 85 9 [1,0,8,0,4,7,0,6,0,3,2] [] [] t36510 = true := by
  dsimp only [t36510, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t67946_ok,t67947_ok,t67948_ok,t67949_ok,t67950_ok]
  decide +kernel
def t36509 : CertTree := (.advance 0 2 t67945)
theorem t36509_ok : checkTreeNode 12 85 9 [1,8,0,0,4,7,0,6,0,3,2] [] [] t36509 = true := by
  dsimp only [t36509, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t67945_ok]
  decide +kernel
def t36508 : CertTree := (.dual 48 [(2,p 0x172d282e49cc20e51e6962882),(1,p 0x172d282641cc1ce51a5922082),(2,p 0x172d282241cc1ce51a4922082),(3,p 0x1694911ce61638e1882),(1,p 0x39ce10840a1082)] [])
theorem t36508_ok : checkTreeNode 12 85 9 [1,0,0,0,4,7,0,6,0,3,2] [8] [] t36508 = true := by
  decide +kernel
def t36507 : CertTree := (.conflictDup 3 5 8 10)
theorem t36507_ok : checkTreeNode 12 85 9 [1,0,0,7,4,0,0,6,8,3,2] [] [] t36507 = true := by
  decide +kernel
def t36506 : CertTree := (.branch false t67940 [(1,t67941),(2,t67942),(5,t67943),(8,t67944)])
theorem t36506_ok : checkTreeNode 12 85 9 [1,0,0,7,4,0,8,6,0,3,2] [] [] t36506 = true := by
  dsimp only [t36506, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t67940_ok,t67941_ok,t67942_ok,t67943_ok,t67944_ok]
  decide +kernel
def t36505 : CertTree := (.branch false t67935 [(1,t67936),(2,t67937),(6,t67938),(8,t67939)])
theorem t36505_ok : checkTreeNode 12 85 9 [1,0,0,7,4,8,0,6,0,3,2] [] [] t36505 = true := by
  dsimp only [t36505, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t67935_ok,t67936_ok,t67937_ok,t67938_ok,t67939_ok]
  decide +kernel
def t36504 : CertTree := (.dual 10001 [(313,p 0xb969417448314398818c3162882),(312,p 0xb969417447314398818c3162882),(312,p 0xb969415447314398818c3162882),(1,p 0xb969411447314398818c3162882),(312,p 0xb969411447314318818c3162882)] [])
theorem t36504_ok : checkTreeNode 12 85 9 [1,0,8,7,4,0,0,6,0,3,2] [] [] t36504 = true := by
  decide +kernel
def t36503 : CertTree := (.advance 0 2 t67934)
theorem t36503_ok : checkTreeNode 12 85 9 [1,8,0,7,4,0,0,6,0,3,2] [] [] t36503 = true := by
  dsimp only [t36503, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t67934_ok]
  decide +kernel
def t36502 : CertTree := (.dual 48 [(2,p 0x172d282e99062873106962882),(1,p 0x172d282688e62863105922082),(2,p 0x172d282288e62863104922082),(3,p 0x1694913c631438e1882),(1,p 0xf18c60a1082)] [])
theorem t36502_ok : checkTreeNode 12 85 9 [1,0,0,7,4,0,0,6,0,3,2] [8] [] t36502 = true := by
  decide +kernel
def t18502 : CertTree := (.dual 48 [(2,p 0x2ebae49cc4472906962882),(1,p 0x2eba641cc3c62905922082),(2,p 0x2eba241cc3c62904922082),(3,p 0x2e8a239cc34529038e1882),(1,p 0x2239ce14a50a1082)] [])
theorem t18502_ok : checkTreeNode 12 85 8 [1,0,0,6,0,4,0,0,0,3,2] [7] [] t18502 = true := by
  decide +kernel
def t18486 : CertTree := (.dual 2 [(1,p 0x44d18c51638a1082)] [])
theorem t18486_ok : checkTreeNode 12 85 8 [1,0,0,0,4,0,0,6,7,3,2] [] [] t18486 = true := by
  decide +kernel
def t18485 : CertTree := (.branch false t36514 [(1,t36515),(2,t36516),(3,t36517),(5,t36518),(8,t36519)])
theorem t18485_ok : checkTreeNode 12 85 8 [1,0,0,0,4,0,7,6,0,3,2] [] [] t18485 = true := by
  dsimp only [t18485, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t36514_ok,t36515_ok,t36516_ok,t36517_ok,t36518_ok,t36519_ok]
  decide +kernel
def t18484 : CertTree := (.branch false t36508 [(1,t36509),(2,t36510),(3,t36511),(6,t36512),(8,t36513)])
theorem t18484_ok : checkTreeNode 12 85 8 [1,0,0,0,4,7,0,6,0,3,2] [] [] t18484 = true := by
  dsimp only [t18484, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t36508_ok,t36509_ok,t36510_ok,t36511_ok,t36512_ok,t36513_ok]
  decide +kernel
def t18483 : CertTree := (.branch false t36502 [(1,t36503),(2,t36504),(5,t36505),(6,t36506),(8,t36507)])
theorem t18483_ok : checkTreeNode 12 85 8 [1,0,0,7,4,0,0,6,0,3,2] [] [] t18483 = true := by
  dsimp only [t18483, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t36502_ok,t36503_ok,t36504_ok,t36505_ok,t36506_ok,t36507_ok]
  decide +kernel
end Pure12L85
