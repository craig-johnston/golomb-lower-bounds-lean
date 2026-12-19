import Pure12L85C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000

namespace Pure12L85
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge
open LeapsInBounds.Golomb
def t211233 : CertTree := (.conflictDup 1 3 7 10)
theorem t211233_ok : checkTreeNode 12 85 20 [1,3,19,10,5,12,8,6,7,9,2] [] [] t211233 = true := by
  decide +kernel
def t211232 : CertTree := (.dual 48 [(2,p 0x34518828c2),(1,p 0x2c418820c2),(2,p 0x24418820c2),(3,p 0x1c318818c2)] [])
theorem t211232_ok : checkTreeNode 12 85 20 [1,3,0,10,5,12,8,6,7,9,2] [19] [] t211232 = true := by
  decide +kernel
def t211156 : CertTree := (.branch false t211232 [(2,t211233)])
theorem t211156_ok : checkTreeNode 12 85 19 [1,3,0,10,5,12,8,6,7,9,2] [] [] t211156 = true := by
  dsimp only [t211156, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t211232_ok,t211233_ok]
  decide +kernel
def t210986 : CertTree := (.advance 8 11 t211156)
theorem t210986_ok : checkTreeNode 12 85 18 [1,3,0,10,5,12,8,6,7,9,2] [] [] t210986 = true := by
  dsimp only [t210986, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t211156_ok]
  decide +kernel
def t210446 : CertTree := (.advance 4 6 t210986)
theorem t210446_ok : checkTreeNode 12 85 17 [1,3,0,10,5,12,8,6,7,9,2] [] [] t210446 = true := by
  dsimp only [t210446, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t210986_ok]
  decide +kernel
def t208940 : CertTree := (.advance 8 10 t210446)
theorem t208940_ok : checkTreeNode 12 85 16 [1,3,0,10,5,12,8,6,7,9,2] [] [] t208940 = true := by
  dsimp only [t208940, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t210446_ok]
  decide +kernel
def t208939 : CertTree := (.conflictDup 4 7 8 11)
theorem t208939_ok : checkTreeNode 12 85 16 [1,3,8,0,5,9,10,6,7,15,2] [] [] t208939 = true := by
  decide +kernel
def t208938 : CertTree := (.conflictDup 2 4 6 9)
theorem t208938_ok : checkTreeNode 12 85 16 [1,3,8,15,5,9,10,6,7,0,2] [] [] t208938 = true := by
  decide +kernel
def t208937 : CertTree := (.dual 48 [(2,p 0x172d4916a40b51c78c41852082902),(1,p 0xb96a48b52068a41842082102),(2,p 0xb96a48b52068841842082102),(3,p 0x5cb5242908),(1,p 0xb5282108)] [])
theorem t208937_ok : checkTreeNode 12 85 16 [1,3,8,0,5,9,10,6,7,0,2] [15] [] t208937 = true := by
  decide +kernel
def t204135 : CertTree := (.advance 3 5 t208940)
theorem t204135_ok : checkTreeNode 12 85 15 [1,3,0,10,5,12,8,6,7,9,2] [] [] t204135 = true := by
  dsimp only [t204135, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t208940_ok]
  decide +kernel
def t204134 : CertTree := (.branch false t208937 [(3,t208938),(9,t208939)])
theorem t204134_ok : checkTreeNode 12 85 15 [1,3,8,0,5,9,10,6,7,0,2] [] [] t204134 = true := by
  dsimp only [t204134, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t208937_ok,t208938_ok,t208939_ok]
  decide +kernel
def t204133 : CertTree := (.conflictDup 5 7 8 11)
theorem t204133_ok : checkTreeNode 12 85 15 [1,3,0,8,5,7,14,6,10,9,2] [] [] t204133 = true := by
  decide +kernel
def t204132 : CertTree := (.conflictDup 2 5 7 11)
theorem t204132_ok : checkTreeNode 12 85 15 [1,3,14,8,5,7,0,6,10,9,2] [] [] t204132 = true := by
  decide +kernel
def t204131 : CertTree := (.dual 48 [(2,p 0xb92730839439c834518828c2),(1,p 0x4c839839ca2c418820c2),(2,p 0x44839839ca24418820c2),(3,p 0x2239cc1c318818c2),(1,p 0x39ce)] [])
theorem t204131_ok : checkTreeNode 12 85 15 [1,3,0,8,5,7,0,6,10,9,2] [14] [] t204131 = true := by
  decide +kernel
def t204130 : CertTree := (.conflictDup 5 8 8 10)
theorem t204130_ok : checkTreeNode 12 85 15 [1,3,0,8,5,7,10,6,14,9,2] [] [] t204130 = true := by
  decide +kernel
def t204129 : CertTree := (.conflictDup 1 3 5 7)
theorem t204129_ok : checkTreeNode 12 85 15 [1,3,14,8,5,7,10,6,0,9,2] [] [] t204129 = true := by
  decide +kernel
def t204128 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t204128_ok : checkTreeNode 12 85 15 [1,3,0,8,5,7,10,6,0,9,2] [14] [] t204128 = true := by
  decide +kernel
def t204127 : CertTree := (.conflictDup 4 7 7 11)
theorem t204127_ok : checkTreeNode 12 85 15 [1,3,0,7,5,8,14,6,10,9,2] [] [] t204127 = true := by
  decide +kernel
def t204126 : CertTree := (.conflictDup 2 4 8 11)
theorem t204126_ok : checkTreeNode 12 85 15 [1,3,14,7,5,8,0,6,10,9,2] [] [] t204126 = true := by
  decide +kernel
def t204125 : CertTree := (.dual 48 [(2,p 0xb92730839439c834518828c2),(1,p 0x4c839839ca2c418820c2),(2,p 0x44839839ca24418820c2),(3,p 0x2239cc1c318818c2),(1,p 0x39ce)] [])
theorem t204125_ok : checkTreeNode 12 85 15 [1,3,0,7,5,8,0,6,10,9,2] [14] [] t204125 = true := by
  decide +kernel
def t204124 : CertTree := (.conflictDup 4 7 8 10)
theorem t204124_ok : checkTreeNode 12 85 15 [1,3,0,7,5,8,10,6,14,9,2] [] [] t204124 = true := by
  decide +kernel
def t204123 : CertTree := (.conflictDup 1 4 5 8)
theorem t204123_ok : checkTreeNode 12 85 15 [1,3,14,7,5,8,10,6,0,9,2] [] [] t204123 = true := by
  decide +kernel
def t204122 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t204122_ok : checkTreeNode 12 85 15 [1,3,0,7,5,8,10,6,0,9,2] [14] [] t204122 = true := by
  decide +kernel
def t192608 : CertTree := (.advance 6 8 t204135)
theorem t192608_ok : checkTreeNode 12 85 14 [1,3,0,10,5,12,8,6,7,9,2] [] [] t192608 = true := by
  dsimp only [t192608, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t204135_ok]
  decide +kernel
def t192607 : CertTree := (.advance 4 6 t204134)
theorem t192607_ok : checkTreeNode 12 85 14 [1,3,8,0,5,9,10,6,7,0,2] [] [] t192607 = true := by
  dsimp only [t192607, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t204134_ok]
  decide +kernel
def t192606 : CertTree := (.conflictDup 4 7 8 11)
theorem t192606_ok : checkTreeNode 12 85 14 [1,3,0,9,5,7,11,6,13,8,2] [] [] t192606 = true := by
  decide +kernel
def t192605 : CertTree := (.conflictDup 0 3 6 8)
theorem t192605_ok : checkTreeNode 12 85 14 [1,3,13,9,5,7,11,6,0,8,2] [] [] t192605 = true := by
  decide +kernel
def t192604 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t192604_ok : checkTreeNode 12 85 14 [1,3,0,9,5,7,11,6,0,8,2] [13] [] t192604 = true := by
  decide +kernel
def t192603 : CertTree := (.conflictDup 6 8 8 11)
theorem t192603_ok : checkTreeNode 12 85 14 [1,3,0,10,5,7,13,6,8,9,2] [] [] t192603 = true := by
  decide +kernel
def t192602 : CertTree := (.conflictDup 0 3 8 10)
theorem t192602_ok : checkTreeNode 12 85 14 [1,3,13,10,5,7,0,6,8,9,2] [] [] t192602 = true := by
  decide +kernel
def t192601 : CertTree := (.dual 48 [(2,p 0xb92730839439c834518828c2),(1,p 0x4c839839ca2c418820c2),(2,p 0x44839839ca24418820c2),(3,p 0x2239cc1c318818c2),(1,p 0x39ce)] [])
theorem t192601_ok : checkTreeNode 12 85 14 [1,3,0,10,5,7,0,6,8,9,2] [13] [] t192601 = true := by
  decide +kernel
def t192600 : CertTree := (.branch false t204131 [(2,t204132),(6,t204133)])
theorem t192600_ok : checkTreeNode 12 85 14 [1,3,0,8,5,7,0,6,10,9,2] [] [] t192600 = true := by
  dsimp only [t192600, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t204131_ok,t204132_ok,t204133_ok]
  decide +kernel
def t192599 : CertTree := (.branch false t204128 [(2,t204129),(8,t204130)])
theorem t192599_ok : checkTreeNode 12 85 14 [1,3,0,8,5,7,10,6,0,9,2] [] [] t192599 = true := by
  dsimp only [t192599, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t204128_ok,t204129_ok,t204130_ok]
  decide +kernel
def t192598 : CertTree := (.conflictDup 4 7 7 11)
theorem t192598_ok : checkTreeNode 12 85 14 [1,3,0,7,5,13,9,6,11,8,2] [] [] t192598 = true := by
  decide +kernel
def t192597 : CertTree := (.conflictDup 2 5 7 10)
theorem t192597_ok : checkTreeNode 12 85 14 [1,3,13,7,5,0,9,6,11,8,2] [] [] t192597 = true := by
  decide +kernel
def t192596 : CertTree := (.dual 48 [(2,p 0x4c8314398834518828c2),(1,p 0x44731431882c418820c2),(2,p 0x447314318824418820c2),(3,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t192596_ok : checkTreeNode 12 85 14 [1,3,0,7,5,0,9,6,11,8,2] [13] [] t192596 = true := by
  decide +kernel
def t192595 : CertTree := (.conflictDup 3 6 8 11)
theorem t192595_ok : checkTreeNode 12 85 14 [1,3,0,7,5,11,9,6,13,8,2] [] [] t192595 = true := by
  decide +kernel
def t192594 : CertTree := (.conflictDup 2 4 5 7)
theorem t192594_ok : checkTreeNode 12 85 14 [1,3,13,7,5,11,9,6,0,8,2] [] [] t192594 = true := by
  decide +kernel
def t192593 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t192593_ok : checkTreeNode 12 85 14 [1,3,0,7,5,11,9,6,0,8,2] [13] [] t192593 = true := by
  decide +kernel
def t192592 : CertTree := (.conflictDup 3 6 8 10)
theorem t192592_ok : checkTreeNode 12 85 14 [1,3,0,7,5,9,11,6,13,8,2] [] [] t192592 = true := by
  decide +kernel
def t192591 : CertTree := (.conflictDup 0 3 6 8)
theorem t192591_ok : checkTreeNode 12 85 14 [1,3,13,7,5,9,11,6,0,8,2] [] [] t192591 = true := by
  decide +kernel
def t192590 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t192590_ok : checkTreeNode 12 85 14 [1,3,0,7,5,9,11,6,0,8,2] [13] [] t192590 = true := by
  decide +kernel
def t192589 : CertTree := (.conflictDup 3 6 7 11)
theorem t192589_ok : checkTreeNode 12 85 14 [1,3,0,7,5,13,10,6,8,9,2] [] [] t192589 = true := by
  decide +kernel
def t192588 : CertTree := (.conflictDup 0 3 8 10)
theorem t192588_ok : checkTreeNode 12 85 14 [1,3,13,7,5,0,10,6,8,9,2] [] [] t192588 = true := by
  decide +kernel
def t192587 : CertTree := (.dual 48 [(2,p 0x4c8314398834518828c2),(1,p 0x44731431882c418820c2),(2,p 0x447314318824418820c2),(3,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t192587_ok : checkTreeNode 12 85 14 [1,3,0,7,5,0,10,6,8,9,2] [13] [] t192587 = true := by
  decide +kernel
def t192586 : CertTree := (.conflictDup 6 8 8 11)
theorem t192586_ok : checkTreeNode 12 85 14 [1,3,0,7,5,10,13,6,8,9,2] [] [] t192586 = true := by
  decide +kernel
def t192585 : CertTree := (.conflictDup 0 3 8 10)
theorem t192585_ok : checkTreeNode 12 85 14 [1,3,13,7,5,10,0,6,8,9,2] [] [] t192585 = true := by
  decide +kernel
def t192584 : CertTree := (.dual 48 [(2,p 0xb92730839439c834518828c2),(1,p 0x4c839839ca2c418820c2),(2,p 0x44839839ca24418820c2),(3,p 0x2239cc1c318818c2),(1,p 0x39ce)] [])
theorem t192584_ok : checkTreeNode 12 85 14 [1,3,0,7,5,10,0,6,8,9,2] [13] [] t192584 = true := by
  decide +kernel
def t192583 : CertTree := (.conflictDup 5 7 8 11)
theorem t192583_ok : checkTreeNode 12 85 14 [1,3,0,7,5,13,8,6,10,9,2] [] [] t192583 = true := by
  decide +kernel
def t192582 : CertTree := (.conflictDup 2 5 7 10)
theorem t192582_ok : checkTreeNode 12 85 14 [1,3,13,7,5,0,8,6,10,9,2] [] [] t192582 = true := by
  decide +kernel
def t192581 : CertTree := (.dual 48 [(2,p 0x4c8314398834518828c2),(1,p 0x44731431882c418820c2),(2,p 0x447314318824418820c2),(3,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t192581_ok : checkTreeNode 12 85 14 [1,3,0,7,5,0,8,6,10,9,2] [13] [] t192581 = true := by
  decide +kernel
def t192580 : CertTree := (.conflictDup 5 8 8 11)
theorem t192580_ok : checkTreeNode 12 85 14 [1,3,0,7,5,10,8,6,13,9,2] [] [] t192580 = true := by
  decide +kernel
def t192579 : CertTree := (.conflictDup 0 4 5 8)
theorem t192579_ok : checkTreeNode 12 85 14 [1,3,13,7,5,10,8,6,0,9,2] [] [] t192579 = true := by
  decide +kernel
def t192578 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t192578_ok : checkTreeNode 12 85 14 [1,3,0,7,5,10,8,6,0,9,2] [13] [] t192578 = true := by
  decide +kernel
def t192577 : CertTree := (.branch false t204125 [(2,t204126),(6,t204127)])
theorem t192577_ok : checkTreeNode 12 85 14 [1,3,0,7,5,8,0,6,10,9,2] [] [] t192577 = true := by
  dsimp only [t192577, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t204125_ok,t204126_ok,t204127_ok]
  decide +kernel
def t192576 : CertTree := (.branch false t204122 [(2,t204123),(8,t204124)])
theorem t192576_ok : checkTreeNode 12 85 14 [1,3,0,7,5,8,10,6,0,9,2] [] [] t192576 = true := by
  dsimp only [t192576, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t204122_ok,t204123_ok,t204124_ok]
  decide +kernel
def t169095 : CertTree := (.conflictDup 5 7 7 10)
theorem t169095_ok : checkTreeNode 12 85 13 [1,3,0,11,5,9,12,6,7,8,2] [] [] t169095 = true := by
  decide +kernel
def t169094 : CertTree := (.conflictDup 1 3 8 10)
theorem t169094_ok : checkTreeNode 12 85 13 [1,3,12,11,5,9,0,6,7,8,2] [] [] t169094 = true := by
  decide +kernel
def t169093 : CertTree := (.dual 48 [(2,p 0xb92730839439c834518828c2),(1,p 0x4c839839ca2c418820c2),(2,p 0x44839839ca24418820c2),(3,p 0x2239cc1c318818c2),(1,p 0x39ce)] [])
theorem t169093_ok : checkTreeNode 12 85 13 [1,3,0,11,5,9,0,6,7,8,2] [12] [] t169093 = true := by
  decide +kernel
def t169092 : CertTree := (.conflictDup 5 7 7 11)
theorem t169092_ok : checkTreeNode 12 85 13 [1,3,0,9,5,11,12,6,7,8,2] [] [] t169092 = true := by
  decide +kernel
def t169091 : CertTree := (.conflictDup 1 3 8 10)
theorem t169091_ok : checkTreeNode 12 85 13 [1,3,12,9,5,11,0,6,7,8,2] [] [] t169091 = true := by
  decide +kernel
def t169090 : CertTree := (.dual 48 [(2,p 0xb92730839439c834518828c2),(1,p 0x4c839839ca2c418820c2),(2,p 0x44839839ca24418820c2),(3,p 0x2239cc1c318818c2),(1,p 0x39ce)] [])
theorem t169090_ok : checkTreeNode 12 85 13 [1,3,0,9,5,11,0,6,7,8,2] [12] [] t169090 = true := by
  decide +kernel
def t169089 : CertTree := (.advance 7 9 t192608)
theorem t169089_ok : checkTreeNode 12 85 13 [1,3,0,10,5,12,8,6,7,9,2] [] [] t169089 = true := by
  dsimp only [t169089, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t192608_ok]
  decide +kernel
def t169088 : CertTree := (.conflictDup 0 3 8 10)
theorem t169088_ok : checkTreeNode 12 85 13 [1,3,12,10,5,0,8,6,7,9,2] [] [] t169088 = true := by
  decide +kernel
def t169087 : CertTree := (.dual 48 [(2,p 0x4c8314398834518828c2),(1,p 0x44731431882c418820c2),(2,p 0x447314318824418820c2),(3,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t169087_ok : checkTreeNode 12 85 13 [1,3,0,10,5,0,8,6,7,9,2] [12] [] t169087 = true := by
  decide +kernel
def t169086 : CertTree := (.advance 7 9 t192607)
theorem t169086_ok : checkTreeNode 12 85 13 [1,3,8,0,5,9,10,6,7,0,2] [] [] t169086 = true := by
  dsimp only [t169086, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t192607_ok]
  decide +kernel
def t169085 : CertTree := (.conflictDup 5 7 8 11)
theorem t169085_ok : checkTreeNode 12 85 13 [1,3,0,11,5,12,7,6,9,8,2] [] [] t169085 = true := by
  decide +kernel
def t169084 : CertTree := (.conflictDup 2 4 7 10)
theorem t169084_ok : checkTreeNode 12 85 13 [1,3,12,11,5,0,7,6,9,8,2] [] [] t169084 = true := by
  decide +kernel
def t169083 : CertTree := (.dual 48 [(2,p 0x4c8314398834518828c2),(1,p 0x44731431882c418820c2),(2,p 0x447314318824418820c2),(3,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t169083_ok : checkTreeNode 12 85 13 [1,3,0,11,5,0,7,6,9,8,2] [12] [] t169083 = true := by
  decide +kernel
def t169082 : CertTree := (.conflictDup 5 7 8 10)
theorem t169082_ok : checkTreeNode 12 85 13 [1,3,0,9,5,12,7,6,11,8,2] [] [] t169082 = true := by
  decide +kernel
def t169081 : CertTree := (.conflictDup 2 4 8 11)
theorem t169081_ok : checkTreeNode 12 85 13 [1,3,12,9,5,0,7,6,11,8,2] [] [] t169081 = true := by
  decide +kernel
def t169080 : CertTree := (.dual 48 [(2,p 0x4c8314398834518828c2),(1,p 0x44731431882c418820c2),(2,p 0x447314318824418820c2),(3,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t169080_ok : checkTreeNode 12 85 13 [1,3,0,9,5,0,7,6,11,8,2] [12] [] t169080 = true := by
  decide +kernel
def t169079 : CertTree := (.conflictDup 5 7 7 9)
theorem t169079_ok : checkTreeNode 12 85 13 [1,3,0,9,5,11,7,6,12,8,2] [] [] t169079 = true := by
  decide +kernel
def t169078 : CertTree := (.conflictDup 1 4 5 8)
theorem t169078_ok : checkTreeNode 12 85 13 [1,3,12,9,5,11,7,6,0,8,2] [] [] t169078 = true := by
  decide +kernel
def t169077 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t169077_ok : checkTreeNode 12 85 13 [1,3,0,9,5,11,7,6,0,8,2] [12] [] t169077 = true := by
  decide +kernel
def t169076 : CertTree := (.conflictDup 5 7 8 11)
theorem t169076_ok : checkTreeNode 12 85 13 [1,3,0,10,5,12,7,6,8,9,2] [] [] t169076 = true := by
  decide +kernel
def t169075 : CertTree := (.conflictDup 1 4 7 11)
theorem t169075_ok : checkTreeNode 12 85 13 [1,3,12,10,5,0,7,6,8,9,2] [] [] t169075 = true := by
  decide +kernel
def t169074 : CertTree := (.dual 48 [(2,p 0x4c8314398834518828c2),(1,p 0x44731431882c418820c2),(2,p 0x447314318824418820c2),(3,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t169074_ok : checkTreeNode 12 85 13 [1,3,0,10,5,0,7,6,8,9,2] [12] [] t169074 = true := by
  decide +kernel
def t169073 : CertTree := (.branch false t192604 [(2,t192605),(8,t192606)])
theorem t169073_ok : checkTreeNode 12 85 13 [1,3,0,9,5,7,11,6,0,8,2] [] [] t169073 = true := by
  dsimp only [t169073, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t192604_ok,t192605_ok,t192606_ok]
  decide +kernel
def t169072 : CertTree := (.branch false t192601 [(2,t192602),(6,t192603)])
theorem t169072_ok : checkTreeNode 12 85 13 [1,3,0,10,5,7,0,6,8,9,2] [] [] t169072 = true := by
  dsimp only [t169072, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t192601_ok,t192602_ok,t192603_ok]
  decide +kernel
def t169071 : CertTree := (.advance 3 5 t192600)
theorem t169071_ok : checkTreeNode 12 85 13 [1,3,0,8,5,7,0,6,10,9,2] [] [] t169071 = true := by
  dsimp only [t169071, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t192600_ok]
  decide +kernel
def t169070 : CertTree := (.advance 3 5 t192599)
theorem t169070_ok : checkTreeNode 12 85 13 [1,3,0,8,5,7,10,6,0,9,2] [] [] t169070 = true := by
  dsimp only [t169070, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t192599_ok]
  decide +kernel
def t169069 : CertTree := (.branch false t192596 [(2,t192597),(5,t192598)])
theorem t169069_ok : checkTreeNode 12 85 13 [1,3,0,7,5,0,9,6,11,8,2] [] [] t169069 = true := by
  dsimp only [t169069, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t192596_ok,t192597_ok,t192598_ok]
  decide +kernel
def t169068 : CertTree := (.branch false t192593 [(2,t192594),(8,t192595)])
theorem t169068_ok : checkTreeNode 12 85 13 [1,3,0,7,5,11,9,6,0,8,2] [] [] t169068 = true := by
  dsimp only [t169068, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t192593_ok,t192594_ok,t192595_ok]
  decide +kernel
def t169067 : CertTree := (.branch false t192590 [(2,t192591),(8,t192592)])
theorem t169067_ok : checkTreeNode 12 85 13 [1,3,0,7,5,9,11,6,0,8,2] [] [] t169067 = true := by
  dsimp only [t169067, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t192590_ok,t192591_ok,t192592_ok]
  decide +kernel
def t169066 : CertTree := (.branch false t192587 [(2,t192588),(5,t192589)])
theorem t169066_ok : checkTreeNode 12 85 13 [1,3,0,7,5,0,10,6,8,9,2] [] [] t169066 = true := by
  dsimp only [t169066, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t192587_ok,t192588_ok,t192589_ok]
  decide +kernel
def t169065 : CertTree := (.branch false t192584 [(2,t192585),(6,t192586)])
theorem t169065_ok : checkTreeNode 12 85 13 [1,3,0,7,5,10,0,6,8,9,2] [] [] t169065 = true := by
  dsimp only [t169065, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t192584_ok,t192585_ok,t192586_ok]
  decide +kernel
def t169064 : CertTree := (.branch false t192581 [(2,t192582),(5,t192583)])
theorem t169064_ok : checkTreeNode 12 85 13 [1,3,0,7,5,0,8,6,10,9,2] [] [] t169064 = true := by
  dsimp only [t169064, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t192581_ok,t192582_ok,t192583_ok]
  decide +kernel
def t169063 : CertTree := (.branch false t192578 [(2,t192579),(8,t192580)])
theorem t169063_ok : checkTreeNode 12 85 13 [1,3,0,7,5,10,8,6,0,9,2] [] [] t169063 = true := by
  dsimp only [t169063, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t192578_ok,t192579_ok,t192580_ok]
  decide +kernel
def t169062 : CertTree := (.advance 4 6 t192577)
theorem t169062_ok : checkTreeNode 12 85 13 [1,3,0,7,5,8,0,6,10,9,2] [] [] t169062 = true := by
  dsimp only [t169062, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t192577_ok]
  decide +kernel
def t169061 : CertTree := (.advance 4 6 t192576)
theorem t169061_ok : checkTreeNode 12 85 13 [1,3,0,7,5,8,10,6,0,9,2] [] [] t169061 = true := by
  dsimp only [t169061, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t192576_ok]
  decide +kernel
def t133667 : CertTree := (.conflictDup 6 8 8 11)
theorem t133667_ok : checkTreeNode 12 85 12 [1,3,0,0,5,9,11,6,7,8,2] [] [] t133667 = true := by
  decide +kernel
def t133666 : CertTree := (.branch false t169093 [(2,t169094),(6,t169095)])
theorem t133666_ok : checkTreeNode 12 85 12 [1,3,0,11,5,9,0,6,7,8,2] [] [] t133666 = true := by
  dsimp only [t133666, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t169093_ok,t169094_ok,t169095_ok]
  decide +kernel
def t133665 : CertTree := (.conflictDup 0 3 8 10)
theorem t133665_ok : checkTreeNode 12 85 12 [1,3,11,0,5,9,0,6,7,8,2] [] [] t133665 = true := by
  decide +kernel
def t133664 : CertTree := (.dual 48 [(2,p 0x1724e610728f34518828c2),(1,p 0x1320e60e728d2c418820c2),(2,p 0x1120e60e728d24418820c2),(3,p 0x88e730b1c318818c2),(1,p 0x739c2108)] [])
theorem t133664_ok : checkTreeNode 12 85 12 [1,3,0,0,5,9,0,6,7,8,2] [11] [] t133664 = true := by
  decide +kernel
def t133663 : CertTree := (.conflictDup 6 8 8 11)
theorem t133663_ok : checkTreeNode 12 85 12 [1,3,0,9,5,0,11,6,7,8,2] [] [] t133663 = true := by
  decide +kernel
def t133662 : CertTree := (.branch false t169090 [(2,t169091),(6,t169092)])
theorem t133662_ok : checkTreeNode 12 85 12 [1,3,0,9,5,11,0,6,7,8,2] [] [] t133662 = true := by
  dsimp only [t133662, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t169090_ok,t169091_ok,t169092_ok]
  decide +kernel
def t133661 : CertTree := (.conflictDup 0 3 8 10)
theorem t133661_ok : checkTreeNode 12 85 12 [1,3,11,9,5,0,0,6,7,8,2] [] [] t133661 = true := by
  decide +kernel
def t133660 : CertTree := (.dual 48 [(2,p 0x174c8314398834518828c2),(1,p 0x1344731431882c418820c2),(2,p 0x11447314318824418820c2),(3,p 0x89e318a1c318818c2),(1,p 0x1e318c)] [])
theorem t133660_ok : checkTreeNode 12 85 12 [1,3,0,9,5,0,0,6,7,8,2] [11] [] t133660 = true := by
  decide +kernel
def t133659 : CertTree := (.branch false t169087 [(2,t169088),(5,t169089)])
theorem t133659_ok : checkTreeNode 12 85 12 [1,3,0,10,5,0,8,6,7,9,2] [] [] t133659 = true := by
  dsimp only [t133659, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t169087_ok,t169088_ok,t169089_ok]
  decide +kernel
def t133658 : CertTree := (.advance 0 3 t169086)
theorem t133658_ok : checkTreeNode 12 85 12 [1,3,8,0,5,9,10,6,7,0,2] [] [] t133658 = true := by
  dsimp only [t133658, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t169086_ok]
  decide +kernel
def t133657 : CertTree := (.conflictDup 4 7 7 10)
theorem t133657_ok : checkTreeNode 12 85 12 [1,3,0,0,5,11,7,6,9,8,2] [] [] t133657 = true := by
  decide +kernel
def t133656 : CertTree := (.branch false t169083 [(2,t169084),(5,t169085)])
theorem t133656_ok : checkTreeNode 12 85 12 [1,3,0,11,5,0,7,6,9,8,2] [] [] t133656 = true := by
  dsimp only [t133656, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t169083_ok,t169084_ok,t169085_ok]
  decide +kernel
def t133655 : CertTree := (.conflictDup 0 3 7 9)
theorem t133655_ok : checkTreeNode 12 85 12 [1,3,11,0,5,0,7,6,9,8,2] [] [] t133655 = true := by
  decide +kernel
def t133654 : CertTree := (.dual 48 [(2,p 0x990628f34518828c2),(1,p 0x88e628d2c418820c2),(2,p 0x88e628d24418820c2),(3,p 0x78c628b1c318818c2),(1,p 0x63182108)] [])
theorem t133654_ok : checkTreeNode 12 85 12 [1,3,0,0,5,0,7,6,9,8,2] [11] [] t133654 = true := by
  decide +kernel
def t133653 : CertTree := (.conflictDup 4 7 8 11)
theorem t133653_ok : checkTreeNode 12 85 12 [1,3,0,0,5,9,7,6,11,8,2] [] [] t133653 = true := by
  decide +kernel
def t133652 : CertTree := (.conflictDup 3 5 5 7)
theorem t133652_ok : checkTreeNode 12 85 12 [1,3,0,11,5,9,7,6,0,8,2] [] [] t133652 = true := by
  decide +kernel
def t133651 : CertTree := (.conflictDup 1 3 4 6)
theorem t133651_ok : checkTreeNode 12 85 12 [1,3,11,0,5,9,7,6,0,8,2] [] [] t133651 = true := by
  decide +kernel
def t133650 : CertTree := (.dual 48 [(2,p 0x2e5a502d2712930f34518828c2),(1,p 0x172d2812938d2c418820c2),(2,p 0xb96940d24418820c2),(3,p 0x16948b1c318818c2),(1,p 0x2108)] [])
theorem t133650_ok : checkTreeNode 12 85 12 [1,3,0,0,5,9,7,6,0,8,2] [11] [] t133650 = true := by
  decide +kernel
def t133649 : CertTree := (.branch false t169080 [(2,t169081),(5,t169082)])
theorem t133649_ok : checkTreeNode 12 85 12 [1,3,0,9,5,0,7,6,11,8,2] [] [] t133649 = true := by
  dsimp only [t133649, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t169080_ok,t169081_ok,t169082_ok]
  decide +kernel
def t133648 : CertTree := (.branch false t169077 [(2,t169078),(8,t169079)])
theorem t133648_ok : checkTreeNode 12 85 12 [1,3,0,9,5,11,7,6,0,8,2] [] [] t133648 = true := by
  dsimp only [t133648, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t169077_ok,t169078_ok,t169079_ok]
  decide +kernel
def t133647 : CertTree := (.conflictDup 1 3 3 5)
theorem t133647_ok : checkTreeNode 12 85 12 [1,3,11,9,5,0,7,6,0,8,2] [] [] t133647 = true := by
  decide +kernel
def t133646 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e4c8314398834518828c2),(1,p 0x5cb4a04a4e44731431882c418820c2),(2,p 0x2e5a50447314318824418820c2),(3,p 0x2d291e318a1c318818c2),(1,p 0x318c)] [])
theorem t133646_ok : checkTreeNode 12 85 12 [1,3,0,9,5,0,7,6,0,8,2] [11] [] t133646 = true := by
  decide +kernel
def t133645 : CertTree := (.branch false t169074 [(2,t169075),(5,t169076)])
theorem t133645_ok : checkTreeNode 12 85 12 [1,3,0,10,5,0,7,6,8,9,2] [] [] t133645 = true := by
  dsimp only [t133645, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t169074_ok,t169075_ok,t169076_ok]
  decide +kernel
def t133644 : CertTree := (.conflictDup 6 8 8 10)
theorem t133644_ok : checkTreeNode 12 85 12 [1,3,0,0,5,7,11,6,9,8,2] [] [] t133644 = true := by
  decide +kernel
def t133643 : CertTree := (.conflictDup 3 6 7 10)
theorem t133643_ok : checkTreeNode 12 85 12 [1,3,0,11,5,7,0,6,9,8,2] [] [] t133643 = true := by
  decide +kernel
def t133642 : CertTree := (.conflictDup 0 3 7 9)
theorem t133642_ok : checkTreeNode 12 85 12 [1,3,11,0,5,7,0,6,9,8,2] [] [] t133642 = true := by
  decide +kernel
def t133641 : CertTree := (.dual 48 [(2,p 0x1724e610728f34518828c2),(1,p 0x1320e60e728d2c418820c2),(2,p 0x1120e60e728d24418820c2),(3,p 0x88e730b1c318818c2),(1,p 0x739c2108)] [])
theorem t133641_ok : checkTreeNode 12 85 12 [1,3,0,0,5,7,0,6,9,8,2] [11] [] t133641 = true := by
  decide +kernel
def t133640 : CertTree := (.conflictDup 4 7 8 11)
theorem t133640_ok : checkTreeNode 12 85 12 [1,3,0,0,5,7,9,6,11,8,2] [] [] t133640 = true := by
  decide +kernel
def t133639 : CertTree := (.conflictDup 3 5 5 7)
theorem t133639_ok : checkTreeNode 12 85 12 [1,3,0,11,5,7,9,6,0,8,2] [] [] t133639 = true := by
  decide +kernel
def t133638 : CertTree := (.conflictDup 0 3 6 8)
theorem t133638_ok : checkTreeNode 12 85 12 [1,3,11,0,5,7,9,6,0,8,2] [] [] t133638 = true := by
  decide +kernel
def t133637 : CertTree := (.dual 48 [(2,p 0x2e5a502d2712930f34518828c2),(1,p 0x172d2812938d2c418820c2),(2,p 0xb96940d24418820c2),(3,p 0x16948b1c318818c2),(1,p 0x2108)] [])
theorem t133637_ok : checkTreeNode 12 85 12 [1,3,0,0,5,7,9,6,0,8,2] [11] [] t133637 = true := by
  decide +kernel
def t133636 : CertTree := (.conflictDup 3 6 8 11)
theorem t133636_ok : checkTreeNode 12 85 12 [1,3,0,9,5,7,0,6,11,8,2] [] [] t133636 = true := by
  decide +kernel
def t133635 : CertTree := (.advance 4 6 t169073)
theorem t133635_ok : checkTreeNode 12 85 12 [1,3,0,9,5,7,11,6,0,8,2] [] [] t133635 = true := by
  dsimp only [t133635, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t169073_ok]
  decide +kernel
def t133634 : CertTree := (.conflictDup 1 3 3 5)
theorem t133634_ok : checkTreeNode 12 85 12 [1,3,11,9,5,7,0,6,0,8,2] [] [] t133634 = true := by
  decide +kernel
def t133633 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c834518828c2),(1,p 0x2e5a504c839839ca2c418820c2),(2,p 0x2e5a5044839839ca24418820c2),(3,p 0x2d292239cc1c318818c2),(1,p 0x39ce)] [])
theorem t133633_ok : checkTreeNode 12 85 12 [1,3,0,9,5,7,0,6,0,8,2] [11] [] t133633 = true := by
  decide +kernel
def t133632 : CertTree := (.advance 4 6 t169072)
theorem t133632_ok : checkTreeNode 12 85 12 [1,3,0,10,5,7,0,6,8,9,2] [] [] t133632 = true := by
  dsimp only [t133632, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t169072_ok]
  decide +kernel
def t133631 : CertTree := (.advance 4 6 t169071)
theorem t133631_ok : checkTreeNode 12 85 12 [1,3,0,8,5,7,0,6,10,9,2] [] [] t133631 = true := by
  dsimp only [t133631, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t169071_ok]
  decide +kernel
def t133630 : CertTree := (.advance 4 6 t169070)
theorem t133630_ok : checkTreeNode 12 85 12 [1,3,0,8,5,7,10,6,0,9,2] [] [] t133630 = true := by
  dsimp only [t133630, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t169070_ok]
  decide +kernel
def t133629 : CertTree := (.conflictDup 6 8 8 10)
theorem t133629_ok : checkTreeNode 12 85 12 [1,3,0,7,5,0,11,6,9,8,2] [] [] t133629 = true := by
  decide +kernel
def t133628 : CertTree := (.conflictDup 3 6 7 10)
theorem t133628_ok : checkTreeNode 12 85 12 [1,3,0,7,5,11,0,6,9,8,2] [] [] t133628 = true := by
  decide +kernel
def t133627 : CertTree := (.conflictDup 2 5 7 10)
theorem t133627_ok : checkTreeNode 12 85 12 [1,3,11,7,5,0,0,6,9,8,2] [] [] t133627 = true := by
  decide +kernel
def t133626 : CertTree := (.dual 48 [(2,p 0x174c8314398834518828c2),(1,p 0x1344731431882c418820c2),(2,p 0x11447314318824418820c2),(3,p 0x89e318a1c318818c2),(1,p 0x1e318c)] [])
theorem t133626_ok : checkTreeNode 12 85 12 [1,3,0,7,5,0,0,6,9,8,2] [11] [] t133626 = true := by
  decide +kernel
def t133625 : CertTree := (.advance 3 5 t169069)
theorem t133625_ok : checkTreeNode 12 85 12 [1,3,0,7,5,0,9,6,11,8,2] [] [] t133625 = true := by
  dsimp only [t133625, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t169069_ok]
  decide +kernel
def t133624 : CertTree := (.advance 3 5 t169068)
theorem t133624_ok : checkTreeNode 12 85 12 [1,3,0,7,5,11,9,6,0,8,2] [] [] t133624 = true := by
  dsimp only [t133624, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t169068_ok]
  decide +kernel
def t133623 : CertTree := (.conflictDup 0 3 6 8)
theorem t133623_ok : checkTreeNode 12 85 12 [1,3,11,7,5,0,9,6,0,8,2] [] [] t133623 = true := by
  decide +kernel
def t133622 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e4c8314398834518828c2),(1,p 0x5cb4a04a4e44731431882c418820c2),(2,p 0x2e5a50447314318824418820c2),(3,p 0x2d291e318a1c318818c2),(1,p 0x318c)] [])
theorem t133622_ok : checkTreeNode 12 85 12 [1,3,0,7,5,0,9,6,0,8,2] [11] [] t133622 = true := by
  decide +kernel
def t133621 : CertTree := (.conflictDup 3 6 8 11)
theorem t133621_ok : checkTreeNode 12 85 12 [1,3,0,7,5,9,0,6,11,8,2] [] [] t133621 = true := by
  decide +kernel
def t133620 : CertTree := (.advance 3 5 t169067)
theorem t133620_ok : checkTreeNode 12 85 12 [1,3,0,7,5,9,11,6,0,8,2] [] [] t133620 = true := by
  dsimp only [t133620, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t169067_ok]
  decide +kernel
def t133619 : CertTree := (.conflictDup 1 3 4 6)
theorem t133619_ok : checkTreeNode 12 85 12 [1,3,11,7,5,9,0,6,0,8,2] [] [] t133619 = true := by
  decide +kernel
def t133618 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c834518828c2),(1,p 0x2e5a504c839839ca2c418820c2),(2,p 0x2e5a5044839839ca24418820c2),(3,p 0x2d292239cc1c318818c2),(1,p 0x39ce)] [])
theorem t133618_ok : checkTreeNode 12 85 12 [1,3,0,7,5,9,0,6,0,8,2] [11] [] t133618 = true := by
  decide +kernel
def t133617 : CertTree := (.advance 3 5 t169066)
theorem t133617_ok : checkTreeNode 12 85 12 [1,3,0,7,5,0,10,6,8,9,2] [] [] t133617 = true := by
  dsimp only [t133617, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t169066_ok]
  decide +kernel
def t133616 : CertTree := (.advance 3 5 t169065)
theorem t133616_ok : checkTreeNode 12 85 12 [1,3,0,7,5,10,0,6,8,9,2] [] [] t133616 = true := by
  dsimp only [t133616, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t169065_ok]
  decide +kernel
def t133615 : CertTree := (.advance 3 5 t169064)
theorem t133615_ok : checkTreeNode 12 85 12 [1,3,0,7,5,0,8,6,10,9,2] [] [] t133615 = true := by
  dsimp only [t133615, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t169064_ok]
  decide +kernel
def t133614 : CertTree := (.advance 3 5 t169063)
theorem t133614_ok : checkTreeNode 12 85 12 [1,3,0,7,5,10,8,6,0,9,2] [] [] t133614 = true := by
  dsimp only [t133614, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t169063_ok]
  decide +kernel
def t133613 : CertTree := (.advance 3 5 t169062)
theorem t133613_ok : checkTreeNode 12 85 12 [1,3,0,7,5,8,0,6,10,9,2] [] [] t133613 = true := by
  dsimp only [t133613, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t169062_ok]
  decide +kernel
def t133612 : CertTree := (.advance 3 5 t169061)
theorem t133612_ok : checkTreeNode 12 85 12 [1,3,0,7,5,8,10,6,0,9,2] [] [] t133612 = true := by
  dsimp only [t133612, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t169061_ok]
  decide +kernel
def t95344 : CertTree := (.branch false t133664 [(2,t133665),(3,t133666),(6,t133667)])
theorem t95344_ok : checkTreeNode 12 85 11 [1,3,0,0,5,9,0,6,7,8,2] [] [] t95344 = true := by
  dsimp only [t95344, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t133664_ok,t133665_ok,t133666_ok,t133667_ok]
  decide +kernel
def t95343 : CertTree := (.branch false t133660 [(2,t133661),(5,t133662),(6,t133663)])
theorem t95343_ok : checkTreeNode 12 85 11 [1,3,0,9,5,0,0,6,7,8,2] [] [] t95343 = true := by
  dsimp only [t95343, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t133660_ok,t133661_ok,t133662_ok,t133663_ok]
  decide +kernel
def t95342 : CertTree := (.conflictDup 5 7 8 11)
theorem t95342_ok : checkTreeNode 12 85 11 [1,3,0,0,5,10,8,6,7,9,2] [] [] t95342 = true := by
  decide +kernel
def t95341 : CertTree := (.advance 9 11 t133659)
theorem t95341_ok : checkTreeNode 12 85 11 [1,3,0,10,5,0,8,6,7,9,2] [] [] t95341 = true := by
  dsimp only [t95341, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t133659_ok]
  decide +kernel
def t95340 : CertTree := (.conflictDup 1 3 7 9)
theorem t95340_ok : checkTreeNode 12 85 11 [1,3,10,0,5,0,8,6,7,9,2] [] [] t95340 = true := by
  decide +kernel
def t95339 : CertTree := (.dual 48 [(2,p 0x990628f34518828c2),(1,p 0x88e628d2c418820c2),(2,p 0x88e628d24418820c2),(3,p 0x78c628b1c318818c2),(1,p 0x63182108)] [])
theorem t95339_ok : checkTreeNode 12 85 11 [1,3,0,0,5,0,8,6,7,9,2] [10] [] t95339 = true := by
  decide +kernel
def t95338 : CertTree := (.conflictDup 0 3 9 11)
theorem t95338_ok : checkTreeNode 12 85 11 [1,3,8,0,5,0,9,6,7,10,2] [] [] t95338 = true := by
  decide +kernel
def t95337 : CertTree := (.conflictDup 4 6 6 8)
theorem t95337_ok : checkTreeNode 12 85 11 [1,3,8,0,5,10,9,6,7,0,2] [] [] t95337 = true := by
  decide +kernel
def t95336 : CertTree := (.conflictDup 0 4 6 9)
theorem t95336_ok : checkTreeNode 12 85 11 [1,3,8,10,5,0,9,6,7,0,2] [] [] t95336 = true := by
  decide +kernel
def t95335 : CertTree := (.dual 48 [(2,p 0xb96a48b5205a8e4c831478c41852082902),(1,p 0x5cb5245a9044731468a41842082102),(2,p 0x5cb5245a9044731468841842082102),(3,p 0x2e5a923c63142908),(1,p 0x16a5063182108)] [])
theorem t95335_ok : checkTreeNode 12 85 11 [1,3,8,0,5,0,9,6,7,0,2] [10] [] t95335 = true := by
  decide +kernel
def t95334 : CertTree := (.conflictDup 0 3 9 11)
theorem t95334_ok : checkTreeNode 12 85 11 [1,3,8,0,5,9,0,6,7,10,2] [] [] t95334 = true := by
  decide +kernel
def t95333 : CertTree := (.advance 1 3 t133658)
theorem t95333_ok : checkTreeNode 12 85 11 [1,3,8,0,5,9,10,6,7,0,2] [] [] t95333 = true := by
  dsimp only [t95333, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t133658_ok]
  decide +kernel
def t95332 : CertTree := (.dual 48 [(2,p 0xb96a48b520b92730839439c8),(1,p 0x5cb5245a904c839839ca),(2,p 0x5cb5245a9044839839ca),(3,p 0x172d492239cc),(1,p 0xb52839ce)] [])
theorem t95332_ok : checkTreeNode 12 85 11 [1,3,8,10,5,9,0,6,7,0,2] [] [] t95332 = true := by
  decide +kernel
def t95331 : CertTree := (.dual 48 [(2,p 0xb96a48b520b92730839478c41852082902),(1,p 0xb96a48b520990730739468a41842082102),(2,p 0xb96a48b520890730739468841842082102),(3,p 0x2e5a924473982908),(1,p 0x16a50739c2108)] [])
theorem t95331_ok : checkTreeNode 12 85 11 [1,3,8,0,5,9,0,6,7,0,2] [10] [] t95331 = true := by
  decide +kernel
def t95330 : CertTree := (.branch false t133654 [(2,t133655),(3,t133656),(5,t133657)])
theorem t95330_ok : checkTreeNode 12 85 11 [1,3,0,0,5,0,7,6,9,8,2] [] [] t95330 = true := by
  dsimp only [t95330, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t133654_ok,t133655_ok,t133656_ok,t133657_ok]
  decide +kernel
def t95329 : CertTree := (.branch false t133650 [(2,t133651),(3,t133652),(8,t133653)])
theorem t95329_ok : checkTreeNode 12 85 11 [1,3,0,0,5,9,7,6,0,8,2] [] [] t95329 = true := by
  dsimp only [t95329, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t133650_ok,t133651_ok,t133652_ok,t133653_ok]
  decide +kernel
def t95328 : CertTree := (.branch false t133646 [(2,t133647),(5,t133648),(8,t133649)])
theorem t95328_ok : checkTreeNode 12 85 11 [1,3,0,9,5,0,7,6,0,8,2] [] [] t95328 = true := by
  dsimp only [t95328, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t133646_ok,t133647_ok,t133648_ok,t133649_ok]
  decide +kernel
def t95327 : CertTree := (.conflictDup 5 7 8 10)
theorem t95327_ok : checkTreeNode 12 85 11 [1,3,0,0,5,10,7,6,8,9,2] [] [] t95327 = true := by
  decide +kernel
def t95326 : CertTree := (.advance 9 11 t133645)
theorem t95326_ok : checkTreeNode 12 85 11 [1,3,0,10,5,0,7,6,8,9,2] [] [] t95326 = true := by
  dsimp only [t95326, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t133645_ok]
  decide +kernel
def t95325 : CertTree := (.conflictDup 0 3 7 9)
theorem t95325_ok : checkTreeNode 12 85 11 [1,3,10,0,5,0,7,6,8,9,2] [] [] t95325 = true := by
  decide +kernel
def t95324 : CertTree := (.dual 48 [(2,p 0x990628f34518828c2),(1,p 0x88e628d2c418820c2),(2,p 0x88e628d24418820c2),(3,p 0x78c628b1c318818c2),(1,p 0x63182108)] [])
theorem t95324_ok : checkTreeNode 12 85 11 [1,3,0,0,5,0,7,6,8,9,2] [10] [] t95324 = true := by
  decide +kernel
def t95323 : CertTree := (.conflictDup 0 3 9 11)
theorem t95323_ok : checkTreeNode 12 85 11 [1,3,8,0,5,0,7,6,9,10,2] [] [] t95323 = true := by
  decide +kernel
def t95322 : CertTree := (.conflictDup 4 6 7 9)
theorem t95322_ok : checkTreeNode 12 85 11 [1,3,8,0,5,10,7,6,9,0,2] [] [] t95322 = true := by
  decide +kernel
def t95321 : CertTree := (.conflictDup 3 5 7 9)
theorem t95321_ok : checkTreeNode 12 85 11 [1,3,8,10,5,0,7,6,9,0,2] [] [] t95321 = true := by
  decide +kernel
def t95320 : CertTree := (.dual 48 [(2,p 0xb96a48b5205a8e4c831478c41852082902),(1,p 0x5cb5245a9044731468a41842082102),(2,p 0x5cb5245a9044731468841842082102),(3,p 0x2e5a923c63142908),(1,p 0x16a5063182108)] [])
theorem t95320_ok : checkTreeNode 12 85 11 [1,3,8,0,5,0,7,6,9,0,2] [10] [] t95320 = true := by
  decide +kernel
def t95319 : CertTree := (.branch false t133641 [(2,t133642),(3,t133643),(6,t133644)])
theorem t95319_ok : checkTreeNode 12 85 11 [1,3,0,0,5,7,0,6,9,8,2] [] [] t95319 = true := by
  dsimp only [t95319, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t133641_ok,t133642_ok,t133643_ok,t133644_ok]
  decide +kernel
def t95318 : CertTree := (.branch false t133637 [(2,t133638),(3,t133639),(8,t133640)])
theorem t95318_ok : checkTreeNode 12 85 11 [1,3,0,0,5,7,9,6,0,8,2] [] [] t95318 = true := by
  dsimp only [t95318, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t133637_ok,t133638_ok,t133639_ok,t133640_ok]
  decide +kernel
def t95317 : CertTree := (.branch false t133633 [(2,t133634),(6,t133635),(8,t133636)])
theorem t95317_ok : checkTreeNode 12 85 11 [1,3,0,9,5,7,0,6,0,8,2] [] [] t95317 = true := by
  dsimp only [t95317, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t133633_ok,t133634_ok,t133635_ok,t133636_ok]
  decide +kernel
def t95316 : CertTree := (.conflictDup 5 7 8 10)
theorem t95316_ok : checkTreeNode 12 85 11 [1,3,0,0,5,7,10,6,8,9,2] [] [] t95316 = true := by
  decide +kernel
def t95315 : CertTree := (.advance 9 11 t133632)
theorem t95315_ok : checkTreeNode 12 85 11 [1,3,0,10,5,7,0,6,8,9,2] [] [] t95315 = true := by
  dsimp only [t95315, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t133632_ok]
  decide +kernel
def t95314 : CertTree := (.conflictDup 0 3 7 9)
theorem t95314_ok : checkTreeNode 12 85 11 [1,3,10,0,5,7,0,6,8,9,2] [] [] t95314 = true := by
  decide +kernel
def t95313 : CertTree := (.dual 48 [(2,p 0x1724e610728f34518828c2),(1,p 0x1320e60e728d2c418820c2),(2,p 0x1120e60e728d24418820c2),(3,p 0x88e730b1c318818c2),(1,p 0x739c2108)] [])
theorem t95313_ok : checkTreeNode 12 85 11 [1,3,0,0,5,7,0,6,8,9,2] [10] [] t95313 = true := by
  decide +kernel
def t95312 : CertTree := (.conflictDup 4 6 9 11)
theorem t95312_ok : checkTreeNode 12 85 11 [1,3,0,0,5,7,9,6,8,10,2] [] [] t95312 = true := by
  decide +kernel
def t95311 : CertTree := (.conflictDup 3 5 6 8)
theorem t95311_ok : checkTreeNode 12 85 11 [1,3,0,10,5,7,9,6,8,0,2] [] [] t95311 = true := by
  decide +kernel
def t95310 : CertTree := (.conflictDup 0 3 7 9)
theorem t95310_ok : checkTreeNode 12 85 11 [1,3,10,0,5,7,9,6,8,0,2] [] [] t95310 = true := by
  decide +kernel
def t95309 : CertTree := (.dual 48 [(2,p 0x2e5a922d4816a38f34518828c2),(1,p 0x172d4916a40d2c418820c2),(2,p 0x172d4916a40d24418820c2),(3,p 0xb96a48b1c318818c2),(1,p 0xb5282108)] [])
theorem t95309_ok : checkTreeNode 12 85 11 [1,3,0,0,5,7,9,6,8,0,2] [10] [] t95309 = true := by
  decide +kernel
def t95308 : CertTree := (.conflictDup 5 8 8 11)
theorem t95308_ok : checkTreeNode 12 85 11 [1,3,0,0,5,7,8,6,10,9,2] [] [] t95308 = true := by
  decide +kernel
def t95307 : CertTree := (.conflictDup 3 5 5 7)
theorem t95307_ok : checkTreeNode 12 85 11 [1,3,0,10,5,7,8,6,0,9,2] [] [] t95307 = true := by
  decide +kernel
def t95306 : CertTree := (.conflictDup 0 3 6 8)
theorem t95306_ok : checkTreeNode 12 85 11 [1,3,10,0,5,7,8,6,0,9,2] [] [] t95306 = true := by
  decide +kernel
def t95305 : CertTree := (.dual 48 [(2,p 0x2e5a502d2712930f34518828c2),(1,p 0x172d2812938d2c418820c2),(2,p 0xb96940d24418820c2),(3,p 0x16948b1c318818c2),(1,p 0x2108)] [])
theorem t95305_ok : checkTreeNode 12 85 11 [1,3,0,0,5,7,8,6,0,9,2] [10] [] t95305 = true := by
  decide +kernel
def t95304 : CertTree := (.advance 9 11 t133631)
theorem t95304_ok : checkTreeNode 12 85 11 [1,3,0,8,5,7,0,6,10,9,2] [] [] t95304 = true := by
  dsimp only [t95304, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t133631_ok]
  decide +kernel
def t95303 : CertTree := (.advance 9 11 t133630)
theorem t95303_ok : checkTreeNode 12 85 11 [1,3,0,8,5,7,10,6,0,9,2] [] [] t95303 = true := by
  dsimp only [t95303, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t133630_ok]
  decide +kernel
def t95302 : CertTree := (.conflictDup 1 3 3 5)
theorem t95302_ok : checkTreeNode 12 85 11 [1,3,10,8,5,7,0,6,0,9,2] [] [] t95302 = true := by
  decide +kernel
def t95301 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c834518828c2),(1,p 0x2e5a504c839839ca2c418820c2),(2,p 0x2e5a5044839839ca24418820c2),(3,p 0x2d292239cc1c318818c2),(1,p 0x39ce)] [])
theorem t95301_ok : checkTreeNode 12 85 11 [1,3,0,8,5,7,0,6,0,9,2] [10] [] t95301 = true := by
  decide +kernel
def t95300 : CertTree := (.conflictDup 4 6 9 11)
theorem t95300_ok : checkTreeNode 12 85 11 [1,3,0,8,5,7,0,6,9,10,2] [] [] t95300 = true := by
  decide +kernel
def t95299 : CertTree := (.dual 9 [(1,p 0xb96a48b5205a8e2c518828c2)] [])
theorem t95299_ok : checkTreeNode 12 85 11 [1,3,0,8,5,7,10,6,9,0,2] [] [] t95299 = true := by
  decide +kernel
def t95298 : CertTree := (.conflictDup 1 3 3 5)
theorem t95298_ok : checkTreeNode 12 85 11 [1,3,10,8,5,7,0,6,9,0,2] [] [] t95298 = true := by
  decide +kernel
def t95297 : CertTree := (.dual 48 [(2,p 0xb96a48b520b92730839439c834518828c2),(1,p 0x5cb5245a904c839839ca2c418820c2),(2,p 0x5cb5245a9044839839ca24418820c2),(3,p 0x172d492239cc1c318818c2),(1,p 0xb52839ce)] [])
theorem t95297_ok : checkTreeNode 12 85 11 [1,3,0,8,5,7,0,6,9,0,2] [10] [] t95297 = true := by
  decide +kernel
def t95296 : CertTree := (.branch false t133626 [(2,t133627),(5,t133628),(6,t133629)])
theorem t95296_ok : checkTreeNode 12 85 11 [1,3,0,7,5,0,0,6,9,8,2] [] [] t95296 = true := by
  dsimp only [t95296, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t133626_ok,t133627_ok,t133628_ok,t133629_ok]
  decide +kernel
def t95295 : CertTree := (.branch false t133622 [(2,t133623),(5,t133624),(8,t133625)])
theorem t95295_ok : checkTreeNode 12 85 11 [1,3,0,7,5,0,9,6,0,8,2] [] [] t95295 = true := by
  dsimp only [t95295, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t133622_ok,t133623_ok,t133624_ok,t133625_ok]
  decide +kernel
def t95294 : CertTree := (.branch false t133618 [(2,t133619),(6,t133620),(8,t133621)])
theorem t95294_ok : checkTreeNode 12 85 11 [1,3,0,7,5,9,0,6,0,8,2] [] [] t95294 = true := by
  dsimp only [t95294, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t133618_ok,t133619_ok,t133620_ok,t133621_ok]
  decide +kernel
def t95293 : CertTree := (.advance 9 11 t133617)
theorem t95293_ok : checkTreeNode 12 85 11 [1,3,0,7,5,0,10,6,8,9,2] [] [] t95293 = true := by
  dsimp only [t95293, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t133617_ok]
  decide +kernel
def t95292 : CertTree := (.advance 9 11 t133616)
theorem t95292_ok : checkTreeNode 12 85 11 [1,3,0,7,5,10,0,6,8,9,2] [] [] t95292 = true := by
  dsimp only [t95292, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t133616_ok]
  decide +kernel
def t95291 : CertTree := (.conflictDup 2 4 8 10)
theorem t95291_ok : checkTreeNode 12 85 11 [1,3,10,7,5,0,0,6,8,9,2] [] [] t95291 = true := by
  decide +kernel
def t95290 : CertTree := (.dual 48 [(2,p 0x174c8314398834518828c2),(1,p 0x1344731431882c418820c2),(2,p 0x11447314318824418820c2),(3,p 0x89e318a1c318818c2),(1,p 0x1e318c)] [])
theorem t95290_ok : checkTreeNode 12 85 11 [1,3,0,7,5,0,0,6,8,9,2] [10] [] t95290 = true := by
  decide +kernel
def t95289 : CertTree := (.conflictDup 3 5 9 11)
theorem t95289_ok : checkTreeNode 12 85 11 [1,3,0,7,5,0,9,6,8,10,2] [] [] t95289 = true := by
  decide +kernel
def t95288 : CertTree := (.conflictDup 4 6 6 8)
theorem t95288_ok : checkTreeNode 12 85 11 [1,3,0,7,5,10,9,6,8,0,2] [] [] t95288 = true := by
  decide +kernel
def t95287 : CertTree := (.conflictDup 0 3 7 9)
theorem t95287_ok : checkTreeNode 12 85 11 [1,3,10,7,5,0,9,6,8,0,2] [] [] t95287 = true := by
  decide +kernel
def t95286 : CertTree := (.dual 48 [(2,p 0xb96a48b5205a8e4c8314398834518828c2),(1,p 0x5cb5245a9044731431882c418820c2),(2,p 0x5cb5245a90447314318824418820c2),(3,p 0x172d491e318a1c318818c2),(1,p 0xb528318c)] [])
theorem t95286_ok : checkTreeNode 12 85 11 [1,3,0,7,5,0,9,6,8,0,2] [10] [] t95286 = true := by
  decide +kernel
def t95285 : CertTree := (.advance 9 11 t133615)
theorem t95285_ok : checkTreeNode 12 85 11 [1,3,0,7,5,0,8,6,10,9,2] [] [] t95285 = true := by
  dsimp only [t95285, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t133615_ok]
  decide +kernel
def t95284 : CertTree := (.advance 9 11 t133614)
theorem t95284_ok : checkTreeNode 12 85 11 [1,3,0,7,5,10,8,6,0,9,2] [] [] t95284 = true := by
  dsimp only [t95284, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t133614_ok]
  decide +kernel
def t95283 : CertTree := (.conflictDup 0 3 6 8)
theorem t95283_ok : checkTreeNode 12 85 11 [1,3,10,7,5,0,8,6,0,9,2] [] [] t95283 = true := by
  decide +kernel
def t95282 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e4c8314398834518828c2),(1,p 0x5cb4a04a4e44731431882c418820c2),(2,p 0x2e5a50447314318824418820c2),(3,p 0x2d291e318a1c318818c2),(1,p 0x318c)] [])
theorem t95282_ok : checkTreeNode 12 85 11 [1,3,0,7,5,0,8,6,0,9,2] [10] [] t95282 = true := by
  decide +kernel
def t95281 : CertTree := (.conflictDup 3 5 9 11)
theorem t95281_ok : checkTreeNode 12 85 11 [1,3,0,7,5,0,8,6,9,10,2] [] [] t95281 = true := by
  decide +kernel
def t95280 : CertTree := (.conflictDup 4 6 7 9)
theorem t95280_ok : checkTreeNode 12 85 11 [1,3,0,7,5,10,8,6,9,0,2] [] [] t95280 = true := by
  decide +kernel
def t95279 : CertTree := (.conflictDup 0 3 6 8)
theorem t95279_ok : checkTreeNode 12 85 11 [1,3,10,7,5,0,8,6,9,0,2] [] [] t95279 = true := by
  decide +kernel
def t95278 : CertTree := (.dual 48 [(2,p 0xb96a48b5205a8e4c8314398834518828c2),(1,p 0x5cb5245a9044731431882c418820c2),(2,p 0x5cb5245a90447314318824418820c2),(3,p 0x172d491e318a1c318818c2),(1,p 0xb528318c)] [])
theorem t95278_ok : checkTreeNode 12 85 11 [1,3,0,7,5,0,8,6,9,0,2] [10] [] t95278 = true := by
  decide +kernel
def t95277 : CertTree := (.advance 9 11 t133613)
theorem t95277_ok : checkTreeNode 12 85 11 [1,3,0,7,5,8,0,6,10,9,2] [] [] t95277 = true := by
  dsimp only [t95277, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t133613_ok]
  decide +kernel
def t95276 : CertTree := (.advance 9 11 t133612)
theorem t95276_ok : checkTreeNode 12 85 11 [1,3,0,7,5,8,10,6,0,9,2] [] [] t95276 = true := by
  dsimp only [t95276, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t133612_ok]
  decide +kernel
def t95275 : CertTree := (.conflictDup 1 3 4 6)
theorem t95275_ok : checkTreeNode 12 85 11 [1,3,10,7,5,8,0,6,0,9,2] [] [] t95275 = true := by
  decide +kernel
def t95274 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c834518828c2),(1,p 0x2e5a504c839839ca2c418820c2),(2,p 0x2e5a5044839839ca24418820c2),(3,p 0x2d292239cc1c318818c2),(1,p 0x39ce)] [])
theorem t95274_ok : checkTreeNode 12 85 11 [1,3,0,7,5,8,0,6,0,9,2] [10] [] t95274 = true := by
  decide +kernel
def t95273 : CertTree := (.conflictDup 3 5 9 11)
theorem t95273_ok : checkTreeNode 12 85 11 [1,3,0,7,5,8,0,6,9,10,2] [] [] t95273 = true := by
  decide +kernel
def t95272 : CertTree := (.dual 9 [(1,p 0xb96a48b5205a8e2c518828c2)] [])
theorem t95272_ok : checkTreeNode 12 85 11 [1,3,0,7,5,8,10,6,9,0,2] [] [] t95272 = true := by
  decide +kernel
def t95271 : CertTree := (.conflictDup 1 3 4 6)
theorem t95271_ok : checkTreeNode 12 85 11 [1,3,10,7,5,8,0,6,9,0,2] [] [] t95271 = true := by
  decide +kernel
def t95270 : CertTree := (.dual 48 [(2,p 0xb96a48b520b92730839439c834518828c2),(1,p 0x5cb5245a904c839839ca2c418820c2),(2,p 0x5cb5245a9044839839ca24418820c2),(3,p 0x172d492239cc1c318818c2),(1,p 0xb52839ce)] [])
theorem t95270_ok : checkTreeNode 12 85 11 [1,3,0,7,5,8,0,6,9,0,2] [10] [] t95270 = true := by
  decide +kernel
def t58207 : CertTree := (.conflictDup 6 8 8 10)
theorem t58207_ok : checkTreeNode 12 85 10 [1,3,0,0,5,0,9,6,7,8,2] [] [] t58207 = true := by
  decide +kernel
def t58206 : CertTree := (.advance 9 11 t95344)
theorem t58206_ok : checkTreeNode 12 85 10 [1,3,0,0,5,9,0,6,7,8,2] [] [] t58206 = true := by
  dsimp only [t58206, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t95344_ok]
  decide +kernel
def t58205 : CertTree := (.advance 9 11 t95343)
theorem t58205_ok : checkTreeNode 12 85 10 [1,3,0,9,5,0,0,6,7,8,2] [] [] t58205 = true := by
  dsimp only [t58205, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t95343_ok]
  decide +kernel
def t58204 : CertTree := (.conflictDup 0 3 7 9)
theorem t58204_ok : checkTreeNode 12 85 10 [1,3,9,0,5,0,0,6,7,8,2] [] [] t58204 = true := by
  decide +kernel
def t58203 : CertTree := (.dual 48 [(2,p 0x2e990628f34518828c2),(1,p 0x2688e628d2c418820c2),(2,p 0x2288e628d24418820c2),(3,p 0x2278c628b1c318818c2),(1,p 0x3c63182108)] [])
theorem t58203_ok : checkTreeNode 12 85 10 [1,3,0,0,5,0,0,6,7,8,2] [9] [] t58203 = true := by
  decide +kernel
def t58202 : CertTree := (.branch false t95339 [(2,t95340),(3,t95341),(5,t95342)])
theorem t58202_ok : checkTreeNode 12 85 10 [1,3,0,0,5,0,8,6,7,9,2] [] [] t58202 = true := by
  dsimp only [t58202, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t95339_ok,t95340_ok,t95341_ok,t95342_ok]
  decide +kernel
def t58201 : CertTree := (.conflictDup 4 6 6 8)
theorem t58201_ok : checkTreeNode 12 85 10 [1,3,0,0,5,9,8,6,7,0,2] [] [] t58201 = true := by
  decide +kernel
def t58200 : CertTree := (.conflictDup 3 5 6 8)
theorem t58200_ok : checkTreeNode 12 85 10 [1,3,0,9,5,0,8,6,7,0,2] [] [] t58200 = true := by
  decide +kernel
def t58199 : CertTree := (.conflictDup 0 3 7 9)
theorem t58199_ok : checkTreeNode 12 85 10 [1,3,9,0,5,0,8,6,7,0,2] [] [] t58199 = true := by
  decide +kernel
def t58198 : CertTree := (.dual 48 [(2,p 0x172d4916a40b51c990628f34518828c2),(1,p 0xb96a48b52088e628d2c418820c2),(2,p 0xb96a48b52088e628d24418820c2),(3,p 0x5cb52478c628b1c318818c2),(1,p 0x16a5063182108)] [])
theorem t58198_ok : checkTreeNode 12 85 10 [1,3,0,0,5,0,8,6,7,0,2] [9] [] t58198 = true := by
  decide +kernel
def t58197 : CertTree := (.conflictDup 1 3 9 11)
theorem t58197_ok : checkTreeNode 12 85 10 [1,3,8,0,5,0,0,6,7,9,2] [] [] t58197 = true := by
  decide +kernel
def t58196 : CertTree := (.branch false t95335 [(3,t95336),(5,t95337),(9,t95338)])
theorem t58196_ok : checkTreeNode 12 85 10 [1,3,8,0,5,0,9,6,7,0,2] [] [] t58196 = true := by
  dsimp only [t58196, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t95335_ok,t95336_ok,t95337_ok,t95338_ok]
  decide +kernel
def t58195 : CertTree := (.branch false t95331 [(3,t95332),(6,t95333),(9,t95334)])
theorem t58195_ok : checkTreeNode 12 85 10 [1,3,8,0,5,9,0,6,7,0,2] [] [] t58195 = true := by
  dsimp only [t58195, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t95331_ok,t95332_ok,t95333_ok,t95334_ok]
  decide +kernel
def t58194 : CertTree := (.dual 48 [(2,p 0x2e5a922d482e99062873103186),(1,p 0x172d4916a4134473143188),(2,p 0x172d4916a4114473143188),(3,p 0x5cb52489e318a),(1,p 0x2d4a1e318c)] [])
theorem t58194_ok : checkTreeNode 12 85 10 [1,3,8,9,5,0,0,6,7,0,2] [] [] t58194 = true := by
  decide +kernel
def t58193 : CertTree := (.dual 48 [(2,p 0x172d4916a4174c831478c41852082902),(1,p 0x172d4916a41344731468a41842082102),(2,p 0x172d4916a41144731468841842082102),(3,p 0xb96a4913c63142908),(1,p 0x5a943c63182108)] [])
theorem t58193_ok : checkTreeNode 12 85 10 [1,3,8,0,5,0,0,6,7,0,2] [9] [] t58193 = true := by
  decide +kernel
def t58192 : CertTree := (.advance 9 11 t95330)
theorem t58192_ok : checkTreeNode 12 85 10 [1,3,0,0,5,0,7,6,9,8,2] [] [] t58192 = true := by
  dsimp only [t58192, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t95330_ok]
  decide +kernel
def t58191 : CertTree := (.advance 9 11 t95329)
theorem t58191_ok : checkTreeNode 12 85 10 [1,3,0,0,5,9,7,6,0,8,2] [] [] t58191 = true := by
  dsimp only [t58191, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t95329_ok]
  decide +kernel
def t58190 : CertTree := (.advance 9 11 t95328)
theorem t58190_ok : checkTreeNode 12 85 10 [1,3,0,9,5,0,7,6,0,8,2] [] [] t58190 = true := by
  dsimp only [t58190, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t95328_ok]
  decide +kernel
def t58189 : CertTree := (.conflictDup 0 3 6 8)
theorem t58189_ok : checkTreeNode 12 85 10 [1,3,9,0,5,0,7,6,0,8,2] [] [] t58189 = true := by
  decide +kernel
def t58188 : CertTree := (.dual 48 [(2,p 0xb96940b49c990628f34518828c2),(1,p 0xb96940949c88e628d2c418820c2),(2,p 0x5cb4a088e628d24418820c2),(3,p 0xb4a478c628b1c318818c2),(1,p 0x63182108)] [])
theorem t58188_ok : checkTreeNode 12 85 10 [1,3,0,0,5,0,7,6,0,8,2] [9] [] t58188 = true := by
  decide +kernel
def t58187 : CertTree := (.branch false t95324 [(2,t95325),(3,t95326),(5,t95327)])
theorem t58187_ok : checkTreeNode 12 85 10 [1,3,0,0,5,0,7,6,8,9,2] [] [] t58187 = true := by
  dsimp only [t58187, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t95324_ok,t95325_ok,t95326_ok,t95327_ok]
  decide +kernel
def t58186 : CertTree := (.conflictDup 4 6 7 9)
theorem t58186_ok : checkTreeNode 12 85 10 [1,3,0,0,5,9,7,6,8,0,2] [] [] t58186 = true := by
  decide +kernel
def t58185 : CertTree := (.conflictDup 3 5 7 9)
theorem t58185_ok : checkTreeNode 12 85 10 [1,3,0,9,5,0,7,6,8,0,2] [] [] t58185 = true := by
  decide +kernel
def t58184 : CertTree := (.conflictDup 0 3 6 8)
theorem t58184_ok : checkTreeNode 12 85 10 [1,3,9,0,5,0,7,6,8,0,2] [] [] t58184 = true := by
  decide +kernel
def t58183 : CertTree := (.dual 48 [(2,p 0x172d4916a40b51c990628f34518828c2),(1,p 0xb96a48b52088e628d2c418820c2),(2,p 0xb96a48b52088e628d24418820c2),(3,p 0x5cb52478c628b1c318818c2),(1,p 0x16a5063182108)] [])
theorem t58183_ok : checkTreeNode 12 85 10 [1,3,0,0,5,0,7,6,8,0,2] [9] [] t58183 = true := by
  decide +kernel
def t58182 : CertTree := (.conflictDup 1 3 9 11)
theorem t58182_ok : checkTreeNode 12 85 10 [1,3,8,0,5,0,7,6,0,9,2] [] [] t58182 = true := by
  decide +kernel
def t58181 : CertTree := (.branch false t95320 [(3,t95321),(5,t95322),(9,t95323)])
theorem t58181_ok : checkTreeNode 12 85 10 [1,3,8,0,5,0,7,6,9,0,2] [] [] t58181 = true := by
  dsimp only [t58181, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t95320_ok,t95321_ok,t95322_ok,t95323_ok]
  decide +kernel
def t58180 : CertTree := (.dual 10006 [(455,p 0xbae5a502d2712930949488e41862083102),(1818,p 0x174c94a02108),(1363,p 0x5c94a42108)] [])
theorem t58180_ok : checkTreeNode 12 85 10 [1,3,8,0,5,9,7,6,0,0,2] [] [] t58180 = true := by
  decide +kernel
def t58179 : CertTree := (.dual 10000 [(1250,p 0x175cb4a0524e4483143188),(1250,p 0xa528318c)] [])
theorem t58179_ok : checkTreeNode 12 85 10 [1,3,8,9,5,0,7,6,0,0,2] [] [] t58179 = true := by
  decide +kernel
def t58178 : CertTree := (.dual 48 [(2,p 0x175cb4a05a4e4c831478c41852082902),(1,p 0x175cb4a04a4e44731468a41842082102),(2,p 0xbae5a5044731468841842082102),(3,p 0x2e5a523c63142908),(1,p 0x16a5063182108)] [])
theorem t58178_ok : checkTreeNode 12 85 10 [1,3,8,0,5,0,7,6,0,0,2] [9] [] t58178 = true := by
  decide +kernel
def t58177 : CertTree := (.advance 9 11 t95319)
theorem t58177_ok : checkTreeNode 12 85 10 [1,3,0,0,5,7,0,6,9,8,2] [] [] t58177 = true := by
  dsimp only [t58177, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t95319_ok]
  decide +kernel
def t58176 : CertTree := (.advance 9 11 t95318)
theorem t58176_ok : checkTreeNode 12 85 10 [1,3,0,0,5,7,9,6,0,8,2] [] [] t58176 = true := by
  dsimp only [t58176, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t95318_ok]
  decide +kernel
def t58175 : CertTree := (.advance 9 11 t95317)
theorem t58175_ok : checkTreeNode 12 85 10 [1,3,0,9,5,7,0,6,0,8,2] [] [] t58175 = true := by
  dsimp only [t58175, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t95317_ok]
  decide +kernel
def t58174 : CertTree := (.conflictDup 1 3 4 6)
theorem t58174_ok : checkTreeNode 12 85 10 [1,3,9,0,5,7,0,6,0,8,2] [] [] t58174 = true := by
  decide +kernel
def t58173 : CertTree := (.dual 48 [(2,p 0xb96941724e610728f34518828c2),(1,p 0xb96941320e60e728d2c418820c2),(2,p 0xb96941120e60e728d24418820c2),(3,p 0xb4a488e730b1c318818c2),(1,p 0x739c2108)] [])
theorem t58173_ok : checkTreeNode 12 85 10 [1,3,0,0,5,7,0,6,0,8,2] [9] [] t58173 = true := by
  decide +kernel
def t58172 : CertTree := (.branch false t95313 [(2,t95314),(3,t95315),(6,t95316)])
theorem t58172_ok : checkTreeNode 12 85 10 [1,3,0,0,5,7,0,6,8,9,2] [] [] t58172 = true := by
  dsimp only [t58172, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t95313_ok,t95314_ok,t95315_ok,t95316_ok]
  decide +kernel
def t58171 : CertTree := (.branch false t95309 [(2,t95310),(3,t95311),(9,t95312)])
theorem t58171_ok : checkTreeNode 12 85 10 [1,3,0,0,5,7,9,6,8,0,2] [] [] t58171 = true := by
  dsimp only [t58171, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t95309_ok,t95310_ok,t95311_ok,t95312_ok]
  decide +kernel
def t58170 : CertTree := (.conflictDup 3 5 7 9)
theorem t58170_ok : checkTreeNode 12 85 10 [1,3,0,9,5,7,0,6,8,0,2] [] [] t58170 = true := by
  decide +kernel
def t58169 : CertTree := (.conflictDup 1 3 4 6)
theorem t58169_ok : checkTreeNode 12 85 10 [1,3,9,0,5,7,0,6,8,0,2] [] [] t58169 = true := by
  decide +kernel
def t58168 : CertTree := (.dual 48 [(2,p 0x172d4916a41724e610728f34518828c2),(1,p 0x172d4916a41320e60e728d2c418820c2),(2,p 0x172d4916a41120e60e728d24418820c2),(3,p 0x5cb52488e730b1c318818c2),(1,p 0x16a50739c2108)] [])
theorem t58168_ok : checkTreeNode 12 85 10 [1,3,0,0,5,7,0,6,8,0,2] [9] [] t58168 = true := by
  decide +kernel
def t58167 : CertTree := (.branch false t95305 [(2,t95306),(3,t95307),(8,t95308)])
theorem t58167_ok : checkTreeNode 12 85 10 [1,3,0,0,5,7,8,6,0,9,2] [] [] t58167 = true := by
  dsimp only [t58167, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t95305_ok,t95306_ok,t95307_ok,t95308_ok]
  decide +kernel
def t58166 : CertTree := (.conflictDup 5 7 7 9)
theorem t58166_ok : checkTreeNode 12 85 10 [1,3,0,0,5,7,8,6,9,0,2] [] [] t58166 = true := by
  decide +kernel
def t58165 : CertTree := (.conflictDup 3 5 6 8)
theorem t58165_ok : checkTreeNode 12 85 10 [1,3,0,9,5,7,8,6,0,0,2] [] [] t58165 = true := by
  decide +kernel
def t58164 : CertTree := (.conflictDup 1 3 4 6)
theorem t58164_ok : checkTreeNode 12 85 10 [1,3,9,0,5,7,8,6,0,0,2] [] [] t58164 = true := by
  decide +kernel
def t58163 : CertTree := (.dual 48 [(2,p 0xbae5a502d2712930f34518828c2),(1,p 0x5d72d2812938d2c418820c2),(2,p 0x2eb96940d24418820c2),(3,p 0xb96948b1c318818c2),(1,p 0xb5282108)] [])
theorem t58163_ok : checkTreeNode 12 85 10 [1,3,0,0,5,7,8,6,0,0,2] [9] [] t58163 = true := by
  decide +kernel
def t58162 : CertTree := (.branch false t95301 [(2,t95302),(6,t95303),(8,t95304)])
theorem t58162_ok : checkTreeNode 12 85 10 [1,3,0,8,5,7,0,6,0,9,2] [] [] t58162 = true := by
  dsimp only [t58162, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t95301_ok,t95302_ok,t95303_ok,t95304_ok]
  decide +kernel
def t58161 : CertTree := (.branch false t95297 [(2,t95298),(6,t95299),(9,t95300)])
theorem t58161_ok : checkTreeNode 12 85 10 [1,3,0,8,5,7,0,6,9,0,2] [] [] t58161 = true := by
  dsimp only [t58161, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t95297_ok,t95298_ok,t95299_ok,t95300_ok]
  decide +kernel
def t58160 : CertTree := (.dual 9997 [(833,p 0x5d72d281693894984a4a34618830c2),(834,p 0x2e4a52)] [])
theorem t58160_ok : checkTreeNode 12 85 10 [1,3,0,8,5,7,9,6,0,0,2] [] [] t58160 = true := by
  decide +kernel
def t58159 : CertTree := (.conflictDup 1 3 4 6)
theorem t58159_ok : checkTreeNode 12 85 10 [1,3,9,8,5,7,0,6,0,0,2] [] [] t58159 = true := by
  decide +kernel
def t58158 : CertTree := (.dual 48 [(2,p 0x175cb4a0b92730839439c834518828c2),(1,p 0xbae5a504c839839ca2c418820c2),(2,p 0xbae5a5044839839ca24418820c2),(3,p 0x172d292239cc1c318818c2),(1,p 0xb52839ce)] [])
theorem t58158_ok : checkTreeNode 12 85 10 [1,3,0,8,5,7,0,6,0,0,2] [9] [] t58158 = true := by
  decide +kernel
def t58157 : CertTree := (.advance 9 11 t95296)
theorem t58157_ok : checkTreeNode 12 85 10 [1,3,0,7,5,0,0,6,9,8,2] [] [] t58157 = true := by
  dsimp only [t58157, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t95296_ok]
  decide +kernel
def t58156 : CertTree := (.advance 9 11 t95295)
theorem t58156_ok : checkTreeNode 12 85 10 [1,3,0,7,5,0,9,6,0,8,2] [] [] t58156 = true := by
  dsimp only [t58156, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t95295_ok]
  decide +kernel
def t58155 : CertTree := (.advance 9 11 t95294)
theorem t58155_ok : checkTreeNode 12 85 10 [1,3,0,7,5,9,0,6,0,8,2] [] [] t58155 = true := by
  dsimp only [t58155, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t95294_ok]
  decide +kernel
def t58154 : CertTree := (.conflictDup 1 3 3 5)
theorem t58154_ok : checkTreeNode 12 85 10 [1,3,9,7,5,0,0,6,0,8,2] [] [] t58154 = true := by
  decide +kernel
def t58153 : CertTree := (.dual 48 [(2,p 0xb9694174c8314398834518828c2),(1,p 0xb96941344731431882c418820c2),(2,p 0xb969411447314318824418820c2),(3,p 0xb4a489e318a1c318818c2),(1,p 0x1e318c)] [])
theorem t58153_ok : checkTreeNode 12 85 10 [1,3,0,7,5,0,0,6,0,8,2] [9] [] t58153 = true := by
  decide +kernel
def t58152 : CertTree := (.branch false t95290 [(2,t95291),(5,t95292),(6,t95293)])
theorem t58152_ok : checkTreeNode 12 85 10 [1,3,0,7,5,0,0,6,8,9,2] [] [] t58152 = true := by
  dsimp only [t58152, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t95290_ok,t95291_ok,t95292_ok,t95293_ok]
  decide +kernel
def t58151 : CertTree := (.branch false t95286 [(2,t95287),(5,t95288),(9,t95289)])
theorem t58151_ok : checkTreeNode 12 85 10 [1,3,0,7,5,0,9,6,8,0,2] [] [] t58151 = true := by
  dsimp only [t58151, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t95286_ok,t95287_ok,t95288_ok,t95289_ok]
  decide +kernel
def t58150 : CertTree := (.conflictDup 4 6 7 9)
theorem t58150_ok : checkTreeNode 12 85 10 [1,3,0,7,5,9,0,6,8,0,2] [] [] t58150 = true := by
  decide +kernel
def t58149 : CertTree := (.conflictDup 1 3 3 5)
theorem t58149_ok : checkTreeNode 12 85 10 [1,3,9,7,5,0,0,6,8,0,2] [] [] t58149 = true := by
  decide +kernel
def t58148 : CertTree := (.dual 48 [(2,p 0x172d4916a4174c8314398834518828c2),(1,p 0x172d4916a41344731431882c418820c2),(2,p 0x172d4916a411447314318824418820c2),(3,p 0x5cb52489e318a1c318818c2),(1,p 0x2d4a1e318c)] [])
theorem t58148_ok : checkTreeNode 12 85 10 [1,3,0,7,5,0,0,6,8,0,2] [9] [] t58148 = true := by
  decide +kernel
def t58147 : CertTree := (.branch false t95282 [(2,t95283),(5,t95284),(8,t95285)])
theorem t58147_ok : checkTreeNode 12 85 10 [1,3,0,7,5,0,8,6,0,9,2] [] [] t58147 = true := by
  dsimp only [t58147, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t95282_ok,t95283_ok,t95284_ok,t95285_ok]
  decide +kernel
def t58146 : CertTree := (.branch false t95278 [(2,t95279),(5,t95280),(9,t95281)])
theorem t58146_ok : checkTreeNode 12 85 10 [1,3,0,7,5,0,8,6,9,0,2] [] [] t58146 = true := by
  dsimp only [t58146, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t95278_ok,t95279_ok,t95280_ok,t95281_ok]
  decide +kernel
def t58145 : CertTree := (.conflictDup 4 6 6 8)
theorem t58145_ok : checkTreeNode 12 85 10 [1,3,0,7,5,9,8,6,0,0,2] [] [] t58145 = true := by
  decide +kernel
def t58144 : CertTree := (.conflictDup 1 3 3 5)
theorem t58144_ok : checkTreeNode 12 85 10 [1,3,9,7,5,0,8,6,0,0,2] [] [] t58144 = true := by
  decide +kernel
def t58143 : CertTree := (.dual 48 [(2,p 0x175cb4a05a4e4c8314398834518828c2),(1,p 0x175cb4a04a4e44731431882c418820c2),(2,p 0xbae5a50447314318824418820c2),(3,p 0x172d291e318a1c318818c2),(1,p 0xb528318c)] [])
theorem t58143_ok : checkTreeNode 12 85 10 [1,3,0,7,5,0,8,6,0,0,2] [9] [] t58143 = true := by
  decide +kernel
def t58142 : CertTree := (.branch false t95274 [(2,t95275),(6,t95276),(8,t95277)])
theorem t58142_ok : checkTreeNode 12 85 10 [1,3,0,7,5,8,0,6,0,9,2] [] [] t58142 = true := by
  dsimp only [t58142, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t95274_ok,t95275_ok,t95276_ok,t95277_ok]
  decide +kernel
def t58141 : CertTree := (.branch false t95270 [(2,t95271),(6,t95272),(9,t95273)])
theorem t58141_ok : checkTreeNode 12 85 10 [1,3,0,7,5,8,0,6,9,0,2] [] [] t58141 = true := by
  dsimp only [t58141, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t95270_ok,t95271_ok,t95272_ok,t95273_ok]
  decide +kernel
def t58140 : CertTree := (.dual 9997 [(833,p 0x5d72d281693894984a4a34618830c2),(834,p 0x2e4a52)] [])
theorem t58140_ok : checkTreeNode 12 85 10 [1,3,0,7,5,8,9,6,0,0,2] [] [] t58140 = true := by
  decide +kernel
def t58139 : CertTree := (.conflictDup 0 3 4 6)
theorem t58139_ok : checkTreeNode 12 85 10 [1,3,9,7,5,8,0,6,0,0,2] [] [] t58139 = true := by
  decide +kernel
def t58138 : CertTree := (.dual 48 [(2,p 0x175cb4a0b92730839439c834518828c2),(1,p 0xbae5a504c839839ca2c418820c2),(2,p 0xbae5a5044839839ca24418820c2),(3,p 0x172d292239cc1c318818c2),(1,p 0xb52839ce)] [])
theorem t58138_ok : checkTreeNode 12 85 10 [1,3,0,7,5,8,0,6,0,0,2] [9] [] t58138 = true := by
  decide +kernel
def t30945 : CertTree := (.branch false t58203 [(2,t58204),(3,t58205),(5,t58206),(6,t58207)])
theorem t30945_ok : checkTreeNode 12 85 9 [1,3,0,0,5,0,0,6,7,8,2] [] [] t30945 = true := by
  dsimp only [t30945, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t58203_ok,t58204_ok,t58205_ok,t58206_ok,t58207_ok]
  decide +kernel
def t30944 : CertTree := (.branch false t58198 [(2,t58199),(3,t58200),(5,t58201),(9,t58202)])
theorem t30944_ok : checkTreeNode 12 85 9 [1,3,0,0,5,0,8,6,7,0,2] [] [] t30944 = true := by
  dsimp only [t30944, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t58198_ok,t58199_ok,t58200_ok,t58201_ok,t58202_ok]
  decide +kernel
def t30943 : CertTree := (.conflictDup 4 6 7 9)
theorem t30943_ok : checkTreeNode 12 85 9 [1,3,0,0,5,8,0,6,7,0,2] [] [] t30943 = true := by
  decide +kernel
def t30942 : CertTree := (.conflictDup 3 5 7 9)
theorem t30942_ok : checkTreeNode 12 85 9 [1,3,0,8,5,0,0,6,7,0,2] [] [] t30942 = true := by
  decide +kernel
def t30941 : CertTree := (.branch false t58193 [(3,t58194),(5,t58195),(6,t58196),(9,t58197)])
theorem t30941_ok : checkTreeNode 12 85 9 [1,3,8,0,5,0,0,6,7,0,2] [] [] t30941 = true := by
  dsimp only [t30941, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t58193_ok,t58194_ok,t58195_ok,t58196_ok,t58197_ok]
  decide +kernel
def t30940 : CertTree := (.dual 48 [(2,p 0x2e5a922d482e990628f34518828c2),(1,p 0x2e5a922d482688e628d2c418820c2),(2,p 0x2e5a922d482288e628d24418820c2),(3,p 0x172d492278c628b1c318818c2),(1,p 0x5a943c63182108)] [])
theorem t30940_ok : checkTreeNode 12 85 9 [1,3,0,0,5,0,0,6,7,0,2] [8] [] t30940 = true := by
  decide +kernel
def t30939 : CertTree := (.branch false t58188 [(2,t58189),(3,t58190),(5,t58191),(8,t58192)])
theorem t30939_ok : checkTreeNode 12 85 9 [1,3,0,0,5,0,7,6,0,8,2] [] [] t30939 = true := by
  dsimp only [t30939, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t58188_ok,t58189_ok,t58190_ok,t58191_ok,t58192_ok]
  decide +kernel
def t30938 : CertTree := (.branch false t58183 [(2,t58184),(3,t58185),(5,t58186),(9,t58187)])
theorem t30938_ok : checkTreeNode 12 85 9 [1,3,0,0,5,0,7,6,8,0,2] [] [] t30938 = true := by
  dsimp only [t30938, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t58183_ok,t58184_ok,t58185_ok,t58186_ok,t58187_ok]
  decide +kernel
def t30937 : CertTree := (.conflictDup 4 6 6 8)
theorem t30937_ok : checkTreeNode 12 85 9 [1,3,0,0,5,8,7,6,0,0,2] [] [] t30937 = true := by
  decide +kernel
def t30936 : CertTree := (.conflictDup 3 5 6 8)
theorem t30936_ok : checkTreeNode 12 85 9 [1,3,0,8,5,0,7,6,0,0,2] [] [] t30936 = true := by
  decide +kernel
def t30935 : CertTree := (.branch false t58178 [(3,t58179),(5,t58180),(8,t58181),(9,t58182)])
theorem t30935_ok : checkTreeNode 12 85 9 [1,3,8,0,5,0,7,6,0,0,2] [] [] t30935 = true := by
  dsimp only [t30935, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t58178_ok,t58179_ok,t58180_ok,t58181_ok,t58182_ok]
  decide +kernel
def t30934 : CertTree := (.dual 48 [(2,p 0x2eb96940b49c990628f34518828c2),(1,p 0x2eb96940949c88e628d2c418820c2),(2,p 0x175cb4a088e628d24418820c2),(3,p 0x5cb4a478c628b1c318818c2),(1,p 0x16a5063182108)] [])
theorem t30934_ok : checkTreeNode 12 85 9 [1,3,0,0,5,0,7,6,0,0,2] [8] [] t30934 = true := by
  decide +kernel
def t30933 : CertTree := (.branch false t58173 [(2,t58174),(3,t58175),(6,t58176),(8,t58177)])
theorem t30933_ok : checkTreeNode 12 85 9 [1,3,0,0,5,7,0,6,0,8,2] [] [] t30933 = true := by
  dsimp only [t30933, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t58173_ok,t58174_ok,t58175_ok,t58176_ok,t58177_ok]
  decide +kernel
def t30932 : CertTree := (.branch false t58168 [(2,t58169),(3,t58170),(6,t58171),(9,t58172)])
theorem t30932_ok : checkTreeNode 12 85 9 [1,3,0,0,5,7,0,6,8,0,2] [] [] t30932 = true := by
  dsimp only [t30932, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t58168_ok,t58169_ok,t58170_ok,t58171_ok,t58172_ok]
  decide +kernel
def t30931 : CertTree := (.branch false t58163 [(2,t58164),(3,t58165),(8,t58166),(9,t58167)])
theorem t30931_ok : checkTreeNode 12 85 9 [1,3,0,0,5,7,8,6,0,0,2] [] [] t30931 = true := by
  dsimp only [t30931, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t58163_ok,t58164_ok,t58165_ok,t58166_ok,t58167_ok]
  decide +kernel
def t30930 : CertTree := (.branch false t58158 [(2,t58159),(6,t58160),(8,t58161),(9,t58162)])
theorem t30930_ok : checkTreeNode 12 85 9 [1,3,0,8,5,7,0,6,0,0,2] [] [] t30930 = true := by
  dsimp only [t30930, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t58158_ok,t58159_ok,t58160_ok,t58161_ok,t58162_ok]
  decide +kernel
def t30929 : CertTree := (.conflictDup 0 3 4 6)
theorem t30929_ok : checkTreeNode 12 85 9 [1,3,8,0,5,7,0,6,0,0,2] [] [] t30929 = true := by
  decide +kernel
def t30928 : CertTree := (.dual 48 [(2,p 0x2eb96941724e610728f34518828c2),(1,p 0x2eb96941320e60e728d2c418820c2),(2,p 0x2eb96941120e60e728d24418820c2),(3,p 0x5cb4a488e730b1c318818c2),(1,p 0x16a50739c2108)] [])
theorem t30928_ok : checkTreeNode 12 85 9 [1,3,0,0,5,7,0,6,0,0,2] [8] [] t30928 = true := by
  decide +kernel
def t30927 : CertTree := (.branch false t58153 [(2,t58154),(5,t58155),(6,t58156),(8,t58157)])
theorem t30927_ok : checkTreeNode 12 85 9 [1,3,0,7,5,0,0,6,0,8,2] [] [] t30927 = true := by
  dsimp only [t30927, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t58153_ok,t58154_ok,t58155_ok,t58156_ok,t58157_ok]
  decide +kernel
def t30926 : CertTree := (.branch false t58148 [(2,t58149),(5,t58150),(6,t58151),(9,t58152)])
theorem t30926_ok : checkTreeNode 12 85 9 [1,3,0,7,5,0,0,6,8,0,2] [] [] t30926 = true := by
  dsimp only [t30926, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t58148_ok,t58149_ok,t58150_ok,t58151_ok,t58152_ok]
  decide +kernel
def t30925 : CertTree := (.branch false t58143 [(2,t58144),(5,t58145),(8,t58146),(9,t58147)])
theorem t30925_ok : checkTreeNode 12 85 9 [1,3,0,7,5,0,8,6,0,0,2] [] [] t30925 = true := by
  dsimp only [t30925, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t58143_ok,t58144_ok,t58145_ok,t58146_ok,t58147_ok]
  decide +kernel
def t30924 : CertTree := (.branch false t58138 [(2,t58139),(6,t58140),(8,t58141),(9,t58142)])
theorem t30924_ok : checkTreeNode 12 85 9 [1,3,0,7,5,8,0,6,0,0,2] [] [] t30924 = true := by
  dsimp only [t30924, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t58138_ok,t58139_ok,t58140_ok,t58141_ok,t58142_ok]
  decide +kernel
def t30923 : CertTree := (.conflictDup 0 3 3 5)
theorem t30923_ok : checkTreeNode 12 85 9 [1,3,8,7,5,0,0,6,0,0,2] [] [] t30923 = true := by
  decide +kernel
def t30922 : CertTree := (.dual 48 [(2,p 0x2eb9694174c8314398834518828c2),(1,p 0x2eb96941344731431882c418820c2),(2,p 0x2eb969411447314318824418820c2),(3,p 0x5cb4a489e318a1c318818c2),(1,p 0x2d4a1e318c)] [])
theorem t30922_ok : checkTreeNode 12 85 9 [1,3,0,7,5,0,0,6,0,0,2] [8] [] t30922 = true := by
  decide +kernel
def t15510 : CertTree := (.branch false t30940 [(2,t30941),(3,t30942),(5,t30943),(6,t30944),(9,t30945)])
theorem t15510_ok : checkTreeNode 12 85 8 [1,3,0,0,5,0,0,6,7,0,2] [] [] t15510 = true := by
  dsimp only [t15510, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t30940_ok,t30941_ok,t30942_ok,t30943_ok,t30944_ok,t30945_ok]
  decide +kernel
def t15509 : CertTree := (.branch false t30934 [(2,t30935),(3,t30936),(5,t30937),(8,t30938),(9,t30939)])
theorem t15509_ok : checkTreeNode 12 85 8 [1,3,0,0,5,0,7,6,0,0,2] [] [] t15509 = true := by
  dsimp only [t15509, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t30934_ok,t30935_ok,t30936_ok,t30937_ok,t30938_ok,t30939_ok]
  decide +kernel
def t15508 : CertTree := (.branch false t30928 [(2,t30929),(3,t30930),(6,t30931),(8,t30932),(9,t30933)])
theorem t15508_ok : checkTreeNode 12 85 8 [1,3,0,0,5,7,0,6,0,0,2] [] [] t15508 = true := by
  dsimp only [t15508, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t30928_ok,t30929_ok,t30930_ok,t30931_ok,t30932_ok,t30933_ok]
  decide +kernel
def t15507 : CertTree := (.branch false t30922 [(2,t30923),(5,t30924),(6,t30925),(8,t30926),(9,t30927)])
theorem t15507_ok : checkTreeNode 12 85 8 [1,3,0,7,5,0,0,6,0,0,2] [] [] t15507 = true := by
  dsimp only [t15507, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t30922_ok,t30923_ok,t30924_ok,t30925_ok,t30926_ok,t30927_ok]
  decide +kernel
end Pure12L85
