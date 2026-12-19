import Pure12L85C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000

namespace Pure12L85
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge
open LeapsInBounds.Golomb
def t208842 : CertTree := (.conflictDup 0 4 7 11)
theorem t208842_ok : checkTreeNode 12 85 16 [1,8,15,4,6,14,7,12,11,2,3] [] [] t208842 = true := by
  decide +kernel
def t208841 : CertTree := (.dual 48 [(2,p 0x34518828c2),(1,p 0x2c418820c2),(2,p 0x24418820c2),(3,p 0x1c318818c2)] [])
theorem t208841_ok : checkTreeNode 12 85 16 [1,8,0,4,6,14,7,12,11,2,3] [15] [] t208841 = true := by
  decide +kernel
def t203595 : CertTree := (.conflictDup 4 6 7 10)
theorem t203595_ok : checkTreeNode 12 85 15 [1,8,0,4,6,14,12,7,11,2,3] [] [] t203595 = true := by
  decide +kernel
def t203594 : CertTree := (.conflictDup 0 3 7 11)
theorem t203594_ok : checkTreeNode 12 85 15 [1,8,14,4,6,0,12,7,11,2,3] [] [] t203594 = true := by
  decide +kernel
def t203593 : CertTree := (.dual 48 [(2,p 0x4c8314398834518828c2),(1,p 0x44731431882c418820c2),(2,p 0x447314318824418820c2),(3,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t203593_ok : checkTreeNode 12 85 15 [1,8,0,4,6,0,12,7,11,2,3] [14] [] t203593 = true := by
  decide +kernel
def t203592 : CertTree := (.conflictDup 2 4 8 11)
theorem t203592_ok : checkTreeNode 12 85 15 [1,8,14,4,6,11,12,7,13,2,3] [] [] t203592 = true := by
  decide +kernel
def t203591 : CertTree := (.dual 48 [(2,p 0x34518828c2),(1,p 0x2c418820c2),(2,p 0x24418820c2),(3,p 0x1c318818c2)] [])
theorem t203591_ok : checkTreeNode 12 85 15 [1,8,0,4,6,11,12,7,13,2,3] [14] [] t203591 = true := by
  decide +kernel
def t203590 : CertTree := (.branch false t208841 [(2,t208842)])
theorem t203590_ok : checkTreeNode 12 85 15 [1,8,0,4,6,14,7,12,11,2,3] [] [] t203590 = true := by
  dsimp only [t203590, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t208841_ok,t208842_ok]
  decide +kernel
def t203589 : CertTree := (.conflictDup 0 3 7 9)
theorem t203589_ok : checkTreeNode 12 85 15 [1,8,14,4,6,0,7,12,11,2,3] [] [] t203589 = true := by
  decide +kernel
def t203588 : CertTree := (.dual 48 [(2,p 0x4c8314398834518828c2),(1,p 0x44731431882c418820c2),(2,p 0x447314318824418820c2),(3,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t203588_ok : checkTreeNode 12 85 15 [1,8,0,4,6,0,7,12,11,2,3] [14] [] t203588 = true := by
  decide +kernel
def t203587 : CertTree := (.conflictDup 4 7 7 9)
theorem t203587_ok : checkTreeNode 12 85 15 [1,8,0,4,6,12,7,14,11,2,3] [] [] t203587 = true := by
  decide +kernel
def t203586 : CertTree := (.conflictDup 2 4 4 6)
theorem t203586_ok : checkTreeNode 12 85 15 [1,8,14,4,6,12,7,0,11,2,3] [] [] t203586 = true := by
  decide +kernel
def t203585 : CertTree := (.dual 48 [(2,p 0xb968389418420a34518828c2),(1,p 0x5c941c420c2c418820c2),(2,p 0x5c841c420c24418820c2),(3,p 0x22420e1c318818c2),(1,p 0x4210)] [])
theorem t203585_ok : checkTreeNode 12 85 15 [1,8,0,4,6,12,7,0,11,2,3] [14] [] t203585 = true := by
  decide +kernel
def t203584 : CertTree := (.conflictDup 5 7 8 11)
theorem t203584_ok : checkTreeNode 12 85 15 [1,8,0,4,6,7,12,11,14,2,3] [] [] t203584 = true := by
  decide +kernel
def t203583 : CertTree := (.conflictDup 0 3 6 8)
theorem t203583_ok : checkTreeNode 12 85 15 [1,8,14,4,6,7,12,11,0,2,3] [] [] t203583 = true := by
  decide +kernel
def t203582 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t203582_ok : checkTreeNode 12 85 15 [1,8,0,4,6,7,12,11,0,2,3] [14] [] t203582 = true := by
  decide +kernel
def t203581 : CertTree := (.conflictDup 3 7 7 10)
theorem t203581_ok : checkTreeNode 12 85 15 [1,8,0,4,6,7,11,12,14,2,3] [] [] t203581 = true := by
  decide +kernel
def t203580 : CertTree := (.conflictDup 0 3 6 8)
theorem t203580_ok : checkTreeNode 12 85 15 [1,8,14,4,6,7,11,12,0,2,3] [] [] t203580 = true := by
  decide +kernel
def t203579 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t203579_ok : checkTreeNode 12 85 15 [1,8,0,4,6,7,11,12,0,2,3] [14] [] t203579 = true := by
  decide +kernel
def t203578 : CertTree := (.conflictDup 4 6 7 9)
theorem t203578_ok : checkTreeNode 12 85 15 [1,7,0,4,6,14,12,9,11,2,3] [] [] t203578 = true := by
  decide +kernel
def t203577 : CertTree := (.conflictDup 1 4 7 11)
theorem t203577_ok : checkTreeNode 12 85 15 [1,7,14,4,6,0,12,9,11,2,3] [] [] t203577 = true := by
  decide +kernel
def t203576 : CertTree := (.dual 48 [(2,p 0x4c8314398834518828c2),(1,p 0x44731431882c418820c2),(2,p 0x447314318824418820c2),(3,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t203576_ok : checkTreeNode 12 85 15 [1,7,0,4,6,0,12,9,11,2,3] [14] [] t203576 = true := by
  decide +kernel
def t203575 : CertTree := (.conflictDup 5 7 7 9)
theorem t203575_ok : checkTreeNode 12 85 15 [1,7,0,4,6,14,9,12,11,2,3] [] [] t203575 = true := by
  decide +kernel
def t203574 : CertTree := (.conflictDup 1 4 7 10)
theorem t203574_ok : checkTreeNode 12 85 15 [1,7,14,4,6,0,9,12,11,2,3] [] [] t203574 = true := by
  decide +kernel
def t203573 : CertTree := (.dual 48 [(2,p 0x4c8314398834518828c2),(1,p 0x44731431882c418820c2),(2,p 0x447314318824418820c2),(3,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t203573_ok : checkTreeNode 12 85 15 [1,7,0,4,6,0,9,12,11,2,3] [14] [] t203573 = true := by
  decide +kernel
def t203572 : CertTree := (.conflictDup 4 7 7 10)
theorem t203572_ok : checkTreeNode 12 85 15 [1,7,0,4,6,12,9,14,11,2,3] [] [] t203572 = true := by
  decide +kernel
def t203571 : CertTree := (.conflictDup 1 3 5 7)
theorem t203571_ok : checkTreeNode 12 85 15 [1,7,14,4,6,12,9,0,11,2,3] [] [] t203571 = true := by
  decide +kernel
def t203570 : CertTree := (.dual 48 [(2,p 0xb968389418420a34518828c2),(1,p 0x5c941c420c2c418820c2),(2,p 0x5c841c420c24418820c2),(3,p 0x22420e1c318818c2),(1,p 0x4210)] [])
theorem t203570_ok : checkTreeNode 12 85 15 [1,7,0,4,6,12,9,0,11,2,3] [14] [] t203570 = true := by
  decide +kernel
def t191144 : CertTree := (.branch false t203593 [(2,t203594),(5,t203595)])
theorem t191144_ok : checkTreeNode 12 85 14 [1,8,0,4,6,0,12,7,11,2,3] [] [] t191144 = true := by
  dsimp only [t191144, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t203593_ok,t203594_ok,t203595_ok]
  decide +kernel
def t191143 : CertTree := (.conflictDup 5 7 7 11)
theorem t191143_ok : checkTreeNode 12 85 14 [1,8,0,4,6,13,11,7,12,2,3] [] [] t191143 = true := by
  decide +kernel
def t191142 : CertTree := (.conflictDup 2 4 8 11)
theorem t191142_ok : checkTreeNode 12 85 14 [1,8,13,4,6,0,11,7,12,2,3] [] [] t191142 = true := by
  decide +kernel
def t191141 : CertTree := (.dual 48 [(2,p 0x4c8314398834518828c2),(1,p 0x44731431882c418820c2),(2,p 0x447314318824418820c2),(3,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t191141_ok : checkTreeNode 12 85 14 [1,8,0,4,6,0,11,7,12,2,3] [13] [] t191141 = true := by
  decide +kernel
def t191140 : CertTree := (.conflictDup 6 8 8 11)
theorem t191140_ok : checkTreeNode 12 85 14 [1,8,12,4,6,0,11,7,13,2,3] [] [] t191140 = true := by
  decide +kernel
def t191139 : CertTree := (.conflictDup 0 5 5 8)
theorem t191139_ok : checkTreeNode 12 85 14 [1,8,12,4,6,13,11,7,0,2,3] [] [] t191139 = true := by
  decide +kernel
def t191138 : CertTree := (.dual 48 [(2,p 0xb96940b49c99062873103186),(1,p 0x5cb4a04a4e4473143188),(2,p 0x2e5a504473143188),(3,p 0x2d291e318a),(1,p 0x318c)] [])
theorem t191138_ok : checkTreeNode 12 85 14 [1,8,12,4,6,0,11,7,0,2,3] [13] [] t191138 = true := by
  decide +kernel
def t191137 : CertTree := (.branch false t203591 [(2,t203592)])
theorem t191137_ok : checkTreeNode 12 85 14 [1,8,0,4,6,11,12,7,13,2,3] [] [] t191137 = true := by
  dsimp only [t191137, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t203591_ok,t203592_ok]
  decide +kernel
def t191136 : CertTree := (.conflictDup 2 5 5 7)
theorem t191136_ok : checkTreeNode 12 85 14 [1,8,13,4,6,11,12,7,0,2,3] [] [] t191136 = true := by
  decide +kernel
def t191135 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t191135_ok : checkTreeNode 12 85 14 [1,8,0,4,6,11,12,7,0,2,3] [13] [] t191135 = true := by
  decide +kernel
def t191134 : CertTree := (.branch false t203588 [(2,t203589),(5,t203590)])
theorem t191134_ok : checkTreeNode 12 85 14 [1,8,0,4,6,0,7,12,11,2,3] [] [] t191134 = true := by
  dsimp only [t191134, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t203588_ok,t203589_ok,t203590_ok]
  decide +kernel
def t191133 : CertTree := (.branch false t203585 [(2,t203586),(7,t203587)])
theorem t191133_ok : checkTreeNode 12 85 14 [1,8,0,4,6,12,7,0,11,2,3] [] [] t191133 = true := by
  dsimp only [t191133, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t203585_ok,t203586_ok,t203587_ok]
  decide +kernel
def t191132 : CertTree := (.conflictDup 3 6 7 9)
theorem t191132_ok : checkTreeNode 12 85 14 [1,8,0,4,6,13,7,11,12,2,3] [] [] t191132 = true := by
  decide +kernel
def t191131 : CertTree := (.conflictDup 2 4 8 11)
theorem t191131_ok : checkTreeNode 12 85 14 [1,8,13,4,6,0,7,11,12,2,3] [] [] t191131 = true := by
  decide +kernel
def t191130 : CertTree := (.dual 48 [(2,p 0x4c8314398834518828c2),(1,p 0x44731431882c418820c2),(2,p 0x447314318824418820c2),(3,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t191130_ok : checkTreeNode 12 85 14 [1,8,0,4,6,0,7,11,12,2,3] [13] [] t191130 = true := by
  decide +kernel
def t191129 : CertTree := (.conflictDup 6 8 8 11)
theorem t191129_ok : checkTreeNode 12 85 14 [1,8,12,4,6,0,7,11,13,2,3] [] [] t191129 = true := by
  decide +kernel
def t191128 : CertTree := (.conflictDup 0 5 5 8)
theorem t191128_ok : checkTreeNode 12 85 14 [1,8,12,4,6,13,7,11,0,2,3] [] [] t191128 = true := by
  decide +kernel
def t191127 : CertTree := (.dual 48 [(2,p 0xb96940b49c99062873103186),(1,p 0x5cb4a04a4e4473143188),(2,p 0x2e5a504473143188),(3,p 0x2d291e318a),(1,p 0x318c)] [])
theorem t191127_ok : checkTreeNode 12 85 14 [1,8,12,4,6,0,7,11,0,2,3] [13] [] t191127 = true := by
  decide +kernel
def t191126 : CertTree := (.conflictDup 5 7 8 11)
theorem t191126_ok : checkTreeNode 12 85 14 [1,8,0,4,6,11,7,12,13,2,3] [] [] t191126 = true := by
  decide +kernel
def t191125 : CertTree := (.conflictDup 2 4 4 6)
theorem t191125_ok : checkTreeNode 12 85 14 [1,8,13,4,6,11,7,12,0,2,3] [] [] t191125 = true := by
  decide +kernel
def t191124 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t191124_ok : checkTreeNode 12 85 14 [1,8,0,4,6,11,7,12,0,2,3] [13] [] t191124 = true := by
  decide +kernel
def t191123 : CertTree := (.branch false t203582 [(2,t203583),(8,t203584)])
theorem t191123_ok : checkTreeNode 12 85 14 [1,8,0,4,6,7,12,11,0,2,3] [] [] t191123 = true := by
  dsimp only [t191123, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t203582_ok,t203583_ok,t203584_ok]
  decide +kernel
def t191122 : CertTree := (.branch false t203579 [(2,t203580),(8,t203581)])
theorem t191122_ok : checkTreeNode 12 85 14 [1,8,0,4,6,7,11,12,0,2,3] [] [] t191122 = true := by
  dsimp only [t191122, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t203579_ok,t203580_ok,t203581_ok]
  decide +kernel
def t191121 : CertTree := (.branch false t203576 [(2,t203577),(5,t203578)])
theorem t191121_ok : checkTreeNode 12 85 14 [1,7,0,4,6,0,12,9,11,2,3] [] [] t191121 = true := by
  dsimp only [t191121, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t203576_ok,t203577_ok,t203578_ok]
  decide +kernel
def t191120 : CertTree := (.conflictDup 3 6 7 10)
theorem t191120_ok : checkTreeNode 12 85 14 [1,7,0,4,6,13,11,9,12,2,3] [] [] t191120 = true := by
  decide +kernel
def t191119 : CertTree := (.conflictDup 2 4 8 11)
theorem t191119_ok : checkTreeNode 12 85 14 [1,7,13,4,6,0,11,9,12,2,3] [] [] t191119 = true := by
  decide +kernel
def t191118 : CertTree := (.dual 48 [(2,p 0x4c8314398834518828c2),(1,p 0x44731431882c418820c2),(2,p 0x447314318824418820c2),(3,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t191118_ok : checkTreeNode 12 85 14 [1,7,0,4,6,0,11,9,12,2,3] [13] [] t191118 = true := by
  decide +kernel
def t191117 : CertTree := (.conflictDup 4 6 8 11)
theorem t191117_ok : checkTreeNode 12 85 14 [1,7,0,4,6,12,11,9,13,2,3] [] [] t191117 = true := by
  decide +kernel
def t191116 : CertTree := (.conflictDup 1 3 6 8)
theorem t191116_ok : checkTreeNode 12 85 14 [1,7,13,4,6,12,11,9,0,2,3] [] [] t191116 = true := by
  decide +kernel
def t191115 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t191115_ok : checkTreeNode 12 85 14 [1,7,0,4,6,12,11,9,0,2,3] [13] [] t191115 = true := by
  decide +kernel
def t191114 : CertTree := (.branch false t203573 [(2,t203574),(5,t203575)])
theorem t191114_ok : checkTreeNode 12 85 14 [1,7,0,4,6,0,9,12,11,2,3] [] [] t191114 = true := by
  dsimp only [t191114, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t203573_ok,t203574_ok,t203575_ok]
  decide +kernel
def t191113 : CertTree := (.branch false t203570 [(2,t203571),(7,t203572)])
theorem t191113_ok : checkTreeNode 12 85 14 [1,7,0,4,6,12,9,0,11,2,3] [] [] t191113 = true := by
  dsimp only [t191113, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t203570_ok,t203571_ok,t203572_ok]
  decide +kernel
def t191112 : CertTree := (.conflictDup 4 7 7 11)
theorem t191112_ok : checkTreeNode 12 85 14 [1,7,0,4,6,13,9,11,12,2,3] [] [] t191112 = true := by
  decide +kernel
def t191111 : CertTree := (.conflictDup 2 4 8 11)
theorem t191111_ok : checkTreeNode 12 85 14 [1,7,13,4,6,0,9,11,12,2,3] [] [] t191111 = true := by
  decide +kernel
def t191110 : CertTree := (.dual 48 [(2,p 0x4c8314398834518828c2),(1,p 0x44731431882c418820c2),(2,p 0x447314318824418820c2),(3,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t191110_ok : checkTreeNode 12 85 14 [1,7,0,4,6,0,9,11,12,2,3] [13] [] t191110 = true := by
  decide +kernel
def t191109 : CertTree := (.conflictDup 4 6 8 11)
theorem t191109_ok : checkTreeNode 12 85 14 [1,7,0,4,6,12,9,11,13,2,3] [] [] t191109 = true := by
  decide +kernel
def t191108 : CertTree := (.conflictDup 1 3 6 8)
theorem t191108_ok : checkTreeNode 12 85 14 [1,7,13,4,6,12,9,11,0,2,3] [] [] t191108 = true := by
  decide +kernel
def t191107 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t191107_ok : checkTreeNode 12 85 14 [1,7,0,4,6,12,9,11,0,2,3] [13] [] t191107 = true := by
  decide +kernel
def t191106 : CertTree := (.conflictDup 4 7 7 11)
theorem t191106_ok : checkTreeNode 12 85 14 [1,7,0,4,6,9,13,11,12,2,3] [] [] t191106 = true := by
  decide +kernel
def t191105 : CertTree := (.conflictDup 2 4 8 11)
theorem t191105_ok : checkTreeNode 12 85 14 [1,7,13,4,6,9,0,11,12,2,3] [] [] t191105 = true := by
  decide +kernel
def t191104 : CertTree := (.dual 48 [(2,p 0xb92730839439c834518828c2),(1,p 0x4c839839ca2c418820c2),(2,p 0x44839839ca24418820c2),(3,p 0x2239cc1c318818c2),(1,p 0x39ce)] [])
theorem t191104_ok : checkTreeNode 12 85 14 [1,7,0,4,6,9,0,11,12,2,3] [13] [] t191104 = true := by
  decide +kernel
def t191103 : CertTree := (.conflictDup 4 6 8 10)
theorem t191103_ok : checkTreeNode 12 85 14 [1,7,0,4,6,9,12,11,13,2,3] [] [] t191103 = true := by
  decide +kernel
def t191102 : CertTree := (.conflictDup 2 5 6 8)
theorem t191102_ok : checkTreeNode 12 85 14 [1,7,13,4,6,9,12,11,0,2,3] [] [] t191102 = true := by
  decide +kernel
def t191101 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t191101_ok : checkTreeNode 12 85 14 [1,7,0,4,6,9,12,11,0,2,3] [13] [] t191101 = true := by
  decide +kernel
def t191100 : CertTree := (.conflictDup 3 7 7 11)
theorem t191100_ok : checkTreeNode 12 85 14 [1,7,0,4,6,9,11,13,12,2,3] [] [] t191100 = true := by
  decide +kernel
def t191099 : CertTree := (.conflictDup 2 4 8 11)
theorem t191099_ok : checkTreeNode 12 85 14 [1,7,13,4,6,9,11,0,12,2,3] [] [] t191099 = true := by
  decide +kernel
def t191098 : CertTree := (.dual 48 [(2,p 0xb968389418420a34518828c2),(1,p 0x5c941c420c2c418820c2),(2,p 0x5c841c420c24418820c2),(3,p 0x22420e1c318818c2),(1,p 0x4210)] [])
theorem t191098_ok : checkTreeNode 12 85 14 [1,7,0,4,6,9,11,0,12,2,3] [13] [] t191098 = true := by
  decide +kernel
def t191097 : CertTree := (.conflictDup 4 6 8 10)
theorem t191097_ok : checkTreeNode 12 85 14 [1,7,0,4,6,9,11,12,13,2,3] [] [] t191097 = true := by
  decide +kernel
def t191096 : CertTree := (.conflictDup 2 5 6 8)
theorem t191096_ok : checkTreeNode 12 85 14 [1,7,13,4,6,9,11,12,0,2,3] [] [] t191096 = true := by
  decide +kernel
def t191095 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t191095_ok : checkTreeNode 12 85 14 [1,7,0,4,6,9,11,12,0,2,3] [13] [] t191095 = true := by
  decide +kernel
def t166304 : CertTree := (.advance 8 10 t191144)
theorem t166304_ok : checkTreeNode 12 85 13 [1,8,0,4,6,0,12,7,11,2,3] [] [] t166304 = true := by
  dsimp only [t166304, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t191144_ok]
  decide +kernel
def t166303 : CertTree := (.conflictDup 4 6 7 9)
theorem t166303_ok : checkTreeNode 12 85 13 [1,8,0,4,6,12,0,7,11,2,3] [] [] t166303 = true := by
  decide +kernel
def t166302 : CertTree := (.conflictDup 2 4 8 11)
theorem t166302_ok : checkTreeNode 12 85 13 [1,8,12,4,6,0,0,7,11,2,3] [] [] t166302 = true := by
  decide +kernel
def t166301 : CertTree := (.dual 48 [(2,p 0x174c8314398834518828c2),(1,p 0x1344731431882c418820c2),(2,p 0x11447314318824418820c2),(3,p 0x89e318a1c318818c2),(1,p 0x1e318c)] [])
theorem t166301_ok : checkTreeNode 12 85 13 [1,8,0,4,6,0,0,7,11,2,3] [12] [] t166301 = true := by
  decide +kernel
def t166300 : CertTree := (.branch false t191141 [(2,t191142),(5,t191143)])
theorem t166300_ok : checkTreeNode 12 85 13 [1,8,0,4,6,0,11,7,12,2,3] [] [] t166300 = true := by
  dsimp only [t166300, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t191141_ok,t191142_ok,t191143_ok]
  decide +kernel
def t166299 : CertTree := (.conflictDup 4 6 6 8)
theorem t166299_ok : checkTreeNode 12 85 13 [1,8,0,4,6,12,11,7,0,2,3] [] [] t166299 = true := by
  decide +kernel
def t166298 : CertTree := (.branch false t191138 [(5,t191139),(8,t191140)])
theorem t166298_ok : checkTreeNode 12 85 13 [1,8,12,4,6,0,11,7,0,2,3] [] [] t166298 = true := by
  dsimp only [t166298, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t191138_ok,t191139_ok,t191140_ok]
  decide +kernel
def t166297 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e4c8314398834518828c2),(1,p 0x5cb4a04a4e44731431882c418820c2),(2,p 0x2e5a50447314318824418820c2),(3,p 0x2d291e318a1c318818c2),(1,p 0x318c)] [])
theorem t166297_ok : checkTreeNode 12 85 13 [1,8,0,4,6,0,11,7,0,2,3] [12] [] t166297 = true := by
  decide +kernel
def t166296 : CertTree := (.conflictDup 4 6 8 11)
theorem t166296_ok : checkTreeNode 12 85 13 [1,8,0,4,6,11,0,7,12,2,3] [] [] t166296 = true := by
  decide +kernel
def t166295 : CertTree := (.branch false t191135 [(2,t191136),(8,t191137)])
theorem t166295_ok : checkTreeNode 12 85 13 [1,8,0,4,6,11,12,7,0,2,3] [] [] t166295 = true := by
  dsimp only [t166295, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t191135_ok,t191136_ok,t191137_ok]
  decide +kernel
def t166294 : CertTree := (.conflictDup 0 3 3 6)
theorem t166294_ok : checkTreeNode 12 85 13 [1,8,12,4,6,11,0,7,0,2,3] [] [] t166294 = true := by
  decide +kernel
def t166293 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c834518828c2),(1,p 0x2e5a504c839839ca2c418820c2),(2,p 0x2e5a5044839839ca24418820c2),(3,p 0x2d292239cc1c318818c2),(1,p 0x39ce)] [])
theorem t166293_ok : checkTreeNode 12 85 13 [1,8,0,4,6,11,0,7,0,2,3] [12] [] t166293 = true := by
  decide +kernel
def t166292 : CertTree := (.advance 8 10 t191134)
theorem t166292_ok : checkTreeNode 12 85 13 [1,8,0,4,6,0,7,12,11,2,3] [] [] t166292 = true := by
  dsimp only [t166292, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t191134_ok]
  decide +kernel
def t166291 : CertTree := (.advance 8 10 t191133)
theorem t166291_ok : checkTreeNode 12 85 13 [1,8,0,4,6,12,7,0,11,2,3] [] [] t166291 = true := by
  dsimp only [t166291, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t191133_ok]
  decide +kernel
def t166290 : CertTree := (.conflictDup 2 4 8 11)
theorem t166290_ok : checkTreeNode 12 85 13 [1,8,12,4,6,0,7,0,11,2,3] [] [] t166290 = true := by
  decide +kernel
def t166289 : CertTree := (.dual 48 [(2,p 0x2e5a0e4c8314398834518828c2),(1,p 0x2e4a0e44731431882c418820c2),(2,p 0x2e420e447314318824418820c2),(3,p 0x1121071e318a1c318818c2),(1,p 0x8420318c)] [])
theorem t166289_ok : checkTreeNode 12 85 13 [1,8,0,4,6,0,7,0,11,2,3] [12] [] t166289 = true := by
  decide +kernel
def t166288 : CertTree := (.branch false t191130 [(2,t191131),(5,t191132)])
theorem t166288_ok : checkTreeNode 12 85 13 [1,8,0,4,6,0,7,11,12,2,3] [] [] t166288 = true := by
  dsimp only [t166288, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t191130_ok,t191131_ok,t191132_ok]
  decide +kernel
def t166287 : CertTree := (.conflictDup 4 6 6 8)
theorem t166287_ok : checkTreeNode 12 85 13 [1,8,0,4,6,12,7,11,0,2,3] [] [] t166287 = true := by
  decide +kernel
def t166286 : CertTree := (.branch false t191127 [(5,t191128),(8,t191129)])
theorem t166286_ok : checkTreeNode 12 85 13 [1,8,12,4,6,0,7,11,0,2,3] [] [] t166286 = true := by
  dsimp only [t166286, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t191127_ok,t191128_ok,t191129_ok]
  decide +kernel
def t166285 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e4c8314398834518828c2),(1,p 0x5cb4a04a4e44731431882c418820c2),(2,p 0x2e5a50447314318824418820c2),(3,p 0x2d291e318a1c318818c2),(1,p 0x318c)] [])
theorem t166285_ok : checkTreeNode 12 85 13 [1,8,0,4,6,0,7,11,0,2,3] [12] [] t166285 = true := by
  decide +kernel
def t166284 : CertTree := (.conflictDup 4 6 8 11)
theorem t166284_ok : checkTreeNode 12 85 13 [1,8,0,4,6,11,7,0,12,2,3] [] [] t166284 = true := by
  decide +kernel
def t166283 : CertTree := (.branch false t191124 [(2,t191125),(8,t191126)])
theorem t166283_ok : checkTreeNode 12 85 13 [1,8,0,4,6,11,7,12,0,2,3] [] [] t166283 = true := by
  dsimp only [t166283, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t191124_ok,t191125_ok,t191126_ok]
  decide +kernel
def t166282 : CertTree := (.conflictDup 1 4 4 7)
theorem t166282_ok : checkTreeNode 12 85 13 [1,8,12,4,6,11,7,0,0,2,3] [] [] t166282 = true := by
  decide +kernel
def t166281 : CertTree := (.dual 48 [(2,p 0x2eb968389418420a34518828c2),(1,p 0x175c941c420c2c418820c2),(2,p 0x175c841c420c24418820c2),(3,p 0xba2420e1c318818c2),(1,p 0x4210)] [])
theorem t166281_ok : checkTreeNode 12 85 13 [1,8,0,4,6,11,7,0,0,2,3] [12] [] t166281 = true := by
  decide +kernel
def t166280 : CertTree := (.conflictDup 3 6 8 11)
theorem t166280_ok : checkTreeNode 12 85 13 [1,8,0,4,6,7,0,11,12,2,3] [] [] t166280 = true := by
  decide +kernel
def t166279 : CertTree := (.advance 4 6 t191123)
theorem t166279_ok : checkTreeNode 12 85 13 [1,8,0,4,6,7,12,11,0,2,3] [] [] t166279 = true := by
  dsimp only [t166279, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t191123_ok]
  decide +kernel
def t166278 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c8),(1,p 0x2e5a504c839839ca),(2,p 0x2e5a5044839839ca),(3,p 0x2d292239cc),(1,p 0x39ce)] [])
theorem t166278_ok : checkTreeNode 12 85 13 [1,8,12,4,6,7,0,11,0,2,3] [] [] t166278 = true := by
  decide +kernel
def t166277 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c834518828c2),(1,p 0x2e5a504c839839ca2c418820c2),(2,p 0x2e5a5044839839ca24418820c2),(3,p 0x2d292239cc1c318818c2),(1,p 0x39ce)] [])
theorem t166277_ok : checkTreeNode 12 85 13 [1,8,0,4,6,7,0,11,0,2,3] [12] [] t166277 = true := by
  decide +kernel
def t166276 : CertTree := (.conflictDup 3 6 8 11)
theorem t166276_ok : checkTreeNode 12 85 13 [1,8,0,4,6,7,11,0,12,2,3] [] [] t166276 = true := by
  decide +kernel
def t166275 : CertTree := (.advance 4 6 t191122)
theorem t166275_ok : checkTreeNode 12 85 13 [1,8,0,4,6,7,11,12,0,2,3] [] [] t166275 = true := by
  dsimp only [t166275, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t191122_ok]
  decide +kernel
def t166274 : CertTree := (.conflictDup 1 4 4 7)
theorem t166274_ok : checkTreeNode 12 85 13 [1,8,12,4,6,7,11,0,0,2,3] [] [] t166274 = true := by
  decide +kernel
def t166273 : CertTree := (.dual 48 [(2,p 0x2eb968389418420a34518828c2),(1,p 0x175c941c420c2c418820c2),(2,p 0x175c841c420c24418820c2),(3,p 0xba2420e1c318818c2),(1,p 0x4210)] [])
theorem t166273_ok : checkTreeNode 12 85 13 [1,8,0,4,6,7,11,0,0,2,3] [12] [] t166273 = true := by
  decide +kernel
def t166272 : CertTree := (.advance 8 10 t191121)
theorem t166272_ok : checkTreeNode 12 85 13 [1,7,0,4,6,0,12,9,11,2,3] [] [] t166272 = true := by
  dsimp only [t166272, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t191121_ok]
  decide +kernel
def t166271 : CertTree := (.conflictDup 3 6 7 10)
theorem t166271_ok : checkTreeNode 12 85 13 [1,7,0,4,6,12,0,9,11,2,3] [] [] t166271 = true := by
  decide +kernel
def t166270 : CertTree := (.conflictDup 2 4 8 11)
theorem t166270_ok : checkTreeNode 12 85 13 [1,7,12,4,6,0,0,9,11,2,3] [] [] t166270 = true := by
  decide +kernel
def t166269 : CertTree := (.dual 48 [(2,p 0x174c8314398834518828c2),(1,p 0x1344731431882c418820c2),(2,p 0x11447314318824418820c2),(3,p 0x89e318a1c318818c2),(1,p 0x1e318c)] [])
theorem t166269_ok : checkTreeNode 12 85 13 [1,7,0,4,6,0,0,9,11,2,3] [12] [] t166269 = true := by
  decide +kernel
def t166268 : CertTree := (.branch false t191118 [(2,t191119),(5,t191120)])
theorem t166268_ok : checkTreeNode 12 85 13 [1,7,0,4,6,0,11,9,12,2,3] [] [] t166268 = true := by
  dsimp only [t166268, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t191118_ok,t191119_ok,t191120_ok]
  decide +kernel
def t166267 : CertTree := (.branch false t191115 [(2,t191116),(8,t191117)])
theorem t166267_ok : checkTreeNode 12 85 13 [1,7,0,4,6,12,11,9,0,2,3] [] [] t166267 = true := by
  dsimp only [t166267, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t191115_ok,t191116_ok,t191117_ok]
  decide +kernel
def t166266 : CertTree := (.conflictDup 0 3 6 8)
theorem t166266_ok : checkTreeNode 12 85 13 [1,7,12,4,6,0,11,9,0,2,3] [] [] t166266 = true := by
  decide +kernel
def t166265 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e4c8314398834518828c2),(1,p 0x5cb4a04a4e44731431882c418820c2),(2,p 0x2e5a50447314318824418820c2),(3,p 0x2d291e318a1c318818c2),(1,p 0x318c)] [])
theorem t166265_ok : checkTreeNode 12 85 13 [1,7,0,4,6,0,11,9,0,2,3] [12] [] t166265 = true := by
  decide +kernel
def t166264 : CertTree := (.conflictDup 4 6 8 11)
theorem t166264_ok : checkTreeNode 12 85 13 [1,7,0,4,6,11,0,9,12,2,3] [] [] t166264 = true := by
  decide +kernel
def t166263 : CertTree := (.conflictDup 3 6 6 8)
theorem t166263_ok : checkTreeNode 12 85 13 [1,7,0,4,6,11,12,9,0,2,3] [] [] t166263 = true := by
  decide +kernel
def t166262 : CertTree := (.dual 10002 [(1667,p 0x2e5a5044839839ca),(1666,p 0x39ce)] [])
theorem t166262_ok : checkTreeNode 12 85 13 [1,7,12,4,6,11,0,9,0,2,3] [] [] t166262 = true := by
  decide +kernel
def t166261 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c834518828c2),(1,p 0x2e5a504c839839ca2c418820c2),(2,p 0x2e5a5044839839ca24418820c2),(3,p 0x2d292239cc1c318818c2),(1,p 0x39ce)] [])
theorem t166261_ok : checkTreeNode 12 85 13 [1,7,0,4,6,11,0,9,0,2,3] [12] [] t166261 = true := by
  decide +kernel
def t166260 : CertTree := (.advance 8 10 t191114)
theorem t166260_ok : checkTreeNode 12 85 13 [1,7,0,4,6,0,9,12,11,2,3] [] [] t166260 = true := by
  dsimp only [t166260, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t191114_ok]
  decide +kernel
def t166259 : CertTree := (.advance 8 10 t191113)
theorem t166259_ok : checkTreeNode 12 85 13 [1,7,0,4,6,12,9,0,11,2,3] [] [] t166259 = true := by
  dsimp only [t166259, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t191113_ok]
  decide +kernel
def t166258 : CertTree := (.conflictDup 2 4 8 11)
theorem t166258_ok : checkTreeNode 12 85 13 [1,7,12,4,6,0,9,0,11,2,3] [] [] t166258 = true := by
  decide +kernel
def t166257 : CertTree := (.dual 48 [(2,p 0x2e5a0e4c8314398834518828c2),(1,p 0x2e4a0e44731431882c418820c2),(2,p 0x2e420e447314318824418820c2),(3,p 0x1121071e318a1c318818c2),(1,p 0x8420318c)] [])
theorem t166257_ok : checkTreeNode 12 85 13 [1,7,0,4,6,0,9,0,11,2,3] [12] [] t166257 = true := by
  decide +kernel
def t166256 : CertTree := (.branch false t191110 [(2,t191111),(5,t191112)])
theorem t166256_ok : checkTreeNode 12 85 13 [1,7,0,4,6,0,9,11,12,2,3] [] [] t166256 = true := by
  dsimp only [t166256, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t191110_ok,t191111_ok,t191112_ok]
  decide +kernel
def t166255 : CertTree := (.branch false t191107 [(2,t191108),(8,t191109)])
theorem t166255_ok : checkTreeNode 12 85 13 [1,7,0,4,6,12,9,11,0,2,3] [] [] t166255 = true := by
  dsimp only [t166255, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t191107_ok,t191108_ok,t191109_ok]
  decide +kernel
def t166254 : CertTree := (.conflictDup 0 3 6 8)
theorem t166254_ok : checkTreeNode 12 85 13 [1,7,12,4,6,0,9,11,0,2,3] [] [] t166254 = true := by
  decide +kernel
def t166253 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e4c8314398834518828c2),(1,p 0x5cb4a04a4e44731431882c418820c2),(2,p 0x2e5a50447314318824418820c2),(3,p 0x2d291e318a1c318818c2),(1,p 0x318c)] [])
theorem t166253_ok : checkTreeNode 12 85 13 [1,7,0,4,6,0,9,11,0,2,3] [12] [] t166253 = true := by
  decide +kernel
def t166252 : CertTree := (.conflictDup 4 6 8 11)
theorem t166252_ok : checkTreeNode 12 85 13 [1,7,0,4,6,11,9,0,12,2,3] [] [] t166252 = true := by
  decide +kernel
def t166251 : CertTree := (.conflictDup 3 6 6 8)
theorem t166251_ok : checkTreeNode 12 85 13 [1,7,0,4,6,11,9,12,0,2,3] [] [] t166251 = true := by
  decide +kernel
def t166250 : CertTree := (.conflictDup 0 3 5 7)
theorem t166250_ok : checkTreeNode 12 85 13 [1,7,12,4,6,11,9,0,0,2,3] [] [] t166250 = true := by
  decide +kernel
def t166249 : CertTree := (.dual 48 [(2,p 0x2eb968389418420a34518828c2),(1,p 0x175c941c420c2c418820c2),(2,p 0x175c841c420c24418820c2),(3,p 0xba2420e1c318818c2),(1,p 0x4210)] [])
theorem t166249_ok : checkTreeNode 12 85 13 [1,7,0,4,6,11,9,0,0,2,3] [12] [] t166249 = true := by
  decide +kernel
def t166248 : CertTree := (.branch false t191104 [(2,t191105),(6,t191106)])
theorem t166248_ok : checkTreeNode 12 85 13 [1,7,0,4,6,9,0,11,12,2,3] [] [] t166248 = true := by
  dsimp only [t166248, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t191104_ok,t191105_ok,t191106_ok]
  decide +kernel
def t166247 : CertTree := (.branch false t191101 [(2,t191102),(8,t191103)])
theorem t166247_ok : checkTreeNode 12 85 13 [1,7,0,4,6,9,12,11,0,2,3] [] [] t166247 = true := by
  dsimp only [t166247, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t191101_ok,t191102_ok,t191103_ok]
  decide +kernel
def t166246 : CertTree := (.conflictDup 1 3 3 6)
theorem t166246_ok : checkTreeNode 12 85 13 [1,7,12,4,6,9,0,11,0,2,3] [] [] t166246 = true := by
  decide +kernel
def t166245 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c834518828c2),(1,p 0x2e5a504c839839ca2c418820c2),(2,p 0x2e5a5044839839ca24418820c2),(3,p 0x2d292239cc1c318818c2),(1,p 0x39ce)] [])
theorem t166245_ok : checkTreeNode 12 85 13 [1,7,0,4,6,9,0,11,0,2,3] [12] [] t166245 = true := by
  decide +kernel
def t166244 : CertTree := (.branch false t191098 [(2,t191099),(7,t191100)])
theorem t166244_ok : checkTreeNode 12 85 13 [1,7,0,4,6,9,11,0,12,2,3] [] [] t166244 = true := by
  dsimp only [t166244, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t191098_ok,t191099_ok,t191100_ok]
  decide +kernel
def t166243 : CertTree := (.branch false t191095 [(2,t191096),(8,t191097)])
theorem t166243_ok : checkTreeNode 12 85 13 [1,7,0,4,6,9,11,12,0,2,3] [] [] t166243 = true := by
  dsimp only [t166243, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t191095_ok,t191096_ok,t191097_ok]
  decide +kernel
def t166242 : CertTree := (.conflictDup 0 3 5 7)
theorem t166242_ok : checkTreeNode 12 85 13 [1,7,12,4,6,9,11,0,0,2,3] [] [] t166242 = true := by
  decide +kernel
def t166241 : CertTree := (.dual 48 [(2,p 0x2eb968389418420a34518828c2),(1,p 0x175c941c420c2c418820c2),(2,p 0x175c841c420c24418820c2),(3,p 0xba2420e1c318818c2),(1,p 0x4210)] [])
theorem t166241_ok : checkTreeNode 12 85 13 [1,7,0,4,6,9,11,0,0,2,3] [12] [] t166241 = true := by
  decide +kernel
def t130263 : CertTree := (.branch false t166301 [(2,t166302),(5,t166303),(6,t166304)])
theorem t130263_ok : checkTreeNode 12 85 12 [1,8,0,4,6,0,0,7,11,2,3] [] [] t130263 = true := by
  dsimp only [t130263, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t166301_ok,t166302_ok,t166303_ok,t166304_ok]
  decide +kernel
def t130262 : CertTree := (.branch false t166297 [(2,t166298),(5,t166299),(8,t166300)])
theorem t130262_ok : checkTreeNode 12 85 12 [1,8,0,4,6,0,11,7,0,2,3] [] [] t130262 = true := by
  dsimp only [t130262, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t166297_ok,t166298_ok,t166299_ok,t166300_ok]
  decide +kernel
def t130261 : CertTree := (.branch false t166293 [(2,t166294),(6,t166295),(8,t166296)])
theorem t130261_ok : checkTreeNode 12 85 12 [1,8,0,4,6,11,0,7,0,2,3] [] [] t130261 = true := by
  dsimp only [t130261, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t166293_ok,t166294_ok,t166295_ok,t166296_ok]
  decide +kernel
def t130260 : CertTree := (.dual 6 [(1,p 0xb9694114473143188)] [])
theorem t130260_ok : checkTreeNode 12 85 12 [1,8,11,4,6,0,0,7,0,2,3] [] [] t130260 = true := by
  decide +kernel
def t130259 : CertTree := (.dual 48 [(2,p 0xb9694174c8314398834518828c2),(1,p 0xb96941344731431882c418820c2),(2,p 0xb969411447314318824418820c2),(3,p 0xb4a489e318a1c318818c2),(1,p 0x1e318c)] [])
theorem t130259_ok : checkTreeNode 12 85 12 [1,8,0,4,6,0,0,7,0,2,3] [11] [] t130259 = true := by
  decide +kernel
def t130258 : CertTree := (.branch false t166289 [(2,t166290),(5,t166291),(7,t166292)])
theorem t130258_ok : checkTreeNode 12 85 12 [1,8,0,4,6,0,7,0,11,2,3] [] [] t130258 = true := by
  dsimp only [t130258, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t166289_ok,t166290_ok,t166291_ok,t166292_ok]
  decide +kernel
def t130257 : CertTree := (.branch false t166285 [(2,t166286),(5,t166287),(8,t166288)])
theorem t130257_ok : checkTreeNode 12 85 12 [1,8,0,4,6,0,7,11,0,2,3] [] [] t130257 = true := by
  dsimp only [t130257, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t166285_ok,t166286_ok,t166287_ok,t166288_ok]
  decide +kernel
def t130256 : CertTree := (.branch false t166281 [(2,t166282),(7,t166283),(8,t166284)])
theorem t130256_ok : checkTreeNode 12 85 12 [1,8,0,4,6,11,7,0,0,2,3] [] [] t130256 = true := by
  dsimp only [t130256, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t166281_ok,t166282_ok,t166283_ok,t166284_ok]
  decide +kernel
def t130255 : CertTree := (.dual 8 [(1,p 0x175ca41c88e62873103186)] [])
theorem t130255_ok : checkTreeNode 12 85 12 [1,8,11,4,6,0,7,0,0,2,3] [] [] t130255 = true := by
  decide +kernel
def t130254 : CertTree := (.dual 48 [(2,p 0xbae5a0e4c8314398834518828c2),(1,p 0xbae4a0e44731431882c418820c2),(2,p 0xbae420e447314318824418820c2),(3,p 0x5d121071e318a1c318818c2),(1,p 0x8420318c)] [])
theorem t130254_ok : checkTreeNode 12 85 12 [1,8,0,4,6,0,7,0,0,2,3] [11] [] t130254 = true := by
  decide +kernel
def t130253 : CertTree := (.conflictDup 4 6 8 10)
theorem t130253_ok : checkTreeNode 12 85 12 [1,8,0,4,6,7,0,0,11,2,3] [] [] t130253 = true := by
  decide +kernel
def t130252 : CertTree := (.branch false t166277 [(2,t166278),(6,t166279),(8,t166280)])
theorem t130252_ok : checkTreeNode 12 85 12 [1,8,0,4,6,7,0,11,0,2,3] [] [] t130252 = true := by
  dsimp only [t130252, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t166277_ok,t166278_ok,t166279_ok,t166280_ok]
  decide +kernel
def t130251 : CertTree := (.branch false t166273 [(2,t166274),(7,t166275),(8,t166276)])
theorem t130251_ok : checkTreeNode 12 85 12 [1,8,0,4,6,7,11,0,0,2,3] [] [] t130251 = true := by
  dsimp only [t130251, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t166273_ok,t166274_ok,t166275_ok,t166276_ok]
  decide +kernel
def t130250 : CertTree := (.dual 48 [(2,p 0xbaeb92730839439c8),(1,p 0x5d74c839839ca),(2,p 0x5d744839839ca),(3,p 0x2e8a239cc),(1,p 0x2239ce)] [])
theorem t130250_ok : checkTreeNode 12 85 12 [1,8,11,4,6,7,0,0,0,2,3] [] [] t130250 = true := by
  decide +kernel
def t130249 : CertTree := (.dual 48 [(2,p 0xbaeb92730839439c834518828c2),(1,p 0x5d74c839839ca2c418820c2),(2,p 0x5d744839839ca24418820c2),(3,p 0x2e8a239cc1c318818c2),(1,p 0x2239ce)] [])
theorem t130249_ok : checkTreeNode 12 85 12 [1,8,0,4,6,7,0,0,0,2,3] [11] [] t130249 = true := by
  decide +kernel
def t130248 : CertTree := (.branch false t166269 [(2,t166270),(5,t166271),(6,t166272)])
theorem t130248_ok : checkTreeNode 12 85 12 [1,7,0,4,6,0,0,9,11,2,3] [] [] t130248 = true := by
  dsimp only [t130248, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t166269_ok,t166270_ok,t166271_ok,t166272_ok]
  decide +kernel
def t130247 : CertTree := (.branch false t166265 [(2,t166266),(5,t166267),(8,t166268)])
theorem t130247_ok : checkTreeNode 12 85 12 [1,7,0,4,6,0,11,9,0,2,3] [] [] t130247 = true := by
  dsimp only [t130247, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t166265_ok,t166266_ok,t166267_ok,t166268_ok]
  decide +kernel
def t130246 : CertTree := (.branch false t166261 [(2,t166262),(6,t166263),(8,t166264)])
theorem t130246_ok : checkTreeNode 12 85 12 [1,7,0,4,6,11,0,9,0,2,3] [] [] t130246 = true := by
  dsimp only [t130246, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t166261_ok,t166262_ok,t166263_ok,t166264_ok]
  decide +kernel
def t130245 : CertTree := (.dual 6 [(1,p 0xb9694114473143188)] [])
theorem t130245_ok : checkTreeNode 12 85 12 [1,7,11,4,6,0,0,9,0,2,3] [] [] t130245 = true := by
  decide +kernel
def t130244 : CertTree := (.dual 48 [(2,p 0xb9694174c8314398834518828c2),(1,p 0xb96941344731431882c418820c2),(2,p 0xb969411447314318824418820c2),(3,p 0xb4a489e318a1c318818c2),(1,p 0x1e318c)] [])
theorem t130244_ok : checkTreeNode 12 85 12 [1,7,0,4,6,0,0,9,0,2,3] [11] [] t130244 = true := by
  decide +kernel
def t130243 : CertTree := (.branch false t166257 [(2,t166258),(5,t166259),(7,t166260)])
theorem t130243_ok : checkTreeNode 12 85 12 [1,7,0,4,6,0,9,0,11,2,3] [] [] t130243 = true := by
  dsimp only [t130243, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t166257_ok,t166258_ok,t166259_ok,t166260_ok]
  decide +kernel
def t130242 : CertTree := (.branch false t166253 [(2,t166254),(5,t166255),(8,t166256)])
theorem t130242_ok : checkTreeNode 12 85 12 [1,7,0,4,6,0,9,11,0,2,3] [] [] t130242 = true := by
  dsimp only [t130242, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t166253_ok,t166254_ok,t166255_ok,t166256_ok]
  decide +kernel
def t130241 : CertTree := (.branch false t166249 [(2,t166250),(7,t166251),(8,t166252)])
theorem t130241_ok : checkTreeNode 12 85 12 [1,7,0,4,6,11,9,0,0,2,3] [] [] t130241 = true := by
  dsimp only [t130241, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t166249_ok,t166250_ok,t166251_ok,t166252_ok]
  decide +kernel
def t130240 : CertTree := (.dual 6 [(1,p 0xbae420e4473143188)] [])
theorem t130240_ok : checkTreeNode 12 85 12 [1,7,11,4,6,0,9,0,0,2,3] [] [] t130240 = true := by
  decide +kernel
def t130239 : CertTree := (.dual 48 [(2,p 0xbae5a0e4c8314398834518828c2),(1,p 0xbae4a0e44731431882c418820c2),(2,p 0xbae420e447314318824418820c2),(3,p 0x5d121071e318a1c318818c2),(1,p 0x8420318c)] [])
theorem t130239_ok : checkTreeNode 12 85 12 [1,7,0,4,6,0,9,0,0,2,3] [11] [] t130239 = true := by
  decide +kernel
def t130238 : CertTree := (.dual 2 [(1,p 0x44739c20c6),(1,p 0x2239ce)] [])
theorem t130238_ok : checkTreeNode 12 85 12 [1,7,0,4,6,9,0,0,11,2,3] [] [] t130238 = true := by
  decide +kernel
def t130237 : CertTree := (.branch false t166245 [(2,t166246),(6,t166247),(8,t166248)])
theorem t130237_ok : checkTreeNode 12 85 12 [1,7,0,4,6,9,0,11,0,2,3] [] [] t130237 = true := by
  dsimp only [t130237, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t166245_ok,t166246_ok,t166247_ok,t166248_ok]
  decide +kernel
def t130236 : CertTree := (.branch false t166241 [(2,t166242),(7,t166243),(8,t166244)])
theorem t130236_ok : checkTreeNode 12 85 12 [1,7,0,4,6,9,11,0,0,2,3] [] [] t130236 = true := by
  dsimp only [t130236, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t166241_ok,t166242_ok,t166243_ok,t166244_ok]
  decide +kernel
def t130235 : CertTree := (.conflictDup 2 4 4 6)
theorem t130235_ok : checkTreeNode 12 85 12 [1,7,11,4,6,9,0,0,0,2,3] [] [] t130235 = true := by
  decide +kernel
def t130234 : CertTree := (.dual 48 [(2,p 0xbaeb92730839439c834518828c2),(1,p 0x5d74c839839ca2c418820c2),(2,p 0x5d744839839ca24418820c2),(3,p 0x2e8a239cc1c318818c2),(1,p 0x2239ce)] [])
theorem t130234_ok : checkTreeNode 12 85 12 [1,7,0,4,6,9,0,0,0,2,3] [11] [] t130234 = true := by
  decide +kernel
def t92784 : CertTree := (.conflictDup 5 7 7 9)
theorem t92784_ok : checkTreeNode 12 85 11 [1,0,0,4,0,7,9,10,6,2,3] [] [] t92784 = true := by
  decide +kernel
def t92783 : CertTree := (.dual 8 [(1,p 0x5c841c48a1082),(3,p 0x842048a1082)] [])
theorem t92783_ok : checkTreeNode 12 85 11 [1,0,0,4,10,7,9,0,6,2,3] [] [] t92783 = true := by
  decide +kernel
def t92782 : CertTree := (.dual 9998 [(833,p 0x2e5a0e21061e394818a3122082),(417,p 0x10840d14a40a1082),(2083,p 0x421014a50a1082)] [])
theorem t92782_ok : checkTreeNode 12 85 11 [1,0,10,4,0,7,9,0,6,2,3] [] [] t92782 = true := by
  decide +kernel
def t92781 : CertTree := (.conflictDup 0 2 8 11)
theorem t92781_ok : checkTreeNode 12 85 11 [1,10,0,4,0,7,9,0,6,2,3] [] [] t92781 = true := by
  decide +kernel
def t92780 : CertTree := (.dual 48 [(2,p 0x5cb41c4a0c4472906962882),(1,p 0x5c941c420c3c62905922082),(2,p 0x5c841c420c3c62904922082),(3,p 0x22420e34529038e1882),(1,p 0x421014a50a1082)] [])
theorem t92780_ok : checkTreeNode 12 85 11 [1,0,0,4,0,7,9,0,6,2,3] [10] [] t92780 = true := by
  decide +kernel
def t92779 : CertTree := (.dual 6 [(1,p 0x1320e61e314814a3122082)] [])
theorem t92779_ok : checkTreeNode 12 85 11 [1,0,9,4,0,7,0,10,6,2,3] [] [] t92779 = true := by
  decide +kernel
def t92778 : CertTree := (.dual 9998 [(833,p 0x2e5a0e21061e394818a3122082),(834,p 0x10840b14a40a1082),(1666,p 0x421014a50a1082)] [])
theorem t92778_ok : checkTreeNode 12 85 11 [1,0,9,4,0,7,10,0,6,2,3] [] [] t92778 = true := by
  decide +kernel
def t92777 : CertTree := (.dual 10002 [(833,p 0xba641cc1ce5122082),(834,p 0xba239cc1ce5122082),(1666,p 0x39ce)] [])
theorem t92777_ok : checkTreeNode 12 85 11 [1,0,9,4,10,7,0,0,6,2,3] [] [] t92777 = true := by
  decide +kernel
def t92776 : CertTree := (.conflictDup 0 2 8 11)
theorem t92776_ok : checkTreeNode 12 85 11 [1,10,9,4,0,7,0,0,6,2,3] [] [] t92776 = true := by
  decide +kernel
def t92775 : CertTree := (.dual 48 [(2,p 0x5d724e622394818a3162882),(1,p 0x5d320e61e314814a3122082),(2,p 0x2e890730f18a4122082),(3,p 0x2288e730d14a40e1882),(1,p 0x2239ce14a50a1082)] [])
theorem t92775_ok : checkTreeNode 12 85 11 [1,0,9,4,0,7,0,0,6,2,3] [10] [] t92775 = true := by
  decide +kernel
def t92562 : CertTree := (.branch false t130259 [(2,t130260),(5,t130261),(6,t130262),(8,t130263)])
theorem t92562_ok : checkTreeNode 12 85 11 [1,8,0,4,6,0,0,7,0,2,3] [] [] t92562 = true := by
  dsimp only [t92562, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t130259_ok,t130260_ok,t130261_ok,t130262_ok,t130263_ok]
  decide +kernel
def t92561 : CertTree := (.branch false t130254 [(2,t130255),(5,t130256),(7,t130257),(8,t130258)])
theorem t92561_ok : checkTreeNode 12 85 11 [1,8,0,4,6,0,7,0,0,2,3] [] [] t92561 = true := by
  dsimp only [t92561, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t130254_ok,t130255_ok,t130256_ok,t130257_ok,t130258_ok]
  decide +kernel
def t92560 : CertTree := (.branch false t130249 [(2,t130250),(6,t130251),(7,t130252),(8,t130253)])
theorem t92560_ok : checkTreeNode 12 85 11 [1,8,0,4,6,7,0,0,0,2,3] [] [] t92560 = true := by
  dsimp only [t92560, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t130249_ok,t130250_ok,t130251_ok,t130252_ok,t130253_ok]
  decide +kernel
def t92559 : CertTree := (.branch false t130244 [(2,t130245),(5,t130246),(6,t130247),(8,t130248)])
theorem t92559_ok : checkTreeNode 12 85 11 [1,7,0,4,6,0,0,9,0,2,3] [] [] t92559 = true := by
  dsimp only [t92559, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t130244_ok,t130245_ok,t130246_ok,t130247_ok,t130248_ok]
  decide +kernel
def t92558 : CertTree := (.branch false t130239 [(2,t130240),(5,t130241),(7,t130242),(8,t130243)])
theorem t92558_ok : checkTreeNode 12 85 11 [1,7,0,4,6,0,9,0,0,2,3] [] [] t92558 = true := by
  dsimp only [t92558, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t130239_ok,t130240_ok,t130241_ok,t130242_ok,t130243_ok]
  decide +kernel
def t92557 : CertTree := (.branch false t130234 [(2,t130235),(6,t130236),(7,t130237),(8,t130238)])
theorem t92557_ok : checkTreeNode 12 85 11 [1,7,0,4,6,9,0,0,0,2,3] [] [] t92557 = true := by
  dsimp only [t92557, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t130234_ok,t130235_ok,t130236_ok,t130237_ok,t130238_ok]
  decide +kernel
def t56245 : CertTree := (.dual 10000 [(833,p 0x2239cc34629048e1882),(834,p 0x2239cc34529048e1882),(833,p 0x2239cc34529048a1082),(833,p 0x2239cc2c529048a1082)] [])
theorem t56245_ok : checkTreeNode 12 85 10 [1,0,0,4,0,7,0,9,6,2,3] [] [] t56245 = true := by
  decide +kernel
def t56244 : CertTree := (.branch false t92780 [(1,t92781),(2,t92782),(4,t92783),(7,t92784)])
theorem t56244_ok : checkTreeNode 12 85 10 [1,0,0,4,0,7,9,0,6,2,3] [] [] t56244 = true := by
  dsimp only [t56244, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t92780_ok,t92781_ok,t92782_ok,t92783_ok,t92784_ok]
  decide +kernel
def t56243 : CertTree := (.dual 2 [(1,p 0x133c739848a1082)] [])
theorem t56243_ok : checkTreeNode 12 85 10 [1,0,0,4,9,7,0,0,6,2,3] [] [] t56243 = true := by
  decide +kernel
def t56242 : CertTree := (.branch false t92775 [(1,t92776),(4,t92777),(6,t92778),(7,t92779)])
theorem t56242_ok : checkTreeNode 12 85 10 [1,0,9,4,0,7,0,0,6,2,3] [] [] t56242 = true := by
  dsimp only [t56242, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t92775_ok,t92776_ok,t92777_ok,t92778_ok,t92779_ok]
  decide +kernel
def t56241 : CertTree := (.dual 1 [(1,p 0x88e738529418c6)] [])
theorem t56241_ok : checkTreeNode 12 85 10 [1,9,0,4,0,7,0,0,6,2,3] [] [] t56241 = true := by
  decide +kernel
def t56240 : CertTree := (.dual 48 [(2,p 0xbae49cc4472906962882),(1,p 0xba641cc3c62905922082),(2,p 0xba241cc3c62904922082),(3,p 0x8a239cc34529038e1882),(1,p 0x2239ce14a50a1082)] [])
theorem t56240_ok : checkTreeNode 12 85 10 [1,0,0,4,0,7,0,0,6,2,3] [9] [] t56240 = true := by
  decide +kernel
def t56065 : CertTree := (.conflictDup 4 6 8 11)
theorem t56065_ok : checkTreeNode 12 85 10 [1,0,0,4,6,8,0,7,9,2,3] [] [] t56065 = true := by
  decide +kernel
def t56064 : CertTree := (.dual 10000 [(81,p 0x172d2816938949869a3082),(651,p 0x172d281693894986962882),(81,p 0xb96940949c6962882),(163,p 0xb96940949c5922082),(81,p 0x5ca4a05922082),(163,p 0x2d290a1082)] [])
theorem t56064_ok : checkTreeNode 12 85 10 [1,0,0,4,6,8,9,7,0,2,3] [] [] t56064 = true := by
  decide +kernel
def t56063 : CertTree := (.dual 10002 [(294,p 0x5cb4a0b92730839441c820e31a3082),(1177,p 0x172d282241cc1ce5122082)] [])
theorem t56063_ok : checkTreeNode 12 85 10 [1,0,9,4,6,8,0,7,0,2,3] [] [] t56063 = true := by
  decide +kernel
def t56062 : CertTree := (.conflictDup 0 2 3 5)
theorem t56062_ok : checkTreeNode 12 85 10 [1,9,0,4,6,8,0,7,0,2,3] [] [] t56062 = true := by
  decide +kernel
def t56061 : CertTree := (.dual 48 [(2,p 0xb96941724e61072873906962882),(1,p 0x5cb4a099073073945922082),(2,p 0x5cb4a089073073944922082),(3,p 0x5a5244739838e1882),(1,p 0x1ce70a1082)] [])
theorem t56061_ok : checkTreeNode 12 85 10 [1,0,0,4,6,8,0,7,0,2,3] [9] [] t56061 = true := by
  decide +kernel
def t56060 : CertTree := (.advance 3 5 t92562)
theorem t56060_ok : checkTreeNode 12 85 10 [1,8,0,4,6,0,0,7,0,2,3] [] [] t56060 = true := by
  dsimp only [t56060, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t92562_ok]
  decide +kernel
def t56059 : CertTree := (.conflictDup 4 6 8 11)
theorem t56059_ok : checkTreeNode 12 85 10 [1,0,0,4,6,8,7,0,9,2,3] [] [] t56059 = true := by
  decide +kernel
def t56058 : CertTree := (.dual 10002 [(531,p 0x172d281693894986962882),(439,p 0xb96940949c6962882),(151,p 0x5ca4a048a1082),(19,p 0x1725280a1082),(15,p 0x1525280a1082),(370,p 0x29290a1082),(566,p 0xa1082)] [])
theorem t56058_ok : checkTreeNode 12 85 10 [1,0,0,4,6,8,7,9,0,2,3] [] [] t56058 = true := by
  decide +kernel
def t56057 : CertTree := (.dual 48 [(2,p 0x175cb41c4a0c2105162882),(1,p 0xbae4a0e2106122082),(2,p 0xbae420e2106122082),(3,p 0x5d121070e1882),(1,p 0x21080a1082)] [])
theorem t56057_ok : checkTreeNode 12 85 10 [1,0,9,4,6,8,7,0,0,2,3] [] [] t56057 = true := by
  decide +kernel
def t56056 : CertTree := (.conflictDup 0 2 3 5)
theorem t56056_ok : checkTreeNode 12 85 10 [1,9,0,4,6,8,7,0,0,2,3] [] [] t56056 = true := by
  decide +kernel
def t56055 : CertTree := (.dual 48 [(2,p 0x5d72d071283084146962882),(1,p 0x2eb9283884185922082),(2,p 0x2eb9083884184922082),(3,p 0x1744841c38e1882),(1,p 0x21080a1082)] [])
theorem t56055_ok : checkTreeNode 12 85 10 [1,0,0,4,6,8,7,0,0,2,3] [9] [] t56055 = true := by
  decide +kernel
def t56054 : CertTree := (.advance 3 5 t92561)
theorem t56054_ok : checkTreeNode 12 85 10 [1,8,0,4,6,0,7,0,0,2,3] [] [] t56054 = true := by
  dsimp only [t56054, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t92561_ok]
  decide +kernel
def t56053 : CertTree := (.conflictDup 3 6 7 9)
theorem t56053_ok : checkTreeNode 12 85 10 [1,0,0,4,6,7,0,8,9,2,3] [] [] t56053 = true := by
  decide +kernel
def t56052 : CertTree := (.conflictDup 3 6 6 8)
theorem t56052_ok : checkTreeNode 12 85 10 [1,0,0,4,6,7,9,8,0,2,3] [] [] t56052 = true := by
  decide +kernel
def t56051 : CertTree := (.conflictDup 2 4 4 6)
theorem t56051_ok : checkTreeNode 12 85 10 [1,0,9,4,6,7,0,8,0,2,3] [] [] t56051 = true := by
  decide +kernel
def t56050 : CertTree := (.conflictDup 0 2 3 5)
theorem t56050_ok : checkTreeNode 12 85 10 [1,9,0,4,6,7,0,8,0,2,3] [] [] t56050 = true := by
  decide +kernel
def t56049 : CertTree := (.dual 48 [(2,p 0xb96941724e61072873906962882),(1,p 0x5cb4a099073073945922082),(2,p 0x5cb4a089073073944922082),(3,p 0x5a5244739838e1882),(1,p 0x1ce70a1082)] [])
theorem t56049_ok : checkTreeNode 12 85 10 [1,0,0,4,6,7,0,8,0,2,3] [9] [] t56049 = true := by
  decide +kernel
def t56048 : CertTree := (.dual 9998 [(833,p 0x172d071283084146962882),(834,p 0x842048a1082),(833,p 0xa1082)] [])
theorem t56048_ok : checkTreeNode 12 85 10 [1,0,0,4,6,7,8,0,9,2,3] [] [] t56048 = true := by
  decide +kernel
def t56047 : CertTree := (.conflictDup 3 6 6 8)
theorem t56047_ok : checkTreeNode 12 85 10 [1,0,0,4,6,7,8,9,0,2,3] [] [] t56047 = true := by
  decide +kernel
def t56046 : CertTree := (.conflictDup 2 4 4 6)
theorem t56046_ok : checkTreeNode 12 85 10 [1,0,9,4,6,7,8,0,0,2,3] [] [] t56046 = true := by
  decide +kernel
def t56045 : CertTree := (.conflictDup 0 2 3 5)
theorem t56045_ok : checkTreeNode 12 85 10 [1,9,0,4,6,7,8,0,0,2,3] [] [] t56045 = true := by
  decide +kernel
def t56044 : CertTree := (.dual 48 [(2,p 0x5d72d071283084146962882),(1,p 0x2eb9283884185922082),(2,p 0x2eb9083884184922082),(3,p 0x1744841c38e1882),(1,p 0x21080a1082)] [])
theorem t56044_ok : checkTreeNode 12 85 10 [1,0,0,4,6,7,8,0,0,2,3] [9] [] t56044 = true := by
  decide +kernel
def t56043 : CertTree := (.advance 3 5 t92560)
theorem t56043_ok : checkTreeNode 12 85 10 [1,8,0,4,6,7,0,0,0,2,3] [] [] t56043 = true := by
  dsimp only [t56043, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t92560_ok]
  decide +kernel
def t56042 : CertTree := (.dual 9999 [(714,p 0x5d13c7314398834518828c2),(1429,p 0x113c631820c6),(3571,p 0x89e318c),(1429,p 0x2239ce)] [])
theorem t56042_ok : checkTreeNode 12 85 10 [1,7,0,4,6,0,0,0,9,2,3] [] [] t56042 = true := by
  decide +kernel
def t56041 : CertTree := (.advance 3 5 t92559)
theorem t56041_ok : checkTreeNode 12 85 10 [1,7,0,4,6,0,0,9,0,2,3] [] [] t56041 = true := by
  dsimp only [t56041, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t92559_ok]
  decide +kernel
def t56040 : CertTree := (.advance 3 5 t92558)
theorem t56040_ok : checkTreeNode 12 85 10 [1,7,0,4,6,0,9,0,0,2,3] [] [] t56040 = true := by
  dsimp only [t56040, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t92558_ok]
  decide +kernel
def t56039 : CertTree := (.advance 3 5 t92557)
theorem t56039_ok : checkTreeNode 12 85 10 [1,7,0,4,6,9,0,0,0,2,3] [] [] t56039 = true := by
  dsimp only [t56039, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t92557_ok]
  decide +kernel
def t56038 : CertTree := (.dual 48 [(2,p 0x2ebae99062873103186),(1,p 0x175d34473143188),(2,p 0x175d14473143188),(3,p 0xba289e318a),(1,p 0x89e318c)] [])
theorem t56038_ok : checkTreeNode 12 85 10 [1,7,9,4,6,0,0,0,0,2,3] [] [] t56038 = true := by
  decide +kernel
def t56037 : CertTree := (.dual 48 [(2,p 0x175d74c8314398834518828c2),(1,p 0x175d344731431882c418820c2),(2,p 0x175d1447314318824418820c2),(3,p 0xba289e318a1c318818c2),(1,p 0x89e318c)] [])
theorem t56037_ok : checkTreeNode 12 85 10 [1,7,0,4,6,0,0,0,0,2,3] [9] [] t56037 = true := by
  decide +kernel
def t30091 : CertTree := (.branch false t56240 [(1,t56241),(2,t56242),(4,t56243),(6,t56244),(7,t56245)])
theorem t30091_ok : checkTreeNode 12 85 9 [1,0,0,4,0,7,0,0,6,2,3] [] [] t30091 = true := by
  dsimp only [t30091, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t56240_ok,t56241_ok,t56242_ok,t56243_ok,t56244_ok,t56245_ok]
  decide +kernel
def t30003 : CertTree := (.conflictDup 3 5 8 10)
theorem t30003_ok : checkTreeNode 12 85 9 [1,0,0,4,6,0,0,7,8,2,3] [] [] t30003 = true := by
  decide +kernel
def t30002 : CertTree := (.dual 10000 [(556,p 0xb96940b49c89062883106962882),(277,p 0xb96940b49c89062873105962882),(278,p 0xb96940b49c89062873105922082),(833,p 0xa1082)] [])
theorem t30002_ok : checkTreeNode 12 85 9 [1,0,0,4,6,0,8,7,0,2,3] [] [] t30002 = true := by
  decide +kernel
def t30001 : CertTree := (.branch false t56061 [(1,t56062),(2,t56063),(6,t56064),(8,t56065)])
theorem t30001_ok : checkTreeNode 12 85 9 [1,0,0,4,6,8,0,7,0,2,3] [] [] t30001 = true := by
  dsimp only [t30001, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t56061_ok,t56062_ok,t56063_ok,t56064_ok,t56065_ok]
  decide +kernel
def t30000 : CertTree := (.dual 10000 [(114,p 0xb9694174c8314398818c3162882),(454,p 0xb969417448314398818c3162882),(227,p 0xb969417447314318818c3162882),(455,p 0xb969411447314318818c3162882)] [])
theorem t30000_ok : checkTreeNode 12 85 9 [1,0,8,4,6,0,0,7,0,2,3] [] [] t30000 = true := by
  decide +kernel
def t29999 : CertTree := (.advance 0 2 t56060)
theorem t29999_ok : checkTreeNode 12 85 9 [1,8,0,4,6,0,0,7,0,2,3] [] [] t29999 = true := by
  dsimp only [t29999, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t56060_ok]
  decide +kernel
def t29998 : CertTree := (.dual 48 [(2,p 0x172d282e99062873106962882),(1,p 0x172d282688e62863105922082),(2,p 0x172d282288e62863104922082),(3,p 0x1694913c631438e1882),(1,p 0xf18c60a1082)] [])
theorem t29998_ok : checkTreeNode 12 85 9 [1,0,0,4,6,0,0,7,0,2,3] [8] [] t29998 = true := by
  decide +kernel
def t29997 : CertTree := (.conflictDup 3 5 8 10)
theorem t29997_ok : checkTreeNode 12 85 9 [1,0,0,4,6,0,7,0,8,2,3] [] [] t29997 = true := by
  decide +kernel
def t29996 : CertTree := (.dual 10000 [(556,p 0xb96940b49c89062883106962882),(277,p 0xb96940b49c89062873105962882),(278,p 0xb96940b49c89062873105922082),(833,p 0xa1082)] [])
theorem t29996_ok : checkTreeNode 12 85 9 [1,0,0,4,6,0,7,8,0,2,3] [] [] t29996 = true := by
  decide +kernel
def t29995 : CertTree := (.branch false t56055 [(1,t56056),(2,t56057),(7,t56058),(8,t56059)])
theorem t29995_ok : checkTreeNode 12 85 9 [1,0,0,4,6,8,7,0,0,2,3] [] [] t29995 = true := by
  dsimp only [t29995, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t56055_ok,t56056_ok,t56057_ok,t56058_ok,t56059_ok]
  decide +kernel
def t29994 : CertTree := (.dual 9999 [(1000,p 0xbae5a0e44731439881cc3162882),(333,p 0x2e890838f18c5122082)] [])
theorem t29994_ok : checkTreeNode 12 85 9 [1,0,8,4,6,0,7,0,0,2,3] [] [] t29994 = true := by
  decide +kernel
def t29993 : CertTree := (.advance 0 2 t56054)
theorem t29993_ok : checkTreeNode 12 85 9 [1,8,0,4,6,0,7,0,0,2,3] [] [] t29993 = true := by
  dsimp only [t29993, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t56054_ok]
  decide +kernel
def t29992 : CertTree := (.dual 48 [(2,p 0x175cb41c99062873106962882),(1,p 0x175c941c88e62863105922082),(2,p 0x175c841c88e62863104922082),(3,p 0xba2420e3c631438e1882),(1,p 0x421018c60a1082)] [])
theorem t29992_ok : checkTreeNode 12 85 9 [1,0,0,4,6,0,7,0,0,2,3] [8] [] t29992 = true := by
  decide +kernel
def t29991 : CertTree := (.conflictDup 4 6 8 11)
theorem t29991_ok : checkTreeNode 12 85 9 [1,0,0,4,6,7,0,0,8,2,3] [] [] t29991 = true := by
  decide +kernel
def t29990 : CertTree := (.branch false t56049 [(1,t56050),(2,t56051),(6,t56052),(8,t56053)])
theorem t29990_ok : checkTreeNode 12 85 9 [1,0,0,4,6,7,0,8,0,2,3] [] [] t29990 = true := by
  dsimp only [t29990, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t56049_ok,t56050_ok,t56051_ok,t56052_ok,t56053_ok]
  decide +kernel
def t29989 : CertTree := (.branch false t56044 [(1,t56045),(2,t56046),(7,t56047),(8,t56048)])
theorem t29989_ok : checkTreeNode 12 85 9 [1,0,0,4,6,7,8,0,0,2,3] [] [] t29989 = true := by
  dsimp only [t29989, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t56044_ok,t56045_ok,t56046_ok,t56047_ok,t56048_ok]
  decide +kernel
def t29988 : CertTree := (.dual 48 [(2,p 0x5d75c939841ca1ce4162882),(1,p 0x2eba641cc1ce5122082),(2,p 0x2eba241cc1ce5122082),(3,p 0x174511ce60e1882),(1,p 0x111ce70a1082)] [])
theorem t29988_ok : checkTreeNode 12 85 9 [1,0,8,4,6,7,0,0,0,2,3] [] [] t29988 = true := by
  decide +kernel
def t29987 : CertTree := (.advance 0 2 t56043)
theorem t29987_ok : checkTreeNode 12 85 9 [1,8,0,4,6,7,0,0,0,2,3] [] [] t29987 = true := by
  dsimp only [t29987, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t56043_ok]
  decide +kernel
def t29986 : CertTree := (.dual 48 [(2,p 0x175d724e61072873906962882),(1,p 0xbae99073073945922082),(2,p 0xbae89073073944922082),(3,p 0x5d144739838e1882),(1,p 0x111ce70a1082)] [])
theorem t29986_ok : checkTreeNode 12 85 9 [1,0,0,4,6,7,0,0,0,2,3] [8] [] t29986 = true := by
  decide +kernel
def t29985 : CertTree := (.branch false t56037 [(2,t56038),(5,t56039),(6,t56040),(7,t56041),(8,t56042)])
theorem t29985_ok : checkTreeNode 12 85 9 [1,7,0,4,6,0,0,0,0,2,3] [] [] t29985 = true := by
  dsimp only [t29985, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t56037_ok,t56038_ok,t56039_ok,t56040_ok,t56041_ok,t56042_ok]
  decide +kernel
def t15248 : CertTree := (.dual 10001 [(234,p 0x5d73c72906922082),(351,p 0x54f3c62905922082),(351,p 0x4cf3c629058e1882),(204,p 0x4cf3c629048e1882),(410,p 0x3cf34529048e1882),(146,p 0x3cf34529048a1082),(29,p 0x3cf34529038a1082),(1140,p 0xf34529438a1082)] [])
theorem t15248_ok : checkTreeNode 12 85 8 [1,0,0,4,0,0,0,7,6,2,3] [] [] t15248 = true := by
  decide +kernel
def t15247 : CertTree := (.dual 10 [(1,p 0xb9683913c72905922082),(1,p 0x10840f2c529048a1082),(1,p 0x34529438a1082)] [])
theorem t15247_ok : checkTreeNode 12 85 8 [1,0,0,4,0,0,7,0,6,2,3] [] [] t15247 = true := by
  decide +kernel
def t15246 : CertTree := (.advance 8 10 t30091)
theorem t15246_ok : checkTreeNode 12 85 8 [1,0,0,4,0,7,0,0,6,2,3] [] [] t15246 = true := by
  dsimp only [t15246, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t30091_ok]
  decide +kernel
def t15245 : CertTree := (.conflictDup 3 5 8 11)
theorem t15245_ok : checkTreeNode 12 85 8 [1,0,0,4,7,0,0,0,6,2,3] [] [] t15245 = true := by
  decide +kernel
def t15244 : CertTree := (.conflictDup 2 4 8 11)
theorem t15244_ok : checkTreeNode 12 85 8 [1,0,7,4,0,0,0,0,6,2,3] [] [] t15244 = true := by
  decide +kernel
def t15243 : CertTree := (.conflictDup 0 2 8 10)
theorem t15243_ok : checkTreeNode 12 85 8 [1,7,0,4,0,0,0,0,6,2,3] [] [] t15243 = true := by
  decide +kernel
def t15242 : CertTree := (.dual 48 [(2,p 0x175d34472906962882),(1,p 0x174d13c62905922082),(2,p 0x174513c62904922082),(3,p 0x1144f34529038e1882),(1,p 0x113cd14a50a1082)] [])
theorem t15242_ok : checkTreeNode 12 85 8 [1,0,0,4,0,0,0,0,6,2,3] [7] [] t15242 = true := by
  decide +kernel
def t15220 : CertTree := (.dual 9998 [(714,p 0xbae99062873106962882),(715,p 0x44f34631448a1082),(1428,p 0x113c631838a1082)] [])
theorem t15220_ok : checkTreeNode 12 85 8 [1,0,0,4,6,0,0,0,7,2,3] [] [] t15220 = true := by
  decide +kernel
def t15219 : CertTree := (.branch false t29998 [(1,t29999),(2,t30000),(5,t30001),(6,t30002),(8,t30003)])
theorem t15219_ok : checkTreeNode 12 85 8 [1,0,0,4,6,0,0,7,0,2,3] [] [] t15219 = true := by
  dsimp only [t15219, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t29998_ok,t29999_ok,t30000_ok,t30001_ok,t30002_ok,t30003_ok]
  decide +kernel
def t15218 : CertTree := (.branch false t29992 [(1,t29993),(2,t29994),(5,t29995),(7,t29996),(8,t29997)])
theorem t15218_ok : checkTreeNode 12 85 8 [1,0,0,4,6,0,7,0,0,2,3] [] [] t15218 = true := by
  dsimp only [t15218, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t29992_ok,t29993_ok,t29994_ok,t29995_ok,t29996_ok,t29997_ok]
  decide +kernel
def t15217 : CertTree := (.branch false t29986 [(1,t29987),(2,t29988),(6,t29989),(7,t29990),(8,t29991)])
theorem t15217_ok : checkTreeNode 12 85 8 [1,0,0,4,6,7,0,0,0,2,3] [] [] t15217 = true := by
  dsimp only [t15217, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t29986_ok,t29987_ok,t29988_ok,t29989_ok,t29990_ok,t29991_ok]
  decide +kernel
def t15216 : CertTree := (.dual 10002 [(82,p 0x175d74c831441881cc31a3082),(246,p 0x175d74c8314398818c3162882),(82,p 0x175d5448314398818c3162882),(574,p 0x175d5447314318818c3162882),(491,p 0x5d144f18c50e1882)] [])
theorem t15216_ok : checkTreeNode 12 85 8 [1,0,7,4,6,0,0,0,0,2,3] [] [] t15216 = true := by
  decide +kernel
def t15215 : CertTree := (.advance 0 2 t29985)
theorem t15215_ok : checkTreeNode 12 85 8 [1,7,0,4,6,0,0,0,0,2,3] [] [] t15215 = true := by
  dsimp only [t15215, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t29985_ok]
  decide +kernel
def t15214 : CertTree := (.dual 48 [(2,p 0x2ebae99062873106962882),(1,p 0x2eba688e62863105922082),(2,p 0x2eba288e62863104922082),(3,p 0x174513c631438e1882),(1,p 0x44f18c60a1082)] [])
theorem t15214_ok : checkTreeNode 12 85 8 [1,0,0,4,6,0,0,0,0,2,3] [7] [] t15214 = true := by
  decide +kernel
def t7161 : CertTree := (.dual 48 [(2,p 0x5d75d320c51e6962882),(1,p 0x5d74d11cc51a5922082),(2,p 0x5d74511cc51a4922082),(3,p 0x5d144f18c51638e1882),(1,p 0x89e318c10840a1082)] [])
theorem t7161_ok : checkTreeNode 12 85 7 [1,0,0,0,4,0,0,0,0,2,3] [6] [] t7161 = true := by
  decide +kernel
def t7160 : CertTree := (.branch false t15242 [(1,t15243),(2,t15244),(4,t15245),(5,t15246),(6,t15247),(7,t15248)])
theorem t7160_ok : checkTreeNode 12 85 7 [1,0,0,4,0,0,0,0,6,2,3] [] [] t7160 = true := by
  dsimp only [t7160, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t15242_ok,t15243_ok,t15244_ok,t15245_ok,t15246_ok,t15247_ok,t15248_ok]
  decide +kernel
def t7156 : CertTree := (.branch false t15214 [(1,t15215),(2,t15216),(5,t15217),(6,t15218),(7,t15219),(8,t15220)])
theorem t7156_ok : checkTreeNode 12 85 7 [1,0,0,4,6,0,0,0,0,2,3] [] [] t7156 = true := by
  dsimp only [t7156, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t15214_ok,t15215_ok,t15216_ok,t15217_ok,t15218_ok,t15219_ok,t15220_ok]
  decide +kernel
end Pure12L85
