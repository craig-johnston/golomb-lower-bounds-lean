import Pure12L85C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000

namespace Pure12L85
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge
open LeapsInBounds.Golomb
def t211025 : CertTree := (.conflictDup 2 4 8 11)
theorem t211025_ok : checkTreeNode 12 85 18 [1,4,16,11,3,9,6,7,17,8,2] [] [] t211025 = true := by
  decide +kernel
def t211024 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c),(1,p 0x5cb4a04a4e),(2,p 0x2e5a50),(3,p 0x5a52)] [])
theorem t211024_ok : checkTreeNode 12 85 18 [1,4,16,11,3,9,6,7,0,8,2] [17] [] t211024 = true := by
  decide +kernel
def t210572 : CertTree := (.conflictDup 3 6 7 9)
theorem t210572_ok : checkTreeNode 12 85 17 [1,4,0,11,3,9,6,7,16,8,2] [] [] t210572 = true := by
  decide +kernel
def t210571 : CertTree := (.branch false t211024 [(8,t211025)])
theorem t210571_ok : checkTreeNode 12 85 17 [1,4,16,11,3,9,6,7,0,8,2] [] [] t210571 = true := by
  dsimp only [t210571, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t211024_ok,t211025_ok]
  decide +kernel
def t210570 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t210570_ok : checkTreeNode 12 85 17 [1,4,0,11,3,9,6,7,0,8,2] [16] [] t210570 = true := by
  decide +kernel
def t209255 : CertTree := (.conflictDup 3 7 7 9)
theorem t209255_ok : checkTreeNode 12 85 16 [1,4,0,10,3,8,6,12,15,7,2] [] [] t209255 = true := by
  decide +kernel
def t209254 : CertTree := (.conflictDup 1 4 4 8)
theorem t209254_ok : checkTreeNode 12 85 16 [1,4,15,10,3,8,6,12,0,7,2] [] [] t209254 = true := by
  decide +kernel
def t209253 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t209253_ok : checkTreeNode 12 85 16 [1,4,0,10,3,8,6,12,0,7,2] [15] [] t209253 = true := by
  decide +kernel
def t209252 : CertTree := (.branch false t210570 [(2,t210571),(8,t210572)])
theorem t209252_ok : checkTreeNode 12 85 16 [1,4,0,11,3,9,6,7,0,8,2] [] [] t209252 = true := by
  dsimp only [t209252, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t210570_ok,t210571_ok,t210572_ok]
  decide +kernel
def t209251 : CertTree := (.conflictDup 3 6 8 10)
theorem t209251_ok : checkTreeNode 12 85 16 [1,4,0,9,3,11,6,7,15,8,2] [] [] t209251 = true := by
  decide +kernel
def t209250 : CertTree := (.conflictDup 2 4 5 8)
theorem t209250_ok : checkTreeNode 12 85 16 [1,4,15,9,3,11,6,7,0,8,2] [] [] t209250 = true := by
  decide +kernel
def t209249 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t209249_ok : checkTreeNode 12 85 16 [1,4,0,9,3,11,6,7,0,8,2] [15] [] t209249 = true := by
  decide +kernel
def t205154 : CertTree := (.conflictDup 5 7 8 11)
theorem t205154_ok : checkTreeNode 12 85 15 [1,4,7,0,3,14,9,6,13,8,2] [] [] t205154 = true := by
  decide +kernel
def t205153 : CertTree := (.conflictDup 2 4 8 10)
theorem t205153_ok : checkTreeNode 12 85 15 [1,4,7,14,3,0,9,6,13,8,2] [] [] t205153 = true := by
  decide +kernel
def t205152 : CertTree := (.dual 48 [(2,p 0x4c831478c41852082902),(1,p 0x44731468a41842082102),(2,p 0x44731468841842082102),(3,p 0x3c63142908),(1,p 0x63182108)] [])
theorem t205152_ok : checkTreeNode 12 85 15 [1,4,7,0,3,0,9,6,13,8,2] [14] [] t205152 = true := by
  decide +kernel
def t205151 : CertTree := (.conflictDup 5 7 8 10)
theorem t205151_ok : checkTreeNode 12 85 15 [1,4,7,0,3,13,9,6,14,8,2] [] [] t205151 = true := by
  decide +kernel
def t205150 : CertTree := (.conflictDup 1 5 5 8)
theorem t205150_ok : checkTreeNode 12 85 15 [1,4,7,14,3,13,9,6,0,8,2] [] [] t205150 = true := by
  decide +kernel
def t205149 : CertTree := (.dual 48 [(2,p 0x172d2816938949878c41852082902),(1,p 0xb96940949c68a41842082102),(2,p 0x5cb4a068841842082102),(3,p 0xb4a42908),(1,p 0x2108)] [])
theorem t205149_ok : checkTreeNode 12 85 15 [1,4,7,0,3,13,9,6,0,8,2] [14] [] t205149 = true := by
  decide +kernel
def t205148 : CertTree := (.branch false t209253 [(2,t209254),(8,t209255)])
theorem t205148_ok : checkTreeNode 12 85 15 [1,4,0,10,3,8,6,12,0,7,2] [] [] t205148 = true := by
  dsimp only [t205148, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t209253_ok,t209254_ok,t209255_ok]
  decide +kernel
def t205147 : CertTree := (.conflictDup 3 6 8 10)
theorem t205147_ok : checkTreeNode 12 85 15 [1,4,0,8,3,10,6,12,14,7,2] [] [] t205147 = true := by
  decide +kernel
def t205146 : CertTree := (.conflictDup 1 3 6 8)
theorem t205146_ok : checkTreeNode 12 85 15 [1,4,14,8,3,10,6,12,0,7,2] [] [] t205146 = true := by
  decide +kernel
def t205145 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t205145_ok : checkTreeNode 12 85 15 [1,4,0,8,3,10,6,12,0,7,2] [14] [] t205145 = true := by
  decide +kernel
def t205144 : CertTree := (.conflictDup 5 7 8 11)
theorem t205144_ok : checkTreeNode 12 85 15 [1,4,8,0,3,14,6,10,11,7,2] [] [] t205144 = true := by
  decide +kernel
def t205143 : CertTree := (.conflictDup 0 5 7 11)
theorem t205143_ok : checkTreeNode 12 85 15 [1,4,8,14,3,0,6,10,11,7,2] [] [] t205143 = true := by
  decide +kernel
def t205142 : CertTree := (.dual 48 [(2,p 0x4c831478c41852082902),(1,p 0x44731468a41842082102),(2,p 0x44731468841842082102),(3,p 0x3c63142908),(1,p 0x63182108)] [])
theorem t205142_ok : checkTreeNode 12 85 15 [1,4,8,0,3,0,6,10,11,7,2] [14] [] t205142 = true := by
  decide +kernel
def t205141 : CertTree := (.advance 5 7 t209252)
theorem t205141_ok : checkTreeNode 12 85 15 [1,4,0,11,3,9,6,7,0,8,2] [] [] t205141 = true := by
  dsimp only [t205141, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t209252_ok]
  decide +kernel
def t205140 : CertTree := (.conflictDup 3 6 7 10)
theorem t205140_ok : checkTreeNode 12 85 15 [1,4,0,9,3,14,6,7,11,8,2] [] [] t205140 = true := by
  decide +kernel
def t205139 : CertTree := (.conflictDup 0 3 8 10)
theorem t205139_ok : checkTreeNode 12 85 15 [1,4,14,9,3,0,6,7,11,8,2] [] [] t205139 = true := by
  decide +kernel
def t205138 : CertTree := (.dual 48 [(2,p 0x4c8314398834518828c2),(1,p 0x44731431882c418820c2),(2,p 0x447314318824418820c2),(3,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t205138_ok : checkTreeNode 12 85 15 [1,4,0,9,3,0,6,7,11,8,2] [14] [] t205138 = true := by
  decide +kernel
def t205137 : CertTree := (.branch false t209249 [(2,t209250),(8,t209251)])
theorem t205137_ok : checkTreeNode 12 85 15 [1,4,0,9,3,11,6,7,0,8,2] [] [] t205137 = true := by
  dsimp only [t205137, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t209249_ok,t209250_ok,t209251_ok]
  decide +kernel
def t194372 : CertTree := (.branch false t205152 [(3,t205153),(5,t205154)])
theorem t194372_ok : checkTreeNode 12 85 14 [1,4,7,0,3,0,9,6,13,8,2] [] [] t194372 = true := by
  dsimp only [t194372, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t205152_ok,t205153_ok,t205154_ok]
  decide +kernel
def t194371 : CertTree := (.branch false t205149 [(3,t205150),(8,t205151)])
theorem t194371_ok : checkTreeNode 12 85 14 [1,4,7,0,3,13,9,6,0,8,2] [] [] t194371 = true := by
  dsimp only [t194371, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t205149_ok,t205150_ok,t205151_ok]
  decide +kernel
def t194370 : CertTree := (.dual 10003 [(455,p 0x5cb4a0524e4483143188),(909,p 0x5cb4a04a4e4483143188),(454,p 0x318c)] [])
theorem t194370_ok : checkTreeNode 12 85 14 [1,4,7,13,3,0,9,6,0,8,2] [] [] t194370 = true := by
  decide +kernel
def t194369 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e4c831478c41852082902),(1,p 0x5cb4a04a4e44731468a41842082102),(2,p 0x2e5a5044731468841842082102),(3,p 0x5a523c63142908),(1,p 0x63182108)] [])
theorem t194369_ok : checkTreeNode 12 85 14 [1,4,7,0,3,0,9,6,0,8,2] [13] [] t194369 = true := by
  decide +kernel
def t194368 : CertTree := (.conflictDup 3 5 6 8)
theorem t194368_ok : checkTreeNode 12 85 14 [1,4,0,13,3,8,6,10,12,7,2] [] [] t194368 = true := by
  decide +kernel
def t194367 : CertTree := (.conflictDup 1 3 4 7)
theorem t194367_ok : checkTreeNode 12 85 14 [1,4,13,0,3,8,6,10,12,7,2] [] [] t194367 = true := by
  decide +kernel
def t194366 : CertTree := (.dual 48 [(2,p 0xf34518828c2),(1,p 0xd2c418820c2),(2,p 0xd24418820c2),(3,p 0xb1c318818c2),(1,p 0x2108)] [])
theorem t194366_ok : checkTreeNode 12 85 14 [1,4,0,0,3,8,6,10,12,7,2] [13] [] t194366 = true := by
  decide +kernel
def t194365 : CertTree := (.conflictDup 3 6 7 9)
theorem t194365_ok : checkTreeNode 12 85 14 [1,4,0,12,3,8,6,10,13,7,2] [] [] t194365 = true := by
  decide +kernel
def t194364 : CertTree := (.conflictDup 1 3 4 7)
theorem t194364_ok : checkTreeNode 12 85 14 [1,4,13,12,3,8,6,10,0,7,2] [] [] t194364 = true := by
  decide +kernel
def t194363 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t194363_ok : checkTreeNode 12 85 14 [1,4,0,12,3,8,6,10,0,7,2] [13] [] t194363 = true := by
  decide +kernel
def t194362 : CertTree := (.advance 5 7 t205148)
theorem t194362_ok : checkTreeNode 12 85 14 [1,4,0,10,3,8,6,12,0,7,2] [] [] t194362 = true := by
  dsimp only [t194362, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t205148_ok]
  decide +kernel
def t194361 : CertTree := (.conflictDup 5 7 8 11)
theorem t194361_ok : checkTreeNode 12 85 14 [1,4,0,8,3,13,6,12,10,7,2] [] [] t194361 = true := by
  decide +kernel
def t194360 : CertTree := (.conflictDup 1 3 8 10)
theorem t194360_ok : checkTreeNode 12 85 14 [1,4,13,8,3,0,6,12,10,7,2] [] [] t194360 = true := by
  decide +kernel
def t194359 : CertTree := (.dual 48 [(2,p 0x4c8314398834518828c2),(1,p 0x44731431882c418820c2),(2,p 0x447314318824418820c2),(3,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t194359_ok : checkTreeNode 12 85 14 [1,4,0,8,3,0,6,12,10,7,2] [13] [] t194359 = true := by
  decide +kernel
def t194358 : CertTree := (.conflictDup 6 8 8 11)
theorem t194358_ok : checkTreeNode 12 85 14 [1,4,0,8,3,12,6,13,10,7,2] [] [] t194358 = true := by
  decide +kernel
def t194357 : CertTree := (.conflictDup 1 3 8 10)
theorem t194357_ok : checkTreeNode 12 85 14 [1,4,13,8,3,12,6,0,10,7,2] [] [] t194357 = true := by
  decide +kernel
def t194356 : CertTree := (.dual 48 [(2,p 0xb968389418420a34518828c2),(1,p 0x5c941c420c2c418820c2),(2,p 0x5c841c420c24418820c2),(3,p 0x22420e1c318818c2),(1,p 0x4210)] [])
theorem t194356_ok : checkTreeNode 12 85 14 [1,4,0,8,3,12,6,0,10,7,2] [13] [] t194356 = true := by
  decide +kernel
def t194355 : CertTree := (.conflictDup 5 7 8 10)
theorem t194355_ok : checkTreeNode 12 85 14 [1,4,0,8,3,13,6,10,12,7,2] [] [] t194355 = true := by
  decide +kernel
def t194354 : CertTree := (.conflictDup 2 4 8 11)
theorem t194354_ok : checkTreeNode 12 85 14 [1,4,13,8,3,0,6,10,12,7,2] [] [] t194354 = true := by
  decide +kernel
def t194353 : CertTree := (.dual 48 [(2,p 0x4c8314398834518828c2),(1,p 0x44731431882c418820c2),(2,p 0x447314318824418820c2),(3,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t194353_ok : checkTreeNode 12 85 14 [1,4,0,8,3,0,6,10,12,7,2] [13] [] t194353 = true := by
  decide +kernel
def t194352 : CertTree := (.conflictDup 3 6 7 9)
theorem t194352_ok : checkTreeNode 12 85 14 [1,4,0,8,3,12,6,10,13,7,2] [] [] t194352 = true := by
  decide +kernel
def t194351 : CertTree := (.conflictDup 1 5 5 8)
theorem t194351_ok : checkTreeNode 12 85 14 [1,4,13,8,3,12,6,10,0,7,2] [] [] t194351 = true := by
  decide +kernel
def t194350 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t194350_ok : checkTreeNode 12 85 14 [1,4,0,8,3,12,6,10,0,7,2] [13] [] t194350 = true := by
  decide +kernel
def t194349 : CertTree := (.branch false t205145 [(2,t205146),(8,t205147)])
theorem t194349_ok : checkTreeNode 12 85 14 [1,4,0,8,3,10,6,12,0,7,2] [] [] t194349 = true := by
  dsimp only [t194349, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t205145_ok,t205146_ok,t205147_ok]
  decide +kernel
def t194348 : CertTree := (.branch false t205142 [(3,t205143),(5,t205144)])
theorem t194348_ok : checkTreeNode 12 85 14 [1,4,8,0,3,0,6,10,11,7,2] [] [] t194348 = true := by
  dsimp only [t194348, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t205142_ok,t205143_ok,t205144_ok]
  decide +kernel
def t194347 : CertTree := (.advance 3 5 t205141)
theorem t194347_ok : checkTreeNode 12 85 14 [1,4,0,11,3,9,6,7,0,8,2] [] [] t194347 = true := by
  dsimp only [t194347, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t205141_ok]
  decide +kernel
def t194346 : CertTree := (.branch false t205138 [(2,t205139),(5,t205140)])
theorem t194346_ok : checkTreeNode 12 85 14 [1,4,0,9,3,0,6,7,11,8,2] [] [] t194346 = true := by
  dsimp only [t194346, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t205138_ok,t205139_ok,t205140_ok]
  decide +kernel
def t194345 : CertTree := (.advance 4 6 t205137)
theorem t194345_ok : checkTreeNode 12 85 14 [1,4,0,9,3,11,6,7,0,8,2] [] [] t194345 = true := by
  dsimp only [t194345, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t205137_ok]
  decide +kernel
def t172746 : CertTree := (.branch false t194369 [(3,t194370),(5,t194371),(8,t194372)])
theorem t172746_ok : checkTreeNode 12 85 13 [1,4,7,0,3,0,9,6,0,8,2] [] [] t172746 = true := by
  dsimp only [t172746, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t194369_ok,t194370_ok,t194371_ok,t194372_ok]
  decide +kernel
def t172745 : CertTree := (.conflictDup 4 6 8 10)
theorem t172745_ok : checkTreeNode 12 85 13 [1,4,0,11,3,12,6,10,8,7,2] [] [] t172745 = true := by
  decide +kernel
def t172744 : CertTree := (.conflictDup 0 3 8 11)
theorem t172744_ok : checkTreeNode 12 85 13 [1,4,12,11,3,0,6,10,8,7,2] [] [] t172744 = true := by
  decide +kernel
def t172743 : CertTree := (.dual 48 [(2,p 0x4c8314398834518828c2),(1,p 0x44731431882c418820c2),(2,p 0x447314318824418820c2),(3,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t172743_ok : checkTreeNode 12 85 13 [1,4,0,11,3,0,6,10,8,7,2] [12] [] t172743 = true := by
  decide +kernel
def t172742 : CertTree := (.dual 1 [(1,p 0x18c6)] [])
theorem t172742_ok : checkTreeNode 12 85 13 [1,4,0,11,3,10,6,12,8,7,2] [] [] t172742 = true := by
  decide +kernel
def t172741 : CertTree := (.conflictDup 0 3 8 11)
theorem t172741_ok : checkTreeNode 12 85 13 [1,4,12,11,3,10,6,0,8,7,2] [] [] t172741 = true := by
  decide +kernel
def t172740 : CertTree := (.dual 48 [(2,p 0xb968389418420a34518828c2),(1,p 0x5c941c420c2c418820c2),(2,p 0x5c841c420c24418820c2),(3,p 0x22420e1c318818c2),(1,p 0x4210)] [])
theorem t172740_ok : checkTreeNode 12 85 13 [1,4,0,11,3,10,6,0,8,7,2] [12] [] t172740 = true := by
  decide +kernel
def t172739 : CertTree := (.conflictDup 5 7 7 9)
theorem t172739_ok : checkTreeNode 12 85 13 [1,4,11,0,3,12,6,8,10,7,2] [] [] t172739 = true := by
  decide +kernel
def t172738 : CertTree := (.conflictDup 1 4 7 11)
theorem t172738_ok : checkTreeNode 12 85 13 [1,4,11,12,3,0,6,8,10,7,2] [] [] t172738 = true := by
  decide +kernel
def t172737 : CertTree := (.dual 48 [(2,p 0x4c831478c41852082902),(1,p 0x44731468a41842082102),(2,p 0x44731468841842082102),(3,p 0x3c63142908),(1,p 0x63182108)] [])
theorem t172737_ok : checkTreeNode 12 85 13 [1,4,11,0,3,0,6,8,10,7,2] [12] [] t172737 = true := by
  decide +kernel
def t172736 : CertTree := (.conflictDup 5 7 8 10)
theorem t172736_ok : checkTreeNode 12 85 13 [1,4,0,10,3,12,6,8,11,7,2] [] [] t172736 = true := by
  decide +kernel
def t172735 : CertTree := (.conflictDup 1 4 7 10)
theorem t172735_ok : checkTreeNode 12 85 13 [1,4,12,10,3,0,6,8,11,7,2] [] [] t172735 = true := by
  decide +kernel
def t172734 : CertTree := (.dual 48 [(2,p 0x4c8314398834518828c2),(1,p 0x44731431882c418820c2),(2,p 0x447314318824418820c2),(3,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t172734_ok : checkTreeNode 12 85 13 [1,4,0,10,3,0,6,8,11,7,2] [12] [] t172734 = true := by
  decide +kernel
def t172733 : CertTree := (.conflictDup 2 4 8 11)
theorem t172733_ok : checkTreeNode 12 85 13 [1,4,11,10,3,0,6,8,12,7,2] [] [] t172733 = true := by
  decide +kernel
def t172732 : CertTree := (.conflictDup 0 4 5 8)
theorem t172732_ok : checkTreeNode 12 85 13 [1,4,11,10,3,12,6,8,0,7,2] [] [] t172732 = true := by
  decide +kernel
def t172731 : CertTree := (.dual 48 [(2,p 0xb96940b49c99062873103186),(1,p 0x5cb4a04a4e4473143188),(2,p 0x2e5a504473143188),(3,p 0x2d291e318a),(1,p 0x318c)] [])
theorem t172731_ok : checkTreeNode 12 85 13 [1,4,11,10,3,0,6,8,0,7,2] [12] [] t172731 = true := by
  decide +kernel
def t172730 : CertTree := (.branch false t194366 [(2,t194367),(3,t194368)])
theorem t172730_ok : checkTreeNode 12 85 13 [1,4,0,0,3,8,6,10,12,7,2] [] [] t172730 = true := by
  dsimp only [t172730, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t194366_ok,t194367_ok,t194368_ok]
  decide +kernel
def t172729 : CertTree := (.branch false t194363 [(2,t194364),(8,t194365)])
theorem t172729_ok : checkTreeNode 12 85 13 [1,4,0,12,3,8,6,10,0,7,2] [] [] t172729 = true := by
  dsimp only [t172729, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t194363_ok,t194364_ok,t194365_ok]
  decide +kernel
def t172728 : CertTree := (.conflictDup 1 3 6 8)
theorem t172728_ok : checkTreeNode 12 85 13 [1,4,12,0,3,8,6,10,0,7,2] [] [] t172728 = true := by
  decide +kernel
def t172727 : CertTree := (.dual 48 [(2,p 0x2e5a502d2712930f34518828c2),(1,p 0x172d2812938d2c418820c2),(2,p 0xb96940d24418820c2),(3,p 0x16948b1c318818c2),(1,p 0x2108)] [])
theorem t172727_ok : checkTreeNode 12 85 13 [1,4,0,0,3,8,6,10,0,7,2] [12] [] t172727 = true := by
  decide +kernel
def t172726 : CertTree := (.conflictDup 3 6 8 11)
theorem t172726_ok : checkTreeNode 12 85 13 [1,4,0,10,3,8,6,0,12,7,2] [] [] t172726 = true := by
  decide +kernel
def t172725 : CertTree := (.advance 3 5 t194362)
theorem t172725_ok : checkTreeNode 12 85 13 [1,4,0,10,3,8,6,12,0,7,2] [] [] t172725 = true := by
  dsimp only [t172725, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t194362_ok]
  decide +kernel
def t172724 : CertTree := (.conflictDup 0 3 4 7)
theorem t172724_ok : checkTreeNode 12 85 13 [1,4,12,10,3,8,6,0,0,7,2] [] [] t172724 = true := by
  decide +kernel
def t172723 : CertTree := (.dual 48 [(2,p 0x2eb968389418420a34518828c2),(1,p 0x175c941c420c2c418820c2),(2,p 0x175c841c420c24418820c2),(3,p 0xba2420e1c318818c2),(1,p 0x4210)] [])
theorem t172723_ok : checkTreeNode 12 85 13 [1,4,0,10,3,8,6,0,0,7,2] [12] [] t172723 = true := by
  decide +kernel
def t172722 : CertTree := (.branch false t194359 [(2,t194360),(5,t194361)])
theorem t172722_ok : checkTreeNode 12 85 13 [1,4,0,8,3,0,6,12,10,7,2] [] [] t172722 = true := by
  dsimp only [t172722, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t194359_ok,t194360_ok,t194361_ok]
  decide +kernel
def t172721 : CertTree := (.branch false t194356 [(2,t194357),(7,t194358)])
theorem t172721_ok : checkTreeNode 12 85 13 [1,4,0,8,3,12,6,0,10,7,2] [] [] t172721 = true := by
  dsimp only [t172721, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t194356_ok,t194357_ok,t194358_ok]
  decide +kernel
def t172720 : CertTree := (.conflictDup 0 3 8 10)
theorem t172720_ok : checkTreeNode 12 85 13 [1,4,12,8,3,0,6,0,10,7,2] [] [] t172720 = true := by
  decide +kernel
def t172719 : CertTree := (.dual 48 [(2,p 0x2e5a0e4c8314398834518828c2),(1,p 0x2e4a0e44731431882c418820c2),(2,p 0x2e420e447314318824418820c2),(3,p 0x1121071e318a1c318818c2),(1,p 0x8420318c)] [])
theorem t172719_ok : checkTreeNode 12 85 13 [1,4,0,8,3,0,6,0,10,7,2] [12] [] t172719 = true := by
  decide +kernel
def t172718 : CertTree := (.branch false t194353 [(2,t194354),(5,t194355)])
theorem t172718_ok : checkTreeNode 12 85 13 [1,4,0,8,3,0,6,10,12,7,2] [] [] t172718 = true := by
  dsimp only [t172718, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t194353_ok,t194354_ok,t194355_ok]
  decide +kernel
def t172717 : CertTree := (.branch false t194350 [(2,t194351),(8,t194352)])
theorem t172717_ok : checkTreeNode 12 85 13 [1,4,0,8,3,12,6,10,0,7,2] [] [] t172717 = true := by
  dsimp only [t172717, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t194350_ok,t194351_ok,t194352_ok]
  decide +kernel
def t172716 : CertTree := (.conflictDup 1 3 6 8)
theorem t172716_ok : checkTreeNode 12 85 13 [1,4,12,8,3,0,6,10,0,7,2] [] [] t172716 = true := by
  decide +kernel
def t172715 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e4c8314398834518828c2),(1,p 0x5cb4a04a4e44731431882c418820c2),(2,p 0x2e5a50447314318824418820c2),(3,p 0x2d291e318a1c318818c2),(1,p 0x318c)] [])
theorem t172715_ok : checkTreeNode 12 85 13 [1,4,0,8,3,0,6,10,0,7,2] [12] [] t172715 = true := by
  decide +kernel
def t172714 : CertTree := (.conflictDup 3 6 8 11)
theorem t172714_ok : checkTreeNode 12 85 13 [1,4,0,8,3,10,6,0,12,7,2] [] [] t172714 = true := by
  decide +kernel
def t172713 : CertTree := (.advance 4 6 t194349)
theorem t172713_ok : checkTreeNode 12 85 13 [1,4,0,8,3,10,6,12,0,7,2] [] [] t172713 = true := by
  dsimp only [t172713, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t194349_ok]
  decide +kernel
def t172712 : CertTree := (.conflictDup 1 3 5 7)
theorem t172712_ok : checkTreeNode 12 85 13 [1,4,12,8,3,10,6,0,0,7,2] [] [] t172712 = true := by
  decide +kernel
def t172711 : CertTree := (.dual 48 [(2,p 0x2eb968389418420a34518828c2),(1,p 0x175c941c420c2c418820c2),(2,p 0x175c841c420c24418820c2),(3,p 0xba2420e1c318818c2),(1,p 0x4210)] [])
theorem t172711_ok : checkTreeNode 12 85 13 [1,4,0,8,3,10,6,0,0,7,2] [12] [] t172711 = true := by
  decide +kernel
def t172710 : CertTree := (.advance 0 3 t194348)
theorem t172710_ok : checkTreeNode 12 85 13 [1,4,8,0,3,0,6,10,11,7,2] [] [] t172710 = true := by
  dsimp only [t172710, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t194348_ok]
  decide +kernel
def t172709 : CertTree := (.conflictDup 3 6 7 11)
theorem t172709_ok : checkTreeNode 12 85 13 [1,4,0,11,3,12,6,7,9,8,2] [] [] t172709 = true := by
  decide +kernel
def t172708 : CertTree := (.conflictDup 0 3 8 10)
theorem t172708_ok : checkTreeNode 12 85 13 [1,4,12,11,3,0,6,7,9,8,2] [] [] t172708 = true := by
  decide +kernel
def t172707 : CertTree := (.dual 48 [(2,p 0x4c8314398834518828c2),(1,p 0x44731431882c418820c2),(2,p 0x447314318824418820c2),(3,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t172707_ok : checkTreeNode 12 85 13 [1,4,0,11,3,0,6,7,9,8,2] [12] [] t172707 = true := by
  decide +kernel
def t172706 : CertTree := (.advance 6 8 t194347)
theorem t172706_ok : checkTreeNode 12 85 13 [1,4,0,11,3,9,6,7,0,8,2] [] [] t172706 = true := by
  dsimp only [t172706, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t194347_ok]
  decide +kernel
def t172705 : CertTree := (.advance 6 8 t194346)
theorem t172705_ok : checkTreeNode 12 85 13 [1,4,0,9,3,0,6,7,11,8,2] [] [] t172705 = true := by
  dsimp only [t172705, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t194346_ok]
  decide +kernel
def t172704 : CertTree := (.advance 6 8 t194345)
theorem t172704_ok : checkTreeNode 12 85 13 [1,4,0,9,3,11,6,7,0,8,2] [] [] t172704 = true := by
  dsimp only [t172704, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t194345_ok]
  decide +kernel
def t138462 : CertTree := (.advance 0 3 t172746)
theorem t138462_ok : checkTreeNode 12 85 12 [1,4,7,0,3,0,9,6,0,8,2] [] [] t138462 = true := by
  dsimp only [t138462, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t172746_ok]
  decide +kernel
def t138461 : CertTree := (.conflictDup 5 7 8 11)
theorem t138461_ok : checkTreeNode 12 85 12 [1,4,0,0,3,11,6,10,8,7,2] [] [] t138461 = true := by
  decide +kernel
def t138460 : CertTree := (.branch false t172743 [(2,t172744),(5,t172745)])
theorem t138460_ok : checkTreeNode 12 85 12 [1,4,0,11,3,0,6,10,8,7,2] [] [] t138460 = true := by
  dsimp only [t138460, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t172743_ok,t172744_ok,t172745_ok]
  decide +kernel
def t138459 : CertTree := (.conflictDup 1 3 8 10)
theorem t138459_ok : checkTreeNode 12 85 12 [1,4,11,0,3,0,6,10,8,7,2] [] [] t138459 = true := by
  decide +kernel
def t138458 : CertTree := (.dual 48 [(2,p 0x990628f34518828c2),(1,p 0x88e628d2c418820c2),(2,p 0x88e628d24418820c2),(3,p 0x78c628b1c318818c2),(1,p 0x63182108)] [])
theorem t138458_ok : checkTreeNode 12 85 12 [1,4,0,0,3,0,6,10,8,7,2] [11] [] t138458 = true := by
  decide +kernel
def t138457 : CertTree := (.conflictDup 6 8 8 11)
theorem t138457_ok : checkTreeNode 12 85 12 [1,4,0,0,3,10,6,11,8,7,2] [] [] t138457 = true := by
  decide +kernel
def t138456 : CertTree := (.branch false t172740 [(2,t172741),(7,t172742)])
theorem t138456_ok : checkTreeNode 12 85 12 [1,4,0,11,3,10,6,0,8,7,2] [] [] t138456 = true := by
  dsimp only [t138456, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t172740_ok,t172741_ok,t172742_ok]
  decide +kernel
def t138455 : CertTree := (.conflictDup 1 3 8 10)
theorem t138455_ok : checkTreeNode 12 85 12 [1,4,11,0,3,10,6,0,8,7,2] [] [] t138455 = true := by
  decide +kernel
def t138454 : CertTree := (.dual 48 [(2,p 0x2e5a0e250610828f34518828c2),(1,p 0x17250710830d2c418820c2),(2,p 0x17210710830d24418820c2),(3,p 0x890838b1c318818c2),(1,p 0x84202108)] [])
theorem t138454_ok : checkTreeNode 12 85 12 [1,4,0,0,3,10,6,0,8,7,2] [11] [] t138454 = true := by
  decide +kernel
def t138453 : CertTree := (.conflictDup 6 8 8 11)
theorem t138453_ok : checkTreeNode 12 85 12 [1,4,0,10,3,0,6,11,8,7,2] [] [] t138453 = true := by
  decide +kernel
def t138452 : CertTree := (.conflictDup 5 7 8 11)
theorem t138452_ok : checkTreeNode 12 85 12 [1,4,0,10,3,11,6,0,8,7,2] [] [] t138452 = true := by
  decide +kernel
def t138451 : CertTree := (.conflictDup 1 3 8 10)
theorem t138451_ok : checkTreeNode 12 85 12 [1,4,11,10,3,0,6,0,8,7,2] [] [] t138451 = true := by
  decide +kernel
def t138450 : CertTree := (.dual 48 [(2,p 0x2e5a0e4c8314398834518828c2),(1,p 0x2e4a0e44731431882c418820c2),(2,p 0x2e420e447314318824418820c2),(3,p 0x1121071e318a1c318818c2),(1,p 0x8420318c)] [])
theorem t138450_ok : checkTreeNode 12 85 12 [1,4,0,10,3,0,6,0,8,7,2] [11] [] t138450 = true := by
  decide +kernel
def t138449 : CertTree := (.conflictDup 5 7 8 10)
theorem t138449_ok : checkTreeNode 12 85 12 [1,4,0,0,3,11,6,8,10,7,2] [] [] t138449 = true := by
  decide +kernel
def t138448 : CertTree := (.conflictDup 3 5 6 8)
theorem t138448_ok : checkTreeNode 12 85 12 [1,4,0,11,3,0,6,8,10,7,2] [] [] t138448 = true := by
  decide +kernel
def t138447 : CertTree := (.branch false t172737 [(3,t172738),(5,t172739)])
theorem t138447_ok : checkTreeNode 12 85 12 [1,4,11,0,3,0,6,8,10,7,2] [] [] t138447 = true := by
  dsimp only [t138447, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t172737_ok,t172738_ok,t172739_ok]
  decide +kernel
def t138446 : CertTree := (.dual 48 [(2,p 0x990628f34518828c2),(1,p 0x88e628d2c418820c2),(2,p 0x88e628d24418820c2),(3,p 0x78c628b1c318818c2),(1,p 0x63182108)] [])
theorem t138446_ok : checkTreeNode 12 85 12 [1,4,0,0,3,0,6,8,10,7,2] [11] [] t138446 = true := by
  decide +kernel
def t138445 : CertTree := (.conflictDup 4 7 7 9)
theorem t138445_ok : checkTreeNode 12 85 12 [1,4,0,0,3,10,6,8,11,7,2] [] [] t138445 = true := by
  decide +kernel
def t138444 : CertTree := (.conflictDup 3 5 6 8)
theorem t138444_ok : checkTreeNode 12 85 12 [1,4,0,11,3,10,6,8,0,7,2] [] [] t138444 = true := by
  decide +kernel
def t138443 : CertTree := (.conflictDup 0 3 5 7)
theorem t138443_ok : checkTreeNode 12 85 12 [1,4,11,0,3,10,6,8,0,7,2] [] [] t138443 = true := by
  decide +kernel
def t138442 : CertTree := (.dual 48 [(2,p 0x2e5a502d2712930f34518828c2),(1,p 0x172d2812938d2c418820c2),(2,p 0xb96940d24418820c2),(3,p 0x16948b1c318818c2),(1,p 0x2108)] [])
theorem t138442_ok : checkTreeNode 12 85 12 [1,4,0,0,3,10,6,8,0,7,2] [11] [] t138442 = true := by
  decide +kernel
def t138441 : CertTree := (.branch false t172734 [(2,t172735),(5,t172736)])
theorem t138441_ok : checkTreeNode 12 85 12 [1,4,0,10,3,0,6,8,11,7,2] [] [] t138441 = true := by
  dsimp only [t138441, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t172734_ok,t172735_ok,t172736_ok]
  decide +kernel
def t138440 : CertTree := (.conflictDup 4 6 6 8)
theorem t138440_ok : checkTreeNode 12 85 12 [1,4,0,10,3,11,6,8,0,7,2] [] [] t138440 = true := by
  decide +kernel
def t138439 : CertTree := (.branch false t172731 [(5,t172732),(8,t172733)])
theorem t138439_ok : checkTreeNode 12 85 12 [1,4,11,10,3,0,6,8,0,7,2] [] [] t138439 = true := by
  dsimp only [t138439, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t172731_ok,t172732_ok,t172733_ok]
  decide +kernel
def t138438 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e4c8314398834518828c2),(1,p 0x5cb4a04a4e44731431882c418820c2),(2,p 0x2e5a50447314318824418820c2),(3,p 0x2d291e318a1c318818c2),(1,p 0x318c)] [])
theorem t138438_ok : checkTreeNode 12 85 12 [1,4,0,10,3,0,6,8,0,7,2] [11] [] t138438 = true := by
  decide +kernel
def t138437 : CertTree := (.branch false t172727 [(2,t172728),(3,t172729),(8,t172730)])
theorem t138437_ok : checkTreeNode 12 85 12 [1,4,0,0,3,8,6,10,0,7,2] [] [] t138437 = true := by
  dsimp only [t138437, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t172727_ok,t172728_ok,t172729_ok,t172730_ok]
  decide +kernel
def t138436 : CertTree := (.branch false t172723 [(2,t172724),(7,t172725),(8,t172726)])
theorem t138436_ok : checkTreeNode 12 85 12 [1,4,0,10,3,8,6,0,0,7,2] [] [] t138436 = true := by
  dsimp only [t138436, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t172723_ok,t172724_ok,t172725_ok,t172726_ok]
  decide +kernel
def t138435 : CertTree := (.branch false t172719 [(2,t172720),(5,t172721),(7,t172722)])
theorem t138435_ok : checkTreeNode 12 85 12 [1,4,0,8,3,0,6,0,10,7,2] [] [] t138435 = true := by
  dsimp only [t138435, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t172719_ok,t172720_ok,t172721_ok,t172722_ok]
  decide +kernel
def t138434 : CertTree := (.branch false t172715 [(2,t172716),(5,t172717),(8,t172718)])
theorem t138434_ok : checkTreeNode 12 85 12 [1,4,0,8,3,0,6,10,0,7,2] [] [] t138434 = true := by
  dsimp only [t138434, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t172715_ok,t172716_ok,t172717_ok,t172718_ok]
  decide +kernel
def t138433 : CertTree := (.branch false t172711 [(2,t172712),(7,t172713),(8,t172714)])
theorem t138433_ok : checkTreeNode 12 85 12 [1,4,0,8,3,10,6,0,0,7,2] [] [] t138433 = true := by
  dsimp only [t138433, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t172711_ok,t172712_ok,t172713_ok,t172714_ok]
  decide +kernel
def t138432 : CertTree := (.conflictDup 6 8 8 10)
theorem t138432_ok : checkTreeNode 12 85 12 [1,4,8,0,3,0,6,11,10,7,2] [] [] t138432 = true := by
  decide +kernel
def t138431 : CertTree := (.conflictDup 5 7 8 10)
theorem t138431_ok : checkTreeNode 12 85 12 [1,4,8,0,3,11,6,0,10,7,2] [] [] t138431 = true := by
  decide +kernel
def t138430 : CertTree := (.conflictDup 2 4 8 11)
theorem t138430_ok : checkTreeNode 12 85 12 [1,4,8,11,3,0,6,0,10,7,2] [] [] t138430 = true := by
  decide +kernel
def t138429 : CertTree := (.dual 48 [(2,p 0x2e5a0e4c831478c41852082902),(1,p 0x2e4a0e44731468a41842082102),(2,p 0x2e420e44731468841842082102),(3,p 0x22420e3c63142908),(1,p 0x1084063182108)] [])
theorem t138429_ok : checkTreeNode 12 85 12 [1,4,8,0,3,0,6,0,10,7,2] [11] [] t138429 = true := by
  decide +kernel
def t138428 : CertTree := (.advance 1 3 t172710)
theorem t138428_ok : checkTreeNode 12 85 12 [1,4,8,0,3,0,6,10,11,7,2] [] [] t138428 = true := by
  dsimp only [t138428, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t172710_ok]
  decide +kernel
def t138427 : CertTree := (.dual 1 [(1,p 0x94a42108)] [])
theorem t138427_ok : checkTreeNode 12 85 12 [1,4,8,0,3,11,6,10,0,7,2] [] [] t138427 = true := by
  decide +kernel
def t138426 : CertTree := (.dual 4 [(1,p 0x1725281e398a)] [])
theorem t138426_ok : checkTreeNode 12 85 12 [1,4,8,11,3,0,6,10,0,7,2] [] [] t138426 = true := by
  decide +kernel
def t138425 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e4c831478c41852082902),(1,p 0x5cb4a04a4e44731468a41842082102),(2,p 0x2e5a5044731468841842082102),(3,p 0x5a523c63142908),(1,p 0x63182108)] [])
theorem t138425_ok : checkTreeNode 12 85 12 [1,4,8,0,3,0,6,10,0,7,2] [11] [] t138425 = true := by
  decide +kernel
def t138424 : CertTree := (.conflictDup 6 8 8 11)
theorem t138424_ok : checkTreeNode 12 85 12 [1,4,0,9,3,0,6,11,7,8,2] [] [] t138424 = true := by
  decide +kernel
def t138423 : CertTree := (.conflictDup 5 7 8 11)
theorem t138423_ok : checkTreeNode 12 85 12 [1,4,0,9,3,11,6,0,7,8,2] [] [] t138423 = true := by
  decide +kernel
def t138422 : CertTree := (.conflictDup 1 3 8 10)
theorem t138422_ok : checkTreeNode 12 85 12 [1,4,11,9,3,0,6,0,7,8,2] [] [] t138422 = true := by
  decide +kernel
def t138421 : CertTree := (.dual 48 [(2,p 0x2e5a0e4c8314398834518828c2),(1,p 0x2e4a0e44731431882c418820c2),(2,p 0x2e420e447314318824418820c2),(3,p 0x1121071e318a1c318818c2),(1,p 0x8420318c)] [])
theorem t138421_ok : checkTreeNode 12 85 12 [1,4,0,9,3,0,6,0,7,8,2] [11] [] t138421 = true := by
  decide +kernel
def t138420 : CertTree := (.conflictDup 6 8 8 11)
theorem t138420_ok : checkTreeNode 12 85 12 [1,4,9,0,3,0,6,11,7,8,2] [] [] t138420 = true := by
  decide +kernel
def t138419 : CertTree := (.conflictDup 5 7 8 11)
theorem t138419_ok : checkTreeNode 12 85 12 [1,4,9,0,3,11,6,0,7,8,2] [] [] t138419 = true := by
  decide +kernel
def t138418 : CertTree := (.conflictDup 0 3 3 5)
theorem t138418_ok : checkTreeNode 12 85 12 [1,4,9,11,3,0,6,0,7,8,2] [] [] t138418 = true := by
  decide +kernel
def t138417 : CertTree := (.dual 48 [(2,p 0x2e5a0e4c831478c41852082902),(1,p 0x2e4a0e44731468a41842082102),(2,p 0x2e420e44731468841842082102),(3,p 0x22420e3c63142908),(1,p 0x1084063182108)] [])
theorem t138417_ok : checkTreeNode 12 85 12 [1,4,9,0,3,0,6,0,7,8,2] [11] [] t138417 = true := by
  decide +kernel
def t138416 : CertTree := (.conflictDup 5 7 8 10)
theorem t138416_ok : checkTreeNode 12 85 12 [1,4,0,0,3,11,6,7,9,8,2] [] [] t138416 = true := by
  decide +kernel
def t138415 : CertTree := (.branch false t172707 [(2,t172708),(5,t172709)])
theorem t138415_ok : checkTreeNode 12 85 12 [1,4,0,11,3,0,6,7,9,8,2] [] [] t138415 = true := by
  dsimp only [t138415, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t172707_ok,t172708_ok,t172709_ok]
  decide +kernel
def t138414 : CertTree := (.conflictDup 0 3 7 9)
theorem t138414_ok : checkTreeNode 12 85 12 [1,4,11,0,3,0,6,7,9,8,2] [] [] t138414 = true := by
  decide +kernel
def t138413 : CertTree := (.dual 48 [(2,p 0x990628f34518828c2),(1,p 0x88e628d2c418820c2),(2,p 0x88e628d24418820c2),(3,p 0x78c628b1c318818c2),(1,p 0x63182108)] [])
theorem t138413_ok : checkTreeNode 12 85 12 [1,4,0,0,3,0,6,7,9,8,2] [11] [] t138413 = true := by
  decide +kernel
def t138412 : CertTree := (.conflictDup 4 7 7 9)
theorem t138412_ok : checkTreeNode 12 85 12 [1,4,0,0,3,9,6,7,11,8,2] [] [] t138412 = true := by
  decide +kernel
def t138411 : CertTree := (.advance 4 6 t172706)
theorem t138411_ok : checkTreeNode 12 85 12 [1,4,0,11,3,9,6,7,0,8,2] [] [] t138411 = true := by
  dsimp only [t138411, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t172706_ok]
  decide +kernel
def t138410 : CertTree := (.conflictDup 1 3 5 7)
theorem t138410_ok : checkTreeNode 12 85 12 [1,4,11,0,3,9,6,7,0,8,2] [] [] t138410 = true := by
  decide +kernel
def t138409 : CertTree := (.dual 48 [(2,p 0x2e5a502d2712930f34518828c2),(1,p 0x172d2812938d2c418820c2),(2,p 0xb96940d24418820c2),(3,p 0x16948b1c318818c2),(1,p 0x2108)] [])
theorem t138409_ok : checkTreeNode 12 85 12 [1,4,0,0,3,9,6,7,0,8,2] [11] [] t138409 = true := by
  decide +kernel
def t138408 : CertTree := (.advance 3 5 t172705)
theorem t138408_ok : checkTreeNode 12 85 12 [1,4,0,9,3,0,6,7,11,8,2] [] [] t138408 = true := by
  dsimp only [t138408, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t172705_ok]
  decide +kernel
def t138407 : CertTree := (.advance 3 5 t172704)
theorem t138407_ok : checkTreeNode 12 85 12 [1,4,0,9,3,11,6,7,0,8,2] [] [] t138407 = true := by
  dsimp only [t138407, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t172704_ok]
  decide +kernel
def t138406 : CertTree := (.dual 10003 [(714,p 0x5cb4a04a4e4483143988),(715,p 0x5cb4a04a4e4473143188)] [])
theorem t138406_ok : checkTreeNode 12 85 12 [1,4,11,9,3,0,6,7,0,8,2] [] [] t138406 = true := by
  decide +kernel
def t138405 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e4c8314398834518828c2),(1,p 0x5cb4a04a4e44731431882c418820c2),(2,p 0x2e5a50447314318824418820c2),(3,p 0x2d291e318a1c318818c2),(1,p 0x318c)] [])
theorem t138405_ok : checkTreeNode 12 85 12 [1,4,0,9,3,0,6,7,0,8,2] [11] [] t138405 = true := by
  decide +kernel
def t99785 : CertTree := (.advance 1 3 t138462)
theorem t99785_ok : checkTreeNode 12 85 11 [1,4,7,0,3,0,9,6,0,8,2] [] [] t99785 = true := by
  dsimp only [t99785, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t138462_ok]
  decide +kernel
def t99784 : CertTree := (.conflictDup 0 3 9 11)
theorem t99784_ok : checkTreeNode 12 85 11 [1,4,7,0,3,0,9,6,8,10,2] [] [] t99784 = true := by
  decide +kernel
def t99783 : CertTree := (.dual 9998 [(714,p 0x172d4916a40b51c78c41852082902),(2143,p 0xb5282108)] [])
theorem t99783_ok : checkTreeNode 12 85 11 [1,4,7,0,3,10,9,6,8,0,2] [] [] t99783 = true := by
  decide +kernel
def t99782 : CertTree := (.dual 48 [(2,p 0x172d4916a40b51c99062873103186),(3,p 0x5cb5245a904473143188),(3,p 0x172d491e318a),(1,p 0xb528318c)] [])
theorem t99782_ok : checkTreeNode 12 85 11 [1,4,7,10,3,0,9,6,8,0,2] [] [] t99782 = true := by
  decide +kernel
def t99781 : CertTree := (.dual 48 [(2,p 0xb96a48b5205a8e4c831478c41852082902),(1,p 0x5cb5245a9044731468a41842082102),(2,p 0x5cb5245a9044731468841842082102),(3,p 0x2e5a923c63142908),(1,p 0x16a5063182108)] [])
theorem t99781_ok : checkTreeNode 12 85 11 [1,4,7,0,3,0,9,6,8,0,2] [10] [] t99781 = true := by
  decide +kernel
def t99780 : CertTree := (.conflictDup 0 3 9 11)
theorem t99780_ok : checkTreeNode 12 85 11 [1,4,7,0,3,0,8,6,9,10,2] [] [] t99780 = true := by
  decide +kernel
def t99779 : CertTree := (.dual 4999 [(263,p 0x172d4916a40a51c78c41862083102),(1579,p 0xb5282108)] [])
theorem t99779_ok : checkTreeNode 12 85 11 [1,4,7,0,3,10,8,6,9,0,2] [] [] t99779 = true := by
  decide +kernel
def t99778 : CertTree := (.dual 48 [(2,p 0x172d4916a40b51c99062873103186),(3,p 0x5cb5245a904473143188),(3,p 0x172d491e318a),(1,p 0xb528318c)] [])
theorem t99778_ok : checkTreeNode 12 85 11 [1,4,7,10,3,0,8,6,9,0,2] [] [] t99778 = true := by
  decide +kernel
def t99777 : CertTree := (.dual 48 [(2,p 0xb96a48b5205a8e4c831478c41852082902),(1,p 0x5cb5245a9044731468a41842082102),(2,p 0x5cb5245a9044731468841842082102),(3,p 0x2e5a923c63142908),(1,p 0x16a5063182108)] [])
theorem t99777_ok : checkTreeNode 12 85 11 [1,4,7,0,3,0,8,6,9,0,2] [10] [] t99777 = true := by
  decide +kernel
def t99776 : CertTree := (.branch false t138458 [(2,t138459),(3,t138460),(5,t138461)])
theorem t99776_ok : checkTreeNode 12 85 11 [1,4,0,0,3,0,6,10,8,7,2] [] [] t99776 = true := by
  dsimp only [t99776, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t138458_ok,t138459_ok,t138460_ok,t138461_ok]
  decide +kernel
def t99775 : CertTree := (.branch false t138454 [(2,t138455),(3,t138456),(7,t138457)])
theorem t99775_ok : checkTreeNode 12 85 11 [1,4,0,0,3,10,6,0,8,7,2] [] [] t99775 = true := by
  dsimp only [t99775, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t138454_ok,t138455_ok,t138456_ok,t138457_ok]
  decide +kernel
def t99774 : CertTree := (.branch false t138450 [(2,t138451),(5,t138452),(7,t138453)])
theorem t99774_ok : checkTreeNode 12 85 11 [1,4,0,10,3,0,6,0,8,7,2] [] [] t99774 = true := by
  dsimp only [t99774, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t138450_ok,t138451_ok,t138452_ok,t138453_ok]
  decide +kernel
def t99773 : CertTree := (.conflictDup 0 3 8 10)
theorem t99773_ok : checkTreeNode 12 85 11 [1,4,10,0,3,0,6,0,8,7,2] [] [] t99773 = true := by
  decide +kernel
def t99772 : CertTree := (.dual 48 [(2,p 0x5cb41c990628f34518828c2),(1,p 0x5c941c88e628d2c418820c2),(2,p 0x5c841c88e628d24418820c2),(3,p 0x44841c78c628b1c318818c2),(1,p 0x1084063182108)] [])
theorem t99772_ok : checkTreeNode 12 85 11 [1,4,0,0,3,0,6,0,8,7,2] [10] [] t99772 = true := by
  decide +kernel
def t99771 : CertTree := (.branch false t138446 [(2,t138447),(3,t138448),(5,t138449)])
theorem t99771_ok : checkTreeNode 12 85 11 [1,4,0,0,3,0,6,8,10,7,2] [] [] t99771 = true := by
  dsimp only [t99771, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t138446_ok,t138447_ok,t138448_ok,t138449_ok]
  decide +kernel
def t99770 : CertTree := (.branch false t138442 [(2,t138443),(3,t138444),(8,t138445)])
theorem t99770_ok : checkTreeNode 12 85 11 [1,4,0,0,3,10,6,8,0,7,2] [] [] t99770 = true := by
  dsimp only [t99770, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t138442_ok,t138443_ok,t138444_ok,t138445_ok]
  decide +kernel
def t99769 : CertTree := (.branch false t138438 [(2,t138439),(5,t138440),(8,t138441)])
theorem t99769_ok : checkTreeNode 12 85 11 [1,4,0,10,3,0,6,8,0,7,2] [] [] t99769 = true := by
  dsimp only [t99769, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t138438_ok,t138439_ok,t138440_ok,t138441_ok]
  decide +kernel
def t99768 : CertTree := (.conflictDup 1 3 6 8)
theorem t99768_ok : checkTreeNode 12 85 11 [1,4,10,0,3,0,6,8,0,7,2] [] [] t99768 = true := by
  decide +kernel
def t99767 : CertTree := (.dual 48 [(2,p 0xb96940b49c990628f34518828c2),(1,p 0xb96940949c88e628d2c418820c2),(2,p 0x5cb4a088e628d24418820c2),(3,p 0xb4a478c628b1c318818c2),(1,p 0x63182108)] [])
theorem t99767_ok : checkTreeNode 12 85 11 [1,4,0,0,3,0,6,8,0,7,2] [10] [] t99767 = true := by
  decide +kernel
def t99766 : CertTree := (.conflictDup 4 7 8 10)
theorem t99766_ok : checkTreeNode 12 85 11 [1,4,0,0,3,8,6,0,10,7,2] [] [] t99766 = true := by
  decide +kernel
def t99765 : CertTree := (.advance 4 6 t138437)
theorem t99765_ok : checkTreeNode 12 85 11 [1,4,0,0,3,8,6,10,0,7,2] [] [] t99765 = true := by
  dsimp only [t99765, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t138437_ok]
  decide +kernel
def t99764 : CertTree := (.advance 4 6 t138436)
theorem t99764_ok : checkTreeNode 12 85 11 [1,4,0,10,3,8,6,0,0,7,2] [] [] t99764 = true := by
  dsimp only [t99764, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t138436_ok]
  decide +kernel
def t99763 : CertTree := (.conflictDup 1 3 5 7)
theorem t99763_ok : checkTreeNode 12 85 11 [1,4,10,0,3,8,6,0,0,7,2] [] [] t99763 = true := by
  decide +kernel
def t99762 : CertTree := (.dual 48 [(2,p 0xbae5a0e250610828f34518828c2),(1,p 0x5d7250710830d2c418820c2),(2,p 0x5d7210710830d24418820c2),(3,p 0x2e890838b1c318818c2),(1,p 0x84202108)] [])
theorem t99762_ok : checkTreeNode 12 85 11 [1,4,0,0,3,8,6,0,0,7,2] [10] [] t99762 = true := by
  decide +kernel
def t99761 : CertTree := (.advance 3 5 t138435)
theorem t99761_ok : checkTreeNode 12 85 11 [1,4,0,8,3,0,6,0,10,7,2] [] [] t99761 = true := by
  dsimp only [t99761, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t138435_ok]
  decide +kernel
def t99760 : CertTree := (.advance 3 5 t138434)
theorem t99760_ok : checkTreeNode 12 85 11 [1,4,0,8,3,0,6,10,0,7,2] [] [] t99760 = true := by
  dsimp only [t99760, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t138434_ok]
  decide +kernel
def t99759 : CertTree := (.advance 3 5 t138433)
theorem t99759_ok : checkTreeNode 12 85 11 [1,4,0,8,3,10,6,0,0,7,2] [] [] t99759 = true := by
  dsimp only [t99759, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t138433_ok]
  decide +kernel
def t99758 : CertTree := (.dual 4 [(1,p 0x5d321071e398a),(1,p 0x4210)] [])
theorem t99758_ok : checkTreeNode 12 85 11 [1,4,10,8,3,0,6,0,0,7,2] [] [] t99758 = true := by
  decide +kernel
def t99757 : CertTree := (.dual 48 [(2,p 0xbae5a0e4c8314398834518828c2),(1,p 0xbae4a0e44731431882c418820c2),(2,p 0xbae420e447314318824418820c2),(3,p 0x5d121071e318a1c318818c2),(1,p 0x8420318c)] [])
theorem t99757_ok : checkTreeNode 12 85 11 [1,4,0,8,3,0,6,0,0,7,2] [10] [] t99757 = true := by
  decide +kernel
def t99756 : CertTree := (.branch false t138429 [(3,t138430),(5,t138431),(7,t138432)])
theorem t99756_ok : checkTreeNode 12 85 11 [1,4,8,0,3,0,6,0,10,7,2] [] [] t99756 = true := by
  dsimp only [t99756, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t138429_ok,t138430_ok,t138431_ok,t138432_ok]
  decide +kernel
def t99755 : CertTree := (.branch false t138425 [(3,t138426),(5,t138427),(8,t138428)])
theorem t99755_ok : checkTreeNode 12 85 11 [1,4,8,0,3,0,6,10,0,7,2] [] [] t99755 = true := by
  dsimp only [t99755, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t138425_ok,t138426_ok,t138427_ok,t138428_ok]
  decide +kernel
def t99754 : CertTree := (.conflictDup 0 3 4 6)
theorem t99754_ok : checkTreeNode 12 85 11 [1,4,8,0,3,10,6,0,0,7,2] [] [] t99754 = true := by
  decide +kernel
def t99753 : CertTree := (.conflictDup 0 3 3 5)
theorem t99753_ok : checkTreeNode 12 85 11 [1,4,8,10,3,0,6,0,0,7,2] [] [] t99753 = true := by
  decide +kernel
def t99752 : CertTree := (.dual 48 [(2,p 0xbae5a0e4c831478c41852082902),(1,p 0xbae4a0e44731468a41842082102),(2,p 0xbae420e44731468841842082102),(3,p 0xba2420e3c63142908),(1,p 0x1084063182108)] [])
theorem t99752_ok : checkTreeNode 12 85 11 [1,4,8,0,3,0,6,0,0,7,2] [10] [] t99752 = true := by
  decide +kernel
def t99751 : CertTree := (.branch false t138421 [(2,t138422),(5,t138423),(7,t138424)])
theorem t99751_ok : checkTreeNode 12 85 11 [1,4,0,9,3,0,6,0,7,8,2] [] [] t99751 = true := by
  dsimp only [t99751, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t138421_ok,t138422_ok,t138423_ok,t138424_ok]
  decide +kernel
def t99750 : CertTree := (.branch false t138417 [(3,t138418),(5,t138419),(7,t138420)])
theorem t99750_ok : checkTreeNode 12 85 11 [1,4,9,0,3,0,6,0,7,8,2] [] [] t99750 = true := by
  dsimp only [t99750, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t138417_ok,t138418_ok,t138419_ok,t138420_ok]
  decide +kernel
def t99749 : CertTree := (.conflictDup 5 7 8 10)
theorem t99749_ok : checkTreeNode 12 85 11 [1,4,0,0,3,10,6,8,7,9,2] [] [] t99749 = true := by
  decide +kernel
def t99748 : CertTree := (.dual 9 [(1,p 0x4c831439882c518828c2)] [])
theorem t99748_ok : checkTreeNode 12 85 11 [1,4,0,10,3,0,6,8,7,9,2] [] [] t99748 = true := by
  decide +kernel
def t99747 : CertTree := (.conflictDup 0 3 7 9)
theorem t99747_ok : checkTreeNode 12 85 11 [1,4,10,0,3,0,6,8,7,9,2] [] [] t99747 = true := by
  decide +kernel
def t99746 : CertTree := (.dual 48 [(2,p 0x990628f34518828c2),(1,p 0x88e628d2c418820c2),(2,p 0x88e628d24418820c2),(3,p 0x78c628b1c318818c2),(1,p 0x63182108)] [])
theorem t99746_ok : checkTreeNode 12 85 11 [1,4,0,0,3,0,6,8,7,9,2] [10] [] t99746 = true := by
  decide +kernel
def t99745 : CertTree := (.conflictDup 3 5 9 11)
theorem t99745_ok : checkTreeNode 12 85 11 [1,4,0,9,3,8,6,0,7,10,2] [] [] t99745 = true := by
  decide +kernel
def t99744 : CertTree := (.conflictDup 4 7 7 9)
theorem t99744_ok : checkTreeNode 12 85 11 [1,4,0,9,3,8,6,10,7,0,2] [] [] t99744 = true := by
  decide +kernel
def t99743 : CertTree := (.conflictDup 1 3 5 7)
theorem t99743_ok : checkTreeNode 12 85 11 [1,4,10,9,3,8,6,0,7,0,2] [] [] t99743 = true := by
  decide +kernel
def t99742 : CertTree := (.dual 48 [(2,p 0x5cb524b968389418420a34518828c2),(1,p 0x2e5a925c941c420c2c418820c2),(2,p 0x2e5a925c841c420c24418820c2),(3,p 0x172d4922420e1c318818c2),(1,p 0xb5284210)] [])
theorem t99742_ok : checkTreeNode 12 85 11 [1,4,0,9,3,8,6,0,7,0,2] [10] [] t99742 = true := by
  decide +kernel
def t99741 : CertTree := (.conflictDup 4 6 9 11)
theorem t99741_ok : checkTreeNode 12 85 11 [1,4,0,8,3,9,6,0,7,10,2] [] [] t99741 = true := by
  decide +kernel
def t99740 : CertTree := (.dual 48 [(2,p 0xb96a48b5205a8e34518828c2),(1,p 0x5cb5245a902c418820c2),(2,p 0x5cb5245a9024418820c2),(3,p 0x2e5a921c318818c2),(1,p 0x5a94)] [])
theorem t99740_ok : checkTreeNode 12 85 11 [1,4,0,8,3,9,6,10,7,0,2] [] [] t99740 = true := by
  decide +kernel
def t99739 : CertTree := (.conflictDup 0 3 5 7)
theorem t99739_ok : checkTreeNode 12 85 11 [1,4,10,8,3,9,6,0,7,0,2] [] [] t99739 = true := by
  decide +kernel
def t99738 : CertTree := (.dual 48 [(2,p 0x5cb524b968389418420a34518828c2),(1,p 0x2e5a925c941c420c2c418820c2),(2,p 0x2e5a925c841c420c24418820c2),(3,p 0x172d4922420e1c318818c2),(1,p 0xb5284210)] [])
theorem t99738_ok : checkTreeNode 12 85 11 [1,4,0,8,3,9,6,0,7,0,2] [10] [] t99738 = true := by
  decide +kernel
def t99737 : CertTree := (.conflictDup 6 8 8 10)
theorem t99737_ok : checkTreeNode 12 85 11 [1,4,8,0,3,0,6,10,7,9,2] [] [] t99737 = true := by
  decide +kernel
def t99736 : CertTree := (.conflictDup 5 7 8 10)
theorem t99736_ok : checkTreeNode 12 85 11 [1,4,8,0,3,10,6,0,7,9,2] [] [] t99736 = true := by
  decide +kernel
def t99735 : CertTree := (.conflictDup 2 4 8 11)
theorem t99735_ok : checkTreeNode 12 85 11 [1,4,8,10,3,0,6,0,7,9,2] [] [] t99735 = true := by
  decide +kernel
def t99734 : CertTree := (.dual 48 [(2,p 0x2e5a0e4c831478c41852082902),(1,p 0x2e4a0e44731468a41842082102),(2,p 0x2e420e44731468841842082102),(3,p 0x22420e3c63142908),(1,p 0x1084063182108)] [])
theorem t99734_ok : checkTreeNode 12 85 11 [1,4,8,0,3,0,6,0,7,9,2] [10] [] t99734 = true := by
  decide +kernel
def t99733 : CertTree := (.conflictDup 1 3 9 11)
theorem t99733_ok : checkTreeNode 12 85 11 [1,4,8,0,3,0,6,9,7,10,2] [] [] t99733 = true := by
  decide +kernel
def t99732 : CertTree := (.conflictDup 5 7 7 9)
theorem t99732_ok : checkTreeNode 12 85 11 [1,4,8,0,3,10,6,9,7,0,2] [] [] t99732 = true := by
  decide +kernel
def t99731 : CertTree := (.conflictDup 1 4 6 9)
theorem t99731_ok : checkTreeNode 12 85 11 [1,4,8,10,3,0,6,9,7,0,2] [] [] t99731 = true := by
  decide +kernel
def t99730 : CertTree := (.dual 48 [(2,p 0xb96a48b5205a8e4c831478c41852082902),(1,p 0x5cb5245a9044731468a41842082102),(2,p 0x5cb5245a9044731468841842082102),(3,p 0x2e5a923c63142908),(1,p 0x16a5063182108)] [])
theorem t99730_ok : checkTreeNode 12 85 11 [1,4,8,0,3,0,6,9,7,0,2] [10] [] t99730 = true := by
  decide +kernel
def t99729 : CertTree := (.branch false t138413 [(2,t138414),(3,t138415),(5,t138416)])
theorem t99729_ok : checkTreeNode 12 85 11 [1,4,0,0,3,0,6,7,9,8,2] [] [] t99729 = true := by
  dsimp only [t99729, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t138413_ok,t138414_ok,t138415_ok,t138416_ok]
  decide +kernel
def t99728 : CertTree := (.branch false t138409 [(2,t138410),(3,t138411),(8,t138412)])
theorem t99728_ok : checkTreeNode 12 85 11 [1,4,0,0,3,9,6,7,0,8,2] [] [] t99728 = true := by
  dsimp only [t99728, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t138409_ok,t138410_ok,t138411_ok,t138412_ok]
  decide +kernel
def t99727 : CertTree := (.branch false t138405 [(2,t138406),(5,t138407),(8,t138408)])
theorem t99727_ok : checkTreeNode 12 85 11 [1,4,0,9,3,0,6,7,0,8,2] [] [] t99727 = true := by
  dsimp only [t99727, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t138405_ok,t138406_ok,t138407_ok,t138408_ok]
  decide +kernel
def t99726 : CertTree := (.conflictDup 4 7 8 11)
theorem t99726_ok : checkTreeNode 12 85 11 [1,4,0,0,3,10,6,7,8,9,2] [] [] t99726 = true := by
  decide +kernel
def t99725 : CertTree := (.conflictDup 3 5 6 8)
theorem t99725_ok : checkTreeNode 12 85 11 [1,4,0,10,3,0,6,7,8,9,2] [] [] t99725 = true := by
  decide +kernel
def t99724 : CertTree := (.conflictDup 0 3 7 9)
theorem t99724_ok : checkTreeNode 12 85 11 [1,4,10,0,3,0,6,7,8,9,2] [] [] t99724 = true := by
  decide +kernel
def t99723 : CertTree := (.dual 48 [(2,p 0x990628f34518828c2),(1,p 0x88e628d2c418820c2),(2,p 0x88e628d24418820c2),(3,p 0x78c628b1c318818c2),(1,p 0x63182108)] [])
theorem t99723_ok : checkTreeNode 12 85 11 [1,4,0,0,3,0,6,7,8,9,2] [10] [] t99723 = true := by
  decide +kernel
def t61846 : CertTree := (.dual 4 [(1,p 0x44d18c5162106),(1,p 0x113463142108)] [])
theorem t61846_ok : checkTreeNode 12 85 10 [1,4,7,0,3,0,0,6,9,8,2] [] [] t61846 = true := by
  decide +kernel
def t61845 : CertTree := (.advance 9 11 t99785)
theorem t61845_ok : checkTreeNode 12 85 10 [1,4,7,0,3,0,9,6,0,8,2] [] [] t61845 = true := by
  dsimp only [t61845, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t99785_ok]
  decide +kernel
def t61844 : CertTree := (.conflictDup 0 3 4 6)
theorem t61844_ok : checkTreeNode 12 85 10 [1,4,7,0,3,9,0,6,0,8,2] [] [] t61844 = true := by
  decide +kernel
def t61843 : CertTree := (.conflictDup 0 3 3 5)
theorem t61843_ok : checkTreeNode 12 85 10 [1,4,7,9,3,0,0,6,0,8,2] [] [] t61843 = true := by
  decide +kernel
def t61842 : CertTree := (.dual 48 [(2,p 0xb9694174c831478c41852082902),(1,p 0xb96941344731468a41842082102),(2,p 0xb96941144731468841842082102),(3,p 0x1694913c63142908),(1,p 0x3c63182108)] [])
theorem t61842_ok : checkTreeNode 12 85 10 [1,4,7,0,3,0,0,6,0,8,2] [9] [] t61842 = true := by
  decide +kernel
def t61841 : CertTree := (.conflictDup 1 3 9 11)
theorem t61841_ok : checkTreeNode 12 85 10 [1,4,7,0,3,0,0,6,8,9,2] [] [] t61841 = true := by
  decide +kernel
def t61840 : CertTree := (.branch false t99781 [(3,t99782),(5,t99783),(9,t99784)])
theorem t61840_ok : checkTreeNode 12 85 10 [1,4,7,0,3,0,9,6,8,0,2] [] [] t61840 = true := by
  dsimp only [t61840, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t99781_ok,t99782_ok,t99783_ok,t99784_ok]
  decide +kernel
def t61839 : CertTree := (.conflictDup 0 3 4 6)
theorem t61839_ok : checkTreeNode 12 85 10 [1,4,7,0,3,9,0,6,8,0,2] [] [] t61839 = true := by
  decide +kernel
def t61838 : CertTree := (.conflictDup 0 3 3 5)
theorem t61838_ok : checkTreeNode 12 85 10 [1,4,7,9,3,0,0,6,8,0,2] [] [] t61838 = true := by
  decide +kernel
def t61837 : CertTree := (.dual 48 [(2,p 0x172d4916a4174c831478c41852082902),(1,p 0x172d4916a41344731468a41842082102),(2,p 0x172d4916a41144731468841842082102),(3,p 0xb96a4913c63142908),(1,p 0x5a943c63182108)] [])
theorem t61837_ok : checkTreeNode 12 85 10 [1,4,7,0,3,0,0,6,8,0,2] [9] [] t61837 = true := by
  decide +kernel
def t61836 : CertTree := (.conflictDup 1 3 9 11)
theorem t61836_ok : checkTreeNode 12 85 10 [1,4,7,0,3,0,8,6,0,9,2] [] [] t61836 = true := by
  decide +kernel
def t61835 : CertTree := (.branch false t99777 [(3,t99778),(5,t99779),(9,t99780)])
theorem t61835_ok : checkTreeNode 12 85 10 [1,4,7,0,3,0,8,6,9,0,2] [] [] t61835 = true := by
  dsimp only [t61835, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t99777_ok,t99778_ok,t99779_ok,t99780_ok]
  decide +kernel
def t61834 : CertTree := (.conflictDup 0 3 4 6)
theorem t61834_ok : checkTreeNode 12 85 10 [1,4,7,0,3,9,8,6,0,0,2] [] [] t61834 = true := by
  decide +kernel
def t61833 : CertTree := (.conflictDup 0 3 3 5)
theorem t61833_ok : checkTreeNode 12 85 10 [1,4,7,9,3,0,8,6,0,0,2] [] [] t61833 = true := by
  decide +kernel
def t61832 : CertTree := (.dual 48 [(2,p 0x175cb4a05a4e4c831478c41852082902),(1,p 0x175cb4a04a4e44731468a41842082102),(2,p 0xbae5a5044731468841842082102),(3,p 0x2e5a523c63142908),(1,p 0x16a5063182108)] [])
theorem t61832_ok : checkTreeNode 12 85 10 [1,4,7,0,3,0,8,6,0,0,2] [9] [] t61832 = true := by
  decide +kernel
def t61831 : CertTree := (.branch false t99772 [(2,t99773),(3,t99774),(5,t99775),(7,t99776)])
theorem t61831_ok : checkTreeNode 12 85 10 [1,4,0,0,3,0,6,0,8,7,2] [] [] t61831 = true := by
  dsimp only [t61831, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t99772_ok,t99773_ok,t99774_ok,t99775_ok,t99776_ok]
  decide +kernel
def t61830 : CertTree := (.branch false t99767 [(2,t99768),(3,t99769),(5,t99770),(8,t99771)])
theorem t61830_ok : checkTreeNode 12 85 10 [1,4,0,0,3,0,6,8,0,7,2] [] [] t61830 = true := by
  dsimp only [t61830, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t99767_ok,t99768_ok,t99769_ok,t99770_ok,t99771_ok]
  decide +kernel
def t61829 : CertTree := (.branch false t99762 [(2,t99763),(3,t99764),(7,t99765),(8,t99766)])
theorem t61829_ok : checkTreeNode 12 85 10 [1,4,0,0,3,8,6,0,0,7,2] [] [] t61829 = true := by
  dsimp only [t61829, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t99762_ok,t99763_ok,t99764_ok,t99765_ok,t99766_ok]
  decide +kernel
def t61828 : CertTree := (.branch false t99757 [(2,t99758),(5,t99759),(7,t99760),(8,t99761)])
theorem t61828_ok : checkTreeNode 12 85 10 [1,4,0,8,3,0,6,0,0,7,2] [] [] t61828 = true := by
  dsimp only [t61828, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t99757_ok,t99758_ok,t99759_ok,t99760_ok,t99761_ok]
  decide +kernel
def t61827 : CertTree := (.branch false t99752 [(3,t99753),(5,t99754),(7,t99755),(8,t99756)])
theorem t61827_ok : checkTreeNode 12 85 10 [1,4,8,0,3,0,6,0,0,7,2] [] [] t61827 = true := by
  dsimp only [t61827, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t99752_ok,t99753_ok,t99754_ok,t99755_ok,t99756_ok]
  decide +kernel
def t61826 : CertTree := (.conflictDup 6 8 8 10)
theorem t61826_ok : checkTreeNode 12 85 10 [1,4,0,0,3,0,6,9,7,8,2] [] [] t61826 = true := by
  decide +kernel
def t61825 : CertTree := (.conflictDup 5 7 8 10)
theorem t61825_ok : checkTreeNode 12 85 10 [1,4,0,0,3,9,6,0,7,8,2] [] [] t61825 = true := by
  decide +kernel
def t61824 : CertTree := (.advance 9 11 t99751)
theorem t61824_ok : checkTreeNode 12 85 10 [1,4,0,9,3,0,6,0,7,8,2] [] [] t61824 = true := by
  dsimp only [t61824, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t99751_ok]
  decide +kernel
def t61823 : CertTree := (.advance 9 11 t99750)
theorem t61823_ok : checkTreeNode 12 85 10 [1,4,9,0,3,0,6,0,7,8,2] [] [] t61823 = true := by
  dsimp only [t61823, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t99750_ok]
  decide +kernel
def t61822 : CertTree := (.dual 48 [(2,p 0x5cb41c990628f34518828c2),(1,p 0x5c941c88e628d2c418820c2),(2,p 0x5c841c88e628d24418820c2),(3,p 0x44841c78c628b1c318818c2),(1,p 0x1084063182108)] [])
theorem t61822_ok : checkTreeNode 12 85 10 [1,4,0,0,3,0,6,0,7,8,2] [9] [] t61822 = true := by
  decide +kernel
def t61821 : CertTree := (.branch false t99746 [(2,t99747),(3,t99748),(5,t99749)])
theorem t61821_ok : checkTreeNode 12 85 10 [1,4,0,0,3,0,6,8,7,9,2] [] [] t61821 = true := by
  dsimp only [t61821, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t99746_ok,t99747_ok,t99748_ok,t99749_ok]
  decide +kernel
def t61820 : CertTree := (.conflictDup 5 7 7 9)
theorem t61820_ok : checkTreeNode 12 85 10 [1,4,0,0,3,9,6,8,7,0,2] [] [] t61820 = true := by
  decide +kernel
def t61819 : CertTree := (.dual 9 [(1,p 0xb96a48b5205a8e4c831439882c518828c2),(1,p 0x5294)] [])
theorem t61819_ok : checkTreeNode 12 85 10 [1,4,0,9,3,0,6,8,7,0,2] [] [] t61819 = true := by
  decide +kernel
def t61818 : CertTree := (.conflictDup 0 3 6 8)
theorem t61818_ok : checkTreeNode 12 85 10 [1,4,9,0,3,0,6,8,7,0,2] [] [] t61818 = true := by
  decide +kernel
def t61817 : CertTree := (.dual 48 [(2,p 0x172d4916a40b51c990628f34518828c2),(1,p 0xb96a48b52088e628d2c418820c2),(2,p 0xb96a48b52088e628d24418820c2),(3,p 0x5cb52478c628b1c318818c2),(1,p 0x16a5063182108)] [])
theorem t61817_ok : checkTreeNode 12 85 10 [1,4,0,0,3,0,6,8,7,0,2] [9] [] t61817 = true := by
  decide +kernel
def t61816 : CertTree := (.conflictDup 4 6 9 11)
theorem t61816_ok : checkTreeNode 12 85 10 [1,4,0,0,3,8,6,0,7,9,2] [] [] t61816 = true := by
  decide +kernel
def t61815 : CertTree := (.dual 10006 [(556,p 0x5cb5245a902d4716a31134618830c2),(1111,p 0xb96a48b1c318818c2)] [])
theorem t61815_ok : checkTreeNode 12 85 10 [1,4,0,0,3,8,6,9,7,0,2] [] [] t61815 = true := by
  decide +kernel
def t61814 : CertTree := (.branch false t99742 [(2,t99743),(7,t99744),(9,t99745)])
theorem t61814_ok : checkTreeNode 12 85 10 [1,4,0,9,3,8,6,0,7,0,2] [] [] t61814 = true := by
  dsimp only [t61814, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t99742_ok,t99743_ok,t99744_ok,t99745_ok]
  decide +kernel
def t61813 : CertTree := (.conflictDup 0 3 5 7)
theorem t61813_ok : checkTreeNode 12 85 10 [1,4,9,0,3,8,6,0,7,0,2] [] [] t61813 = true := by
  decide +kernel
def t61812 : CertTree := (.dual 48 [(2,p 0x172d492e5a0e250610828f34518828c2),(1,p 0xb96a497250710830d2c418820c2),(2,p 0xb96a497210710830d24418820c2),(3,p 0x5cb524890838b1c318818c2),(1,p 0x16a5084202108)] [])
theorem t61812_ok : checkTreeNode 12 85 10 [1,4,0,0,3,8,6,0,7,0,2] [9] [] t61812 = true := by
  decide +kernel
def t61811 : CertTree := (.conflictDup 3 5 9 11)
theorem t61811_ok : checkTreeNode 12 85 10 [1,4,0,8,3,0,6,0,7,9,2] [] [] t61811 = true := by
  decide +kernel
def t61810 : CertTree := (.dual 9 [(1,p 0xb96a48b5205a8e4c831439882c518828c2),(1,p 0x5294)] [])
theorem t61810_ok : checkTreeNode 12 85 10 [1,4,0,8,3,0,6,9,7,0,2] [] [] t61810 = true := by
  decide +kernel
def t61809 : CertTree := (.branch false t99738 [(2,t99739),(7,t99740),(9,t99741)])
theorem t61809_ok : checkTreeNode 12 85 10 [1,4,0,8,3,9,6,0,7,0,2] [] [] t61809 = true := by
  dsimp only [t61809, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t99738_ok,t99739_ok,t99740_ok,t99741_ok]
  decide +kernel
def t61808 : CertTree := (.dual 48 [(2,p 0x2e5a925cb41c99062873103186),(1,p 0x172d492e4a0e4473143188),(2,p 0x172d492e420e4473143188),(3,p 0xb96a49121071e318a),(1,p 0x16a508420318c)] [])
theorem t61808_ok : checkTreeNode 12 85 10 [1,4,9,8,3,0,6,0,7,0,2] [] [] t61808 = true := by
  decide +kernel
def t61807 : CertTree := (.dual 48 [(2,p 0x172d492e5a0e4c8314398834518828c2),(1,p 0x172d492e4a0e44731431882c418820c2),(2,p 0x172d492e420e447314318824418820c2),(3,p 0xb96a49121071e318a1c318818c2),(1,p 0x16a508420318c)] [])
theorem t61807_ok : checkTreeNode 12 85 10 [1,4,0,8,3,0,6,0,7,0,2] [9] [] t61807 = true := by
  decide +kernel
def t61806 : CertTree := (.branch false t99734 [(3,t99735),(5,t99736),(7,t99737)])
theorem t61806_ok : checkTreeNode 12 85 10 [1,4,8,0,3,0,6,0,7,9,2] [] [] t61806 = true := by
  dsimp only [t61806, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t99734_ok,t99735_ok,t99736_ok,t99737_ok]
  decide +kernel
def t61805 : CertTree := (.branch false t99730 [(3,t99731),(5,t99732),(9,t99733)])
theorem t61805_ok : checkTreeNode 12 85 10 [1,4,8,0,3,0,6,9,7,0,2] [] [] t61805 = true := by
  dsimp only [t61805, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t99730_ok,t99731_ok,t99732_ok,t99733_ok]
  decide +kernel
def t61804 : CertTree := (.conflictDup 1 3 4 6)
theorem t61804_ok : checkTreeNode 12 85 10 [1,4,8,0,3,9,6,0,7,0,2] [] [] t61804 = true := by
  decide +kernel
def t61803 : CertTree := (.conflictDup 1 3 3 5)
theorem t61803_ok : checkTreeNode 12 85 10 [1,4,8,9,3,0,6,0,7,0,2] [] [] t61803 = true := by
  decide +kernel
def t61802 : CertTree := (.dual 48 [(2,p 0x172d492e5a0e4c831478c41852082902),(1,p 0x172d492e4a0e44731468a41842082102),(2,p 0x172d492e420e44731468841842082102),(3,p 0x172d4922420e3c63142908),(1,p 0x2d4a1084063182108)] [])
theorem t61802_ok : checkTreeNode 12 85 10 [1,4,8,0,3,0,6,0,7,0,2] [9] [] t61802 = true := by
  decide +kernel
def t61801 : CertTree := (.advance 9 11 t99729)
theorem t61801_ok : checkTreeNode 12 85 10 [1,4,0,0,3,0,6,7,9,8,2] [] [] t61801 = true := by
  dsimp only [t61801, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t99729_ok]
  decide +kernel
def t61800 : CertTree := (.advance 9 11 t99728)
theorem t61800_ok : checkTreeNode 12 85 10 [1,4,0,0,3,9,6,7,0,8,2] [] [] t61800 = true := by
  dsimp only [t61800, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t99728_ok]
  decide +kernel
def t61799 : CertTree := (.advance 9 11 t99727)
theorem t61799_ok : checkTreeNode 12 85 10 [1,4,0,9,3,0,6,7,0,8,2] [] [] t61799 = true := by
  dsimp only [t61799, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t99727_ok]
  decide +kernel
def t61798 : CertTree := (.conflictDup 1 3 6 8)
theorem t61798_ok : checkTreeNode 12 85 10 [1,4,9,0,3,0,6,7,0,8,2] [] [] t61798 = true := by
  decide +kernel
def t61797 : CertTree := (.dual 48 [(2,p 0xb96940b49c990628f34518828c2),(1,p 0xb96940949c88e628d2c418820c2),(2,p 0x5cb4a088e628d24418820c2),(3,p 0xb4a478c628b1c318818c2),(1,p 0x63182108)] [])
theorem t61797_ok : checkTreeNode 12 85 10 [1,4,0,0,3,0,6,7,0,8,2] [9] [] t61797 = true := by
  decide +kernel
def t61796 : CertTree := (.branch false t99723 [(2,t99724),(3,t99725),(5,t99726)])
theorem t61796_ok : checkTreeNode 12 85 10 [1,4,0,0,3,0,6,7,8,9,2] [] [] t61796 = true := by
  dsimp only [t61796, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t99723_ok,t99724_ok,t99725_ok,t99726_ok]
  decide +kernel
def t61795 : CertTree := (.conflictDup 5 7 7 9)
theorem t61795_ok : checkTreeNode 12 85 10 [1,4,0,0,3,9,6,7,8,0,2] [] [] t61795 = true := by
  decide +kernel
def t61794 : CertTree := (.dual 9 [(1,p 0xb96a48b5205a8e4c831439882c518828c2),(1,p 0x5294)] [])
theorem t61794_ok : checkTreeNode 12 85 10 [1,4,0,9,3,0,6,7,8,0,2] [] [] t61794 = true := by
  decide +kernel
def t61793 : CertTree := (.conflictDup 1 3 6 8)
theorem t61793_ok : checkTreeNode 12 85 10 [1,4,9,0,3,0,6,7,8,0,2] [] [] t61793 = true := by
  decide +kernel
def t61792 : CertTree := (.dual 48 [(2,p 0x172d4916a40b51c990628f34518828c2),(1,p 0xb96a48b52088e628d2c418820c2),(2,p 0xb96a48b52088e628d24418820c2),(3,p 0x5cb52478c628b1c318818c2),(1,p 0x16a5063182108)] [])
theorem t61792_ok : checkTreeNode 12 85 10 [1,4,0,0,3,0,6,7,8,0,2] [9] [] t61792 = true := by
  decide +kernel
def t61791 : CertTree := (.conflictDup 4 6 9 11)
theorem t61791_ok : checkTreeNode 12 85 10 [1,4,0,0,3,8,6,7,0,9,2] [] [] t61791 = true := by
  decide +kernel
def t61790 : CertTree := (.dual 48 [(2,p 0x2e5a922d4816a38f34518828c2),(1,p 0x172d4916a40d2c418820c2),(2,p 0x172d4916a40d24418820c2),(3,p 0xb96a48b1c318818c2),(1,p 0xb5282108)] [])
theorem t61790_ok : checkTreeNode 12 85 10 [1,4,0,0,3,8,6,7,9,0,2] [] [] t61790 = true := by
  decide +kernel
def t61789 : CertTree := (.dual 10001 [(667,p 0x2eb96940b49c4a4c34518828c2),(333,p 0x175cb4a04a4e34518828c2),(1000,p 0x2a4a52)] [])
theorem t61789_ok : checkTreeNode 12 85 10 [1,4,0,9,3,8,6,7,0,0,2] [] [] t61789 = true := by
  decide +kernel
def t61788 : CertTree := (.conflictDup 1 3 6 8)
theorem t61788_ok : checkTreeNode 12 85 10 [1,4,9,0,3,8,6,7,0,0,2] [] [] t61788 = true := by
  decide +kernel
def t61787 : CertTree := (.dual 48 [(2,p 0xbae5a502d2712930f34518828c2),(1,p 0x5d72d2812938d2c418820c2),(2,p 0x2eb96940d24418820c2),(3,p 0xb96948b1c318818c2),(1,p 0xb5282108)] [])
theorem t61787_ok : checkTreeNode 12 85 10 [1,4,0,0,3,8,6,7,0,0,2] [9] [] t61787 = true := by
  decide +kernel
def t61786 : CertTree := (.dual 3 [(1,p 0x990838d1c318818c2)] [])
theorem t61786_ok : checkTreeNode 12 85 10 [1,4,0,0,3,7,6,0,8,9,2] [] [] t61786 = true := by
  decide +kernel
def t61785 : CertTree := (.dual 10006 [(556,p 0x5cb5245a902d4716a31134618830c2),(1111,p 0xb96a48b1c318818c2)] [])
theorem t61785_ok : checkTreeNode 12 85 10 [1,4,0,0,3,7,6,9,8,0,2] [] [] t61785 = true := by
  decide +kernel
def t61784 : CertTree := (.dual 10000 [(577,p 0xb96a4972d071683094144a083c718838c2),(192,p 0x2e5a924c841c420c2c418820c2),(1731,p 0x5a94)] [])
theorem t61784_ok : checkTreeNode 12 85 10 [1,4,0,9,3,7,6,0,8,0,2] [] [] t61784 = true := by
  decide +kernel
def t61783 : CertTree := (.conflictDup 1 3 5 7)
theorem t61783_ok : checkTreeNode 12 85 10 [1,4,9,0,3,7,6,0,8,0,2] [] [] t61783 = true := by
  decide +kernel
def t61782 : CertTree := (.dual 48 [(2,p 0x172d492e5a0e250610828f34518828c2),(1,p 0xb96a497250710830d2c418820c2),(2,p 0xb96a497210710830d24418820c2),(3,p 0x5cb524890838b1c318818c2),(1,p 0x16a5084202108)] [])
theorem t61782_ok : checkTreeNode 12 85 10 [1,4,0,0,3,7,6,0,8,0,2] [9] [] t61782 = true := by
  decide +kernel
def t32873 : CertTree := (.branch false t61842 [(3,t61843),(5,t61844),(6,t61845),(8,t61846)])
theorem t32873_ok : checkTreeNode 12 85 9 [1,4,7,0,3,0,0,6,0,8,2] [] [] t32873 = true := by
  dsimp only [t32873, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t61842_ok,t61843_ok,t61844_ok,t61845_ok,t61846_ok]
  decide +kernel
def t32872 : CertTree := (.branch false t61837 [(3,t61838),(5,t61839),(6,t61840),(9,t61841)])
theorem t32872_ok : checkTreeNode 12 85 9 [1,4,7,0,3,0,0,6,8,0,2] [] [] t32872 = true := by
  dsimp only [t32872, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t61837_ok,t61838_ok,t61839_ok,t61840_ok,t61841_ok]
  decide +kernel
def t32871 : CertTree := (.branch false t61832 [(3,t61833),(5,t61834),(8,t61835),(9,t61836)])
theorem t32871_ok : checkTreeNode 12 85 9 [1,4,7,0,3,0,8,6,0,0,2] [] [] t32871 = true := by
  dsimp only [t32871, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t61832_ok,t61833_ok,t61834_ok,t61835_ok,t61836_ok]
  decide +kernel
def t32870 : CertTree := (.conflictDup 1 3 4 6)
theorem t32870_ok : checkTreeNode 12 85 9 [1,4,7,0,3,8,0,6,0,0,2] [] [] t32870 = true := by
  decide +kernel
def t32869 : CertTree := (.conflictDup 1 3 3 5)
theorem t32869_ok : checkTreeNode 12 85 9 [1,4,7,8,3,0,0,6,0,0,2] [] [] t32869 = true := by
  decide +kernel
def t32868 : CertTree := (.dual 48 [(2,p 0x2eb9694174c831478c41852082902),(1,p 0x2eb96941344731468a41842082102),(2,p 0x2eb96941144731468841842082102),(3,p 0xb9694913c63142908),(1,p 0x5a943c63182108)] [])
theorem t32868_ok : checkTreeNode 12 85 9 [1,4,7,0,3,0,0,6,0,0,2] [8] [] t32868 = true := by
  decide +kernel
def t32867 : CertTree := (.advance 9 11 t61831)
theorem t32867_ok : checkTreeNode 12 85 9 [1,4,0,0,3,0,6,0,8,7,2] [] [] t32867 = true := by
  dsimp only [t32867, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t61831_ok]
  decide +kernel
def t32866 : CertTree := (.advance 9 11 t61830)
theorem t32866_ok : checkTreeNode 12 85 9 [1,4,0,0,3,0,6,8,0,7,2] [] [] t32866 = true := by
  dsimp only [t32866, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t61830_ok]
  decide +kernel
def t32865 : CertTree := (.advance 9 11 t61829)
theorem t32865_ok : checkTreeNode 12 85 9 [1,4,0,0,3,8,6,0,0,7,2] [] [] t32865 = true := by
  dsimp only [t32865, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t61829_ok]
  decide +kernel
def t32864 : CertTree := (.advance 9 11 t61828)
theorem t32864_ok : checkTreeNode 12 85 9 [1,4,0,8,3,0,6,0,0,7,2] [] [] t32864 = true := by
  dsimp only [t32864, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t61828_ok]
  decide +kernel
def t32863 : CertTree := (.advance 9 11 t61827)
theorem t32863_ok : checkTreeNode 12 85 9 [1,4,8,0,3,0,6,0,0,7,2] [] [] t32863 = true := by
  dsimp only [t32863, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t61827_ok]
  decide +kernel
def t32862 : CertTree := (.dual 48 [(2,p 0x175cb41c990628f34518828c2),(1,p 0x175c941c88e628d2c418820c2),(2,p 0x175c841c88e628d24418820c2),(3,p 0x1744841c78c628b1c318818c2),(1,p 0x1084063182108)] [])
theorem t32862_ok : checkTreeNode 12 85 9 [1,4,0,0,3,0,6,0,0,7,2] [8] [] t32862 = true := by
  decide +kernel
def t32861 : CertTree := (.branch false t61822 [(2,t61823),(3,t61824),(5,t61825),(7,t61826)])
theorem t32861_ok : checkTreeNode 12 85 9 [1,4,0,0,3,0,6,0,7,8,2] [] [] t32861 = true := by
  dsimp only [t32861, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t61822_ok,t61823_ok,t61824_ok,t61825_ok,t61826_ok]
  decide +kernel
def t32860 : CertTree := (.branch false t61817 [(2,t61818),(3,t61819),(5,t61820),(9,t61821)])
theorem t32860_ok : checkTreeNode 12 85 9 [1,4,0,0,3,0,6,8,7,0,2] [] [] t32860 = true := by
  dsimp only [t32860, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t61817_ok,t61818_ok,t61819_ok,t61820_ok,t61821_ok]
  decide +kernel
def t32859 : CertTree := (.branch false t61812 [(2,t61813),(3,t61814),(7,t61815),(9,t61816)])
theorem t32859_ok : checkTreeNode 12 85 9 [1,4,0,0,3,8,6,0,7,0,2] [] [] t32859 = true := by
  dsimp only [t32859, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t61812_ok,t61813_ok,t61814_ok,t61815_ok,t61816_ok]
  decide +kernel
def t32858 : CertTree := (.branch false t61807 [(2,t61808),(5,t61809),(7,t61810),(9,t61811)])
theorem t32858_ok : checkTreeNode 12 85 9 [1,4,0,8,3,0,6,0,7,0,2] [] [] t32858 = true := by
  dsimp only [t32858, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t61807_ok,t61808_ok,t61809_ok,t61810_ok,t61811_ok]
  decide +kernel
def t32857 : CertTree := (.branch false t61802 [(3,t61803),(5,t61804),(7,t61805),(9,t61806)])
theorem t32857_ok : checkTreeNode 12 85 9 [1,4,8,0,3,0,6,0,7,0,2] [] [] t32857 = true := by
  dsimp only [t32857, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t61802_ok,t61803_ok,t61804_ok,t61805_ok,t61806_ok]
  decide +kernel
def t32856 : CertTree := (.dual 48 [(2,p 0x2e5a925cb41c990628f34518828c2),(1,p 0x2e5a925c941c88e628d2c418820c2),(2,p 0x2e5a925c841c88e628d24418820c2),(3,p 0x2e5a9244841c78c628b1c318818c2),(1,p 0x2d4a1084063182108)] [])
theorem t32856_ok : checkTreeNode 12 85 9 [1,4,0,0,3,0,6,0,7,0,2] [8] [] t32856 = true := by
  decide +kernel
def t32855 : CertTree := (.branch false t61797 [(2,t61798),(3,t61799),(5,t61800),(8,t61801)])
theorem t32855_ok : checkTreeNode 12 85 9 [1,4,0,0,3,0,6,7,0,8,2] [] [] t32855 = true := by
  dsimp only [t32855, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t61797_ok,t61798_ok,t61799_ok,t61800_ok,t61801_ok]
  decide +kernel
def t32854 : CertTree := (.branch false t61792 [(2,t61793),(3,t61794),(5,t61795),(9,t61796)])
theorem t32854_ok : checkTreeNode 12 85 9 [1,4,0,0,3,0,6,7,8,0,2] [] [] t32854 = true := by
  dsimp only [t32854, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t61792_ok,t61793_ok,t61794_ok,t61795_ok,t61796_ok]
  decide +kernel
def t32853 : CertTree := (.branch false t61787 [(2,t61788),(3,t61789),(8,t61790),(9,t61791)])
theorem t32853_ok : checkTreeNode 12 85 9 [1,4,0,0,3,8,6,7,0,0,2] [] [] t32853 = true := by
  dsimp only [t32853, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t61787_ok,t61788_ok,t61789_ok,t61790_ok,t61791_ok]
  decide +kernel
def t32852 : CertTree := (.dual 9 [(1,p 0x175cb4a05a4e44831441882c518828c2)] [])
theorem t32852_ok : checkTreeNode 12 85 9 [1,4,0,8,3,0,6,7,0,0,2] [] [] t32852 = true := by
  decide +kernel
def t32851 : CertTree := (.conflictDup 0 3 6 8)
theorem t32851_ok : checkTreeNode 12 85 9 [1,4,8,0,3,0,6,7,0,0,2] [] [] t32851 = true := by
  decide +kernel
def t32850 : CertTree := (.dual 48 [(2,p 0x2eb96940b49c990628f34518828c2),(1,p 0x2eb96940949c88e628d2c418820c2),(2,p 0x175cb4a088e628d24418820c2),(3,p 0x5cb4a478c628b1c318818c2),(1,p 0x16a5063182108)] [])
theorem t32850_ok : checkTreeNode 12 85 9 [1,4,0,0,3,0,6,7,0,0,2] [8] [] t32850 = true := by
  decide +kernel
def t32849 : CertTree := (.conflictDup 4 6 9 11)
theorem t32849_ok : checkTreeNode 12 85 9 [1,4,0,0,3,7,6,0,0,8,2] [] [] t32849 = true := by
  decide +kernel
def t32848 : CertTree := (.branch false t61782 [(2,t61783),(3,t61784),(7,t61785),(9,t61786)])
theorem t32848_ok : checkTreeNode 12 85 9 [1,4,0,0,3,7,6,0,8,0,2] [] [] t32848 = true := by
  dsimp only [t32848, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t61782_ok,t61783_ok,t61784_ok,t61785_ok,t61786_ok]
  decide +kernel
def t32847 : CertTree := (.dual 9998 [(263,p 0x175cb4a05a4e2d261692913c718838c2),(1316,p 0x2eb92940d1c318818c2),(658,p 0xb92948b1c318818c2),(131,p 0x1725291618c6)] [])
theorem t32847_ok : checkTreeNode 12 85 9 [1,4,0,0,3,7,6,8,0,0,2] [] [] t32847 = true := by
  decide +kernel
def t32846 : CertTree := (.dual 9998 [(769,p 0x175d72d0712830841442083c618830c2),(769,p 0xba64210),(1154,p 0x2e4a52)] [])
theorem t32846_ok : checkTreeNode 12 85 9 [1,4,0,8,3,7,6,0,0,0,2] [] [] t32846 = true := by
  decide +kernel
def t32845 : CertTree := (.conflictDup 0 3 5 7)
theorem t32845_ok : checkTreeNode 12 85 9 [1,4,8,0,3,7,6,0,0,0,2] [] [] t32845 = true := by
  decide +kernel
def t32844 : CertTree := (.dual 48 [(2,p 0x2ebae5a0e250610828f34518828c2),(1,p 0x175d7250710830d2c418820c2),(2,p 0x175d7210710830d24418820c2),(3,p 0xbae890838b1c318818c2),(1,p 0x16a5084202108)] [])
theorem t32844_ok : checkTreeNode 12 85 9 [1,4,0,0,3,7,6,0,0,0,2] [8] [] t32844 = true := by
  decide +kernel
def t16467 : CertTree := (.branch false t32868 [(3,t32869),(5,t32870),(6,t32871),(8,t32872),(9,t32873)])
theorem t16467_ok : checkTreeNode 12 85 8 [1,4,7,0,3,0,0,6,0,0,2] [] [] t16467 = true := by
  dsimp only [t16467, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t32868_ok,t32869_ok,t32870_ok,t32871_ok,t32872_ok,t32873_ok]
  decide +kernel
def t16466 : CertTree := (.dual 48 [(2,p 0x5d72d282e990628f34518828c2),(1,p 0x5d72d282688e628d2c418820c2),(2,p 0x5d72d282288e628d24418820c2),(3,p 0x172d292278c628b1c318818c2),(1,p 0x5a943c63182108)] [])
theorem t16466_ok : checkTreeNode 12 85 8 [1,4,0,0,3,0,0,6,0,0,2] [7] [] t16466 = true := by
  decide +kernel
def t16465 : CertTree := (.branch false t32862 [(2,t32863),(3,t32864),(5,t32865),(7,t32866),(8,t32867)])
theorem t16465_ok : checkTreeNode 12 85 8 [1,4,0,0,3,0,6,0,0,7,2] [] [] t16465 = true := by
  dsimp only [t16465, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t32862_ok,t32863_ok,t32864_ok,t32865_ok,t32866_ok,t32867_ok]
  decide +kernel
def t16464 : CertTree := (.branch false t32856 [(2,t32857),(3,t32858),(5,t32859),(7,t32860),(9,t32861)])
theorem t16464_ok : checkTreeNode 12 85 8 [1,4,0,0,3,0,6,0,7,0,2] [] [] t16464 = true := by
  dsimp only [t16464, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t32856_ok,t32857_ok,t32858_ok,t32859_ok,t32860_ok,t32861_ok]
  decide +kernel
def t16463 : CertTree := (.branch false t32850 [(2,t32851),(3,t32852),(5,t32853),(8,t32854),(9,t32855)])
theorem t16463_ok : checkTreeNode 12 85 8 [1,4,0,0,3,0,6,7,0,0,2] [] [] t16463 = true := by
  dsimp only [t16463, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t32850_ok,t32851_ok,t32852_ok,t32853_ok,t32854_ok,t32855_ok]
  decide +kernel
def t16462 : CertTree := (.branch false t32844 [(2,t32845),(3,t32846),(7,t32847),(8,t32848),(9,t32849)])
theorem t16462_ok : checkTreeNode 12 85 8 [1,4,0,0,3,7,6,0,0,0,2] [] [] t16462 = true := by
  dsimp only [t16462, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t32844_ok,t32845_ok,t32846_ok,t32847_ok,t32848_ok,t32849_ok]
  decide +kernel
end Pure12L85
