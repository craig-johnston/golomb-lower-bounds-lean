import Pure12L85C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000

namespace Pure12L85
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge
open LeapsInBounds.Golomb
def t210600 : CertTree := (.conflictDup 5 8 8 11)
theorem t210600_ok : checkTreeNode 12 85 17 [1,8,0,11,3,10,5,7,16,4,2] [] [] t210600 = true := by
  decide +kernel
def t210599 : CertTree := (.conflictDup 0 3 4 8)
theorem t210599_ok : checkTreeNode 12 85 17 [1,8,16,11,3,10,5,7,0,4,2] [] [] t210599 = true := by
  decide +kernel
def t210598 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t210598_ok : checkTreeNode 12 85 17 [1,8,0,11,3,10,5,7,0,4,2] [16] [] t210598 = true := by
  decide +kernel
def t209371 : CertTree := (.branch false t210598 [(2,t210599),(8,t210600)])
theorem t209371_ok : checkTreeNode 12 85 16 [1,8,0,11,3,10,5,7,0,4,2] [] [] t209371 = true := by
  dsimp only [t209371, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t210598_ok,t210599_ok,t210600_ok]
  decide +kernel
def t209370 : CertTree := (.conflictDup 4 7 8 10)
theorem t209370_ok : checkTreeNode 12 85 16 [1,8,0,10,3,11,5,7,15,4,2] [] [] t209370 = true := by
  decide +kernel
def t209369 : CertTree := (.conflictDup 1 3 5 8)
theorem t209369_ok : checkTreeNode 12 85 16 [1,8,15,10,3,11,5,7,0,4,2] [] [] t209369 = true := by
  decide +kernel
def t209368 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t209368_ok : checkTreeNode 12 85 16 [1,8,0,10,3,11,5,7,0,4,2] [15] [] t209368 = true := by
  decide +kernel
def t205379 : CertTree := (.conflictDup 1 5 6 11)
theorem t205379_ok : checkTreeNode 12 85 15 [1,9,8,12,3,0,5,14,7,4,2] [] [] t205379 = true := by
  decide +kernel
def t205378 : CertTree := (.conflictDup 1 3 4 6)
theorem t205378_ok : checkTreeNode 12 85 15 [1,9,8,12,3,14,5,0,7,4,2] [] [] t205378 = true := by
  decide +kernel
def t205377 : CertTree := (.dual 48 [(2,p 0x5cb41c99062873103186),(1,p 0x2e4a0e4473143188),(2,p 0x2e420e4473143188),(3,p 0x1121071e318a),(1,p 0x8420318c)] [])
theorem t205377_ok : checkTreeNode 12 85 15 [1,9,8,12,3,0,5,0,7,4,2] [14] [] t205377 = true := by
  decide +kernel
def t205376 : CertTree := (.conflictDup 2 5 7 10)
theorem t205376_ok : checkTreeNode 12 85 15 [1,8,10,12,3,0,5,14,7,4,2] [] [] t205376 = true := by
  decide +kernel
def t205375 : CertTree := (.conflictDup 0 3 5 7)
theorem t205375_ok : checkTreeNode 12 85 15 [1,8,10,12,3,14,5,0,7,4,2] [] [] t205375 = true := by
  decide +kernel
def t205374 : CertTree := (.dual 48 [(2,p 0x5cb41c99062873103186),(1,p 0x2e4a0e4473143188),(2,p 0x2e420e4473143188),(3,p 0x1121071e318a),(1,p 0x8420318c)] [])
theorem t205374_ok : checkTreeNode 12 85 15 [1,8,10,12,3,0,5,0,7,4,2] [14] [] t205374 = true := by
  decide +kernel
def t205373 : CertTree := (.advance 5 7 t209371)
theorem t205373_ok : checkTreeNode 12 85 15 [1,8,0,11,3,10,5,7,0,4,2] [] [] t205373 = true := by
  dsimp only [t205373, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t209371_ok]
  decide +kernel
def t205372 : CertTree := (.conflictDup 0 3 8 11)
theorem t205372_ok : checkTreeNode 12 85 15 [1,8,11,0,3,10,5,7,14,4,2] [] [] t205372 = true := by
  decide +kernel
def t205371 : CertTree := (.conflictDup 2 4 4 8)
theorem t205371_ok : checkTreeNode 12 85 15 [1,8,11,14,3,10,5,7,0,4,2] [] [] t205371 = true := by
  decide +kernel
def t205370 : CertTree := (.dual 48 [(2,p 0x172d2816938949878c41852082902),(1,p 0xb96940949c68a41842082102),(2,p 0x5cb4a068841842082102),(3,p 0xb4a42908),(1,p 0x2108)] [])
theorem t205370_ok : checkTreeNode 12 85 15 [1,8,11,0,3,10,5,7,0,4,2] [14] [] t205370 = true := by
  decide +kernel
def t205369 : CertTree := (.branch false t209368 [(2,t209369),(8,t209370)])
theorem t205369_ok : checkTreeNode 12 85 15 [1,8,0,10,3,11,5,7,0,4,2] [] [] t205369 = true := by
  dsimp only [t205369, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t209368_ok,t209369_ok,t209370_ok]
  decide +kernel
def t205368 : CertTree := (.conflictDup 0 3 8 11)
theorem t205368_ok : checkTreeNode 12 85 15 [1,8,11,10,3,0,5,7,14,4,2] [] [] t205368 = true := by
  decide +kernel
def t205367 : CertTree := (.conflictDup 1 3 5 7)
theorem t205367_ok : checkTreeNode 12 85 15 [1,8,11,10,3,14,5,7,0,4,2] [] [] t205367 = true := by
  decide +kernel
def t205366 : CertTree := (.dual 48 [(2,p 0xb96940b49c99062873103186),(1,p 0x5cb4a04a4e4473143188),(2,p 0x2e5a504473143188),(3,p 0x2d291e318a),(1,p 0x318c)] [])
theorem t205366_ok : checkTreeNode 12 85 15 [1,8,11,10,3,0,5,7,0,4,2] [14] [] t205366 = true := by
  decide +kernel
def t194853 : CertTree := (.branch false t205377 [(5,t205378),(7,t205379)])
theorem t194853_ok : checkTreeNode 12 85 14 [1,9,8,12,3,0,5,0,7,4,2] [] [] t194853 = true := by
  dsimp only [t194853, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t205377_ok,t205378_ok,t205379_ok]
  decide +kernel
def t194852 : CertTree := (.branch false t205374 [(5,t205375),(7,t205376)])
theorem t194852_ok : checkTreeNode 12 85 14 [1,8,10,12,3,0,5,0,7,4,2] [] [] t194852 = true := by
  dsimp only [t194852, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t205374_ok,t205375_ok,t205376_ok]
  decide +kernel
def t194851 : CertTree := (.conflictDup 4 7 8 11)
theorem t194851_ok : checkTreeNode 12 85 14 [1,9,8,0,3,11,5,7,13,4,2] [] [] t194851 = true := by
  decide +kernel
def t194850 : CertTree := (.conflictDup 3 5 5 7)
theorem t194850_ok : checkTreeNode 12 85 14 [1,9,8,13,3,11,5,7,0,4,2] [] [] t194850 = true := by
  decide +kernel
def t194849 : CertTree := (.dual 48 [(2,p 0x172d2816938949878c41852082902),(1,p 0xb96940949c68a41842082102),(2,p 0x5cb4a068841842082102),(3,p 0xb4a42908),(1,p 0x2108)] [])
theorem t194849_ok : checkTreeNode 12 85 14 [1,9,8,0,3,11,5,7,0,4,2] [13] [] t194849 = true := by
  decide +kernel
def t194848 : CertTree := (.advance 3 5 t205373)
theorem t194848_ok : checkTreeNode 12 85 14 [1,8,0,11,3,10,5,7,0,4,2] [] [] t194848 = true := by
  dsimp only [t194848, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t205373_ok]
  decide +kernel
def t194847 : CertTree := (.branch false t205370 [(3,t205371),(8,t205372)])
theorem t194847_ok : checkTreeNode 12 85 14 [1,8,11,0,3,10,5,7,0,4,2] [] [] t194847 = true := by
  dsimp only [t194847, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t205370_ok,t205371_ok,t205372_ok]
  decide +kernel
def t194846 : CertTree := (.advance 4 6 t205369)
theorem t194846_ok : checkTreeNode 12 85 14 [1,8,0,10,3,11,5,7,0,4,2] [] [] t194846 = true := by
  dsimp only [t194846, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t205369_ok]
  decide +kernel
def t194845 : CertTree := (.branch false t205366 [(5,t205367),(8,t205368)])
theorem t194845_ok : checkTreeNode 12 85 14 [1,8,11,10,3,0,5,7,0,4,2] [] [] t194845 = true := by
  dsimp only [t194845, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t205366_ok,t205367_ok,t205368_ok]
  decide +kernel
def t194844 : CertTree := (.conflictDup 0 3 8 11)
theorem t194844_ok : checkTreeNode 12 85 14 [1,8,10,11,3,0,5,7,13,4,2] [] [] t194844 = true := by
  decide +kernel
def t194843 : CertTree := (.conflictDup 1 3 5 7)
theorem t194843_ok : checkTreeNode 12 85 14 [1,8,10,11,3,13,5,7,0,4,2] [] [] t194843 = true := by
  decide +kernel
def t194842 : CertTree := (.dual 48 [(2,p 0xb96940b49c99062873103186),(1,p 0x5cb4a04a4e4473143188),(2,p 0x2e5a504473143188),(3,p 0x2d291e318a),(1,p 0x318c)] [])
theorem t194842_ok : checkTreeNode 12 85 14 [1,8,10,11,3,0,5,7,0,4,2] [13] [] t194842 = true := by
  decide +kernel
def t194841 : CertTree := (.conflictDup 1 5 7 11)
theorem t194841_ok : checkTreeNode 12 85 14 [1,8,12,7,3,0,5,13,11,4,2] [] [] t194841 = true := by
  decide +kernel
def t194840 : CertTree := (.conflictDup 0 3 4 7)
theorem t194840_ok : checkTreeNode 12 85 14 [1,8,12,7,3,13,5,0,11,4,2] [] [] t194840 = true := by
  decide +kernel
def t194839 : CertTree := (.dual 48 [(2,p 0x5cb41c99062873103186),(1,p 0x2e4a0e4473143188),(2,p 0x2e420e4473143188),(3,p 0x1121071e318a),(1,p 0x8420318c)] [])
theorem t194839_ok : checkTreeNode 12 85 14 [1,8,12,7,3,0,5,0,11,4,2] [13] [] t194839 = true := by
  decide +kernel
def t194838 : CertTree := (.conflictDup 5 7 8 10)
theorem t194838_ok : checkTreeNode 12 85 14 [1,8,0,7,3,12,5,11,13,4,2] [] [] t194838 = true := by
  decide +kernel
def t194837 : CertTree := (.conflictDup 1 4 5 8)
theorem t194837_ok : checkTreeNode 12 85 14 [1,8,13,7,3,12,5,11,0,4,2] [] [] t194837 = true := by
  decide +kernel
def t194836 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t194836_ok : checkTreeNode 12 85 14 [1,8,0,7,3,12,5,11,0,4,2] [13] [] t194836 = true := by
  decide +kernel
def t194835 : CertTree := (.conflictDup 2 4 8 11)
theorem t194835_ok : checkTreeNode 12 85 14 [1,8,12,7,3,0,5,11,13,4,2] [] [] t194835 = true := by
  decide +kernel
def t194834 : CertTree := (.conflictDup 4 6 6 8)
theorem t194834_ok : checkTreeNode 12 85 14 [1,8,12,7,3,13,5,11,0,4,2] [] [] t194834 = true := by
  decide +kernel
def t194833 : CertTree := (.dual 48 [(2,p 0xb96940b49c99062873103186),(1,p 0x5cb4a04a4e4473143188),(2,p 0x2e5a504473143188),(3,p 0x2d291e318a),(1,p 0x318c)] [])
theorem t194833_ok : checkTreeNode 12 85 14 [1,8,12,7,3,0,5,11,0,4,2] [13] [] t194833 = true := by
  decide +kernel
def t194832 : CertTree := (.conflictDup 4 7 8 11)
theorem t194832_ok : checkTreeNode 12 85 14 [1,8,0,7,3,11,5,12,13,4,2] [] [] t194832 = true := by
  decide +kernel
def t194831 : CertTree := (.conflictDup 1 4 5 8)
theorem t194831_ok : checkTreeNode 12 85 14 [1,8,13,7,3,11,5,12,0,4,2] [] [] t194831 = true := by
  decide +kernel
def t194830 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t194830_ok : checkTreeNode 12 85 14 [1,8,0,7,3,11,5,12,0,4,2] [13] [] t194830 = true := by
  decide +kernel
def t194829 : CertTree := (.conflictDup 1 3 8 11)
theorem t194829_ok : checkTreeNode 12 85 14 [1,8,11,7,3,0,5,12,13,4,2] [] [] t194829 = true := by
  decide +kernel
def t194828 : CertTree := (.conflictDup 0 5 5 8)
theorem t194828_ok : checkTreeNode 12 85 14 [1,8,11,7,3,13,5,12,0,4,2] [] [] t194828 = true := by
  decide +kernel
def t194827 : CertTree := (.dual 48 [(2,p 0xb96940b49c99062873103186),(1,p 0x5cb4a04a4e4473143188),(2,p 0x2e5a504473143188),(3,p 0x2d291e318a),(1,p 0x318c)] [])
theorem t194827_ok : checkTreeNode 12 85 14 [1,8,11,7,3,0,5,12,0,4,2] [13] [] t194827 = true := by
  decide +kernel
def t173541 : CertTree := (.conflictDup 1 3 6 8)
theorem t173541_ok : checkTreeNode 12 85 13 [1,9,8,0,3,0,5,12,7,4,2] [] [] t173541 = true := by
  decide +kernel
def t173540 : CertTree := (.conflictDup 1 3 5 7)
theorem t173540_ok : checkTreeNode 12 85 13 [1,9,8,0,3,12,5,0,7,4,2] [] [] t173540 = true := by
  decide +kernel
def t173539 : CertTree := (.advance 8 11 t194853)
theorem t173539_ok : checkTreeNode 12 85 13 [1,9,8,12,3,0,5,0,7,4,2] [] [] t173539 = true := by
  dsimp only [t173539, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t194853_ok]
  decide +kernel
def t173538 : CertTree := (.dual 48 [(2,p 0x2e5a0e4c831478c41852082902),(1,p 0x2e4a0e44731468a41842082102),(2,p 0x2e420e44731468841842082102),(3,p 0x22420e3c63142908),(1,p 0x1084063182108)] [])
theorem t173538_ok : checkTreeNode 12 85 13 [1,9,8,0,3,0,5,0,7,4,2] [12] [] t173538 = true := by
  decide +kernel
def t173537 : CertTree := (.conflictDup 0 3 7 9)
theorem t173537_ok : checkTreeNode 12 85 13 [1,8,10,0,3,0,5,12,7,4,2] [] [] t173537 = true := by
  decide +kernel
def t173536 : CertTree := (.dual 2 [(1,p 0x44841c2908)] [])
theorem t173536_ok : checkTreeNode 12 85 13 [1,8,10,0,3,12,5,0,7,4,2] [] [] t173536 = true := by
  decide +kernel
def t173535 : CertTree := (.advance 8 11 t194852)
theorem t173535_ok : checkTreeNode 12 85 13 [1,8,10,12,3,0,5,0,7,4,2] [] [] t173535 = true := by
  dsimp only [t173535, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t194852_ok]
  decide +kernel
def t173534 : CertTree := (.dual 48 [(2,p 0x2e5a0e4c831478c41852082902),(1,p 0x2e4a0e44731468a41842082102),(2,p 0x2e420e44731468841842082102),(3,p 0x22420e3c63142908),(1,p 0x1084063182108)] [])
theorem t173534_ok : checkTreeNode 12 85 13 [1,8,10,0,3,0,5,0,7,4,2] [12] [] t173534 = true := by
  decide +kernel
def t173533 : CertTree := (.branch false t194849 [(3,t194850),(8,t194851)])
theorem t173533_ok : checkTreeNode 12 85 13 [1,9,8,0,3,11,5,7,0,4,2] [] [] t173533 = true := by
  dsimp only [t173533, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t194849_ok,t194850_ok,t194851_ok]
  decide +kernel
def t173532 : CertTree := (.advance 4 6 t194848)
theorem t173532_ok : checkTreeNode 12 85 13 [1,8,0,11,3,10,5,7,0,4,2] [] [] t173532 = true := by
  dsimp only [t173532, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t194848_ok]
  decide +kernel
def t173531 : CertTree := (.advance 4 6 t194847)
theorem t173531_ok : checkTreeNode 12 85 13 [1,8,11,0,3,10,5,7,0,4,2] [] [] t173531 = true := by
  dsimp only [t173531, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t194847_ok]
  decide +kernel
def t173530 : CertTree := (.advance 3 5 t194846)
theorem t173530_ok : checkTreeNode 12 85 13 [1,8,0,10,3,11,5,7,0,4,2] [] [] t173530 = true := by
  dsimp only [t173530, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t194846_ok]
  decide +kernel
def t173529 : CertTree := (.advance 3 5 t194845)
theorem t173529_ok : checkTreeNode 12 85 13 [1,8,11,10,3,0,5,7,0,4,2] [] [] t173529 = true := by
  dsimp only [t173529, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t194845_ok]
  decide +kernel
def t173528 : CertTree := (.branch false t194842 [(5,t194843),(8,t194844)])
theorem t173528_ok : checkTreeNode 12 85 13 [1,8,10,11,3,0,5,7,0,4,2] [] [] t173528 = true := by
  dsimp only [t173528, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t194842_ok,t194843_ok,t194844_ok]
  decide +kernel
def t173527 : CertTree := (.conflictDup 6 8 8 11)
theorem t173527_ok : checkTreeNode 12 85 13 [1,8,0,7,3,0,5,12,11,4,2] [] [] t173527 = true := by
  decide +kernel
def t173526 : CertTree := (.conflictDup 5 7 8 11)
theorem t173526_ok : checkTreeNode 12 85 13 [1,8,0,7,3,12,5,0,11,4,2] [] [] t173526 = true := by
  decide +kernel
def t173525 : CertTree := (.branch false t194839 [(5,t194840),(7,t194841)])
theorem t173525_ok : checkTreeNode 12 85 13 [1,8,12,7,3,0,5,0,11,4,2] [] [] t173525 = true := by
  dsimp only [t173525, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t194839_ok,t194840_ok,t194841_ok]
  decide +kernel
def t173524 : CertTree := (.dual 48 [(2,p 0x2e5a0e4c8314398834518828c2),(1,p 0x2e4a0e44731431882c418820c2),(2,p 0x2e420e447314318824418820c2),(3,p 0x1121071e318a1c318818c2),(1,p 0x8420318c)] [])
theorem t173524_ok : checkTreeNode 12 85 13 [1,8,0,7,3,0,5,0,11,4,2] [12] [] t173524 = true := by
  decide +kernel
def t173523 : CertTree := (.conflictDup 6 8 8 10)
theorem t173523_ok : checkTreeNode 12 85 13 [1,8,0,7,3,0,5,11,12,4,2] [] [] t173523 = true := by
  decide +kernel
def t173522 : CertTree := (.branch false t194836 [(2,t194837),(8,t194838)])
theorem t173522_ok : checkTreeNode 12 85 13 [1,8,0,7,3,12,5,11,0,4,2] [] [] t173522 = true := by
  dsimp only [t173522, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t194836_ok,t194837_ok,t194838_ok]
  decide +kernel
def t173521 : CertTree := (.branch false t194833 [(5,t194834),(8,t194835)])
theorem t173521_ok : checkTreeNode 12 85 13 [1,8,12,7,3,0,5,11,0,4,2] [] [] t173521 = true := by
  dsimp only [t173521, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t194833_ok,t194834_ok,t194835_ok]
  decide +kernel
def t173520 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e4c8314398834518828c2),(1,p 0x5cb4a04a4e44731431882c418820c2),(2,p 0x2e5a50447314318824418820c2),(3,p 0x2d291e318a1c318818c2),(1,p 0x318c)] [])
theorem t173520_ok : checkTreeNode 12 85 13 [1,8,0,7,3,0,5,11,0,4,2] [12] [] t173520 = true := by
  decide +kernel
def t173519 : CertTree := (.conflictDup 5 7 8 10)
theorem t173519_ok : checkTreeNode 12 85 13 [1,8,0,7,3,11,5,0,12,4,2] [] [] t173519 = true := by
  decide +kernel
def t173518 : CertTree := (.branch false t194830 [(2,t194831),(8,t194832)])
theorem t173518_ok : checkTreeNode 12 85 13 [1,8,0,7,3,11,5,12,0,4,2] [] [] t173518 = true := by
  dsimp only [t173518, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t194830_ok,t194831_ok,t194832_ok]
  decide +kernel
def t173517 : CertTree := (.conflictDup 2 4 4 7)
theorem t173517_ok : checkTreeNode 12 85 13 [1,8,12,7,3,11,5,0,0,4,2] [] [] t173517 = true := by
  decide +kernel
def t173516 : CertTree := (.dual 48 [(2,p 0x2eb968389418420a34518828c2),(1,p 0x175c941c420c2c418820c2),(2,p 0x175c841c420c24418820c2),(3,p 0xba2420e1c318818c2),(1,p 0x4210)] [])
theorem t173516_ok : checkTreeNode 12 85 13 [1,8,0,7,3,11,5,0,0,4,2] [12] [] t173516 = true := by
  decide +kernel
def t173515 : CertTree := (.conflictDup 2 4 8 11)
theorem t173515_ok : checkTreeNode 12 85 13 [1,8,11,7,3,0,5,0,12,4,2] [] [] t173515 = true := by
  decide +kernel
def t173514 : CertTree := (.branch false t194827 [(5,t194828),(8,t194829)])
theorem t173514_ok : checkTreeNode 12 85 13 [1,8,11,7,3,0,5,12,0,4,2] [] [] t173514 = true := by
  dsimp only [t173514, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t194827_ok,t194828_ok,t194829_ok]
  decide +kernel
def t173513 : CertTree := (.conflictDup 0 3 4 7)
theorem t173513_ok : checkTreeNode 12 85 13 [1,8,11,7,3,12,5,0,0,4,2] [] [] t173513 = true := by
  decide +kernel
def t173512 : CertTree := (.dual 48 [(2,p 0x175cb41c99062873103186),(1,p 0xbae4a0e4473143188),(2,p 0xbae420e4473143188),(3,p 0x5d121071e318a),(1,p 0x8420318c)] [])
theorem t173512_ok : checkTreeNode 12 85 13 [1,8,11,7,3,0,5,0,0,4,2] [12] [] t173512 = true := by
  decide +kernel
def t139381 : CertTree := (.branch false t173538 [(3,t173539),(5,t173540),(7,t173541)])
theorem t139381_ok : checkTreeNode 12 85 12 [1,9,8,0,3,0,5,0,7,4,2] [] [] t139381 = true := by
  dsimp only [t139381, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t173538_ok,t173539_ok,t173540_ok,t173541_ok]
  decide +kernel
def t139380 : CertTree := (.branch false t173534 [(3,t173535),(5,t173536),(7,t173537)])
theorem t139380_ok : checkTreeNode 12 85 12 [1,8,10,0,3,0,5,0,7,4,2] [] [] t139380 = true := by
  dsimp only [t139380, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t173534_ok,t173535_ok,t173536_ok,t173537_ok]
  decide +kernel
def t139379 : CertTree := (.conflictDup 1 3 8 11)
theorem t139379_ok : checkTreeNode 12 85 12 [1,9,8,0,3,0,5,7,11,4,2] [] [] t139379 = true := by
  decide +kernel
def t139378 : CertTree := (.advance 6 8 t173533)
theorem t139378_ok : checkTreeNode 12 85 12 [1,9,8,0,3,11,5,7,0,4,2] [] [] t139378 = true := by
  dsimp only [t139378, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t173533_ok]
  decide +kernel
def t139377 : CertTree := (.dual 9 [(1,p 0xb96940b49c89062873103186)] [])
theorem t139377_ok : checkTreeNode 12 85 12 [1,9,8,11,3,0,5,7,0,4,2] [] [] t139377 = true := by
  decide +kernel
def t139376 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e4c831478c41852082902),(1,p 0x5cb4a04a4e44731468a41842082102),(2,p 0x2e5a5044731468841842082102),(3,p 0x5a523c63142908),(1,p 0x63182108)] [])
theorem t139376_ok : checkTreeNode 12 85 12 [1,9,8,0,3,0,5,7,0,4,2] [11] [] t139376 = true := by
  decide +kernel
def t139375 : CertTree := (.conflictDup 5 7 8 10)
theorem t139375_ok : checkTreeNode 12 85 12 [1,8,0,0,3,10,5,7,11,4,2] [] [] t139375 = true := by
  decide +kernel
def t139374 : CertTree := (.advance 6 8 t173532)
theorem t139374_ok : checkTreeNode 12 85 12 [1,8,0,11,3,10,5,7,0,4,2] [] [] t139374 = true := by
  dsimp only [t139374, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t173532_ok]
  decide +kernel
def t139373 : CertTree := (.advance 6 8 t173531)
theorem t139373_ok : checkTreeNode 12 85 12 [1,8,11,0,3,10,5,7,0,4,2] [] [] t139373 = true := by
  dsimp only [t139373, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t173531_ok]
  decide +kernel
def t139372 : CertTree := (.dual 48 [(2,p 0x2e5a502d2712930f34518828c2),(1,p 0x172d2812938d2c418820c2),(2,p 0xb96940d24418820c2),(3,p 0x16948b1c318818c2),(1,p 0x2108)] [])
theorem t139372_ok : checkTreeNode 12 85 12 [1,8,0,0,3,10,5,7,0,4,2] [11] [] t139372 = true := by
  decide +kernel
def t139371 : CertTree := (.dual 5001 [(469,p 0x44831439882c518828c2),(156,p 0x44831439882c318818c2)] [])
theorem t139371_ok : checkTreeNode 12 85 12 [1,8,0,10,3,0,5,7,11,4,2] [] [] t139371 = true := by
  decide +kernel
def t139370 : CertTree := (.advance 6 8 t173530)
theorem t139370_ok : checkTreeNode 12 85 12 [1,8,0,10,3,11,5,7,0,4,2] [] [] t139370 = true := by
  dsimp only [t139370, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t173530_ok]
  decide +kernel
def t139369 : CertTree := (.advance 6 8 t173529)
theorem t139369_ok : checkTreeNode 12 85 12 [1,8,11,10,3,0,5,7,0,4,2] [] [] t139369 = true := by
  dsimp only [t139369, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t173529_ok]
  decide +kernel
def t139368 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e4c8314398834518828c2),(1,p 0x5cb4a04a4e44731431882c418820c2),(2,p 0x2e5a50447314318824418820c2),(3,p 0x2d291e318a1c318818c2),(1,p 0x318c)] [])
theorem t139368_ok : checkTreeNode 12 85 12 [1,8,0,10,3,0,5,7,0,4,2] [11] [] t139368 = true := by
  decide +kernel
def t139367 : CertTree := (.conflictDup 1 3 7 9)
theorem t139367_ok : checkTreeNode 12 85 12 [1,8,10,0,3,0,5,7,11,4,2] [] [] t139367 = true := by
  decide +kernel
def t139366 : CertTree := (.conflictDup 0 3 4 7)
theorem t139366_ok : checkTreeNode 12 85 12 [1,8,10,0,3,11,5,7,0,4,2] [] [] t139366 = true := by
  decide +kernel
def t139365 : CertTree := (.advance 6 8 t173528)
theorem t139365_ok : checkTreeNode 12 85 12 [1,8,10,11,3,0,5,7,0,4,2] [] [] t139365 = true := by
  dsimp only [t139365, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t173528_ok]
  decide +kernel
def t139364 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e4c831478c41852082902),(1,p 0x5cb4a04a4e44731468a41842082102),(2,p 0x2e5a5044731468841842082102),(3,p 0x5a523c63142908),(1,p 0x63182108)] [])
theorem t139364_ok : checkTreeNode 12 85 12 [1,8,10,0,3,0,5,7,0,4,2] [11] [] t139364 = true := by
  decide +kernel
def t139363 : CertTree := (.branch false t173524 [(2,t173525),(5,t173526),(7,t173527)])
theorem t139363_ok : checkTreeNode 12 85 12 [1,8,0,7,3,0,5,0,11,4,2] [] [] t139363 = true := by
  dsimp only [t139363, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t173524_ok,t173525_ok,t173526_ok,t173527_ok]
  decide +kernel
def t139362 : CertTree := (.branch false t173520 [(2,t173521),(5,t173522),(8,t173523)])
theorem t139362_ok : checkTreeNode 12 85 12 [1,8,0,7,3,0,5,11,0,4,2] [] [] t139362 = true := by
  dsimp only [t139362, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t173520_ok,t173521_ok,t173522_ok,t173523_ok]
  decide +kernel
def t139361 : CertTree := (.branch false t173516 [(2,t173517),(7,t173518),(8,t173519)])
theorem t139361_ok : checkTreeNode 12 85 12 [1,8,0,7,3,11,5,0,0,4,2] [] [] t139361 = true := by
  dsimp only [t139361, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t173516_ok,t173517_ok,t173518_ok,t173519_ok]
  decide +kernel
def t139360 : CertTree := (.branch false t173512 [(5,t173513),(7,t173514),(8,t173515)])
theorem t139360_ok : checkTreeNode 12 85 12 [1,8,11,7,3,0,5,0,0,4,2] [] [] t139360 = true := by
  dsimp only [t139360, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t173512_ok,t173513_ok,t173514_ok,t173515_ok]
  decide +kernel
def t139359 : CertTree := (.dual 48 [(2,p 0xbae5a0e4c8314398834518828c2),(1,p 0xbae4a0e44731431882c418820c2),(2,p 0xbae420e447314318824418820c2),(3,p 0x5d121071e318a1c318818c2),(1,p 0x8420318c)] [])
theorem t139359_ok : checkTreeNode 12 85 12 [1,8,0,7,3,0,5,0,0,4,2] [11] [] t139359 = true := by
  decide +kernel
def t139358 : CertTree := (.conflictDup 1 3 6 8)
theorem t139358_ok : checkTreeNode 12 85 12 [1,9,7,0,3,0,5,11,8,4,2] [] [] t139358 = true := by
  decide +kernel
def t139357 : CertTree := (.conflictDup 4 6 8 11)
theorem t139357_ok : checkTreeNode 12 85 12 [1,9,7,0,3,11,5,0,8,4,2] [] [] t139357 = true := by
  decide +kernel
def t139356 : CertTree := (.conflictDup 3 5 8 11)
theorem t139356_ok : checkTreeNode 12 85 12 [1,9,7,11,3,0,5,0,8,4,2] [] [] t139356 = true := by
  decide +kernel
def t139355 : CertTree := (.dual 48 [(2,p 0x2e5a0e4c831478c41852082902),(1,p 0x2e4a0e44731468a41842082102),(2,p 0x2e420e44731468841842082102),(3,p 0x22420e3c63142908),(1,p 0x1084063182108)] [])
theorem t139355_ok : checkTreeNode 12 85 12 [1,9,7,0,3,0,5,0,8,4,2] [11] [] t139355 = true := by
  decide +kernel
def t139354 : CertTree := (.conflictDup 0 3 8 11)
theorem t139354_ok : checkTreeNode 12 85 12 [1,9,7,0,3,0,5,8,11,4,2] [] [] t139354 = true := by
  decide +kernel
def t139353 : CertTree := (.conflictDup 1 3 5 7)
theorem t139353_ok : checkTreeNode 12 85 12 [1,9,7,0,3,11,5,8,0,4,2] [] [] t139353 = true := by
  decide +kernel
def t139352 : CertTree := (.dual 9 [(1,p 0xb96940b49c89062873103186)] [])
theorem t139352_ok : checkTreeNode 12 85 12 [1,9,7,11,3,0,5,8,0,4,2] [] [] t139352 = true := by
  decide +kernel
def t139351 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e4c831478c41852082902),(1,p 0x5cb4a04a4e44731468a41842082102),(2,p 0x2e5a5044731468841842082102),(3,p 0x5a523c63142908),(1,p 0x63182108)] [])
theorem t139351_ok : checkTreeNode 12 85 12 [1,9,7,0,3,0,5,8,0,4,2] [11] [] t139351 = true := by
  decide +kernel
def t139350 : CertTree := (.conflictDup 2 4 8 11)
theorem t139350_ok : checkTreeNode 12 85 12 [1,8,7,10,3,0,5,0,11,4,2] [] [] t139350 = true := by
  decide +kernel
def t139349 : CertTree := (.conflictDup 0 3 6 8)
theorem t139349_ok : checkTreeNode 12 85 12 [1,8,7,10,3,0,5,11,0,4,2] [] [] t139349 = true := by
  decide +kernel
def t139348 : CertTree := (.conflictDup 0 3 5 7)
theorem t139348_ok : checkTreeNode 12 85 12 [1,8,7,10,3,11,5,0,0,4,2] [] [] t139348 = true := by
  decide +kernel
def t139347 : CertTree := (.dual 48 [(2,p 0x175cb41c99062873103186),(1,p 0xbae4a0e4473143188),(2,p 0xbae420e4473143188),(3,p 0x5d121071e318a),(1,p 0x8420318c)] [])
theorem t139347_ok : checkTreeNode 12 85 12 [1,8,7,10,3,0,5,0,0,4,2] [11] [] t139347 = true := by
  decide +kernel
def t100689 : CertTree := (.conflictDup 4 7 7 9)
theorem t100689_ok : checkTreeNode 12 85 11 [1,0,8,0,3,9,5,10,7,4,2] [] [] t100689 = true := by
  decide +kernel
def t100688 : CertTree := (.conflictDup 3 5 8 11)
theorem t100688_ok : checkTreeNode 12 85 11 [1,0,8,10,3,9,5,0,7,4,2] [] [] t100688 = true := by
  decide +kernel
def t100687 : CertTree := (.conflictDup 0 2 8 10)
theorem t100687_ok : checkTreeNode 12 85 11 [1,10,8,0,3,9,5,0,7,4,2] [] [] t100687 = true := by
  decide +kernel
def t100686 : CertTree := (.dual 48 [(2,p 0x2e5a0e250610828f1883162882),(1,p 0x17250710830d1483122082),(2,p 0x17210710830d1083122082),(3,p 0x22420e14840e1882),(1,p 0x421010840a1082)] [])
theorem t100686_ok : checkTreeNode 12 85 11 [1,0,8,0,3,9,5,0,7,4,2] [10] [] t100686 = true := by
  decide +kernel
def t100685 : CertTree := (.conflictDup 2 4 7 9)
theorem t100685_ok : checkTreeNode 12 85 11 [1,0,8,9,3,0,5,10,7,4,2] [] [] t100685 = true := by
  decide +kernel
def t100684 : CertTree := (.conflictDup 4 6 8 11)
theorem t100684_ok : checkTreeNode 12 85 11 [1,0,8,9,3,10,5,0,7,4,2] [] [] t100684 = true := by
  decide +kernel
def t100683 : CertTree := (.conflictDup 0 2 8 10)
theorem t100683_ok : checkTreeNode 12 85 11 [1,10,8,9,3,0,5,0,7,4,2] [] [] t100683 = true := by
  decide +kernel
def t100682 : CertTree := (.dual 48 [(2,p 0x2e5a0e4c8314398818c3162882),(1,p 0x17250722398a18c4122082),(2,p 0x17210722398a18c4122082),(3,p 0x890838f18c50e1882),(1,p 0x421018c60a1082)] [])
theorem t100682_ok : checkTreeNode 12 85 11 [1,0,8,9,3,0,5,0,7,4,2] [10] [] t100682 = true := by
  decide +kernel
def t100681 : CertTree := (.advance 8 10 t139381)
theorem t100681_ok : checkTreeNode 12 85 11 [1,9,8,0,3,0,5,0,7,4,2] [] [] t100681 = true := by
  dsimp only [t100681, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t139381_ok]
  decide +kernel
def t100680 : CertTree := (.dual 10001 [(833,p 0x890628d2c418820c2),(834,p 0x88e628b2c318818c2)] [])
theorem t100680_ok : checkTreeNode 12 85 11 [1,8,0,0,3,0,5,10,7,4,2] [] [] t100680 = true := by
  decide +kernel
def t100679 : CertTree := (.conflictDup 4 6 8 11)
theorem t100679_ok : checkTreeNode 12 85 11 [1,8,0,0,3,10,5,0,7,4,2] [] [] t100679 = true := by
  decide +kernel
def t100678 : CertTree := (.conflictDup 3 5 8 11)
theorem t100678_ok : checkTreeNode 12 85 11 [1,8,0,10,3,0,5,0,7,4,2] [] [] t100678 = true := by
  decide +kernel
def t100677 : CertTree := (.advance 8 10 t139380)
theorem t100677_ok : checkTreeNode 12 85 11 [1,8,10,0,3,0,5,0,7,4,2] [] [] t100677 = true := by
  dsimp only [t100677, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t139380_ok]
  decide +kernel
def t100676 : CertTree := (.dual 48 [(2,p 0x5cb41c990628f34518828c2),(1,p 0x5c941c88e628d2c418820c2),(2,p 0x5c841c88e628d24418820c2),(3,p 0x44841c78c628b1c318818c2),(1,p 0x1084063182108)] [])
theorem t100676_ok : checkTreeNode 12 85 11 [1,8,0,0,3,0,5,0,7,4,2] [10] [] t100676 = true := by
  decide +kernel
def t100675 : CertTree := (.branch false t139376 [(3,t139377),(5,t139378),(8,t139379)])
theorem t100675_ok : checkTreeNode 12 85 11 [1,9,8,0,3,0,5,7,0,4,2] [] [] t100675 = true := by
  dsimp only [t100675, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t139376_ok,t139377_ok,t139378_ok,t139379_ok]
  decide +kernel
def t100674 : CertTree := (.dual 10001 [(833,p 0x890628d2c418820c2),(834,p 0x88e628b2c318818c2)] [])
theorem t100674_ok : checkTreeNode 12 85 11 [1,8,0,0,3,0,5,7,10,4,2] [] [] t100674 = true := by
  decide +kernel
def t100673 : CertTree := (.branch false t139372 [(2,t139373),(3,t139374),(8,t139375)])
theorem t100673_ok : checkTreeNode 12 85 11 [1,8,0,0,3,10,5,7,0,4,2] [] [] t100673 = true := by
  dsimp only [t100673, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t139372_ok,t139373_ok,t139374_ok,t139375_ok]
  decide +kernel
def t100672 : CertTree := (.branch false t139368 [(2,t139369),(5,t139370),(8,t139371)])
theorem t100672_ok : checkTreeNode 12 85 11 [1,8,0,10,3,0,5,7,0,4,2] [] [] t100672 = true := by
  dsimp only [t100672, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t139368_ok,t139369_ok,t139370_ok,t139371_ok]
  decide +kernel
def t100671 : CertTree := (.branch false t139364 [(3,t139365),(5,t139366),(8,t139367)])
theorem t100671_ok : checkTreeNode 12 85 11 [1,8,10,0,3,0,5,7,0,4,2] [] [] t100671 = true := by
  dsimp only [t100671, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t139364_ok,t139365_ok,t139366_ok,t139367_ok]
  decide +kernel
def t100670 : CertTree := (.dual 48 [(2,p 0xb96940b49c990628f34518828c2),(1,p 0xb96940949c88e628d2c418820c2),(2,p 0x5cb4a088e628d24418820c2),(3,p 0xb4a478c628b1c318818c2),(1,p 0x63182108)] [])
theorem t100670_ok : checkTreeNode 12 85 11 [1,8,0,0,3,0,5,7,0,4,2] [10] [] t100670 = true := by
  decide +kernel
def t100669 : CertTree := (.branch false t139359 [(2,t139360),(5,t139361),(7,t139362),(8,t139363)])
theorem t100669_ok : checkTreeNode 12 85 11 [1,8,0,7,3,0,5,0,0,4,2] [] [] t100669 = true := by
  dsimp only [t100669, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t139359_ok,t139360_ok,t139361_ok,t139362_ok,t139363_ok]
  decide +kernel
def t100668 : CertTree := (.branch false t139355 [(3,t139356),(5,t139357),(7,t139358)])
theorem t100668_ok : checkTreeNode 12 85 11 [1,9,7,0,3,0,5,0,8,4,2] [] [] t100668 = true := by
  dsimp only [t100668, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t139355_ok,t139356_ok,t139357_ok,t139358_ok]
  decide +kernel
def t100667 : CertTree := (.conflictDup 5 7 8 10)
theorem t100667_ok : checkTreeNode 12 85 11 [1,0,7,0,3,9,5,8,10,4,2] [] [] t100667 = true := by
  decide +kernel
def t100666 : CertTree := (.conflictDup 3 5 6 8)
theorem t100666_ok : checkTreeNode 12 85 11 [1,0,7,10,3,9,5,8,0,4,2] [] [] t100666 = true := by
  decide +kernel
def t100665 : CertTree := (.conflictDup 1 3 4 7)
theorem t100665_ok : checkTreeNode 12 85 11 [1,10,7,0,3,9,5,8,0,4,2] [] [] t100665 = true := by
  decide +kernel
def t100664 : CertTree := (.dual 48 [(2,p 0x2e5a502d2712930f1883162882),(1,p 0x172d2812938d1483122082),(2,p 0xb96940d1083122082),(3,p 0x5a5214840e1882),(1,p 0x10840a1082)] [])
theorem t100664_ok : checkTreeNode 12 85 11 [1,0,7,0,3,9,5,8,0,4,2] [10] [] t100664 = true := by
  decide +kernel
def t100663 : CertTree := (.branch false t139351 [(3,t139352),(5,t139353),(8,t139354)])
theorem t100663_ok : checkTreeNode 12 85 11 [1,9,7,0,3,0,5,8,0,4,2] [] [] t100663 = true := by
  dsimp only [t100663, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t139351_ok,t139352_ok,t139353_ok,t139354_ok]
  decide +kernel
def t100662 : CertTree := (.conflictDup 4 7 8 11)
theorem t100662_ok : checkTreeNode 12 85 11 [1,0,7,0,3,8,5,9,10,4,2] [] [] t100662 = true := by
  decide +kernel
def t100661 : CertTree := (.conflictDup 3 5 5 7)
theorem t100661_ok : checkTreeNode 12 85 11 [1,0,7,10,3,8,5,9,0,4,2] [] [] t100661 = true := by
  decide +kernel
def t100660 : CertTree := (.conflictDup 0 2 4 6)
theorem t100660_ok : checkTreeNode 12 85 11 [1,10,7,0,3,8,5,9,0,4,2] [] [] t100660 = true := by
  decide +kernel
def t100659 : CertTree := (.dual 48 [(2,p 0x2e5a502d2712930f1883162882),(1,p 0x172d2812938d1483122082),(2,p 0xb96940d1083122082),(3,p 0x5a5214840e1882),(1,p 0x10840a1082)] [])
theorem t100659_ok : checkTreeNode 12 85 11 [1,0,7,0,3,8,5,9,0,4,2] [10] [] t100659 = true := by
  decide +kernel
def t100658 : CertTree := (.conflictDup 0 3 8 11)
theorem t100658_ok : checkTreeNode 12 85 11 [1,8,7,0,3,0,5,0,10,4,2] [] [] t100658 = true := by
  decide +kernel
def t100657 : CertTree := (.conflictDup 1 3 6 8)
theorem t100657_ok : checkTreeNode 12 85 11 [1,8,7,0,3,0,5,10,0,4,2] [] [] t100657 = true := by
  decide +kernel
def t100656 : CertTree := (.conflictDup 1 3 5 7)
theorem t100656_ok : checkTreeNode 12 85 11 [1,8,7,0,3,10,5,0,0,4,2] [] [] t100656 = true := by
  decide +kernel
def t100655 : CertTree := (.branch false t139347 [(5,t139348),(7,t139349),(8,t139350)])
theorem t100655_ok : checkTreeNode 12 85 11 [1,8,7,10,3,0,5,0,0,4,2] [] [] t100655 = true := by
  dsimp only [t100655, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t139347_ok,t139348_ok,t139349_ok,t139350_ok]
  decide +kernel
def t100654 : CertTree := (.dual 48 [(2,p 0xbae5a0e4c831478c41852082902),(1,p 0xbae4a0e44731468a41842082102),(2,p 0xbae420e44731468841842082102),(3,p 0xba2420e3c63142908),(1,p 0x1084063182108)] [])
theorem t100654_ok : checkTreeNode 12 85 11 [1,8,7,0,3,0,5,0,0,4,2] [10] [] t100654 = true := by
  decide +kernel
def t62786 : CertTree := (.dual 9999 [(278,p 0x890628d1483122082),(833,p 0x88e628d1483122082),(278,p 0x88e628b14830e1882),(555,p 0x1e318a14840e1882)] [])
theorem t62786_ok : checkTreeNode 12 85 10 [1,0,8,0,3,0,5,9,7,4,2] [] [] t62786 = true := by
  decide +kernel
def t62785 : CertTree := (.branch false t100686 [(1,t100687),(3,t100688),(7,t100689)])
theorem t62785_ok : checkTreeNode 12 85 10 [1,0,8,0,3,9,5,0,7,4,2] [] [] t62785 = true := by
  dsimp only [t62785, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t100686_ok,t100687_ok,t100688_ok,t100689_ok]
  decide +kernel
def t62784 : CertTree := (.branch false t100682 [(1,t100683),(5,t100684),(7,t100685)])
theorem t62784_ok : checkTreeNode 12 85 10 [1,0,8,9,3,0,5,0,7,4,2] [] [] t62784 = true := by
  dsimp only [t62784, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t100682_ok,t100683_ok,t100684_ok,t100685_ok]
  decide +kernel
def t62783 : CertTree := (.advance 0 2 t100681)
theorem t62783_ok : checkTreeNode 12 85 10 [1,9,8,0,3,0,5,0,7,4,2] [] [] t62783 = true := by
  dsimp only [t62783, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t100681_ok]
  decide +kernel
def t62782 : CertTree := (.dual 48 [(2,p 0x5cb41c990628f1883162882),(1,p 0x5c941c88e628d1483122082),(2,p 0x5c841c88e628d1083122082),(3,p 0x1121071e318a14840e1882),(1,p 0x8420318c10840a1082)] [])
theorem t62782_ok : checkTreeNode 12 85 10 [1,0,8,0,3,0,5,0,7,4,2] [9] [] t62782 = true := by
  decide +kernel
def t62781 : CertTree := (.branch false t100676 [(2,t100677),(3,t100678),(5,t100679),(7,t100680)])
theorem t62781_ok : checkTreeNode 12 85 10 [1,8,0,0,3,0,5,0,7,4,2] [] [] t62781 = true := by
  dsimp only [t62781, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t100676_ok,t100677_ok,t100678_ok,t100679_ok,t100680_ok]
  decide +kernel
def t62780 : CertTree := (.dual 9999 [(278,p 0x890628d1483122082),(833,p 0x88e628d1483122082),(278,p 0x88e628b14830e1882),(555,p 0x1e318a14840e1882)] [])
theorem t62780_ok : checkTreeNode 12 85 10 [1,0,8,0,3,0,5,7,9,4,2] [] [] t62780 = true := by
  decide +kernel
def t62779 : CertTree := (.conflictDup 4 6 6 8)
theorem t62779_ok : checkTreeNode 12 85 10 [1,0,8,0,3,9,5,7,0,4,2] [] [] t62779 = true := by
  decide +kernel
def t62778 : CertTree := (.conflictDup 3 5 6 8)
theorem t62778_ok : checkTreeNode 12 85 10 [1,0,8,9,3,0,5,7,0,4,2] [] [] t62778 = true := by
  decide +kernel
def t62777 : CertTree := (.advance 0 2 t100675)
theorem t62777_ok : checkTreeNode 12 85 10 [1,9,8,0,3,0,5,7,0,4,2] [] [] t62777 = true := by
  dsimp only [t62777, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t100675_ok]
  decide +kernel
def t62776 : CertTree := (.dual 48 [(2,p 0xb96940b49c990628f1883162882),(1,p 0xb96940949c88e628d1483122082),(2,p 0x5cb4a088e628d1083122082),(3,p 0x2d291e318a14840e1882),(1,p 0x318c10840a1082)] [])
theorem t62776_ok : checkTreeNode 12 85 10 [1,0,8,0,3,0,5,7,0,4,2] [9] [] t62776 = true := by
  decide +kernel
def t62775 : CertTree := (.branch false t100670 [(2,t100671),(3,t100672),(5,t100673),(8,t100674)])
theorem t62775_ok : checkTreeNode 12 85 10 [1,8,0,0,3,0,5,7,0,4,2] [] [] t62775 = true := by
  dsimp only [t62775, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t100670_ok,t100671_ok,t100672_ok,t100673_ok,t100674_ok]
  decide +kernel
def t62774 : CertTree := (.conflictDup 4 7 8 11)
theorem t62774_ok : checkTreeNode 12 85 10 [1,0,8,0,3,7,5,0,9,4,2] [] [] t62774 = true := by
  decide +kernel
def t62773 : CertTree := (.dual 9999 [(597,p 0x5cb4a05a4e2d2616929120831a3082),(149,p 0x5cb4a04a4e18840e1882),(1194,p 0xa1082)] [])
theorem t62773_ok : checkTreeNode 12 85 10 [1,0,8,0,3,7,5,9,0,4,2] [] [] t62773 = true := by
  decide +kernel
def t62772 : CertTree := (.conflictDup 3 5 5 7)
theorem t62772_ok : checkTreeNode 12 85 10 [1,0,8,9,3,7,5,0,0,4,2] [] [] t62772 = true := by
  decide +kernel
def t62771 : CertTree := (.conflictDup 0 2 4 6)
theorem t62771_ok : checkTreeNode 12 85 10 [1,9,8,0,3,7,5,0,0,4,2] [] [] t62771 = true := by
  decide +kernel
def t62770 : CertTree := (.dual 48 [(2,p 0xbae5a0e250610828f1883162882),(1,p 0x5d7250710830d1483122082),(2,p 0x5d7210710830d1083122082),(3,p 0xba2420e14840e1882),(1,p 0x421010840a1082)] [])
theorem t62770_ok : checkTreeNode 12 85 10 [1,0,8,0,3,7,5,0,0,4,2] [9] [] t62770 = true := by
  decide +kernel
def t62769 : CertTree := (.conflictDup 6 8 8 11)
theorem t62769_ok : checkTreeNode 12 85 10 [1,0,0,7,3,0,5,9,8,4,2] [] [] t62769 = true := by
  decide +kernel
def t62768 : CertTree := (.conflictDup 5 7 8 11)
theorem t62768_ok : checkTreeNode 12 85 10 [1,0,0,7,3,9,5,0,8,4,2] [] [] t62768 = true := by
  decide +kernel
def t62767 : CertTree := (.dual 20 [(1,p 0x2e5a0e44731439881cc3162882),(1,p 0x2e5a0e447314398818c3162882),(1,p 0x890838f18c50e1882)] [])
theorem t62767_ok : checkTreeNode 12 85 10 [1,0,9,7,3,0,5,0,8,4,2] [] [] t62767 = true := by
  decide +kernel
def t62766 : CertTree := (.conflictDup 0 2 3 5)
theorem t62766_ok : checkTreeNode 12 85 10 [1,9,0,7,3,0,5,0,8,4,2] [] [] t62766 = true := by
  decide +kernel
def t62765 : CertTree := (.dual 48 [(2,p 0x5cb41c99062873106962882),(1,p 0x5c941c88e62863105922082),(2,p 0x5c841c88e62863104922082),(3,p 0x22420e3c631438e1882),(1,p 0x421018c60a1082)] [])
theorem t62765_ok : checkTreeNode 12 85 10 [1,0,0,7,3,0,5,0,8,4,2] [9] [] t62765 = true := by
  decide +kernel
def t62764 : CertTree := (.advance 3 5 t100669)
theorem t62764_ok : checkTreeNode 12 85 10 [1,8,0,7,3,0,5,0,0,4,2] [] [] t62764 = true := by
  dsimp only [t62764, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t100669_ok]
  decide +kernel
def t62763 : CertTree := (.conflictDup 6 8 8 11)
theorem t62763_ok : checkTreeNode 12 85 10 [1,0,7,0,3,0,5,9,8,4,2] [] [] t62763 = true := by
  decide +kernel
def t62762 : CertTree := (.conflictDup 5 7 8 11)
theorem t62762_ok : checkTreeNode 12 85 10 [1,0,7,0,3,9,5,0,8,4,2] [] [] t62762 = true := by
  decide +kernel
def t62761 : CertTree := (.conflictDup 3 5 8 10)
theorem t62761_ok : checkTreeNode 12 85 10 [1,0,7,9,3,0,5,0,8,4,2] [] [] t62761 = true := by
  decide +kernel
def t62760 : CertTree := (.advance 0 2 t100668)
theorem t62760_ok : checkTreeNode 12 85 10 [1,9,7,0,3,0,5,0,8,4,2] [] [] t62760 = true := by
  dsimp only [t62760, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t100668_ok]
  decide +kernel
def t62759 : CertTree := (.dual 48 [(2,p 0x5cb41c990628f1883162882),(1,p 0x5c941c88e628d1483122082),(2,p 0x5c841c88e628d1083122082),(3,p 0x1121071e318a14840e1882),(1,p 0x8420318c10840a1082)] [])
theorem t62759_ok : checkTreeNode 12 85 10 [1,0,7,0,3,0,5,0,8,4,2] [9] [] t62759 = true := by
  decide +kernel
def t62758 : CertTree := (.conflictDup 6 8 8 10)
theorem t62758_ok : checkTreeNode 12 85 10 [1,0,7,0,3,0,5,8,9,4,2] [] [] t62758 = true := by
  decide +kernel
def t62757 : CertTree := (.branch false t100664 [(1,t100665),(3,t100666),(8,t100667)])
theorem t62757_ok : checkTreeNode 12 85 10 [1,0,7,0,3,9,5,8,0,4,2] [] [] t62757 = true := by
  dsimp only [t62757, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t100664_ok,t100665_ok,t100666_ok,t100667_ok]
  decide +kernel
def t62756 : CertTree := (.dual 10000 [(1111,p 0x5cb4a05a4e448314398818c3162882),(556,p 0xa1082)] [])
theorem t62756_ok : checkTreeNode 12 85 10 [1,0,7,9,3,0,5,8,0,4,2] [] [] t62756 = true := by
  decide +kernel
def t62755 : CertTree := (.advance 0 2 t100663)
theorem t62755_ok : checkTreeNode 12 85 10 [1,9,7,0,3,0,5,8,0,4,2] [] [] t62755 = true := by
  dsimp only [t62755, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t100663_ok]
  decide +kernel
def t62754 : CertTree := (.dual 48 [(2,p 0xb96940b49c990628f1883162882),(1,p 0xb96940949c88e628d1483122082),(2,p 0x5cb4a088e628d1083122082),(3,p 0x2d291e318a14840e1882),(1,p 0x318c10840a1082)] [])
theorem t62754_ok : checkTreeNode 12 85 10 [1,0,7,0,3,0,5,8,0,4,2] [9] [] t62754 = true := by
  decide +kernel
def t62753 : CertTree := (.conflictDup 5 7 8 10)
theorem t62753_ok : checkTreeNode 12 85 10 [1,0,7,0,3,8,5,0,9,4,2] [] [] t62753 = true := by
  decide +kernel
def t62752 : CertTree := (.branch false t100659 [(1,t100660),(3,t100661),(8,t100662)])
theorem t62752_ok : checkTreeNode 12 85 10 [1,0,7,0,3,8,5,9,0,4,2] [] [] t62752 = true := by
  dsimp only [t62752, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t100659_ok,t100660_ok,t100661_ok,t100662_ok]
  decide +kernel
def t62751 : CertTree := (.conflictDup 2 4 4 7)
theorem t62751_ok : checkTreeNode 12 85 10 [1,0,7,9,3,8,5,0,0,4,2] [] [] t62751 = true := by
  decide +kernel
def t62750 : CertTree := (.conflictDup 1 3 4 7)
theorem t62750_ok : checkTreeNode 12 85 10 [1,9,7,0,3,8,5,0,0,4,2] [] [] t62750 = true := by
  decide +kernel
def t62749 : CertTree := (.dual 48 [(2,p 0xbae5a0e250610828f1883162882),(1,p 0x5d7250710830d1483122082),(2,p 0x5d7210710830d1083122082),(3,p 0xba2420e14840e1882),(1,p 0x421010840a1082)] [])
theorem t62749_ok : checkTreeNode 12 85 10 [1,0,7,0,3,8,5,0,0,4,2] [9] [] t62749 = true := by
  decide +kernel
def t62748 : CertTree := (.branch false t100654 [(3,t100655),(5,t100656),(7,t100657),(8,t100658)])
theorem t62748_ok : checkTreeNode 12 85 10 [1,8,7,0,3,0,5,0,0,4,2] [] [] t62748 = true := by
  dsimp only [t62748, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t100654_ok,t100655_ok,t100656_ok,t100657_ok,t100658_ok]
  decide +kernel
def t33459 : CertTree := (.conflictDup 6 8 8 11)
theorem t33459_ok : checkTreeNode 12 85 9 [1,0,0,0,3,0,5,8,7,4,2] [] [] t33459 = true := by
  decide +kernel
def t33458 : CertTree := (.conflictDup 5 7 8 11)
theorem t33458_ok : checkTreeNode 12 85 9 [1,0,0,0,3,8,5,0,7,4,2] [] [] t33458 = true := by
  decide +kernel
def t33457 : CertTree := (.conflictDup 3 5 8 10)
theorem t33457_ok : checkTreeNode 12 85 9 [1,0,0,8,3,0,5,0,7,4,2] [] [] t33457 = true := by
  decide +kernel
def t33456 : CertTree := (.branch false t62782 [(1,t62783),(3,t62784),(5,t62785),(7,t62786)])
theorem t33456_ok : checkTreeNode 12 85 9 [1,0,8,0,3,0,5,0,7,4,2] [] [] t33456 = true := by
  dsimp only [t33456, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t62782_ok,t62783_ok,t62784_ok,t62785_ok,t62786_ok]
  decide +kernel
def t33455 : CertTree := (.advance 0 2 t62781)
theorem t33455_ok : checkTreeNode 12 85 9 [1,8,0,0,3,0,5,0,7,4,2] [] [] t33455 = true := by
  dsimp only [t33455, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t62781_ok]
  decide +kernel
def t33454 : CertTree := (.dual 48 [(2,p 0xb96839320c51e6962882),(1,p 0xb9283911cc51a5922082),(2,p 0xb9083911cc51a4922082),(3,p 0x890838f18c51638e1882),(1,p 0x8420318c10840a1082)] [])
theorem t33454_ok : checkTreeNode 12 85 9 [1,0,0,0,3,0,5,0,7,4,2] [8] [] t33454 = true := by
  decide +kernel
def t33453 : CertTree := (.conflictDup 6 8 8 10)
theorem t33453_ok : checkTreeNode 12 85 9 [1,0,0,0,3,0,5,7,8,4,2] [] [] t33453 = true := by
  decide +kernel
def t33452 : CertTree := (.dual 9998 [(385,p 0xb96940b49c5a4c2525227962882),(384,p 0xb96940b49c5a4c2525226962882),(385,p 0x1238a1082),(1538,p 0x38a1082)] [])
theorem t33452_ok : checkTreeNode 12 85 9 [1,0,0,0,3,8,5,7,0,4,2] [] [] t33452 = true := by
  decide +kernel
def t33451 : CertTree := (.dual 9 [(1,p 0xb96940b49c89062883105962882)] [])
theorem t33451_ok : checkTreeNode 12 85 9 [1,0,0,8,3,0,5,7,0,4,2] [] [] t33451 = true := by
  decide +kernel
def t33450 : CertTree := (.branch false t62776 [(1,t62777),(3,t62778),(5,t62779),(8,t62780)])
theorem t33450_ok : checkTreeNode 12 85 9 [1,0,8,0,3,0,5,7,0,4,2] [] [] t33450 = true := by
  dsimp only [t33450, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t62776_ok,t62777_ok,t62778_ok,t62779_ok,t62780_ok]
  decide +kernel
def t33449 : CertTree := (.advance 0 2 t62775)
theorem t33449_ok : checkTreeNode 12 85 9 [1,8,0,0,3,0,5,7,0,4,2] [] [] t33449 = true := by
  dsimp only [t33449, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t62775_ok]
  decide +kernel
def t33448 : CertTree := (.dual 48 [(2,p 0x172d2816939320c51e6962882),(1,p 0x172d281293911cc51a5922082),(2,p 0xb9694111cc51a4922082),(3,p 0x16948f18c51638e1882),(1,p 0x318c10840a1082)] [])
theorem t33448_ok : checkTreeNode 12 85 9 [1,0,0,0,3,0,5,7,0,4,2] [8] [] t33448 = true := by
  decide +kernel
def t33447 : CertTree := (.conflictDup 5 7 8 10)
theorem t33447_ok : checkTreeNode 12 85 9 [1,0,0,0,3,7,5,0,8,4,2] [] [] t33447 = true := by
  decide +kernel
def t33446 : CertTree := (.dual 9998 [(385,p 0xb96940b49c5a4c2525227962882),(384,p 0xb96940b49c5a4c2525226962882),(385,p 0x1238a1082),(1538,p 0x38a1082)] [])
theorem t33446_ok : checkTreeNode 12 85 9 [1,0,0,0,3,7,5,8,0,4,2] [] [] t33446 = true := by
  decide +kernel
def t33445 : CertTree := (.dual 9998 [(403,p 0xbae5a0e290610828841079a3082),(242,p 0x2e99083884185922082),(1532,p 0x1744841c48a1082),(726,p 0x21080a1082)] [])
theorem t33445_ok : checkTreeNode 12 85 9 [1,0,0,8,3,7,5,0,0,4,2] [] [] t33445 = true := by
  decide +kernel
def t33444 : CertTree := (.branch false t62770 [(1,t62771),(3,t62772),(7,t62773),(8,t62774)])
theorem t33444_ok : checkTreeNode 12 85 9 [1,0,8,0,3,7,5,0,0,4,2] [] [] t33444 = true := by
  dsimp only [t33444, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t62770_ok,t62771_ok,t62772_ok,t62773_ok,t62774_ok]
  decide +kernel
def t33443 : CertTree := (.dual 4 [(1,p 0x2e890838b1c318818c2),(1,p 0x4d121071618c6)] [])
theorem t33443_ok : checkTreeNode 12 85 9 [1,8,0,0,3,7,5,0,0,4,2] [] [] t33443 = true := by
  decide +kernel
def t33442 : CertTree := (.dual 48 [(2,p 0x175cb41c4a0c21051e6962882),(1,p 0xbae4a0e21061a5922082),(2,p 0xbae420e21061a4922082),(3,p 0x5d121071638e1882),(1,p 0x421010840a1082)] [])
theorem t33442_ok : checkTreeNode 12 85 9 [1,0,0,0,3,7,5,0,0,4,2] [8] [] t33442 = true := by
  decide +kernel
def t33441 : CertTree := (.branch false t62765 [(1,t62766),(2,t62767),(5,t62768),(7,t62769)])
theorem t33441_ok : checkTreeNode 12 85 9 [1,0,0,7,3,0,5,0,8,4,2] [] [] t33441 = true := by
  dsimp only [t33441, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t62765_ok,t62766_ok,t62767_ok,t62768_ok,t62769_ok]
  decide +kernel
def t33440 : CertTree := (.dual 9 [(1,p 0xb96940b49c89062883105962882)] [])
theorem t33440_ok : checkTreeNode 12 85 9 [1,0,0,7,3,0,5,8,0,4,2] [] [] t33440 = true := by
  decide +kernel
def t33439 : CertTree := (.dual 9998 [(403,p 0xbae5a0e290610828841079a3082),(242,p 0x2e99083884185922082),(1532,p 0x1744841c48a1082),(726,p 0x21080a1082)] [])
theorem t33439_ok : checkTreeNode 12 85 9 [1,0,0,7,3,8,5,0,0,4,2] [] [] t33439 = true := by
  decide +kernel
def t33438 : CertTree := (.dual 8 [(1,p 0xbae520e447314398818c3162882)] [])
theorem t33438_ok : checkTreeNode 12 85 9 [1,0,8,7,3,0,5,0,0,4,2] [] [] t33438 = true := by
  decide +kernel
def t33437 : CertTree := (.advance 0 2 t62764)
theorem t33437_ok : checkTreeNode 12 85 9 [1,8,0,7,3,0,5,0,0,4,2] [] [] t33437 = true := by
  dsimp only [t33437, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t62764_ok]
  decide +kernel
def t33436 : CertTree := (.dual 48 [(2,p 0x175cb41c99062873106962882),(1,p 0x175c941c88e62863105922082),(2,p 0x175c841c88e62863104922082),(3,p 0xba2420e3c631438e1882),(1,p 0x421018c60a1082)] [])
theorem t33436_ok : checkTreeNode 12 85 9 [1,0,0,7,3,0,5,0,0,4,2] [8] [] t33436 = true := by
  decide +kernel
def t33435 : CertTree := (.branch false t62759 [(1,t62760),(3,t62761),(5,t62762),(7,t62763)])
theorem t33435_ok : checkTreeNode 12 85 9 [1,0,7,0,3,0,5,0,8,4,2] [] [] t33435 = true := by
  dsimp only [t33435, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t62759_ok,t62760_ok,t62761_ok,t62762_ok,t62763_ok]
  decide +kernel
def t33434 : CertTree := (.branch false t62754 [(1,t62755),(3,t62756),(5,t62757),(8,t62758)])
theorem t33434_ok : checkTreeNode 12 85 9 [1,0,7,0,3,0,5,8,0,4,2] [] [] t33434 = true := by
  dsimp only [t33434, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t62754_ok,t62755_ok,t62756_ok,t62757_ok,t62758_ok]
  decide +kernel
def t33433 : CertTree := (.branch false t62749 [(1,t62750),(3,t62751),(7,t62752),(8,t62753)])
theorem t33433_ok : checkTreeNode 12 85 9 [1,0,7,0,3,8,5,0,0,4,2] [] [] t33433 = true := by
  dsimp only [t33433, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t62749_ok,t62750_ok,t62751_ok,t62752_ok,t62753_ok]
  decide +kernel
def t33432 : CertTree := (.dual 8 [(1,p 0xbae520e447314398818c3162882)] [])
theorem t33432_ok : checkTreeNode 12 85 9 [1,0,7,8,3,0,5,0,0,4,2] [] [] t33432 = true := by
  decide +kernel
def t33431 : CertTree := (.advance 0 2 t62748)
theorem t33431_ok : checkTreeNode 12 85 9 [1,8,7,0,3,0,5,0,0,4,2] [] [] t33431 = true := by
  dsimp only [t33431, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t62748_ok]
  decide +kernel
def t33430 : CertTree := (.dual 48 [(2,p 0x175cb41c990628f1883162882),(1,p 0x175c941c88e628d1483122082),(2,p 0x175c841c88e628d1083122082),(3,p 0x5d121071e318a14840e1882),(1,p 0x8420318c10840a1082)] [])
theorem t33430_ok : checkTreeNode 12 85 9 [1,0,7,0,3,0,5,0,0,4,2] [8] [] t33430 = true := by
  decide +kernel
def t16823 : CertTree := (.dual 48 [(2,p 0x2e5a505d320c51e6962882),(1,p 0x2e5a504d11cc51a5922082),(2,p 0x2e5a504511cc51a4922082),(3,p 0x5a5244f18c51638e1882),(1,p 0x1e318c10840a1082)] [])
theorem t16823_ok : checkTreeNode 12 85 8 [1,0,0,0,3,0,0,5,0,4,2] [7] [] t16823 = true := by
  decide +kernel
def t16822 : CertTree := (.branch false t33454 [(1,t33455),(2,t33456),(3,t33457),(5,t33458),(7,t33459)])
theorem t16822_ok : checkTreeNode 12 85 8 [1,0,0,0,3,0,5,0,7,4,2] [] [] t16822 = true := by
  dsimp only [t16822, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t33454_ok,t33455_ok,t33456_ok,t33457_ok,t33458_ok,t33459_ok]
  decide +kernel
def t16821 : CertTree := (.branch false t33448 [(1,t33449),(2,t33450),(3,t33451),(5,t33452),(8,t33453)])
theorem t16821_ok : checkTreeNode 12 85 8 [1,0,0,0,3,0,5,7,0,4,2] [] [] t16821 = true := by
  dsimp only [t16821, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t33448_ok,t33449_ok,t33450_ok,t33451_ok,t33452_ok,t33453_ok]
  decide +kernel
def t16820 : CertTree := (.branch false t33442 [(1,t33443),(2,t33444),(3,t33445),(7,t33446),(8,t33447)])
theorem t16820_ok : checkTreeNode 12 85 8 [1,0,0,0,3,7,5,0,0,4,2] [] [] t16820 = true := by
  dsimp only [t16820, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t33442_ok,t33443_ok,t33444_ok,t33445_ok,t33446_ok,t33447_ok]
  decide +kernel
def t16819 : CertTree := (.branch false t33436 [(1,t33437),(2,t33438),(5,t33439),(7,t33440),(8,t33441)])
theorem t16819_ok : checkTreeNode 12 85 8 [1,0,0,7,3,0,5,0,0,4,2] [] [] t16819 = true := by
  dsimp only [t16819, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t33436_ok,t33437_ok,t33438_ok,t33439_ok,t33440_ok,t33441_ok]
  decide +kernel
def t16818 : CertTree := (.branch false t33430 [(1,t33431),(3,t33432),(5,t33433),(7,t33434),(8,t33435)])
theorem t16818_ok : checkTreeNode 12 85 8 [1,0,7,0,3,0,5,0,0,4,2] [] [] t16818 = true := by
  dsimp only [t16818, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t33430_ok,t33431_ok,t33432_ok,t33433_ok,t33434_ok,t33435_ok]
  decide +kernel
end Pure12L85
