import Pure12L85C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000

namespace Pure12L85
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge
open LeapsInBounds.Golomb
def t211029 : CertTree := (.conflictDup 0 5 7 10)
theorem t211029_ok : checkTreeNode 12 85 18 [1,5,4,17,3,13,8,7,11,12,2] [] [] t211029 = true := by
  decide +kernel
def t211028 : CertTree := (.dual 48 [(2,p 0x78c41852082902),(1,p 0x68a41842082102),(2,p 0x68841842082102),(3,p 0x2908),(1,p 0x2108)] [])
theorem t211028_ok : checkTreeNode 12 85 18 [1,5,4,0,3,13,8,7,11,12,2] [17] [] t211028 = true := by
  decide +kernel
def t210581 : CertTree := (.branch false t211028 [(3,t211029)])
theorem t210581_ok : checkTreeNode 12 85 17 [1,5,4,0,3,13,8,7,11,12,2] [] [] t210581 = true := by
  dsimp only [t210581, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t211028_ok,t211029_ok]
  decide +kernel
def t210580 : CertTree := (.conflictDup 1 4 8 11)
theorem t210580_ok : checkTreeNode 12 85 17 [1,5,4,16,3,14,7,8,12,11,2] [] [] t210580 = true := by
  decide +kernel
def t210579 : CertTree := (.dual 48 [(2,p 0x78c41852082902),(1,p 0x68a41842082102),(2,p 0x68841842082102),(3,p 0x2908),(1,p 0x2108)] [])
theorem t210579_ok : checkTreeNode 12 85 17 [1,5,4,0,3,14,7,8,12,11,2] [16] [] t210579 = true := by
  decide +kernel
def t209278 : CertTree := (.advance 4 6 t210581)
theorem t209278_ok : checkTreeNode 12 85 16 [1,5,4,0,3,13,8,7,11,12,2] [] [] t209278 = true := by
  dsimp only [t209278, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t210581_ok]
  decide +kernel
def t209277 : CertTree := (.branch false t210579 [(3,t210580)])
theorem t209277_ok : checkTreeNode 12 85 16 [1,5,4,0,3,14,7,8,12,11,2] [] [] t209277 = true := by
  dsimp only [t209277, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t210579_ok,t210580_ok]
  decide +kernel
def t205239 : CertTree := (.advance 6 8 t209278)
theorem t205239_ok : checkTreeNode 12 85 15 [1,5,4,0,3,13,8,7,11,12,2] [] [] t205239 = true := by
  dsimp only [t205239, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t209278_ok]
  decide +kernel
def t205238 : CertTree := (.advance 6 8 t209277)
theorem t205238_ok : checkTreeNode 12 85 15 [1,5,4,0,3,14,7,8,12,11,2] [] [] t205238 = true := by
  dsimp only [t205238, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t209277_ok]
  decide +kernel
def t205237 : CertTree := (.conflictDup 1 4 8 10)
theorem t205237_ok : checkTreeNode 12 85 15 [1,5,4,14,3,0,7,8,12,11,2] [] [] t205237 = true := by
  decide +kernel
def t205236 : CertTree := (.dual 48 [(2,p 0x4c831478c41852082902),(1,p 0x44731468a41842082102),(2,p 0x44731468841842082102),(3,p 0x3c63142908),(1,p 0x63182108)] [])
theorem t205236_ok : checkTreeNode 12 85 15 [1,5,4,0,3,0,7,8,12,11,2] [14] [] t205236 = true := by
  decide +kernel
def t194552 : CertTree := (.conflictDup 4 7 8 11)
theorem t194552_ok : checkTreeNode 12 85 14 [1,10,4,0,3,5,13,6,12,7,2] [] [] t194552 = true := by
  decide +kernel
def t194551 : CertTree := (.conflictDup 3 6 8 11)
theorem t194551_ok : checkTreeNode 12 85 14 [1,10,4,13,3,5,0,6,12,7,2] [] [] t194551 = true := by
  decide +kernel
def t194550 : CertTree := (.dual 48 [(2,p 0xb92730839478c41852082902),(1,p 0x990730739468a41842082102),(2,p 0x890730739468841842082102),(3,p 0x4473982908),(1,p 0x739c2108)] [])
theorem t194550_ok : checkTreeNode 12 85 14 [1,10,4,0,3,5,0,6,12,7,2] [13] [] t194550 = true := by
  decide +kernel
def t194549 : CertTree := (.conflictDup 4 7 8 10)
theorem t194549_ok : checkTreeNode 12 85 14 [1,10,4,0,3,5,12,6,13,7,2] [] [] t194549 = true := by
  decide +kernel
def t194548 : CertTree := (.conflictDup 2 4 5 7)
theorem t194548_ok : checkTreeNode 12 85 14 [1,10,4,13,3,5,12,6,0,7,2] [] [] t194548 = true := by
  decide +kernel
def t194547 : CertTree := (.dual 48 [(2,p 0x172d2816938949878c41852082902),(1,p 0xb96940949c68a41842082102),(2,p 0x5cb4a068841842082102),(3,p 0xb4a42908),(1,p 0x2108)] [])
theorem t194547_ok : checkTreeNode 12 85 14 [1,10,4,0,3,5,12,6,0,7,2] [13] [] t194547 = true := by
  decide +kernel
def t194546 : CertTree := (.conflictDup 4 6 9 11)
theorem t194546_ok : checkTreeNode 12 85 14 [1,5,4,0,3,12,8,11,7,13,2] [] [] t194546 = true := by
  decide +kernel
def t194545 : CertTree := (.conflictDup 0 5 6 9)
theorem t194545_ok : checkTreeNode 12 85 14 [1,5,4,13,3,12,8,11,7,0,2] [] [] t194545 = true := by
  decide +kernel
def t194544 : CertTree := (.dual 48 [(2,p 0x172d4916a40b51c78c41852082902),(1,p 0xb96a48b52068a41842082102),(2,p 0xb96a48b52068841842082102),(3,p 0x5cb5242908),(1,p 0xb5282108)] [])
theorem t194544_ok : checkTreeNode 12 85 14 [1,5,4,0,3,12,8,11,7,0,2] [13] [] t194544 = true := by
  decide +kernel
def t194543 : CertTree := (.conflictDup 4 7 7 10)
theorem t194543_ok : checkTreeNode 12 85 14 [1,5,4,0,3,13,11,7,8,12,2] [] [] t194543 = true := by
  decide +kernel
def t194542 : CertTree := (.conflictDup 1 4 8 11)
theorem t194542_ok : checkTreeNode 12 85 14 [1,5,4,13,3,0,11,7,8,12,2] [] [] t194542 = true := by
  decide +kernel
def t194541 : CertTree := (.dual 48 [(2,p 0x4c831478c41852082902),(1,p 0x44731468a41842082102),(2,p 0x44731468841842082102),(3,p 0x3c63142908),(1,p 0x63182108)] [])
theorem t194541_ok : checkTreeNode 12 85 14 [1,5,4,0,3,0,11,7,8,12,2] [13] [] t194541 = true := by
  decide +kernel
def t194540 : CertTree := (.advance 9 11 t205239)
theorem t194540_ok : checkTreeNode 12 85 14 [1,5,4,0,3,13,8,7,11,12,2] [] [] t194540 = true := by
  dsimp only [t194540, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t205239_ok]
  decide +kernel
def t194539 : CertTree := (.conflictDup 1 5 8 11)
theorem t194539_ok : checkTreeNode 12 85 14 [1,5,4,13,3,0,8,7,11,12,2] [] [] t194539 = true := by
  decide +kernel
def t194538 : CertTree := (.dual 48 [(2,p 0x4c831478c41852082902),(1,p 0x44731468a41842082102),(2,p 0x44731468841842082102),(3,p 0x3c63142908),(1,p 0x63182108)] [])
theorem t194538_ok : checkTreeNode 12 85 14 [1,5,4,0,3,0,8,7,11,12,2] [13] [] t194538 = true := by
  decide +kernel
def t194537 : CertTree := (.conflictDup 5 7 8 10)
theorem t194537_ok : checkTreeNode 12 85 14 [1,5,4,0,3,13,7,11,8,12,2] [] [] t194537 = true := by
  decide +kernel
def t194536 : CertTree := (.conflictDup 1 4 8 11)
theorem t194536_ok : checkTreeNode 12 85 14 [1,5,4,13,3,0,7,11,8,12,2] [] [] t194536 = true := by
  decide +kernel
def t194535 : CertTree := (.dual 48 [(2,p 0x4c831478c41852082902),(1,p 0x44731468a41842082102),(2,p 0x44731468841842082102),(3,p 0x3c63142908),(1,p 0x63182108)] [])
theorem t194535_ok : checkTreeNode 12 85 14 [1,5,4,0,3,0,7,11,8,12,2] [13] [] t194535 = true := by
  decide +kernel
def t194534 : CertTree := (.conflictDup 4 7 8 10)
theorem t194534_ok : checkTreeNode 12 85 14 [1,5,4,0,3,11,7,12,8,13,2] [] [] t194534 = true := by
  decide +kernel
def t194533 : CertTree := (.conflictDup 2 5 7 9)
theorem t194533_ok : checkTreeNode 12 85 14 [1,5,4,13,3,11,7,12,8,0,2] [] [] t194533 = true := by
  decide +kernel
def t194532 : CertTree := (.dual 48 [(2,p 0x172d4916a40b51c78c41852082902),(1,p 0xb96a48b52068a41842082102),(2,p 0xb96a48b52068841842082102),(3,p 0x5cb5242908),(1,p 0xb5282108)] [])
theorem t194532_ok : checkTreeNode 12 85 14 [1,5,4,0,3,11,7,12,8,0,2] [13] [] t194532 = true := by
  decide +kernel
def t194531 : CertTree := (.branch false t205236 [(3,t205237),(5,t205238)])
theorem t194531_ok : checkTreeNode 12 85 14 [1,5,4,0,3,0,7,8,12,11,2] [] [] t194531 = true := by
  dsimp only [t194531, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t205236_ok,t205237_ok,t205238_ok]
  decide +kernel
def t194530 : CertTree := (.conflictDup 4 7 8 10)
theorem t194530_ok : checkTreeNode 12 85 14 [1,5,4,0,3,13,7,8,11,12,2] [] [] t194530 = true := by
  decide +kernel
def t194529 : CertTree := (.conflictDup 1 5 8 11)
theorem t194529_ok : checkTreeNode 12 85 14 [1,5,4,13,3,0,7,8,11,12,2] [] [] t194529 = true := by
  decide +kernel
def t194528 : CertTree := (.dual 48 [(2,p 0x4c831478c41852082902),(1,p 0x44731468a41842082102),(2,p 0x44731468841842082102),(3,p 0x3c63142908),(1,p 0x63182108)] [])
theorem t194528_ok : checkTreeNode 12 85 14 [1,5,4,0,3,0,7,8,11,12,2] [13] [] t194528 = true := by
  decide +kernel
def t173024 : CertTree := (.branch false t194550 [(3,t194551),(6,t194552)])
theorem t173024_ok : checkTreeNode 12 85 13 [1,10,4,0,3,5,0,6,12,7,2] [] [] t173024 = true := by
  dsimp only [t173024, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t194550_ok,t194551_ok,t194552_ok]
  decide +kernel
def t173023 : CertTree := (.branch false t194547 [(3,t194548),(8,t194549)])
theorem t173023_ok : checkTreeNode 12 85 13 [1,10,4,0,3,5,12,6,0,7,2] [] [] t173023 = true := by
  dsimp only [t173023, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t194547_ok,t194548_ok,t194549_ok]
  decide +kernel
def t173022 : CertTree := (.conflictDup 0 3 3 5)
theorem t173022_ok : checkTreeNode 12 85 13 [1,10,4,12,3,5,0,6,0,7,2] [] [] t173022 = true := by
  decide +kernel
def t173021 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839478c41852082902),(1,p 0x5cb4a0990730739468a41842082102),(2,p 0x5cb4a0890730739468841842082102),(3,p 0x5a524473982908),(1,p 0x739c2108)] [])
theorem t173021_ok : checkTreeNode 12 85 13 [1,10,4,0,3,5,0,6,0,7,2] [12] [] t173021 = true := by
  decide +kernel
def t173020 : CertTree := (.conflictDup 6 8 8 10)
theorem t173020_ok : checkTreeNode 12 85 13 [1,5,4,0,3,0,11,8,7,12,2] [] [] t173020 = true := by
  decide +kernel
def t173019 : CertTree := (.conflictDup 4 6 7 9)
theorem t173019_ok : checkTreeNode 12 85 13 [1,5,4,0,3,12,11,8,7,0,2] [] [] t173019 = true := by
  decide +kernel
def t173018 : CertTree := (.conflictDup 3 5 7 9)
theorem t173018_ok : checkTreeNode 12 85 13 [1,5,4,12,3,0,11,8,7,0,2] [] [] t173018 = true := by
  decide +kernel
def t173017 : CertTree := (.dual 48 [(2,p 0xb96a48b5205a8e4c831478c41852082902),(1,p 0x5cb5245a9044731468a41842082102),(2,p 0x5cb5245a9044731468841842082102),(3,p 0x2e5a923c63142908),(1,p 0x16a5063182108)] [])
theorem t173017_ok : checkTreeNode 12 85 13 [1,5,4,0,3,0,11,8,7,0,2] [12] [] t173017 = true := by
  decide +kernel
def t173016 : CertTree := (.conflictDup 6 8 8 11)
theorem t173016_ok : checkTreeNode 12 85 13 [1,5,4,0,3,0,8,12,7,11,2] [] [] t173016 = true := by
  decide +kernel
def t173015 : CertTree := (.conflictDup 5 7 8 11)
theorem t173015_ok : checkTreeNode 12 85 13 [1,5,4,0,3,12,8,0,7,11,2] [] [] t173015 = true := by
  decide +kernel
def t173014 : CertTree := (.dual 48 [(2,p 0x5cb41c99062873103186),(1,p 0x2e4a0e4473143188),(2,p 0x2e420e4473143188),(3,p 0x1121071e318a),(1,p 0x8420318c)] [])
theorem t173014_ok : checkTreeNode 12 85 13 [1,5,4,12,3,0,8,0,7,11,2] [] [] t173014 = true := by
  decide +kernel
def t173013 : CertTree := (.dual 48 [(2,p 0x2e5a0e4c831478c41852082902),(1,p 0x2e4a0e44731468a41842082102),(2,p 0x2e420e44731468841842082102),(3,p 0x22420e3c63142908),(1,p 0x1084063182108)] [])
theorem t173013_ok : checkTreeNode 12 85 13 [1,5,4,0,3,0,8,0,7,11,2] [12] [] t173013 = true := by
  decide +kernel
def t173012 : CertTree := (.conflictDup 6 8 8 10)
theorem t173012_ok : checkTreeNode 12 85 13 [1,5,4,0,3,0,8,11,7,12,2] [] [] t173012 = true := by
  decide +kernel
def t173011 : CertTree := (.branch false t194544 [(3,t194545),(9,t194546)])
theorem t173011_ok : checkTreeNode 12 85 13 [1,5,4,0,3,12,8,11,7,0,2] [] [] t173011 = true := by
  dsimp only [t173011, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t194544_ok,t194545_ok,t194546_ok]
  decide +kernel
def t173010 : CertTree := (.conflictDup 2 5 6 8)
theorem t173010_ok : checkTreeNode 12 85 13 [1,5,4,12,3,0,8,11,7,0,2] [] [] t173010 = true := by
  decide +kernel
def t173009 : CertTree := (.dual 48 [(2,p 0xb96a48b5205a8e4c831478c41852082902),(1,p 0x5cb5245a9044731468a41842082102),(2,p 0x5cb5245a9044731468841842082102),(3,p 0x2e5a923c63142908),(1,p 0x16a5063182108)] [])
theorem t173009_ok : checkTreeNode 12 85 13 [1,5,4,0,3,0,8,11,7,0,2] [12] [] t173009 = true := by
  decide +kernel
def t173008 : CertTree := (.conflictDup 4 6 9 11)
theorem t173008_ok : checkTreeNode 12 85 13 [1,5,4,0,3,11,8,0,7,12,2] [] [] t173008 = true := by
  decide +kernel
def t173007 : CertTree := (.conflictDup 5 7 7 9)
theorem t173007_ok : checkTreeNode 12 85 13 [1,5,4,0,3,11,8,12,7,0,2] [] [] t173007 = true := by
  decide +kernel
def t173006 : CertTree := (.conflictDup 2 5 5 7)
theorem t173006_ok : checkTreeNode 12 85 13 [1,5,4,12,3,11,8,0,7,0,2] [] [] t173006 = true := by
  decide +kernel
def t173005 : CertTree := (.dual 48 [(2,p 0xb96a4972d0712830841478c41852082902),(1,p 0x5cb524b92838841868a41842082102),(2,p 0x5cb524b90838841868841842082102),(3,p 0x2e5a9244841c2908),(1,p 0x16a5084202108)] [])
theorem t173005_ok : checkTreeNode 12 85 13 [1,5,4,0,3,11,8,0,7,0,2] [12] [] t173005 = true := by
  decide +kernel
def t173004 : CertTree := (.branch false t194541 [(3,t194542),(5,t194543)])
theorem t173004_ok : checkTreeNode 12 85 13 [1,5,4,0,3,0,11,7,8,12,2] [] [] t173004 = true := by
  dsimp only [t173004, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t194541_ok,t194542_ok,t194543_ok]
  decide +kernel
def t173003 : CertTree := (.conflictDup 4 6 7 9)
theorem t173003_ok : checkTreeNode 12 85 13 [1,5,4,0,3,12,11,7,8,0,2] [] [] t173003 = true := by
  decide +kernel
def t173002 : CertTree := (.conflictDup 3 5 7 9)
theorem t173002_ok : checkTreeNode 12 85 13 [1,5,4,12,3,0,11,7,8,0,2] [] [] t173002 = true := by
  decide +kernel
def t173001 : CertTree := (.dual 48 [(2,p 0xb96a48b5205a8e4c831478c41852082902),(1,p 0x5cb5245a9044731468a41842082102),(2,p 0x5cb5245a9044731468841842082102),(3,p 0x2e5a923c63142908),(1,p 0x16a5063182108)] [])
theorem t173001_ok : checkTreeNode 12 85 13 [1,5,4,0,3,0,11,7,8,0,2] [12] [] t173001 = true := by
  decide +kernel
def t173000 : CertTree := (.branch false t194538 [(3,t194539),(5,t194540)])
theorem t173000_ok : checkTreeNode 12 85 13 [1,5,4,0,3,0,8,7,11,12,2] [] [] t173000 = true := by
  dsimp only [t173000, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t194538_ok,t194539_ok,t194540_ok]
  decide +kernel
def t172999 : CertTree := (.conflictDup 4 6 6 8)
theorem t172999_ok : checkTreeNode 12 85 13 [1,5,4,0,3,12,8,7,11,0,2] [] [] t172999 = true := by
  decide +kernel
def t172998 : CertTree := (.conflictDup 3 5 6 8)
theorem t172998_ok : checkTreeNode 12 85 13 [1,5,4,12,3,0,8,7,11,0,2] [] [] t172998 = true := by
  decide +kernel
def t172997 : CertTree := (.dual 48 [(2,p 0xb96a48b5205a8e4c831478c41852082902),(1,p 0x5cb5245a9044731468a41842082102),(2,p 0x5cb5245a9044731468841842082102),(3,p 0x2e5a923c63142908),(1,p 0x16a5063182108)] [])
theorem t172997_ok : checkTreeNode 12 85 13 [1,5,4,0,3,0,8,7,11,0,2] [12] [] t172997 = true := by
  decide +kernel
def t172996 : CertTree := (.conflictDup 6 8 8 10)
theorem t172996_ok : checkTreeNode 12 85 13 [1,5,4,0,3,0,7,12,8,11,2] [] [] t172996 = true := by
  decide +kernel
def t172995 : CertTree := (.conflictDup 5 7 8 10)
theorem t172995_ok : checkTreeNode 12 85 13 [1,5,4,0,3,12,7,0,8,11,2] [] [] t172995 = true := by
  decide +kernel
def t172994 : CertTree := (.conflictDup 1 4 8 11)
theorem t172994_ok : checkTreeNode 12 85 13 [1,5,4,12,3,0,7,0,8,11,2] [] [] t172994 = true := by
  decide +kernel
def t172993 : CertTree := (.dual 48 [(2,p 0x2e5a0e4c831478c41852082902),(1,p 0x2e4a0e44731468a41842082102),(2,p 0x2e420e44731468841842082102),(3,p 0x22420e3c63142908),(1,p 0x1084063182108)] [])
theorem t172993_ok : checkTreeNode 12 85 13 [1,5,4,0,3,0,7,0,8,11,2] [12] [] t172993 = true := by
  decide +kernel
def t172992 : CertTree := (.branch false t194535 [(3,t194536),(5,t194537)])
theorem t172992_ok : checkTreeNode 12 85 13 [1,5,4,0,3,0,7,11,8,12,2] [] [] t172992 = true := by
  dsimp only [t172992, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t194535_ok,t194536_ok,t194537_ok]
  decide +kernel
def t172991 : CertTree := (.conflictDup 5 7 7 9)
theorem t172991_ok : checkTreeNode 12 85 13 [1,5,4,0,3,12,7,11,8,0,2] [] [] t172991 = true := by
  decide +kernel
def t172990 : CertTree := (.conflictDup 2 5 7 9)
theorem t172990_ok : checkTreeNode 12 85 13 [1,5,4,12,3,0,7,11,8,0,2] [] [] t172990 = true := by
  decide +kernel
def t172989 : CertTree := (.dual 48 [(2,p 0xb96a48b5205a8e4c831478c41852082902),(1,p 0x5cb5245a9044731468a41842082102),(2,p 0x5cb5245a9044731468841842082102),(3,p 0x2e5a923c63142908),(1,p 0x16a5063182108)] [])
theorem t172989_ok : checkTreeNode 12 85 13 [1,5,4,0,3,0,7,11,8,0,2] [12] [] t172989 = true := by
  decide +kernel
def t172988 : CertTree := (.conflictDup 4 6 9 11)
theorem t172988_ok : checkTreeNode 12 85 13 [1,5,4,0,3,11,7,0,8,12,2] [] [] t172988 = true := by
  decide +kernel
def t172987 : CertTree := (.branch false t194532 [(3,t194533),(9,t194534)])
theorem t172987_ok : checkTreeNode 12 85 13 [1,5,4,0,3,11,7,12,8,0,2] [] [] t172987 = true := by
  dsimp only [t172987, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t194532_ok,t194533_ok,t194534_ok]
  decide +kernel
def t172986 : CertTree := (.conflictDup 1 4 4 7)
theorem t172986_ok : checkTreeNode 12 85 13 [1,5,4,12,3,11,7,0,8,0,2] [] [] t172986 = true := by
  decide +kernel
def t172985 : CertTree := (.dual 48 [(2,p 0xb96a4972d0712830841478c41852082902),(1,p 0x5cb524b92838841868a41842082102),(2,p 0x5cb524b90838841868841842082102),(3,p 0x2e5a9244841c2908),(1,p 0x16a5084202108)] [])
theorem t172985_ok : checkTreeNode 12 85 13 [1,5,4,0,3,11,7,0,8,0,2] [12] [] t172985 = true := by
  decide +kernel
def t172984 : CertTree := (.advance 9 11 t194531)
theorem t172984_ok : checkTreeNode 12 85 13 [1,5,4,0,3,0,7,8,12,11,2] [] [] t172984 = true := by
  dsimp only [t172984, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t194531_ok]
  decide +kernel
def t172983 : CertTree := (.conflictDup 4 6 6 8)
theorem t172983_ok : checkTreeNode 12 85 13 [1,5,4,0,3,12,7,8,0,11,2] [] [] t172983 = true := by
  decide +kernel
def t172982 : CertTree := (.conflictDup 3 5 6 8)
theorem t172982_ok : checkTreeNode 12 85 13 [1,5,4,12,3,0,7,8,0,11,2] [] [] t172982 = true := by
  decide +kernel
def t172981 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e4c831478c41852082902),(1,p 0x5cb4a04a4e44731468a41842082102),(2,p 0x2e5a5044731468841842082102),(3,p 0x5a523c63142908),(1,p 0x63182108)] [])
theorem t172981_ok : checkTreeNode 12 85 13 [1,5,4,0,3,0,7,8,0,11,2] [12] [] t172981 = true := by
  decide +kernel
def t172980 : CertTree := (.branch false t194528 [(3,t194529),(5,t194530)])
theorem t172980_ok : checkTreeNode 12 85 13 [1,5,4,0,3,0,7,8,11,12,2] [] [] t172980 = true := by
  dsimp only [t172980, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t194528_ok,t194529_ok,t194530_ok]
  decide +kernel
def t172979 : CertTree := (.conflictDup 5 7 7 9)
theorem t172979_ok : checkTreeNode 12 85 13 [1,5,4,0,3,12,7,8,11,0,2] [] [] t172979 = true := by
  decide +kernel
def t172978 : CertTree := (.conflictDup 2 5 7 9)
theorem t172978_ok : checkTreeNode 12 85 13 [1,5,4,12,3,0,7,8,11,0,2] [] [] t172978 = true := by
  decide +kernel
def t172977 : CertTree := (.dual 48 [(2,p 0xb96a48b5205a8e4c831478c41852082902),(1,p 0x5cb5245a9044731468a41842082102),(2,p 0x5cb5245a9044731468841842082102),(3,p 0x2e5a923c63142908),(1,p 0x16a5063182108)] [])
theorem t172977_ok : checkTreeNode 12 85 13 [1,5,4,0,3,0,7,8,11,0,2] [12] [] t172977 = true := by
  decide +kernel
def t138784 : CertTree := (.conflictDup 5 7 7 9)
theorem t138784_ok : checkTreeNode 12 85 12 [1,0,4,0,3,5,11,10,6,7,2] [] [] t138784 = true := by
  decide +kernel
def t138783 : CertTree := (.conflictDup 2 4 8 11)
theorem t138783_ok : checkTreeNode 12 85 12 [1,0,4,11,3,5,0,10,6,7,2] [] [] t138783 = true := by
  decide +kernel
def t138782 : CertTree := (.conflictDup 1 3 8 11)
theorem t138782_ok : checkTreeNode 12 85 12 [1,11,4,0,3,5,0,10,6,7,2] [] [] t138782 = true := by
  decide +kernel
def t138781 : CertTree := (.dual 48 [(2,p 0x1724e610728f1883162882),(1,p 0x1320e60e728d1483122082),(2,p 0x1120e60e728d1083122082),(3,p 0x2239cc14840e1882),(1,p 0x39ce10840a1082)] [])
theorem t138781_ok : checkTreeNode 12 85 12 [1,0,4,0,3,5,0,10,6,7,2] [11] [] t138781 = true := by
  decide +kernel
def t138780 : CertTree := (.conflictDup 4 7 8 11)
theorem t138780_ok : checkTreeNode 12 85 12 [1,0,4,0,3,5,11,6,10,7,2] [] [] t138780 = true := by
  decide +kernel
def t138779 : CertTree := (.conflictDup 3 6 8 11)
theorem t138779_ok : checkTreeNode 12 85 12 [1,0,4,11,3,5,0,6,10,7,2] [] [] t138779 = true := by
  decide +kernel
def t138778 : CertTree := (.conflictDup 0 3 7 9)
theorem t138778_ok : checkTreeNode 12 85 12 [1,11,4,0,3,5,0,6,10,7,2] [] [] t138778 = true := by
  decide +kernel
def t138777 : CertTree := (.dual 48 [(2,p 0x1724e610728f1883162882),(1,p 0x1320e60e728d1483122082),(2,p 0x1120e60e728d1083122082),(3,p 0x2239cc14840e1882),(1,p 0x39ce10840a1082)] [])
theorem t138777_ok : checkTreeNode 12 85 12 [1,0,4,0,3,5,0,6,10,7,2] [11] [] t138777 = true := by
  decide +kernel
def t138776 : CertTree := (.branch false t173021 [(3,t173022),(6,t173023),(8,t173024)])
theorem t138776_ok : checkTreeNode 12 85 12 [1,10,4,0,3,5,0,6,0,7,2] [] [] t138776 = true := by
  dsimp only [t138776, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t173021_ok,t173022_ok,t173023_ok,t173024_ok]
  decide +kernel
def t138775 : CertTree := (.dual 9 [(1,p 0x1344731468a41852082902),(3,p 0x1e318c)] [])
theorem t138775_ok : checkTreeNode 12 85 12 [1,5,4,0,3,0,0,8,7,11,2] [] [] t138775 = true := by
  decide +kernel
def t138774 : CertTree := (.branch false t173017 [(3,t173018),(5,t173019),(9,t173020)])
theorem t138774_ok : checkTreeNode 12 85 12 [1,5,4,0,3,0,11,8,7,0,2] [] [] t138774 = true := by
  dsimp only [t138774, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t173017_ok,t173018_ok,t173019_ok,t173020_ok]
  decide +kernel
def t138773 : CertTree := (.dual 10 [(1,p 0xb96a48b520990730839468c41852082902),(2,p 0xb52839ce)] [])
theorem t138773_ok : checkTreeNode 12 85 12 [1,5,4,0,3,11,0,8,7,0,2] [] [] t138773 = true := by
  decide +kernel
def t138772 : CertTree := (.conflictDup 2 4 7 9)
theorem t138772_ok : checkTreeNode 12 85 12 [1,5,4,11,3,0,0,8,7,0,2] [] [] t138772 = true := by
  decide +kernel
def t138771 : CertTree := (.dual 48 [(2,p 0x172d4916a4174c831478c41852082902),(1,p 0x172d4916a41344731468a41842082102),(2,p 0x172d4916a41144731468841842082102),(3,p 0xb96a4913c63142908),(1,p 0x5a943c63182108)] [])
theorem t138771_ok : checkTreeNode 12 85 12 [1,5,4,0,3,0,0,8,7,0,2] [11] [] t138771 = true := by
  decide +kernel
def t138770 : CertTree := (.branch false t173013 [(3,t173014),(5,t173015),(7,t173016)])
theorem t138770_ok : checkTreeNode 12 85 12 [1,5,4,0,3,0,8,0,7,11,2] [] [] t138770 = true := by
  dsimp only [t138770, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t173013_ok,t173014_ok,t173015_ok,t173016_ok]
  decide +kernel
def t138769 : CertTree := (.branch false t173009 [(3,t173010),(5,t173011),(9,t173012)])
theorem t138769_ok : checkTreeNode 12 85 12 [1,5,4,0,3,0,8,11,7,0,2] [] [] t138769 = true := by
  dsimp only [t138769, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t173009_ok,t173010_ok,t173011_ok,t173012_ok]
  decide +kernel
def t138768 : CertTree := (.branch false t173005 [(3,t173006),(7,t173007),(9,t173008)])
theorem t138768_ok : checkTreeNode 12 85 12 [1,5,4,0,3,11,8,0,7,0,2] [] [] t138768 = true := by
  dsimp only [t138768, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t173005_ok,t173006_ok,t173007_ok,t173008_ok]
  decide +kernel
def t138767 : CertTree := (.dual 48 [(2,p 0x2e5a925cb41c99062873103186),(1,p 0x172d492e4a0e4473143188),(2,p 0x172d492e420e4473143188),(3,p 0xb96a49121071e318a),(1,p 0x16a508420318c)] [])
theorem t138767_ok : checkTreeNode 12 85 12 [1,5,4,11,3,0,8,0,7,0,2] [] [] t138767 = true := by
  decide +kernel
def t138766 : CertTree := (.dual 48 [(2,p 0x172d492e5a0e4c831478c41852082902),(1,p 0x172d492e4a0e44731468a41842082102),(2,p 0x172d492e420e44731468841842082102),(3,p 0x172d4922420e3c63142908),(1,p 0x2d4a1084063182108)] [])
theorem t138766_ok : checkTreeNode 12 85 12 [1,5,4,0,3,0,8,0,7,0,2] [11] [] t138766 = true := by
  decide +kernel
def t138765 : CertTree := (.dual 9 [(1,p 0x1344731468a41852082902),(3,p 0x1e318c)] [])
theorem t138765_ok : checkTreeNode 12 85 12 [1,5,4,0,3,0,0,7,8,11,2] [] [] t138765 = true := by
  decide +kernel
def t138764 : CertTree := (.branch false t173001 [(3,t173002),(5,t173003),(9,t173004)])
theorem t138764_ok : checkTreeNode 12 85 12 [1,5,4,0,3,0,11,7,8,0,2] [] [] t138764 = true := by
  dsimp only [t138764, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t173001_ok,t173002_ok,t173003_ok,t173004_ok]
  decide +kernel
def t138763 : CertTree := (.dual 9998 [(714,p 0xb96a48b520990730839468c41852082902),(2857,p 0x16a50739c2108)] [])
theorem t138763_ok : checkTreeNode 12 85 12 [1,5,4,0,3,11,0,7,8,0,2] [] [] t138763 = true := by
  decide +kernel
def t138762 : CertTree := (.conflictDup 2 4 7 9)
theorem t138762_ok : checkTreeNode 12 85 12 [1,5,4,11,3,0,0,7,8,0,2] [] [] t138762 = true := by
  decide +kernel
def t138761 : CertTree := (.dual 48 [(2,p 0x172d4916a4174c831478c41852082902),(1,p 0x172d4916a41344731468a41842082102),(2,p 0x172d4916a41144731468841842082102),(3,p 0xb96a4913c63142908),(1,p 0x5a943c63182108)] [])
theorem t138761_ok : checkTreeNode 12 85 12 [1,5,4,0,3,0,0,7,8,0,2] [11] [] t138761 = true := by
  decide +kernel
def t138760 : CertTree := (.dual 9 [(1,p 0x5cb4a04a4e44831468a41852082902),(2,p 0x94a4318c)] [])
theorem t138760_ok : checkTreeNode 12 85 12 [1,5,4,0,3,0,8,7,0,11,2] [] [] t138760 = true := by
  decide +kernel
def t138759 : CertTree := (.branch false t172997 [(3,t172998),(5,t172999),(9,t173000)])
theorem t138759_ok : checkTreeNode 12 85 12 [1,5,4,0,3,0,8,7,11,0,2] [] [] t138759 = true := by
  dsimp only [t138759, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t172997_ok,t172998_ok,t172999_ok,t173000_ok]
  decide +kernel
def t138758 : CertTree := (.dual 10000 [(1111,p 0x2eb96940949c68a41852082902),(1667,p 0x2e4a52)] [])
theorem t138758_ok : checkTreeNode 12 85 12 [1,5,4,0,3,11,8,7,0,0,2] [] [] t138758 = true := by
  decide +kernel
def t138757 : CertTree := (.conflictDup 2 4 6 8)
theorem t138757_ok : checkTreeNode 12 85 12 [1,5,4,11,3,0,8,7,0,0,2] [] [] t138757 = true := by
  decide +kernel
def t138756 : CertTree := (.dual 48 [(2,p 0x175cb4a05a4e4c831478c41852082902),(1,p 0x175cb4a04a4e44731468a41842082102),(2,p 0xbae5a5044731468841842082102),(3,p 0x2e5a523c63142908),(1,p 0x16a5063182108)] [])
theorem t138756_ok : checkTreeNode 12 85 12 [1,5,4,0,3,0,8,7,0,0,2] [11] [] t138756 = true := by
  decide +kernel
def t138755 : CertTree := (.branch false t172993 [(3,t172994),(5,t172995),(7,t172996)])
theorem t138755_ok : checkTreeNode 12 85 12 [1,5,4,0,3,0,7,0,8,11,2] [] [] t138755 = true := by
  dsimp only [t138755, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t172993_ok,t172994_ok,t172995_ok,t172996_ok]
  decide +kernel
def t138754 : CertTree := (.branch false t172989 [(3,t172990),(5,t172991),(9,t172992)])
theorem t138754_ok : checkTreeNode 12 85 12 [1,5,4,0,3,0,7,11,8,0,2] [] [] t138754 = true := by
  dsimp only [t138754, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t172989_ok,t172990_ok,t172991_ok,t172992_ok]
  decide +kernel
def t138753 : CertTree := (.branch false t172985 [(3,t172986),(7,t172987),(9,t172988)])
theorem t138753_ok : checkTreeNode 12 85 12 [1,5,4,0,3,11,7,0,8,0,2] [] [] t138753 = true := by
  dsimp only [t138753, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t172985_ok,t172986_ok,t172987_ok,t172988_ok]
  decide +kernel
def t138752 : CertTree := (.dual 48 [(2,p 0x2e5a925cb41c99062873103186),(1,p 0x172d492e4a0e4473143188),(2,p 0x172d492e420e4473143188),(3,p 0xb96a49121071e318a),(1,p 0x16a508420318c)] [])
theorem t138752_ok : checkTreeNode 12 85 12 [1,5,4,11,3,0,7,0,8,0,2] [] [] t138752 = true := by
  decide +kernel
def t138751 : CertTree := (.dual 48 [(2,p 0x172d492e5a0e4c831478c41852082902),(1,p 0x172d492e4a0e44731468a41842082102),(2,p 0x172d492e420e44731468841842082102),(3,p 0x172d4922420e3c63142908),(1,p 0x2d4a1084063182108)] [])
theorem t138751_ok : checkTreeNode 12 85 12 [1,5,4,0,3,0,7,0,8,0,2] [11] [] t138751 = true := by
  decide +kernel
def t138750 : CertTree := (.branch false t172981 [(3,t172982),(5,t172983),(8,t172984)])
theorem t138750_ok : checkTreeNode 12 85 12 [1,5,4,0,3,0,7,8,0,11,2] [] [] t138750 = true := by
  dsimp only [t138750, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t172981_ok,t172982_ok,t172983_ok,t172984_ok]
  decide +kernel
def t138749 : CertTree := (.branch false t172977 [(3,t172978),(5,t172979),(9,t172980)])
theorem t138749_ok : checkTreeNode 12 85 12 [1,5,4,0,3,0,7,8,11,0,2] [] [] t138749 = true := by
  dsimp only [t138749, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t172977_ok,t172978_ok,t172979_ok,t172980_ok]
  decide +kernel
def t138748 : CertTree := (.dual 10000 [(1111,p 0x2eb96940949c68a41852082902),(1667,p 0x2e4a52)] [])
theorem t138748_ok : checkTreeNode 12 85 12 [1,5,4,0,3,11,7,8,0,0,2] [] [] t138748 = true := by
  decide +kernel
def t138747 : CertTree := (.conflictDup 2 4 6 8)
theorem t138747_ok : checkTreeNode 12 85 12 [1,5,4,11,3,0,7,8,0,0,2] [] [] t138747 = true := by
  decide +kernel
def t138746 : CertTree := (.dual 48 [(2,p 0x175cb4a05a4e4c831478c41852082902),(1,p 0x175cb4a04a4e44731468a41842082102),(2,p 0xbae5a5044731468841842082102),(3,p 0x2e5a523c63142908),(1,p 0x16a5063182108)] [])
theorem t138746_ok : checkTreeNode 12 85 12 [1,5,4,0,3,0,7,8,0,0,2] [11] [] t138746 = true := by
  decide +kernel
def t100016 : CertTree := (.branch false t138781 [(1,t138782),(3,t138783),(6,t138784)])
theorem t100016_ok : checkTreeNode 12 85 11 [1,0,4,0,3,5,0,10,6,7,2] [] [] t100016 = true := by
  dsimp only [t100016, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t138781_ok,t138782_ok,t138783_ok,t138784_ok]
  decide +kernel
def t100015 : CertTree := (.conflictDup 5 7 8 11)
theorem t100015_ok : checkTreeNode 12 85 11 [1,0,4,0,3,5,10,0,6,7,2] [] [] t100015 = true := by
  decide +kernel
def t100014 : CertTree := (.conflictDup 3 5 8 10)
theorem t100014_ok : checkTreeNode 12 85 11 [1,0,4,10,3,5,0,0,6,7,2] [] [] t100014 = true := by
  decide +kernel
def t100013 : CertTree := (.conflictDup 0 3 8 11)
theorem t100013_ok : checkTreeNode 12 85 11 [1,10,4,0,3,5,0,0,6,7,2] [] [] t100013 = true := by
  decide +kernel
def t100012 : CertTree := (.dual 48 [(2,p 0x5d724e610728f1883162882),(1,p 0x5d320e60e728d1483122082),(2,p 0x5d120e60e728d1083122082),(3,p 0x8a239cc14840e1882),(1,p 0x2239ce10840a1082)] [])
theorem t100012_ok : checkTreeNode 12 85 11 [1,0,4,0,3,5,0,0,6,7,2] [10] [] t100012 = true := by
  decide +kernel
def t100011 : CertTree := (.conflictDup 6 8 8 11)
theorem t100011_ok : checkTreeNode 12 85 11 [1,0,4,0,3,5,10,7,6,9,2] [] [] t100011 = true := by
  decide +kernel
def t100010 : CertTree := (.conflictDup 2 5 8 11)
theorem t100010_ok : checkTreeNode 12 85 11 [1,0,4,10,3,5,0,7,6,9,2] [] [] t100010 = true := by
  decide +kernel
def t100009 : CertTree := (.conflictDup 0 2 9 11)
theorem t100009_ok : checkTreeNode 12 85 11 [1,10,4,0,3,5,0,7,6,9,2] [] [] t100009 = true := by
  decide +kernel
def t100008 : CertTree := (.dual 48 [(2,p 0x1724e610728f1883162882),(1,p 0x1320e60e728d1483122082),(2,p 0x1120e60e728d1083122082),(3,p 0x2239cc14840e1882),(1,p 0x39ce10840a1082)] [])
theorem t100008_ok : checkTreeNode 12 85 11 [1,0,4,0,3,5,0,7,6,9,2] [10] [] t100008 = true := by
  decide +kernel
def t100007 : CertTree := (.branch false t138777 [(1,t138778),(3,t138779),(6,t138780)])
theorem t100007_ok : checkTreeNode 12 85 11 [1,0,4,0,3,5,0,6,10,7,2] [] [] t100007 = true := by
  dsimp only [t100007, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t138777_ok,t138778_ok,t138779_ok,t138780_ok]
  decide +kernel
def t100006 : CertTree := (.dual 15 [(1,p 0x5cb4a05a4e2d261692911c831a3082)] [])
theorem t100006_ok : checkTreeNode 12 85 11 [1,0,4,0,3,5,10,6,0,7,2] [] [] t100006 = true := by
  decide +kernel
def t100005 : CertTree := (.dual 48 [(2,p 0x2e5a505c939841ca1ce4162882),(1,p 0x172d282641cc1ce5122082),(2,p 0x172d282241cc1ce5122082),(3,p 0x1694911ce60e1882),(1,p 0x1ce70a1082)] [])
theorem t100005_ok : checkTreeNode 12 85 11 [1,0,4,10,3,5,0,6,0,7,2] [] [] t100005 = true := by
  decide +kernel
def t100004 : CertTree := (.advance 0 2 t138776)
theorem t100004_ok : checkTreeNode 12 85 11 [1,10,4,0,3,5,0,6,0,7,2] [] [] t100004 = true := by
  dsimp only [t100004, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t138776_ok]
  decide +kernel
def t100003 : CertTree := (.dual 48 [(2,p 0xb96941724e610728f1883162882),(1,p 0xb96941320e60e728d1483122082),(2,p 0xb96941120e60e728d1083122082),(3,p 0x2d292239cc14840e1882),(1,p 0x39ce10840a1082)] [])
theorem t100003_ok : checkTreeNode 12 85 11 [1,0,4,0,3,5,0,6,0,7,2] [10] [] t100003 = true := by
  decide +kernel
def t100002 : CertTree := (.conflictDup 4 7 8 11)
theorem t100002_ok : checkTreeNode 12 85 11 [1,0,4,0,3,5,10,6,7,9,2] [] [] t100002 = true := by
  decide +kernel
def t100001 : CertTree := (.conflictDup 3 6 8 11)
theorem t100001_ok : checkTreeNode 12 85 11 [1,0,4,10,3,5,0,6,7,9,2] [] [] t100001 = true := by
  decide +kernel
def t100000 : CertTree := (.conflictDup 0 2 9 11)
theorem t100000_ok : checkTreeNode 12 85 11 [1,10,4,0,3,5,0,6,7,9,2] [] [] t100000 = true := by
  decide +kernel
def t99999 : CertTree := (.dual 48 [(2,p 0x1724e610728f1883162882),(1,p 0x1320e60e728d1483122082),(2,p 0x1120e60e728d1083122082),(3,p 0x2239cc14840e1882),(1,p 0x39ce10840a1082)] [])
theorem t99999_ok : checkTreeNode 12 85 11 [1,0,4,0,3,5,0,6,7,9,2] [10] [] t99999 = true := by
  decide +kernel
def t99998 : CertTree := (.branch false t138771 [(3,t138772),(5,t138773),(6,t138774),(9,t138775)])
theorem t99998_ok : checkTreeNode 12 85 11 [1,5,4,0,3,0,0,8,7,0,2] [] [] t99998 = true := by
  dsimp only [t99998, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t138771_ok,t138772_ok,t138773_ok,t138774_ok,t138775_ok]
  decide +kernel
def t99997 : CertTree := (.branch false t138766 [(3,t138767),(5,t138768),(7,t138769),(9,t138770)])
theorem t99997_ok : checkTreeNode 12 85 11 [1,5,4,0,3,0,8,0,7,0,2] [] [] t99997 = true := by
  dsimp only [t99997, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t138766_ok,t138767_ok,t138768_ok,t138769_ok,t138770_ok]
  decide +kernel
def t99996 : CertTree := (.branch false t138761 [(3,t138762),(5,t138763),(6,t138764),(9,t138765)])
theorem t99996_ok : checkTreeNode 12 85 11 [1,5,4,0,3,0,0,7,8,0,2] [] [] t99996 = true := by
  dsimp only [t99996, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t138761_ok,t138762_ok,t138763_ok,t138764_ok,t138765_ok]
  decide +kernel
def t99995 : CertTree := (.branch false t138756 [(3,t138757),(5,t138758),(8,t138759),(9,t138760)])
theorem t99995_ok : checkTreeNode 12 85 11 [1,5,4,0,3,0,8,7,0,0,2] [] [] t99995 = true := by
  dsimp only [t99995, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t138756_ok,t138757_ok,t138758_ok,t138759_ok,t138760_ok]
  decide +kernel
def t99994 : CertTree := (.branch false t138751 [(3,t138752),(5,t138753),(7,t138754),(9,t138755)])
theorem t99994_ok : checkTreeNode 12 85 11 [1,5,4,0,3,0,7,0,8,0,2] [] [] t99994 = true := by
  dsimp only [t99994, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t138751_ok,t138752_ok,t138753_ok,t138754_ok,t138755_ok]
  decide +kernel
def t99993 : CertTree := (.branch false t138746 [(3,t138747),(5,t138748),(8,t138749),(9,t138750)])
theorem t99993_ok : checkTreeNode 12 85 11 [1,5,4,0,3,0,7,8,0,0,2] [] [] t99993 = true := by
  dsimp only [t99993, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t138746_ok,t138747_ok,t138748_ok,t138749_ok,t138750_ok]
  decide +kernel
def t99637 : CertTree := (.conflictDup 5 7 7 9)
theorem t99637_ok : checkTreeNode 12 85 11 [1,0,0,3,0,8,7,10,5,4,2] [] [] t99637 = true := by
  decide +kernel
def t99636 : CertTree := (.dual 8 [(1,p 0x5c841c48a1082),(3,p 0x842048a1082)] [])
theorem t99636_ok : checkTreeNode 12 85 11 [1,0,0,3,10,8,7,0,5,4,2] [] [] t99636 = true := by
  decide +kernel
def t99635 : CertTree := (.dual 9998 [(714,p 0x2e5a0e25061e394818a3122082),(1429,p 0x10840b14a40a1082),(1428,p 0x421014a50a1082)] [])
theorem t99635_ok : checkTreeNode 12 85 11 [1,0,10,3,0,8,7,0,5,4,2] [] [] t99635 = true := by
  decide +kernel
def t99634 : CertTree := (.conflictDup 0 2 8 11)
theorem t99634_ok : checkTreeNode 12 85 11 [1,10,0,3,0,8,7,0,5,4,2] [] [] t99634 = true := by
  decide +kernel
def t99633 : CertTree := (.dual 48 [(2,p 0x5cb41c4a0c4472906962882),(1,p 0x5c941c420c3c62905922082),(2,p 0x5c841c420c3c62904922082),(3,p 0x22420e34529038e1882),(1,p 0x421014a50a1082)] [])
theorem t99633_ok : checkTreeNode 12 85 11 [1,0,0,3,0,8,7,0,5,4,2] [10] [] t99633 = true := by
  decide +kernel
def t99632 : CertTree := (.conflictDup 5 7 7 9)
theorem t99632_ok : checkTreeNode 12 85 11 [1,0,0,3,0,7,8,10,5,4,2] [] [] t99632 = true := by
  decide +kernel
def t99631 : CertTree := (.dual 8 [(1,p 0x5c841c48a1082),(3,p 0x842048a1082)] [])
theorem t99631_ok : checkTreeNode 12 85 11 [1,0,0,3,10,7,8,0,5,4,2] [] [] t99631 = true := by
  decide +kernel
def t99630 : CertTree := (.dual 9998 [(714,p 0x2e5a0e25061e394818a3122082),(1429,p 0x10840b14a40a1082),(1428,p 0x421014a50a1082)] [])
theorem t99630_ok : checkTreeNode 12 85 11 [1,0,10,3,0,7,8,0,5,4,2] [] [] t99630 = true := by
  decide +kernel
def t99629 : CertTree := (.conflictDup 0 2 8 11)
theorem t99629_ok : checkTreeNode 12 85 11 [1,10,0,3,0,7,8,0,5,4,2] [] [] t99629 = true := by
  decide +kernel
def t99628 : CertTree := (.dual 48 [(2,p 0x5cb41c4a0c4472906962882),(1,p 0x5c941c420c3c62905922082),(2,p 0x5c841c420c3c62904922082),(3,p 0x22420e34529038e1882),(1,p 0x421014a50a1082)] [])
theorem t99628_ok : checkTreeNode 12 85 11 [1,0,0,3,0,7,8,0,5,4,2] [10] [] t99628 = true := by
  decide +kernel
def t62054 : CertTree := (.branch false t100012 [(1,t100013),(3,t100014),(6,t100015),(7,t100016)])
theorem t62054_ok : checkTreeNode 12 85 10 [1,0,4,0,3,5,0,0,6,7,2] [] [] t62054 = true := by
  dsimp only [t62054, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t100012_ok,t100013_ok,t100014_ok,t100015_ok,t100016_ok]
  decide +kernel
def t62053 : CertTree := (.branch false t100008 [(1,t100009),(3,t100010),(6,t100011)])
theorem t62053_ok : checkTreeNode 12 85 10 [1,0,4,0,3,5,0,7,6,9,2] [] [] t62053 = true := by
  dsimp only [t62053, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t100008_ok,t100009_ok,t100010_ok,t100011_ok]
  decide +kernel
def t62052 : CertTree := (.dual 48 [(2,p 0x2e5a922d4816a38f1883162882),(1,p 0x172d4916a40d1483122082),(2,p 0x172d4916a40d1083122082),(3,p 0x2e5a9214840e1882),(1,p 0x5a9410840a1082)] [])
theorem t62052_ok : checkTreeNode 12 85 10 [1,0,4,0,3,5,9,7,6,0,2] [] [] t62052 = true := by
  decide +kernel
def t62051 : CertTree := (.conflictDup 2 4 7 9)
theorem t62051_ok : checkTreeNode 12 85 10 [1,0,4,9,3,5,0,7,6,0,2] [] [] t62051 = true := by
  decide +kernel
def t62050 : CertTree := (.conflictDup 1 3 7 9)
theorem t62050_ok : checkTreeNode 12 85 10 [1,9,4,0,3,5,0,7,6,0,2] [] [] t62050 = true := by
  decide +kernel
def t62049 : CertTree := (.dual 48 [(2,p 0x172d4916a41724e610728f1883162882),(1,p 0x172d4916a41320e60e728d1483122082),(2,p 0x172d4916a41120e60e728d1083122082),(3,p 0x172d492239cc14840e1882),(1,p 0xb52839ce10840a1082)] [])
theorem t62049_ok : checkTreeNode 12 85 10 [1,0,4,0,3,5,0,7,6,0,2] [9] [] t62049 = true := by
  decide +kernel
def t62048 : CertTree := (.branch false t100003 [(1,t100004),(3,t100005),(6,t100006),(8,t100007)])
theorem t62048_ok : checkTreeNode 12 85 10 [1,0,4,0,3,5,0,6,0,7,2] [] [] t62048 = true := by
  dsimp only [t62048, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t100003_ok,t100004_ok,t100005_ok,t100006_ok,t100007_ok]
  decide +kernel
def t62047 : CertTree := (.branch false t99999 [(1,t100000),(3,t100001),(6,t100002)])
theorem t62047_ok : checkTreeNode 12 85 10 [1,0,4,0,3,5,0,6,7,9,2] [] [] t62047 = true := by
  dsimp only [t62047, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t99999_ok,t100000_ok,t100001_ok,t100002_ok]
  decide +kernel
def t62046 : CertTree := (.dual 48 [(2,p 0x2e5a922d4816a38f1883162882),(1,p 0x172d4916a40d1483122082),(2,p 0x172d4916a40d1083122082),(3,p 0x2e5a9214840e1882),(1,p 0x5a9410840a1082)] [])
theorem t62046_ok : checkTreeNode 12 85 10 [1,0,4,0,3,5,9,6,7,0,2] [] [] t62046 = true := by
  decide +kernel
def t62045 : CertTree := (.conflictDup 2 4 7 9)
theorem t62045_ok : checkTreeNode 12 85 10 [1,0,4,9,3,5,0,6,7,0,2] [] [] t62045 = true := by
  decide +kernel
def t62044 : CertTree := (.conflictDup 1 3 7 9)
theorem t62044_ok : checkTreeNode 12 85 10 [1,9,4,0,3,5,0,6,7,0,2] [] [] t62044 = true := by
  decide +kernel
def t62043 : CertTree := (.dual 48 [(2,p 0x172d4916a41724e610728f1883162882),(1,p 0x172d4916a41320e60e728d1483122082),(2,p 0x172d4916a41120e60e728d1083122082),(3,p 0x172d492239cc14840e1882),(1,p 0xb52839ce10840a1082)] [])
theorem t62043_ok : checkTreeNode 12 85 10 [1,0,4,0,3,5,0,6,7,0,2] [9] [] t62043 = true := by
  decide +kernel
def t62042 : CertTree := (.advance 0 3 t99998)
theorem t62042_ok : checkTreeNode 12 85 10 [1,5,4,0,3,0,0,8,7,0,2] [] [] t62042 = true := by
  dsimp only [t62042, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t99998_ok]
  decide +kernel
def t62041 : CertTree := (.advance 0 3 t99997)
theorem t62041_ok : checkTreeNode 12 85 10 [1,5,4,0,3,0,8,0,7,0,2] [] [] t62041 = true := by
  dsimp only [t62041, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t99997_ok]
  decide +kernel
def t62040 : CertTree := (.advance 0 3 t99996)
theorem t62040_ok : checkTreeNode 12 85 10 [1,5,4,0,3,0,0,7,8,0,2] [] [] t62040 = true := by
  dsimp only [t62040, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t99996_ok]
  decide +kernel
def t62039 : CertTree := (.advance 0 3 t99995)
theorem t62039_ok : checkTreeNode 12 85 10 [1,5,4,0,3,0,8,7,0,0,2] [] [] t62039 = true := by
  dsimp only [t62039, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t99995_ok]
  decide +kernel
def t62038 : CertTree := (.advance 0 3 t99994)
theorem t62038_ok : checkTreeNode 12 85 10 [1,5,4,0,3,0,7,0,8,0,2] [] [] t62038 = true := by
  dsimp only [t62038, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t99994_ok]
  decide +kernel
def t62037 : CertTree := (.advance 0 3 t99993)
theorem t62037_ok : checkTreeNode 12 85 10 [1,5,4,0,3,0,7,8,0,0,2] [] [] t62037 = true := by
  dsimp only [t62037, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t99993_ok]
  decide +kernel
def t61713 : CertTree := (.branch false t99633 [(1,t99634),(2,t99635),(4,t99636),(7,t99637)])
theorem t61713_ok : checkTreeNode 12 85 10 [1,0,0,3,0,8,7,0,5,4,2] [] [] t61713 = true := by
  dsimp only [t61713, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t99633_ok,t99634_ok,t99635_ok,t99636_ok,t99637_ok]
  decide +kernel
def t61712 : CertTree := (.branch false t99628 [(1,t99629),(2,t99630),(4,t99631),(7,t99632)])
theorem t61712_ok : checkTreeNode 12 85 10 [1,0,0,3,0,7,8,0,5,4,2] [] [] t61712 = true := by
  dsimp only [t61712, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t99628_ok,t99629_ok,t99630_ok,t99631_ok,t99632_ok]
  decide +kernel
def t32967 : CertTree := (.advance 9 11 t62054)
theorem t32967_ok : checkTreeNode 12 85 9 [1,0,4,0,3,5,0,0,6,7,2] [] [] t32967 = true := by
  dsimp only [t32967, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t62054_ok]
  decide +kernel
def t32966 : CertTree := (.branch false t62049 [(1,t62050),(3,t62051),(6,t62052),(9,t62053)])
theorem t32966_ok : checkTreeNode 12 85 9 [1,0,4,0,3,5,0,7,6,0,2] [] [] t32966 = true := by
  dsimp only [t32966, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t62049_ok,t62050_ok,t62051_ok,t62052_ok,t62053_ok]
  decide +kernel
def t32965 : CertTree := (.advance 9 11 t62048)
theorem t32965_ok : checkTreeNode 12 85 9 [1,0,4,0,3,5,0,6,0,7,2] [] [] t32965 = true := by
  dsimp only [t32965, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t62048_ok]
  decide +kernel
def t32964 : CertTree := (.branch false t62043 [(1,t62044),(3,t62045),(6,t62046),(9,t62047)])
theorem t32964_ok : checkTreeNode 12 85 9 [1,0,4,0,3,5,0,6,7,0,2] [] [] t32964 = true := by
  dsimp only [t32964, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t62043_ok,t62044_ok,t62045_ok,t62046_ok,t62047_ok]
  decide +kernel
def t32963 : CertTree := (.conflictDup 0 3 9 11)
theorem t32963_ok : checkTreeNode 12 85 9 [1,5,4,0,3,0,0,0,7,8,2] [] [] t32963 = true := by
  decide +kernel
def t32962 : CertTree := (.advance 1 3 t62042)
theorem t32962_ok : checkTreeNode 12 85 9 [1,5,4,0,3,0,0,8,7,0,2] [] [] t32962 = true := by
  dsimp only [t32962, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t62042_ok]
  decide +kernel
def t32961 : CertTree := (.advance 1 3 t62041)
theorem t32961_ok : checkTreeNode 12 85 9 [1,5,4,0,3,0,8,0,7,0,2] [] [] t32961 = true := by
  dsimp only [t32961, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t62041_ok]
  decide +kernel
def t32960 : CertTree := (.dual 20 [(1,p 0x172d492e992730839478c41862083102),(7,p 0x5a9444739c2108),(4,p 0x2239ce)] [])
theorem t32960_ok : checkTreeNode 12 85 9 [1,5,4,0,3,8,0,0,7,0,2] [] [] t32960 = true := by
  decide +kernel
def t32959 : CertTree := (.dual 48 [(2,p 0x5cb524bae99062873103186),(1,p 0x2e5a925d34473143188),(2,p 0x2e5a925d14473143188),(3,p 0x172d492289e318a),(1,p 0xb52889e318c)] [])
theorem t32959_ok : checkTreeNode 12 85 9 [1,5,4,8,3,0,0,0,7,0,2] [] [] t32959 = true := by
  decide +kernel
def t32958 : CertTree := (.dual 48 [(2,p 0x2e5a925d74c831478c41852082902),(1,p 0x2e5a925d344731468a41842082102),(2,p 0x2e5a925d144731468841842082102),(3,p 0x2e5a924513c63142908),(1,p 0x16a5113c63182108)] [])
theorem t32958_ok : checkTreeNode 12 85 9 [1,5,4,0,3,0,0,0,7,0,2] [8] [] t32958 = true := by
  decide +kernel
def t32957 : CertTree := (.conflictDup 0 3 9 11)
theorem t32957_ok : checkTreeNode 12 85 9 [1,5,4,0,3,0,0,7,0,8,2] [] [] t32957 = true := by
  decide +kernel
def t32956 : CertTree := (.advance 1 3 t62040)
theorem t32956_ok : checkTreeNode 12 85 9 [1,5,4,0,3,0,0,7,8,0,2] [] [] t32956 = true := by
  dsimp only [t32956, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t62040_ok]
  decide +kernel
def t32955 : CertTree := (.advance 1 3 t62039)
theorem t32955_ok : checkTreeNode 12 85 9 [1,5,4,0,3,0,8,7,0,0,2] [] [] t32955 = true := by
  dsimp only [t32955, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t62039_ok]
  decide +kernel
def t32954 : CertTree := (.dual 10 [(1,p 0x175cb4a0990730839468c41852082902),(1,p 0x174c94a041ce),(1,p 0x5c94a439ce)] [])
theorem t32954_ok : checkTreeNode 12 85 9 [1,5,4,0,3,8,0,7,0,0,2] [] [] t32954 = true := by
  decide +kernel
def t32953 : CertTree := (.dual 48 [(2,p 0x5d72d282e99062873103186),(1,p 0x2eb9694134473143188),(2,p 0x2eb9694114473143188),(3,p 0x5cb4a489e318a),(1,p 0x2d4a1e318c)] [])
theorem t32953_ok : checkTreeNode 12 85 9 [1,5,4,8,3,0,0,7,0,0,2] [] [] t32953 = true := by
  decide +kernel
def t32952 : CertTree := (.dual 48 [(2,p 0x2eb9694174c831478c41852082902),(1,p 0x2eb96941344731468a41842082102),(2,p 0x2eb96941144731468841842082102),(3,p 0xb9694913c63142908),(1,p 0x5a943c63182108)] [])
theorem t32952_ok : checkTreeNode 12 85 9 [1,5,4,0,3,0,0,7,0,0,2] [8] [] t32952 = true := by
  decide +kernel
def t32951 : CertTree := (.conflictDup 0 3 9 11)
theorem t32951_ok : checkTreeNode 12 85 9 [1,5,4,0,3,0,7,0,0,8,2] [] [] t32951 = true := by
  decide +kernel
def t32950 : CertTree := (.advance 1 3 t62038)
theorem t32950_ok : checkTreeNode 12 85 9 [1,5,4,0,3,0,7,0,8,0,2] [] [] t32950 = true := by
  dsimp only [t32950, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t62038_ok]
  decide +kernel
def t32949 : CertTree := (.advance 1 3 t62037)
theorem t32949_ok : checkTreeNode 12 85 9 [1,5,4,0,3,0,7,8,0,0,2] [] [] t32949 = true := by
  dsimp only [t32949, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t62037_ok]
  decide +kernel
def t32948 : CertTree := (.dual 10006 [(385,p 0x175d72d0712830941488e41872083902),(1538,p 0x5d344841c2108),(1923,p 0x174c84202108)] [])
theorem t32948_ok : checkTreeNode 12 85 9 [1,5,4,0,3,8,7,0,0,0,2] [] [] t32948 = true := by
  decide +kernel
def t32947 : CertTree := (.dual 48 [(2,p 0x5d75cb41c99062873103186),(1,p 0x2ebae4a0e4473143188),(2,p 0x2ebae420e4473143188),(3,p 0x175d121071e318a),(1,p 0x16a508420318c)] [])
theorem t32947_ok : checkTreeNode 12 85 9 [1,5,4,8,3,0,7,0,0,0,2] [] [] t32947 = true := by
  decide +kernel
def t32946 : CertTree := (.dual 48 [(2,p 0x2ebae5a0e4c831478c41852082902),(1,p 0x2ebae4a0e44731468a41842082102),(2,p 0x2ebae420e44731468841842082102),(3,p 0x2eba2420e3c63142908),(1,p 0x2d4a1084063182108)] [])
theorem t32946_ok : checkTreeNode 12 85 9 [1,5,4,0,3,0,7,0,0,0,2] [8] [] t32946 = true := by
  decide +kernel
def t32777 : CertTree := (.dual 48 [(2,p 0x134472906962882),(1,p 0x113c62905922082),(2,p 0x113c62904922082),(3,p 0xf34529038e1882),(1,p 0xd14a50a1082)] [])
theorem t32777_ok : checkTreeNode 12 85 9 [1,0,0,3,0,0,7,8,5,4,2] [] [] t32777 = true := by
  decide +kernel
def t32776 : CertTree := (.advance 8 10 t61713)
theorem t32776_ok : checkTreeNode 12 85 9 [1,0,0,3,0,8,7,0,5,4,2] [] [] t32776 = true := by
  dsimp only [t32776, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t61713_ok]
  decide +kernel
def t32775 : CertTree := (.conflictDup 3 5 8 11)
theorem t32775_ok : checkTreeNode 12 85 9 [1,0,0,3,8,0,7,0,5,4,2] [] [] t32775 = true := by
  decide +kernel
def t32774 : CertTree := (.conflictDup 2 4 8 11)
theorem t32774_ok : checkTreeNode 12 85 9 [1,0,8,3,0,0,7,0,5,4,2] [] [] t32774 = true := by
  decide +kernel
def t32773 : CertTree := (.conflictDup 0 2 8 10)
theorem t32773_ok : checkTreeNode 12 85 9 [1,8,0,3,0,0,7,0,5,4,2] [] [] t32773 = true := by
  decide +kernel
def t32772 : CertTree := (.dual 48 [(2,p 0xb9683934472906962882),(1,p 0xb9283913c62905922082),(2,p 0xb9083913c62904922082),(3,p 0x890838f34529038e1882),(1,p 0x10840d14a50a1082)] [])
theorem t32772_ok : checkTreeNode 12 85 9 [1,0,0,3,0,0,7,0,5,4,2] [8] [] t32772 = true := by
  decide +kernel
def t32771 : CertTree := (.dual 8 [(1,p 0x2641cc3462904922082),(1,p 0x2239cc34629048a1082)] [])
theorem t32771_ok : checkTreeNode 12 85 9 [1,0,0,3,0,7,0,8,5,4,2] [] [] t32771 = true := by
  decide +kernel
def t32770 : CertTree := (.advance 8 10 t61712)
theorem t32770_ok : checkTreeNode 12 85 9 [1,0,0,3,0,7,8,0,5,4,2] [] [] t32770 = true := by
  dsimp only [t32770, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t61712_ok]
  decide +kernel
def t32769 : CertTree := (.conflictDup 3 5 8 11)
theorem t32769_ok : checkTreeNode 12 85 9 [1,0,0,3,8,7,0,0,5,4,2] [] [] t32769 = true := by
  decide +kernel
def t32768 : CertTree := (.conflictDup 2 4 8 11)
theorem t32768_ok : checkTreeNode 12 85 9 [1,0,8,3,0,7,0,0,5,4,2] [] [] t32768 = true := by
  decide +kernel
def t32767 : CertTree := (.conflictDup 0 2 8 10)
theorem t32767_ok : checkTreeNode 12 85 9 [1,8,0,3,0,7,0,0,5,4,2] [] [] t32767 = true := by
  decide +kernel
def t32766 : CertTree := (.dual 48 [(2,p 0xbae49cc4472906962882),(1,p 0xba641cc3c62905922082),(2,p 0xba241cc3c62904922082),(3,p 0x8a239cc34529038e1882),(1,p 0x2239ce14a50a1082)] [])
theorem t32766_ok : checkTreeNode 12 85 9 [1,0,0,3,0,7,0,0,5,4,2] [8] [] t32766 = true := by
  decide +kernel
def t16505 : CertTree := (.advance 4 6 t32967)
theorem t16505_ok : checkTreeNode 12 85 8 [1,0,4,0,3,5,0,0,6,7,2] [] [] t16505 = true := by
  dsimp only [t16505, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t32967_ok]
  decide +kernel
def t16504 : CertTree := (.advance 4 6 t32966)
theorem t16504_ok : checkTreeNode 12 85 8 [1,0,4,0,3,5,0,7,6,0,2] [] [] t16504 = true := by
  dsimp only [t16504, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t32966_ok]
  decide +kernel
def t16503 : CertTree := (.dual 50 [(1,p 0x172d492e5a0e2d0612828f1c831a3082),(1,p 0x172d492e5a0e250612828f1c83162882),(8,p 0x5cb524990838b10830e1882)] [])
theorem t16503_ok : checkTreeNode 12 85 8 [1,0,4,0,3,5,7,0,6,0,2] [] [] t16503 = true := by
  decide +kernel
def t16502 : CertTree := (.dual 48 [(2,p 0xb96a4975c939841ca1ce4162882),(1,p 0x5cb524ba641cc1ce5122082),(2,p 0x5cb524ba241cc1ce5122082),(3,p 0x2e5a924511ce60e1882),(1,p 0x16a5111ce70a1082)] [])
theorem t16502_ok : checkTreeNode 12 85 8 [1,0,4,7,3,5,0,0,6,0,2] [] [] t16502 = true := by
  decide +kernel
def t16501 : CertTree := (.conflictDup 0 2 4 6)
theorem t16501_ok : checkTreeNode 12 85 8 [1,7,4,0,3,5,0,0,6,0,2] [] [] t16501 = true := by
  decide +kernel
def t16500 : CertTree := (.dual 48 [(2,p 0x2e5a925d724e610728f1883162882),(1,p 0x2e5a925d320e60e728d1483122082),(2,p 0x2e5a925d120e60e728d1083122082),(3,p 0x5cb5248a239cc14840e1882),(1,p 0x2d4a2239ce10840a1082)] [])
theorem t16500_ok : checkTreeNode 12 85 8 [1,0,4,0,3,5,0,0,6,0,2] [7] [] t16500 = true := by
  decide +kernel
def t16499 : CertTree := (.advance 4 6 t32965)
theorem t16499_ok : checkTreeNode 12 85 8 [1,0,4,0,3,5,0,6,0,7,2] [] [] t16499 = true := by
  dsimp only [t16499, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t32965_ok]
  decide +kernel
def t16498 : CertTree := (.advance 4 6 t32964)
theorem t16498_ok : checkTreeNode 12 85 8 [1,0,4,0,3,5,0,6,7,0,2] [] [] t16498 = true := by
  dsimp only [t16498, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t32964_ok]
  decide +kernel
def t16497 : CertTree := (.dual 10002 [(625,p 0x175cb4a05a4e2d2614929120831a3082),(938,p 0x1725290e1882)] [])
theorem t16497_ok : checkTreeNode 12 85 8 [1,0,4,0,3,5,7,6,0,0,2] [] [] t16497 = true := by
  decide +kernel
def t16496 : CertTree := (.dual 48 [(2,p 0xbae5a505c939841ca1ce4162882),(1,p 0x5d72d282641cc1ce5122082),(2,p 0x5d72d282241cc1ce5122082),(3,p 0xb9694911ce60e1882),(1,p 0x5a941ce70a1082)] [])
theorem t16496_ok : checkTreeNode 12 85 8 [1,0,4,7,3,5,0,6,0,0,2] [] [] t16496 = true := by
  decide +kernel
def t16495 : CertTree := (.conflictDup 0 2 4 6)
theorem t16495_ok : checkTreeNode 12 85 8 [1,7,4,0,3,5,0,6,0,0,2] [] [] t16495 = true := by
  decide +kernel
def t16494 : CertTree := (.dual 48 [(2,p 0x2eb96941724e610728f1883162882),(1,p 0x2eb96941320e60e728d1483122082),(2,p 0x2eb96941120e60e728d1083122082),(3,p 0x172d292239cc14840e1882),(1,p 0xb52839ce10840a1082)] [])
theorem t16494_ok : checkTreeNode 12 85 8 [1,0,4,0,3,5,0,6,0,0,2] [7] [] t16494 = true := by
  decide +kernel
def t16493 : CertTree := (.conflictDup 1 3 9 11)
theorem t16493_ok : checkTreeNode 12 85 8 [1,5,4,0,3,0,0,0,0,7,2] [] [] t16493 = true := by
  decide +kernel
def t16492 : CertTree := (.branch false t32958 [(3,t32959),(5,t32960),(6,t32961),(7,t32962),(9,t32963)])
theorem t16492_ok : checkTreeNode 12 85 8 [1,5,4,0,3,0,0,0,7,0,2] [] [] t16492 = true := by
  dsimp only [t16492, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t32958_ok,t32959_ok,t32960_ok,t32961_ok,t32962_ok,t32963_ok]
  decide +kernel
def t16491 : CertTree := (.branch false t32952 [(3,t32953),(5,t32954),(6,t32955),(8,t32956),(9,t32957)])
theorem t16491_ok : checkTreeNode 12 85 8 [1,5,4,0,3,0,0,7,0,0,2] [] [] t16491 = true := by
  dsimp only [t16491, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t32952_ok,t32953_ok,t32954_ok,t32955_ok,t32956_ok,t32957_ok]
  decide +kernel
def t16490 : CertTree := (.branch false t32946 [(3,t32947),(5,t32948),(7,t32949),(8,t32950),(9,t32951)])
theorem t16490_ok : checkTreeNode 12 85 8 [1,5,4,0,3,0,7,0,0,0,2] [] [] t16490 = true := by
  dsimp only [t16490, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t32946_ok,t32947_ok,t32948_ok,t32949_ok,t32950_ok,t32951_ok]
  decide +kernel
def t16489 : CertTree := (.conflictDup 0 3 4 6)
theorem t16489_ok : checkTreeNode 12 85 8 [1,5,4,0,3,7,0,0,0,0,2] [] [] t16489 = true := by
  decide +kernel
def t16488 : CertTree := (.conflictDup 0 3 3 5)
theorem t16488_ok : checkTreeNode 12 85 8 [1,5,4,7,3,0,0,0,0,0,2] [] [] t16488 = true := by
  decide +kernel
def t16487 : CertTree := (.dual 48 [(2,p 0x5d75d74c831478c41852082902),(1,p 0x5d75d344731468a41842082102),(2,p 0x5d75d144731468841842082102),(3,p 0x5d74513c63142908),(1,p 0x16a5113c63182108)] [])
theorem t16487_ok : checkTreeNode 12 85 8 [1,5,4,0,3,0,0,0,0,0,2] [7] [] t16487 = true := by
  decide +kernel
def t16437 : CertTree := (.dual 25 [(1,p 0x5d13c62905922082),(1,p 0x4d13c62905922082),(1,p 0x4d13462905922082),(2,p 0x44f34629048a1082)] [])
theorem t16437_ok : checkTreeNode 12 85 8 [1,0,0,3,0,0,0,7,5,4,2] [] [] t16437 = true := by
  decide +kernel
def t16436 : CertTree := (.branch false t32772 [(1,t32773),(2,t32774),(4,t32775),(5,t32776),(7,t32777)])
theorem t16436_ok : checkTreeNode 12 85 8 [1,0,0,3,0,0,7,0,5,4,2] [] [] t16436 = true := by
  dsimp only [t16436, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t32772_ok,t32773_ok,t32774_ok,t32775_ok,t32776_ok,t32777_ok]
  decide +kernel
def t16435 : CertTree := (.branch false t32766 [(1,t32767),(2,t32768),(4,t32769),(6,t32770),(7,t32771)])
theorem t16435_ok : checkTreeNode 12 85 8 [1,0,0,3,0,7,0,0,5,4,2] [] [] t16435 = true := by
  dsimp only [t16435, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t32766_ok,t32767_ok,t32768_ok,t32769_ok,t32770_ok,t32771_ok]
  decide +kernel
def t16434 : CertTree := (.dual 9998 [(714,p 0xbae99062873106962882),(715,p 0x44f34631448a1082),(1428,p 0x113c631838a1082)] [])
theorem t16434_ok : checkTreeNode 12 85 8 [1,0,0,3,7,0,0,0,5,4,2] [] [] t16434 = true := by
  decide +kernel
def t16433 : CertTree := (.dual 8 [(1,p 0xba689e314814a3122082),(1,p 0x113cd14a50a1082),(1,p 0x79a294a)] [])
theorem t16433_ok : checkTreeNode 12 85 8 [1,0,7,3,0,0,0,0,5,4,2] [] [] t16433 = true := by
  decide +kernel
def t16432 : CertTree := (.dual 10000 [(1111,p 0xba679a314824418820c2),(1111,p 0x113cd2c529020c6),(1111,p 0x44f34529418c6),(1111,p 0x2279a294a),(1112,p 0x79a294a),(1111,p 0x1e318c)] [])
theorem t16432_ok : checkTreeNode 12 85 8 [1,7,0,3,0,0,0,0,5,4,2] [] [] t16432 = true := by
  decide +kernel
def t16431 : CertTree := (.dual 48 [(2,p 0x175d34472906962882),(1,p 0x174d13c62905922082),(2,p 0x174513c62904922082),(3,p 0x1144f34529038e1882),(1,p 0x113cd14a50a1082)] [])
theorem t16431_ok : checkTreeNode 12 85 8 [1,0,0,3,0,0,0,0,5,4,2] [7] [] t16431 = true := by
  decide +kernel
def t7633 : CertTree := (.conflictDup 4 6 9 11)
theorem t7633_ok : checkTreeNode 12 85 7 [1,0,4,0,3,5,0,0,0,6,2] [] [] t7633 = true := by
  decide +kernel
def t7632 : CertTree := (.branch false t16500 [(1,t16501),(3,t16502),(6,t16503),(7,t16504),(9,t16505)])
theorem t7632_ok : checkTreeNode 12 85 7 [1,0,4,0,3,5,0,0,6,0,2] [] [] t7632 = true := by
  dsimp only [t7632, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t16500_ok,t16501_ok,t16502_ok,t16503_ok,t16504_ok,t16505_ok]
  decide +kernel
def t7631 : CertTree := (.branch false t16494 [(1,t16495),(3,t16496),(6,t16497),(8,t16498),(9,t16499)])
theorem t7631_ok : checkTreeNode 12 85 7 [1,0,4,0,3,5,0,6,0,0,2] [] [] t7631 = true := by
  dsimp only [t7631, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t16494_ok,t16495_ok,t16496_ok,t16497_ok,t16498_ok,t16499_ok]
  decide +kernel
def t7630 : CertTree := (.dual 10006 [(417,p 0x2ebae5a0e2d0616829120831e3882),(1250,p 0x2eba2420e14840e1882)] [])
theorem t7630_ok : checkTreeNode 12 85 7 [1,0,4,0,3,5,6,0,0,0,2] [] [] t7630 = true := by
  decide +kernel
def t7629 : CertTree := (.dual 48 [(2,p 0x175d75c939841ca1ce4162882),(1,p 0xbaeba641cc1ce5122082),(2,p 0xbaeba241cc1ce5122082),(3,p 0x5d74511ce60e1882),(1,p 0x16a5111ce70a1082)] [])
theorem t7629_ok : checkTreeNode 12 85 7 [1,0,4,6,3,5,0,0,0,0,2] [] [] t7629 = true := by
  decide +kernel
def t7628 : CertTree := (.dual 10000 [(385,p 0x2ebae990730739468a41852082902),(384,p 0x2eba6990730739468a41852082902),(3077,p 0x5d344739c2108),(2308,p 0x9a239ce)] [])
theorem t7628_ok : checkTreeNode 12 85 7 [1,6,4,0,3,5,0,0,0,0,2] [] [] t7628 = true := by
  decide +kernel
def t7627 : CertTree := (.dual 48 [(2,p 0x5d75d724e610728f1883162882),(1,p 0x5d75d320e60e728d1483122082),(2,p 0x5d75d120e60e728d1083122082),(3,p 0xbae8a239cc14840e1882),(1,p 0x2d4a2239ce10840a1082)] [])
theorem t7627_ok : checkTreeNode 12 85 7 [1,0,4,0,3,5,0,0,0,0,2] [6] [] t7627 = true := by
  decide +kernel
def t7626 : CertTree := (.branch false t16487 [(3,t16488),(5,t16489),(6,t16490),(7,t16491),(8,t16492),(9,t16493)])
theorem t7626_ok : checkTreeNode 12 85 7 [1,5,4,0,3,0,0,0,0,0,2] [] [] t7626 = true := by
  dsimp only [t7626, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t16487_ok,t16488_ok,t16489_ok,t16490_ok,t16491_ok,t16492_ok,t16493_ok]
  decide +kernel
def t7617 : CertTree := (.branch false t16431 [(1,t16432),(2,t16433),(4,t16434),(5,t16435),(6,t16436),(7,t16437)])
theorem t7617_ok : checkTreeNode 12 85 7 [1,0,0,3,0,0,0,0,5,4,2] [] [] t7617 = true := by
  dsimp only [t7617, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t16431_ok,t16432_ok,t16433_ok,t16434_ok,t16435_ok,t16436_ok,t16437_ok]
  decide +kernel
def t2957 : CertTree := (.branch false t7627 [(1,t7628),(3,t7629),(6,t7630),(7,t7631),(8,t7632),(9,t7633)])
theorem t2957_ok : checkTreeNode 12 85 6 [1,0,4,0,3,5,0,0,0,0,2] [] [] t2957 = true := by
  dsimp only [t2957, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t7627_ok,t7628_ok,t7629_ok,t7630_ok,t7631_ok,t7632_ok,t7633_ok]
  decide +kernel
def t2956 : CertTree := (.dual 48 [(2,p 0x5d75d74c8314398818c3162882),(1,p 0x2ebae9a2398a18c4122082),(2,p 0x2ebae8a2398a18c4122082),(3,p 0x175d144f18c50e1882),(1,p 0x5a9444f18c60a1082)] [])
theorem t2956_ok : checkTreeNode 12 85 6 [1,0,4,5,3,0,0,0,0,0,2] [] [] t2956 = true := by
  decide +kernel
def t2955 : CertTree := (.advance 0 2 t7626)
theorem t2955_ok : checkTreeNode 12 85 6 [1,5,4,0,3,0,0,0,0,0,2] [] [] t2955 = true := by
  dsimp only [t2955, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t7626_ok]
  decide +kernel
def t2954 : CertTree := (.dual 48 [(2,p 0xbaebae990628f1883162882),(1,p 0xbaeba688e628d1483122082),(2,p 0xbaeba288e628d1083122082),(3,p 0x2eba289e318a14840e1882),(1,p 0xb52889e318c10840a1082)] [])
theorem t2954_ok : checkTreeNode 12 85 6 [1,0,4,0,3,0,0,0,0,0,2] [5] [] t2954 = true := by
  decide +kernel
def t2952 : CertTree := (.advance 9 11 t7617)
theorem t2952_ok : checkTreeNode 12 85 6 [1,0,0,3,0,0,0,0,5,4,2] [] [] t2952 = true := by
  dsimp only [t2952, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t7617_ok]
  decide +kernel
end Pure12L85
