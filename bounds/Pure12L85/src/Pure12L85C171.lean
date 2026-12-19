import Pure12L85C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000

namespace Pure12L85
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge
open LeapsInBounds.Golomb
def t211130 : CertTree := (.conflictDup 0 5 7 11)
theorem t211130_ok : checkTreeNode 12 85 19 [1,7,13,10,2,14,3,18,6,5,4] [] [] t211130 = true := by
  decide +kernel
def t211129 : CertTree := (.dual 48 [(2,p 0xb968389418420a),(1,p 0x5c941c420c),(2,p 0x5c841c420c),(3,p 0x22420e),(1,p 0x4210)] [])
theorem t211129_ok : checkTreeNode 12 85 19 [1,7,13,10,2,14,3,0,6,5,4] [18] [] t211129 = true := by
  decide +kernel
def t210938 : CertTree := (.branch false t211129 [(7,t211130)])
theorem t210938_ok : checkTreeNode 12 85 18 [1,7,13,10,2,14,3,0,6,5,4] [] [] t210938 = true := by
  dsimp only [t210938, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t211129_ok,t211130_ok]
  decide +kernel
def t210249 : CertTree := (.advance 5 7 t210938)
theorem t210249_ok : checkTreeNode 12 85 17 [1,7,13,10,2,14,3,0,6,5,4] [] [] t210249 = true := by
  dsimp only [t210249, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t210938_ok]
  decide +kernel
def t208398 : CertTree := (.conflictDup 5 7 7 9)
theorem t208398_ok : checkTreeNode 12 85 16 [1,8,5,0,2,10,11,6,15,3,4] [] [] t208398 = true := by
  decide +kernel
def t208397 : CertTree := (.conflictDup 3 5 6 8)
theorem t208397_ok : checkTreeNode 12 85 16 [1,8,5,15,2,10,11,6,0,3,4] [] [] t208397 = true := by
  decide +kernel
def t208396 : CertTree := (.dual 48 [(2,p 0x172d2816938949878c41852082902),(1,p 0xb96940949c68a41842082102),(2,p 0x5cb4a068841842082102),(3,p 0xb4a42908),(1,p 0x2108)] [])
theorem t208396_ok : checkTreeNode 12 85 16 [1,8,5,0,2,10,11,6,0,3,4] [15] [] t208396 = true := by
  decide +kernel
def t208384 : CertTree := (.advance 4 6 t210249)
theorem t208384_ok : checkTreeNode 12 85 16 [1,7,13,10,2,14,3,0,6,5,4] [] [] t208384 = true := by
  dsimp only [t208384, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t210249_ok]
  decide +kernel
def t202131 : CertTree := (.branch false t208396 [(3,t208397),(8,t208398)])
theorem t202131_ok : checkTreeNode 12 85 15 [1,8,5,0,2,10,11,6,0,3,4] [] [] t202131 = true := by
  dsimp only [t202131, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t208396_ok,t208397_ok,t208398_ok]
  decide +kernel
def t202085 : CertTree := (.conflictDup 2 5 7 10)
theorem t202085_ok : checkTreeNode 12 85 15 [1,7,13,10,2,0,3,14,6,5,4] [] [] t202085 = true := by
  decide +kernel
def t202084 : CertTree := (.advance 8 11 t208384)
theorem t202084_ok : checkTreeNode 12 85 15 [1,7,13,10,2,14,3,0,6,5,4] [] [] t202084 = true := by
  dsimp only [t202084, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t208384_ok]
  decide +kernel
def t202083 : CertTree := (.dual 48 [(2,p 0x5cb41c99062873103186),(1,p 0x2e4a0e4473143188),(2,p 0x2e420e4473143188),(3,p 0x1121071e318a),(1,p 0x8420318c)] [])
theorem t202083_ok : checkTreeNode 12 85 15 [1,7,13,10,2,0,3,0,6,5,4] [14] [] t202083 = true := by
  decide +kernel
def t188013 : CertTree := (.advance 0 3 t202131)
theorem t188013_ok : checkTreeNode 12 85 14 [1,8,5,0,2,10,11,6,0,3,4] [] [] t188013 = true := by
  dsimp only [t188013, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t202131_ok]
  decide +kernel
def t188012 : CertTree := (.conflictDup 4 7 8 11)
theorem t188012_ok : checkTreeNode 12 85 14 [1,10,5,0,2,6,12,9,13,3,4] [] [] t188012 = true := by
  decide +kernel
def t188011 : CertTree := (.conflictDup 3 6 6 8)
theorem t188011_ok : checkTreeNode 12 85 14 [1,10,5,13,2,6,12,9,0,3,4] [] [] t188011 = true := by
  decide +kernel
def t188010 : CertTree := (.dual 48 [(2,p 0x172d2816938949878c41852082902),(1,p 0xb96940949c68a41842082102),(2,p 0x5cb4a068841842082102),(3,p 0xb4a42908),(1,p 0x2108)] [])
theorem t188010_ok : checkTreeNode 12 85 14 [1,10,5,0,2,6,12,9,0,3,4] [13] [] t188010 = true := by
  decide +kernel
def t188009 : CertTree := (.conflictDup 4 7 8 11)
theorem t188009_ok : checkTreeNode 12 85 14 [1,9,5,0,2,6,12,11,13,3,4] [] [] t188009 = true := by
  decide +kernel
def t188008 : CertTree := (.conflictDup 1 5 5 8)
theorem t188008_ok : checkTreeNode 12 85 14 [1,9,5,13,2,6,12,11,0,3,4] [] [] t188008 = true := by
  decide +kernel
def t188007 : CertTree := (.dual 48 [(2,p 0x172d2816938949878c41852082902),(1,p 0xb96940949c68a41842082102),(2,p 0x5cb4a068841842082102),(3,p 0xb4a42908),(1,p 0x2108)] [])
theorem t188007_ok : checkTreeNode 12 85 14 [1,9,5,0,2,6,12,11,0,3,4] [13] [] t188007 = true := by
  decide +kernel
def t188006 : CertTree := (.dual 2 [(1,p 0x2908)] [])
theorem t188006_ok : checkTreeNode 12 85 14 [1,9,5,0,2,6,11,12,13,3,4] [] [] t188006 = true := by
  decide +kernel
def t188005 : CertTree := (.conflictDup 1 5 5 8)
theorem t188005_ok : checkTreeNode 12 85 14 [1,9,5,13,2,6,11,12,0,3,4] [] [] t188005 = true := by
  decide +kernel
def t188004 : CertTree := (.dual 48 [(2,p 0x172d2816938949878c41852082902),(1,p 0xb96940949c68a41842082102),(2,p 0x5cb4a068841842082102),(3,p 0xb4a42908),(1,p 0x2108)] [])
theorem t188004_ok : checkTreeNode 12 85 14 [1,9,5,0,2,6,11,12,0,3,4] [13] [] t188004 = true := by
  decide +kernel
def t187865 : CertTree := (.dual 10003 [(526,p 0x4c8314418834518828c2),(527,p 0x44831439882c518828c2)] [])
theorem t187865_ok : checkTreeNode 12 85 14 [1,7,0,10,2,0,3,13,6,5,4] [] [] t187865 = true := by
  decide +kernel
def t187864 : CertTree := (.conflictDup 4 6 8 11)
theorem t187864_ok : checkTreeNode 12 85 14 [1,7,0,10,2,13,3,0,6,5,4] [] [] t187864 = true := by
  decide +kernel
def t187863 : CertTree := (.branch false t202083 [(5,t202084),(7,t202085)])
theorem t187863_ok : checkTreeNode 12 85 14 [1,7,13,10,2,0,3,0,6,5,4] [] [] t187863 = true := by
  dsimp only [t187863, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t202083_ok,t202084_ok,t202085_ok]
  decide +kernel
def t187862 : CertTree := (.dual 48 [(2,p 0x2e5a0e4c8314398834518828c2),(1,p 0x2e4a0e44731431882c418820c2),(2,p 0x2e420e447314318824418820c2),(3,p 0x1121071e318a1c318818c2),(1,p 0x8420318c)] [])
theorem t187862_ok : checkTreeNode 12 85 14 [1,7,0,10,2,0,3,0,6,5,4] [13] [] t187862 = true := by
  decide +kernel
def t187861 : CertTree := (.conflictDup 2 5 7 10)
theorem t187861_ok : checkTreeNode 12 85 14 [1,7,10,12,2,0,3,13,6,5,4] [] [] t187861 = true := by
  decide +kernel
def t187860 : CertTree := (.conflictDup 4 6 8 11)
theorem t187860_ok : checkTreeNode 12 85 14 [1,7,10,12,2,13,3,0,6,5,4] [] [] t187860 = true := by
  decide +kernel
def t187859 : CertTree := (.dual 48 [(2,p 0x5cb41c99062873103186),(1,p 0x2e4a0e4473143188),(2,p 0x2e420e4473143188),(3,p 0x1121071e318a),(1,p 0x8420318c)] [])
theorem t187859_ok : checkTreeNode 12 85 14 [1,7,10,12,2,0,3,0,6,5,4] [13] [] t187859 = true := by
  decide +kernel
def t187858 : CertTree := (.conflictDup 6 8 8 10)
theorem t187858_ok : checkTreeNode 12 85 14 [1,6,0,8,2,12,3,13,11,5,4] [] [] t187858 = true := by
  decide +kernel
def t187857 : CertTree := (.conflictDup 0 3 8 11)
theorem t187857_ok : checkTreeNode 12 85 14 [1,6,13,8,2,12,3,0,11,5,4] [] [] t187857 = true := by
  decide +kernel
def t187856 : CertTree := (.dual 48 [(2,p 0xb968389418420a34518828c2),(1,p 0x5c941c420c2c418820c2),(2,p 0x5c841c420c24418820c2),(3,p 0x22420e1c318818c2),(1,p 0x4210)] [])
theorem t187856_ok : checkTreeNode 12 85 14 [1,6,0,8,2,12,3,0,11,5,4] [13] [] t187856 = true := by
  decide +kernel
def t160765 : CertTree := (.advance 1 3 t188013)
theorem t160765_ok : checkTreeNode 12 85 13 [1,8,5,0,2,10,11,6,0,3,4] [] [] t160765 = true := by
  dsimp only [t160765, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t188013_ok]
  decide +kernel
def t160764 : CertTree := (.conflictDup 1 3 8 10)
theorem t160764_ok : checkTreeNode 12 85 13 [1,10,5,0,2,6,0,9,12,3,4] [] [] t160764 = true := by
  decide +kernel
def t160763 : CertTree := (.branch false t188010 [(3,t188011),(8,t188012)])
theorem t160763_ok : checkTreeNode 12 85 13 [1,10,5,0,2,6,12,9,0,3,4] [] [] t160763 = true := by
  dsimp only [t160763, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t188010_ok,t188011_ok,t188012_ok]
  decide +kernel
def t160762 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c8),(1,p 0x2e5a504c839839ca),(2,p 0x2e5a5044839839ca),(3,p 0x2d292239cc),(1,p 0x39ce)] [])
theorem t160762_ok : checkTreeNode 12 85 13 [1,10,5,12,2,6,0,9,0,3,4] [] [] t160762 = true := by
  decide +kernel
def t160761 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839478c41852082902),(1,p 0x5cb4a0990730739468a41842082102),(2,p 0x5cb4a0890730739468841842082102),(3,p 0x5a524473982908),(1,p 0x739c2108)] [])
theorem t160761_ok : checkTreeNode 12 85 13 [1,10,5,0,2,6,0,9,0,3,4] [12] [] t160761 = true := by
  decide +kernel
def t160760 : CertTree := (.conflictDup 0 3 8 10)
theorem t160760_ok : checkTreeNode 12 85 13 [1,9,5,0,2,6,0,11,12,3,4] [] [] t160760 = true := by
  decide +kernel
def t160759 : CertTree := (.branch false t188007 [(3,t188008),(8,t188009)])
theorem t160759_ok : checkTreeNode 12 85 13 [1,9,5,0,2,6,12,11,0,3,4] [] [] t160759 = true := by
  dsimp only [t160759, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t188007_ok,t188008_ok,t188009_ok]
  decide +kernel
def t160758 : CertTree := (.conflictDup 1 3 3 5)
theorem t160758_ok : checkTreeNode 12 85 13 [1,9,5,12,2,6,0,11,0,3,4] [] [] t160758 = true := by
  decide +kernel
def t160757 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839478c41852082902),(1,p 0x5cb4a0990730739468a41842082102),(2,p 0x5cb4a0890730739468841842082102),(3,p 0x5a524473982908),(1,p 0x739c2108)] [])
theorem t160757_ok : checkTreeNode 12 85 13 [1,9,5,0,2,6,0,11,0,3,4] [12] [] t160757 = true := by
  decide +kernel
def t160756 : CertTree := (.conflictDup 4 7 8 11)
theorem t160756_ok : checkTreeNode 12 85 13 [1,9,5,0,2,6,11,0,12,3,4] [] [] t160756 = true := by
  decide +kernel
def t160755 : CertTree := (.branch false t188004 [(3,t188005),(8,t188006)])
theorem t160755_ok : checkTreeNode 12 85 13 [1,9,5,0,2,6,11,12,0,3,4] [] [] t160755 = true := by
  dsimp only [t160755, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t188004_ok,t188005_ok,t188006_ok]
  decide +kernel
def t160754 : CertTree := (.conflictDup 2 4 5 7)
theorem t160754_ok : checkTreeNode 12 85 13 [1,9,5,12,2,6,11,0,0,3,4] [] [] t160754 = true := by
  decide +kernel
def t160753 : CertTree := (.dual 48 [(2,p 0x5d72d0712830841478c41852082902),(1,p 0x2eb92838841868a41842082102),(2,p 0x2eb90838841868841842082102),(3,p 0x1744841c2908),(1,p 0x84202108)] [])
theorem t160753_ok : checkTreeNode 12 85 13 [1,9,5,0,2,6,11,0,0,3,4] [12] [] t160753 = true := by
  decide +kernel
def t160540 : CertTree := (.branch false t187862 [(2,t187863),(5,t187864),(7,t187865)])
theorem t160540_ok : checkTreeNode 12 85 13 [1,7,0,10,2,0,3,0,6,5,4] [] [] t160540 = true := by
  dsimp only [t160540, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t187862_ok,t187863_ok,t187864_ok,t187865_ok]
  decide +kernel
def t160539 : CertTree := (.conflictDup 6 8 8 11)
theorem t160539_ok : checkTreeNode 12 85 13 [1,7,10,0,2,0,3,12,6,5,4] [] [] t160539 = true := by
  decide +kernel
def t160538 : CertTree := (.conflictDup 5 7 8 11)
theorem t160538_ok : checkTreeNode 12 85 13 [1,7,10,0,2,12,3,0,6,5,4] [] [] t160538 = true := by
  decide +kernel
def t160537 : CertTree := (.branch false t187859 [(5,t187860),(7,t187861)])
theorem t160537_ok : checkTreeNode 12 85 13 [1,7,10,12,2,0,3,0,6,5,4] [] [] t160537 = true := by
  dsimp only [t160537, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t187859_ok,t187860_ok,t187861_ok]
  decide +kernel
def t160536 : CertTree := (.dual 48 [(2,p 0x2e5a0e4c831478c41852082902),(1,p 0x2e4a0e44731468a41842082102),(2,p 0x2e420e44731468841842082102),(3,p 0x22420e3c63142908),(1,p 0x1084063182108)] [])
theorem t160536_ok : checkTreeNode 12 85 13 [1,7,10,0,2,0,3,0,6,5,4] [12] [] t160536 = true := by
  decide +kernel
def t160535 : CertTree := (.conflictDup 0 3 8 10)
theorem t160535_ok : checkTreeNode 12 85 13 [1,6,10,0,2,0,3,8,12,5,4] [] [] t160535 = true := by
  decide +kernel
def t160534 : CertTree := (.conflictDup 0 3 4 7)
theorem t160534_ok : checkTreeNode 12 85 13 [1,6,10,0,2,12,3,8,0,5,4] [] [] t160534 = true := by
  decide +kernel
def t160533 : CertTree := (.dual 10 [(1,p 0xb96940b49c99062873103186)] [])
theorem t160533_ok : checkTreeNode 12 85 13 [1,6,10,12,2,0,3,8,0,5,4] [] [] t160533 = true := by
  decide +kernel
def t160532 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e4c831478c41852082902),(1,p 0x5cb4a04a4e44731468a41842082102),(2,p 0x2e5a5044731468841842082102),(3,p 0x5a523c63142908),(1,p 0x63182108)] [])
theorem t160532_ok : checkTreeNode 12 85 13 [1,6,10,0,2,0,3,8,0,5,4] [12] [] t160532 = true := by
  decide +kernel
def t160531 : CertTree := (.dual 10000 [(556,p 0x4c931439882c518828c2),(555,p 0x44831439882c518828c2)] [])
theorem t160531_ok : checkTreeNode 12 85 13 [1,6,0,8,2,0,3,12,11,5,4] [] [] t160531 = true := by
  decide +kernel
def t160530 : CertTree := (.branch false t187856 [(2,t187857),(7,t187858)])
theorem t160530_ok : checkTreeNode 12 85 13 [1,6,0,8,2,12,3,0,11,5,4] [] [] t160530 = true := by
  dsimp only [t160530, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t187856_ok,t187857_ok,t187858_ok]
  decide +kernel
def t160529 : CertTree := (.conflictDup 2 4 8 11)
theorem t160529_ok : checkTreeNode 12 85 13 [1,6,12,8,2,0,3,0,11,5,4] [] [] t160529 = true := by
  decide +kernel
def t160528 : CertTree := (.dual 48 [(2,p 0x2e5a0e4c8314398834518828c2),(1,p 0x2e4a0e44731431882c418820c2),(2,p 0x2e420e447314318824418820c2),(3,p 0x1121071e318a1c318818c2),(1,p 0x8420318c)] [])
theorem t160528_ok : checkTreeNode 12 85 13 [1,6,0,8,2,0,3,0,11,5,4] [12] [] t160528 = true := by
  decide +kernel
def t160527 : CertTree := (.conflictDup 0 3 5 7)
theorem t160527_ok : checkTreeNode 12 85 13 [1,6,8,0,2,12,3,10,11,5,4] [] [] t160527 = true := by
  decide +kernel
def t160526 : CertTree := (.conflictDup 2 4 8 11)
theorem t160526_ok : checkTreeNode 12 85 13 [1,6,8,12,2,0,3,10,11,5,4] [] [] t160526 = true := by
  decide +kernel
def t160525 : CertTree := (.dual 48 [(2,p 0x4c831478c41852082902),(1,p 0x44731468a41842082102),(2,p 0x44731468841842082102),(3,p 0x3c63142908),(1,p 0x63182108)] [])
theorem t160525_ok : checkTreeNode 12 85 13 [1,6,8,0,2,0,3,10,11,5,4] [12] [] t160525 = true := by
  decide +kernel
def t122443 : CertTree := (.conflictDup 0 3 8 10)
theorem t122443_ok : checkTreeNode 12 85 12 [1,8,5,0,2,0,10,6,11,3,4] [] [] t122443 = true := by
  decide +kernel
def t122442 : CertTree := (.conflictDup 1 3 4 6)
theorem t122442_ok : checkTreeNode 12 85 12 [1,8,5,0,2,11,10,6,0,3,4] [] [] t122442 = true := by
  decide +kernel
def t122441 : CertTree := (.conflictDup 2 4 6 8)
theorem t122441_ok : checkTreeNode 12 85 12 [1,8,5,11,2,0,10,6,0,3,4] [] [] t122441 = true := by
  decide +kernel
def t122440 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e4c831478c41852082902),(1,p 0x5cb4a04a4e44731468a41842082102),(2,p 0x2e5a5044731468841842082102),(3,p 0x5a523c63142908),(1,p 0x63182108)] [])
theorem t122440_ok : checkTreeNode 12 85 12 [1,8,5,0,2,0,10,6,0,3,4] [11] [] t122440 = true := by
  decide +kernel
def t122439 : CertTree := (.conflictDup 0 3 8 10)
theorem t122439_ok : checkTreeNode 12 85 12 [1,8,5,0,2,10,0,6,11,3,4] [] [] t122439 = true := by
  decide +kernel
def t122438 : CertTree := (.advance 4 6 t160765)
theorem t122438_ok : checkTreeNode 12 85 12 [1,8,5,0,2,10,11,6,0,3,4] [] [] t122438 = true := by
  dsimp only [t122438, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t160765_ok]
  decide +kernel
def t122437 : CertTree := (.conflictDup 1 3 3 5)
theorem t122437_ok : checkTreeNode 12 85 12 [1,8,5,11,2,10,0,6,0,3,4] [] [] t122437 = true := by
  decide +kernel
def t122436 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839478c41852082902),(1,p 0x5cb4a0990730739468a41842082102),(2,p 0x5cb4a0890730739468841842082102),(3,p 0x5a524473982908),(1,p 0x739c2108)] [])
theorem t122436_ok : checkTreeNode 12 85 12 [1,8,5,0,2,10,0,6,0,3,4] [11] [] t122436 = true := by
  decide +kernel
def t122435 : CertTree := (.conflictDup 0 3 8 10)
theorem t122435_ok : checkTreeNode 12 85 12 [1,8,5,0,2,0,6,10,11,3,4] [] [] t122435 = true := by
  decide +kernel
def t122434 : CertTree := (.conflictDup 1 3 4 6)
theorem t122434_ok : checkTreeNode 12 85 12 [1,8,5,0,2,11,6,10,0,3,4] [] [] t122434 = true := by
  decide +kernel
def t122433 : CertTree := (.conflictDup 2 4 6 8)
theorem t122433_ok : checkTreeNode 12 85 12 [1,8,5,11,2,0,6,10,0,3,4] [] [] t122433 = true := by
  decide +kernel
def t122432 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e4c831478c41852082902),(1,p 0x5cb4a04a4e44731468a41842082102),(2,p 0x2e5a5044731468841842082102),(3,p 0x5a523c63142908),(1,p 0x63182108)] [])
theorem t122432_ok : checkTreeNode 12 85 12 [1,8,5,0,2,0,6,10,0,3,4] [11] [] t122432 = true := by
  decide +kernel
def t122431 : CertTree := (.branch false t160761 [(3,t160762),(6,t160763),(8,t160764)])
theorem t122431_ok : checkTreeNode 12 85 12 [1,10,5,0,2,6,0,9,0,3,4] [] [] t122431 = true := by
  dsimp only [t122431, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t160761_ok,t160762_ok,t160763_ok,t160764_ok]
  decide +kernel
def t122430 : CertTree := (.conflictDup 1 3 8 10)
theorem t122430_ok : checkTreeNode 12 85 12 [1,9,5,0,2,6,0,0,11,3,4] [] [] t122430 = true := by
  decide +kernel
def t122429 : CertTree := (.branch false t160757 [(3,t160758),(6,t160759),(8,t160760)])
theorem t122429_ok : checkTreeNode 12 85 12 [1,9,5,0,2,6,0,11,0,3,4] [] [] t122429 = true := by
  dsimp only [t122429, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t160757_ok,t160758_ok,t160759_ok,t160760_ok]
  decide +kernel
def t122428 : CertTree := (.branch false t160753 [(3,t160754),(7,t160755),(8,t160756)])
theorem t122428_ok : checkTreeNode 12 85 12 [1,9,5,0,2,6,11,0,0,3,4] [] [] t122428 = true := by
  dsimp only [t122428, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t160753_ok,t160754_ok,t160755_ok,t160756_ok]
  decide +kernel
def t122427 : CertTree := (.dual 48 [(2,p 0xbaeb92730839439c8),(1,p 0x5d74c839839ca),(2,p 0x5d744839839ca),(3,p 0x2e8a239cc),(1,p 0x2239ce)] [])
theorem t122427_ok : checkTreeNode 12 85 12 [1,9,5,11,2,6,0,0,0,3,4] [] [] t122427 = true := by
  decide +kernel
def t122426 : CertTree := (.dual 48 [(2,p 0xbaeb92730839478c41852082902),(1,p 0xbae990730739468a41842082102),(2,p 0xbae890730739468841842082102),(3,p 0x5d14473982908),(1,p 0x44739c2108)] [])
theorem t122426_ok : checkTreeNode 12 85 12 [1,9,5,0,2,6,0,0,0,3,4] [11] [] t122426 = true := by
  decide +kernel
def t122218 : CertTree := (.advance 3 5 t160540)
theorem t122218_ok : checkTreeNode 12 85 12 [1,7,0,10,2,0,3,0,6,5,4] [] [] t122218 = true := by
  dsimp only [t122218, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t160540_ok]
  decide +kernel
def t122217 : CertTree := (.branch false t160536 [(3,t160537),(5,t160538),(7,t160539)])
theorem t122217_ok : checkTreeNode 12 85 12 [1,7,10,0,2,0,3,0,6,5,4] [] [] t122217 = true := by
  dsimp only [t122217, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t160536_ok,t160537_ok,t160538_ok,t160539_ok]
  decide +kernel
def t122216 : CertTree := (.conflictDup 0 3 6 8)
theorem t122216_ok : checkTreeNode 12 85 12 [1,7,6,0,2,0,3,11,10,5,4] [] [] t122216 = true := by
  decide +kernel
def t122215 : CertTree := (.conflictDup 0 3 5 7)
theorem t122215_ok : checkTreeNode 12 85 12 [1,7,6,0,2,11,3,0,10,5,4] [] [] t122215 = true := by
  decide +kernel
def t122214 : CertTree := (.conflictDup 2 5 8 11)
theorem t122214_ok : checkTreeNode 12 85 12 [1,7,6,11,2,0,3,0,10,5,4] [] [] t122214 = true := by
  decide +kernel
def t122213 : CertTree := (.dual 48 [(2,p 0x2e5a0e4c831478c41852082902),(1,p 0x2e4a0e44731468a41842082102),(2,p 0x2e420e44731468841842082102),(3,p 0x22420e3c63142908),(1,p 0x1084063182108)] [])
theorem t122213_ok : checkTreeNode 12 85 12 [1,7,6,0,2,0,3,0,10,5,4] [11] [] t122213 = true := by
  decide +kernel
def t122212 : CertTree := (.dual 10 [(1,p 0x4c8314398834518828c2)] [])
theorem t122212_ok : checkTreeNode 12 85 12 [1,6,0,10,2,0,3,11,8,5,4] [] [] t122212 = true := by
  decide +kernel
def t122211 : CertTree := (.conflictDup 4 6 8 10)
theorem t122211_ok : checkTreeNode 12 85 12 [1,6,0,10,2,11,3,0,8,5,4] [] [] t122211 = true := by
  decide +kernel
def t122210 : CertTree := (.conflictDup 1 3 8 11)
theorem t122210_ok : checkTreeNode 12 85 12 [1,6,11,10,2,0,3,0,8,5,4] [] [] t122210 = true := by
  decide +kernel
def t122209 : CertTree := (.dual 48 [(2,p 0x2e5a0e4c8314398834518828c2),(1,p 0x2e4a0e44731431882c418820c2),(2,p 0x2e420e447314318824418820c2),(3,p 0x1121071e318a1c318818c2),(1,p 0x8420318c)] [])
theorem t122209_ok : checkTreeNode 12 85 12 [1,6,0,10,2,0,3,0,8,5,4] [11] [] t122209 = true := by
  decide +kernel
def t122208 : CertTree := (.branch false t160532 [(3,t160533),(5,t160534),(8,t160535)])
theorem t122208_ok : checkTreeNode 12 85 12 [1,6,10,0,2,0,3,8,0,5,4] [] [] t122208 = true := by
  dsimp only [t122208, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t160532_ok,t160533_ok,t160534_ok,t160535_ok]
  decide +kernel
def t122207 : CertTree := (.branch false t160528 [(2,t160529),(5,t160530),(7,t160531)])
theorem t122207_ok : checkTreeNode 12 85 12 [1,6,0,8,2,0,3,0,11,5,4] [] [] t122207 = true := by
  dsimp only [t122207, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t160528_ok,t160529_ok,t160530_ok,t160531_ok]
  decide +kernel
def t122206 : CertTree := (.dual 9 [(1,p 0x5cb4a05a4e44831439882c518828c2),(1,p 0x318c)] [])
theorem t122206_ok : checkTreeNode 12 85 12 [1,6,0,8,2,0,3,11,0,5,4] [] [] t122206 = true := by
  decide +kernel
def t122205 : CertTree := (.dual 9997 [(370,p 0x5d72d0714830a41442083c718838c2),(741,p 0xba2420e24318818c2),(1482,p 0x1544841c18c6)] [])
theorem t122205_ok : checkTreeNode 12 85 12 [1,6,0,8,2,11,3,0,0,5,4] [] [] t122205 = true := by
  decide +kernel
def t122204 : CertTree := (.dual 33 [(1,p 0x175ca41c89062873103186),(1,p 0xbae4a0e4473143988),(2,p 0xbae4a0e4473143188),(1,p 0xba6420e3c73143188)] [])
theorem t122204_ok : checkTreeNode 12 85 12 [1,6,11,8,2,0,3,0,0,5,4] [] [] t122204 = true := by
  decide +kernel
def t122203 : CertTree := (.dual 48 [(2,p 0xbae5a0e4c8314398834518828c2),(1,p 0xbae4a0e44731431882c418820c2),(2,p 0xbae420e447314318824418820c2),(3,p 0x5d121071e318a1c318818c2),(1,p 0x8420318c)] [])
theorem t122203_ok : checkTreeNode 12 85 12 [1,6,0,8,2,0,3,0,0,5,4] [11] [] t122203 = true := by
  decide +kernel
def t122202 : CertTree := (.branch false t160525 [(3,t160526),(5,t160527)])
theorem t122202_ok : checkTreeNode 12 85 12 [1,6,8,0,2,0,3,10,11,5,4] [] [] t122202 = true := by
  dsimp only [t122202, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t160525_ok,t160526_ok,t160527_ok]
  decide +kernel
def t122201 : CertTree := (.conflictDup 4 6 6 8)
theorem t122201_ok : checkTreeNode 12 85 12 [1,6,8,0,2,11,3,10,0,5,4] [] [] t122201 = true := by
  decide +kernel
def t122200 : CertTree := (.conflictDup 3 5 6 8)
theorem t122200_ok : checkTreeNode 12 85 12 [1,6,8,11,2,0,3,10,0,5,4] [] [] t122200 = true := by
  decide +kernel
def t122199 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e4c831478c41852082902),(1,p 0x5cb4a04a4e44731468a41842082102),(2,p 0x2e5a5044731468841842082102),(3,p 0x5a523c63142908),(1,p 0x63182108)] [])
theorem t122199_ok : checkTreeNode 12 85 12 [1,6,8,0,2,0,3,10,0,5,4] [11] [] t122199 = true := by
  decide +kernel
def t85455 : CertTree := (.conflictDup 1 3 8 10)
theorem t85455_ok : checkTreeNode 12 85 11 [1,8,5,0,2,0,0,6,10,3,4] [] [] t85455 = true := by
  decide +kernel
def t85454 : CertTree := (.branch false t122440 [(3,t122441),(5,t122442),(8,t122443)])
theorem t85454_ok : checkTreeNode 12 85 11 [1,8,5,0,2,0,10,6,0,3,4] [] [] t85454 = true := by
  dsimp only [t85454, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t122440_ok,t122441_ok,t122442_ok,t122443_ok]
  decide +kernel
def t85453 : CertTree := (.branch false t122436 [(3,t122437),(6,t122438),(8,t122439)])
theorem t85453_ok : checkTreeNode 12 85 11 [1,8,5,0,2,10,0,6,0,3,4] [] [] t85453 = true := by
  dsimp only [t85453, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t122436_ok,t122437_ok,t122438_ok,t122439_ok]
  decide +kernel
def t85452 : CertTree := (.dual 48 [(2,p 0x172d282e99062873103186),(1,p 0xb9694134473143188),(2,p 0xb9694114473143188),(3,p 0xb4a489e318a),(1,p 0x1e318c)] [])
theorem t85452_ok : checkTreeNode 12 85 11 [1,8,5,10,2,0,0,6,0,3,4] [] [] t85452 = true := by
  decide +kernel
def t85451 : CertTree := (.dual 48 [(2,p 0xb9694174c831478c41852082902),(1,p 0xb96941344731468a41842082102),(2,p 0xb96941144731468841842082102),(3,p 0x1694913c63142908),(1,p 0x3c63182108)] [])
theorem t85451_ok : checkTreeNode 12 85 11 [1,8,5,0,2,0,0,6,0,3,4] [10] [] t85451 = true := by
  decide +kernel
def t85450 : CertTree := (.conflictDup 1 3 8 10)
theorem t85450_ok : checkTreeNode 12 85 11 [1,8,5,0,2,0,6,0,10,3,4] [] [] t85450 = true := by
  decide +kernel
def t85449 : CertTree := (.branch false t122432 [(3,t122433),(5,t122434),(8,t122435)])
theorem t85449_ok : checkTreeNode 12 85 11 [1,8,5,0,2,0,6,10,0,3,4] [] [] t85449 = true := by
  dsimp only [t85449, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t122432_ok,t122433_ok,t122434_ok,t122435_ok]
  decide +kernel
def t85448 : CertTree := (.dual 2 [(1,p 0x1544841c2908)] [])
theorem t85448_ok : checkTreeNode 12 85 11 [1,8,5,0,2,10,6,0,0,3,4] [] [] t85448 = true := by
  decide +kernel
def t85447 : CertTree := (.dual 48 [(2,p 0x175cb41c99062873103186),(1,p 0xbae4a0e4473143188),(2,p 0xbae420e4473143188),(3,p 0x5d121071e318a),(1,p 0x8420318c)] [])
theorem t85447_ok : checkTreeNode 12 85 11 [1,8,5,10,2,0,6,0,0,3,4] [] [] t85447 = true := by
  decide +kernel
def t85446 : CertTree := (.dual 48 [(2,p 0xbae5a0e4c831478c41852082902),(1,p 0xbae4a0e44731468a41842082102),(2,p 0xbae420e44731468841842082102),(3,p 0xba2420e3c63142908),(1,p 0x1084063182108)] [])
theorem t85446_ok : checkTreeNode 12 85 11 [1,8,5,0,2,0,6,0,0,3,4] [10] [] t85446 = true := by
  decide +kernel
def t85445 : CertTree := (.dual 10001 [(645,p 0x1120e610728d18830e1882),(968,p 0x111ce60e728d14830e1882),(645,p 0x3c739839ca14840e1882),(323,p 0x1ce70e1082)] [])
theorem t85445_ok : checkTreeNode 12 85 11 [1,0,5,0,2,6,0,9,10,3,4] [] [] t85445 = true := by
  decide +kernel
def t85444 : CertTree := (.dual 33 [(1,p 0x5cb4a05a4e2d261692911c831a3082),(3,p 0xb96940d18830e1882)] [])
theorem t85444_ok : checkTreeNode 12 85 11 [1,0,5,0,2,6,10,9,0,3,4] [] [] t85444 = true := by
  decide +kernel
def t85443 : CertTree := (.dual 48 [(2,p 0x2e5a505c939841ca1ce4162882),(1,p 0x172d282641cc1ce5122082),(2,p 0x172d282241cc1ce5122082),(3,p 0x1694911ce60e1882),(1,p 0x1ce70a1082)] [])
theorem t85443_ok : checkTreeNode 12 85 11 [1,0,5,10,2,6,0,9,0,3,4] [] [] t85443 = true := by
  decide +kernel
def t85442 : CertTree := (.advance 0 2 t122431)
theorem t85442_ok : checkTreeNode 12 85 11 [1,10,5,0,2,6,0,9,0,3,4] [] [] t85442 = true := by
  dsimp only [t85442, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t122431_ok]
  decide +kernel
def t85441 : CertTree := (.dual 48 [(2,p 0xb96941724e610728f1883162882),(1,p 0xb96941320e60e728d1483122082),(2,p 0xb96941120e60e728d1083122082),(3,p 0x2d292239cc14840e1882),(1,p 0x39ce10840a1082)] [])
theorem t85441_ok : checkTreeNode 12 85 11 [1,0,5,0,2,6,0,9,0,3,4] [10] [] t85441 = true := by
  decide +kernel
def t85440 : CertTree := (.conflictDup 4 7 8 11)
theorem t85440_ok : checkTreeNode 12 85 11 [1,0,5,0,2,6,9,0,10,3,4] [] [] t85440 = true := by
  decide +kernel
def t85439 : CertTree := (.dual 10005 [(417,p 0x5cb4a05a4e2d261692911c831a3082),(625,p 0xb96940d18830e1882)] [])
theorem t85439_ok : checkTreeNode 12 85 11 [1,0,5,0,2,6,9,10,0,3,4] [] [] t85439 = true := by
  decide +kernel
def t85438 : CertTree := (.conflictDup 2 4 5 7)
theorem t85438_ok : checkTreeNode 12 85 11 [1,0,5,10,2,6,9,0,0,3,4] [] [] t85438 = true := by
  decide +kernel
def t85437 : CertTree := (.conflictDup 1 3 5 7)
theorem t85437_ok : checkTreeNode 12 85 11 [1,10,5,0,2,6,9,0,0,3,4] [] [] t85437 = true := by
  decide +kernel
def t85436 : CertTree := (.dual 48 [(2,p 0xbae5a0e250610828f1883162882),(1,p 0x5d7250710830d1483122082),(2,p 0x5d7210710830d1083122082),(3,p 0xba2420e14840e1882),(1,p 0x421010840a1082)] [])
theorem t85436_ok : checkTreeNode 12 85 11 [1,0,5,0,2,6,9,0,0,3,4] [10] [] t85436 = true := by
  decide +kernel
def t85435 : CertTree := (.branch false t122426 [(3,t122427),(6,t122428),(7,t122429),(8,t122430)])
theorem t85435_ok : checkTreeNode 12 85 11 [1,9,5,0,2,6,0,0,0,3,4] [] [] t85435 = true := by
  dsimp only [t85435, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t122426_ok,t122427_ok,t122428_ok,t122429_ok,t122430_ok]
  decide +kernel
def t85266 : CertTree := (.dual 48 [(2,p 0x990628f34518828c2),(1,p 0x88e628d2c418820c2),(2,p 0x88e628d24418820c2),(3,p 0x78c628b1c318818c2),(1,p 0x63182108)] [])
theorem t85266_ok : checkTreeNode 12 85 11 [1,7,0,0,2,0,3,10,6,5,4] [] [] t85266 = true := by
  decide +kernel
def t85265 : CertTree := (.conflictDup 4 7 8 11)
theorem t85265_ok : checkTreeNode 12 85 11 [1,7,0,0,2,10,3,0,6,5,4] [] [] t85265 = true := by
  decide +kernel
def t85264 : CertTree := (.advance 8 10 t122218)
theorem t85264_ok : checkTreeNode 12 85 11 [1,7,0,10,2,0,3,0,6,5,4] [] [] t85264 = true := by
  dsimp only [t85264, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t122218_ok]
  decide +kernel
def t85263 : CertTree := (.advance 8 10 t122217)
theorem t85263_ok : checkTreeNode 12 85 11 [1,7,10,0,2,0,3,0,6,5,4] [] [] t85263 = true := by
  dsimp only [t85263, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t122217_ok]
  decide +kernel
def t85262 : CertTree := (.dual 48 [(2,p 0x5cb41c990628f34518828c2),(1,p 0x5c941c88e628d2c418820c2),(2,p 0x5c841c88e628d24418820c2),(3,p 0x44841c78c628b1c318818c2),(1,p 0x1084063182108)] [])
theorem t85262_ok : checkTreeNode 12 85 11 [1,7,0,0,2,0,3,0,6,5,4] [10] [] t85262 = true := by
  decide +kernel
def t85261 : CertTree := (.branch false t122213 [(3,t122214),(5,t122215),(7,t122216)])
theorem t85261_ok : checkTreeNode 12 85 11 [1,7,6,0,2,0,3,0,10,5,4] [] [] t85261 = true := by
  dsimp only [t85261, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t122213_ok,t122214_ok,t122215_ok,t122216_ok]
  decide +kernel
def t85260 : CertTree := (.conflictDup 1 3 6 8)
theorem t85260_ok : checkTreeNode 12 85 11 [1,7,6,0,2,0,3,10,0,5,4] [] [] t85260 = true := by
  decide +kernel
def t85259 : CertTree := (.conflictDup 1 3 5 7)
theorem t85259_ok : checkTreeNode 12 85 11 [1,7,6,0,2,10,3,0,0,5,4] [] [] t85259 = true := by
  decide +kernel
def t85258 : CertTree := (.dual 48 [(2,p 0x175cb41c99062873103186),(1,p 0xbae4a0e4473143188),(2,p 0xbae420e4473143188),(3,p 0x5d121071e318a),(1,p 0x8420318c)] [])
theorem t85258_ok : checkTreeNode 12 85 11 [1,7,6,10,2,0,3,0,0,5,4] [] [] t85258 = true := by
  decide +kernel
def t85257 : CertTree := (.dual 48 [(2,p 0xbae5a0e4c831478c41852082902),(1,p 0xbae4a0e44731468a41842082102),(2,p 0xbae420e44731468841842082102),(3,p 0xba2420e3c63142908),(1,p 0x1084063182108)] [])
theorem t85257_ok : checkTreeNode 12 85 11 [1,7,6,0,2,0,3,0,0,5,4] [10] [] t85257 = true := by
  decide +kernel
def t85256 : CertTree := (.conflictDup 6 8 8 10)
theorem t85256_ok : checkTreeNode 12 85 11 [1,6,0,0,2,0,3,10,8,5,4] [] [] t85256 = true := by
  decide +kernel
def t85255 : CertTree := (.conflictDup 5 7 8 10)
theorem t85255_ok : checkTreeNode 12 85 11 [1,6,0,0,2,10,3,0,8,5,4] [] [] t85255 = true := by
  decide +kernel
def t85254 : CertTree := (.branch false t122209 [(2,t122210),(5,t122211),(7,t122212)])
theorem t85254_ok : checkTreeNode 12 85 11 [1,6,0,10,2,0,3,0,8,5,4] [] [] t85254 = true := by
  dsimp only [t85254, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t122209_ok,t122210_ok,t122211_ok,t122212_ok]
  decide +kernel
def t85253 : CertTree := (.conflictDup 0 3 8 11)
theorem t85253_ok : checkTreeNode 12 85 11 [1,6,10,0,2,0,3,0,8,5,4] [] [] t85253 = true := by
  decide +kernel
def t85252 : CertTree := (.dual 48 [(2,p 0x5cb41c990628f34518828c2),(1,p 0x5c941c88e628d2c418820c2),(2,p 0x5c841c88e628d24418820c2),(3,p 0x44841c78c628b1c318818c2),(1,p 0x1084063182108)] [])
theorem t85252_ok : checkTreeNode 12 85 11 [1,6,0,0,2,0,3,0,8,5,4] [10] [] t85252 = true := by
  decide +kernel
def t85251 : CertTree := (.dual 10002 [(909,p 0x890628d2c518820c2),(455,p 0x890628d24418820c2),(454,p 0x318c)] [])
theorem t85251_ok : checkTreeNode 12 85 11 [1,6,0,0,2,0,3,8,10,5,4] [] [] t85251 = true := by
  decide +kernel
def t85250 : CertTree := (.dual 10006 [(556,p 0x5cb4a05a4e292614929134618830c2),(277,p 0xb92940b1c318818c2),(834,p 0x14948b1c318818c2)] [])
theorem t85250_ok : checkTreeNode 12 85 11 [1,6,0,0,2,10,3,8,0,5,4] [] [] t85250 = true := by
  decide +kernel
def t85249 : CertTree := (.dual 10 [(1,p 0x5cb4a05a4e4c8314398834518828c2)] [])
theorem t85249_ok : checkTreeNode 12 85 11 [1,6,0,10,2,0,3,8,0,5,4] [] [] t85249 = true := by
  decide +kernel
def t85248 : CertTree := (.advance 6 8 t122208)
theorem t85248_ok : checkTreeNode 12 85 11 [1,6,10,0,2,0,3,8,0,5,4] [] [] t85248 = true := by
  dsimp only [t85248, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t122208_ok]
  decide +kernel
def t85247 : CertTree := (.dual 48 [(2,p 0xb96940b49c990628f34518828c2),(1,p 0xb96940949c88e628d2c418820c2),(2,p 0x5cb4a088e628d24418820c2),(3,p 0xb4a478c628b1c318818c2),(1,p 0x63182108)] [])
theorem t85247_ok : checkTreeNode 12 85 11 [1,6,0,0,2,0,3,8,0,5,4] [10] [] t85247 = true := by
  decide +kernel
def t85246 : CertTree := (.branch false t122203 [(2,t122204),(5,t122205),(7,t122206),(8,t122207)])
theorem t85246_ok : checkTreeNode 12 85 11 [1,6,0,8,2,0,3,0,0,5,4] [] [] t85246 = true := by
  dsimp only [t85246, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t122203_ok,t122204_ok,t122205_ok,t122206_ok,t122207_ok]
  decide +kernel
def t85245 : CertTree := (.conflictDup 0 3 8 10)
theorem t85245_ok : checkTreeNode 12 85 11 [1,6,8,0,2,0,3,0,10,5,4] [] [] t85245 = true := by
  decide +kernel
def t85244 : CertTree := (.branch false t122199 [(3,t122200),(5,t122201),(8,t122202)])
theorem t85244_ok : checkTreeNode 12 85 11 [1,6,8,0,2,0,3,10,0,5,4] [] [] t85244 = true := by
  dsimp only [t85244, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t122199_ok,t122200_ok,t122201_ok,t122202_ok]
  decide +kernel
def t85243 : CertTree := (.conflictDup 0 3 4 7)
theorem t85243_ok : checkTreeNode 12 85 11 [1,6,8,0,2,10,3,0,0,5,4] [] [] t85243 = true := by
  decide +kernel
def t85242 : CertTree := (.dual 10002 [(256,p 0x175cb41c89062873103186),(513,p 0x175ca41c89062873103186),(257,p 0xbae520e4483143988),(512,p 0x1521081a318a),(513,p 0x4a52)] [])
theorem t85242_ok : checkTreeNode 12 85 11 [1,6,8,10,2,0,3,0,0,5,4] [] [] t85242 = true := by
  decide +kernel
def t85241 : CertTree := (.dual 48 [(2,p 0xbae5a0e4c831478c41852082902),(1,p 0xbae4a0e44731468a41842082102),(2,p 0xbae420e44731468841842082102),(3,p 0xba2420e3c63142908),(1,p 0x1084063182108)] [])
theorem t85241_ok : checkTreeNode 12 85 11 [1,6,8,0,2,0,3,0,0,5,4] [10] [] t85241 = true := by
  decide +kernel
def t49481 : CertTree := (.dual 48 [(2,p 0x990628f1883162882),(1,p 0x88e628d1483122082),(2,p 0x88e628d1083122082),(3,p 0x1e318a14840e1882),(1,p 0x318c10840a1082)] [])
theorem t49481_ok : checkTreeNode 12 85 10 [1,0,5,0,2,0,8,6,9,3,4] [] [] t49481 = true := by
  decide +kernel
def t49480 : CertTree := (.dual 20 [(1,p 0x5cb4a05a4e2d2616929120831a3082),(1,p 0xb94940b14830e1882),(3,p 0xa1082)] [])
theorem t49480_ok : checkTreeNode 12 85 10 [1,0,5,0,2,9,8,6,0,3,4] [] [] t49480 = true := by
  decide +kernel
def t49479 : CertTree := (.conflictDup 2 4 6 8)
theorem t49479_ok : checkTreeNode 12 85 10 [1,0,5,9,2,0,8,6,0,3,4] [] [] t49479 = true := by
  decide +kernel
def t49478 : CertTree := (.conflictDup 1 3 6 8)
theorem t49478_ok : checkTreeNode 12 85 10 [1,9,5,0,2,0,8,6,0,3,4] [] [] t49478 = true := by
  decide +kernel
def t49477 : CertTree := (.dual 48 [(2,p 0xb96940b49c990628f1883162882),(1,p 0xb96940949c88e628d1483122082),(2,p 0x5cb4a088e628d1083122082),(3,p 0x2d291e318a14840e1882),(1,p 0x318c10840a1082)] [])
theorem t49477_ok : checkTreeNode 12 85 10 [1,0,5,0,2,0,8,6,0,3,4] [9] [] t49477 = true := by
  decide +kernel
def t49476 : CertTree := (.dual 10001 [(1667,p 0x111ce60e728d14830e1882),(833,p 0x44739839ca14840e1882)] [])
theorem t49476_ok : checkTreeNode 12 85 10 [1,0,5,0,2,8,0,6,9,3,4] [] [] t49476 = true := by
  decide +kernel
def t49475 : CertTree := (.dual 20 [(1,p 0x5cb4a05a4e2d2616929120831a3082),(1,p 0xb94940b14830e1882),(3,p 0xa1082)] [])
theorem t49475_ok : checkTreeNode 12 85 10 [1,0,5,0,2,8,9,6,0,3,4] [] [] t49475 = true := by
  decide +kernel
def t49474 : CertTree := (.dual 48 [(2,p 0x2e5a505c939841ca1ce4162882),(1,p 0x172d282641cc1ce5122082),(2,p 0x172d282241cc1ce5122082),(3,p 0x1694911ce60e1882),(1,p 0x1ce70a1082)] [])
theorem t49474_ok : checkTreeNode 12 85 10 [1,0,5,9,2,8,0,6,0,3,4] [] [] t49474 = true := by
  decide +kernel
def t49473 : CertTree := (.conflictDup 0 2 4 6)
theorem t49473_ok : checkTreeNode 12 85 10 [1,9,5,0,2,8,0,6,0,3,4] [] [] t49473 = true := by
  decide +kernel
def t49472 : CertTree := (.dual 48 [(2,p 0xb96941724e610728f1883162882),(1,p 0xb96941320e60e728d1483122082),(2,p 0xb96941120e60e728d1083122082),(3,p 0x2d292239cc14840e1882),(1,p 0x39ce10840a1082)] [])
theorem t49472_ok : checkTreeNode 12 85 10 [1,0,5,0,2,8,0,6,0,3,4] [9] [] t49472 = true := by
  decide +kernel
def t49471 : CertTree := (.branch false t85451 [(3,t85452),(5,t85453),(6,t85454),(8,t85455)])
theorem t49471_ok : checkTreeNode 12 85 10 [1,8,5,0,2,0,0,6,0,3,4] [] [] t49471 = true := by
  dsimp only [t49471, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t85451_ok,t85452_ok,t85453_ok,t85454_ok,t85455_ok]
  decide +kernel
def t49470 : CertTree := (.dual 10003 [(357,p 0x990628d1483122082),(1072,p 0x88e628d1483122082),(357,p 0xd18c50a1082),(357,p 0xa1082)] [])
theorem t49470_ok : checkTreeNode 12 85 10 [1,0,5,0,2,0,6,8,9,3,4] [] [] t49470 = true := by
  decide +kernel
def t49469 : CertTree := (.dual 20 [(1,p 0x5cb4a05a4e2d2616929120831a3082),(1,p 0xb94940b14830e1882),(3,p 0xa1082)] [])
theorem t49469_ok : checkTreeNode 12 85 10 [1,0,5,0,2,9,6,8,0,3,4] [] [] t49469 = true := by
  decide +kernel
def t49468 : CertTree := (.conflictDup 2 4 6 8)
theorem t49468_ok : checkTreeNode 12 85 10 [1,0,5,9,2,0,6,8,0,3,4] [] [] t49468 = true := by
  decide +kernel
def t49467 : CertTree := (.conflictDup 1 3 6 8)
theorem t49467_ok : checkTreeNode 12 85 10 [1,9,5,0,2,0,6,8,0,3,4] [] [] t49467 = true := by
  decide +kernel
def t49466 : CertTree := (.dual 48 [(2,p 0xb96940b49c990628f1883162882),(1,p 0xb96940949c88e628d1483122082),(2,p 0x5cb4a088e628d1083122082),(3,p 0x2d291e318a14840e1882),(1,p 0x318c10840a1082)] [])
theorem t49466_ok : checkTreeNode 12 85 10 [1,0,5,0,2,0,6,8,0,3,4] [9] [] t49466 = true := by
  decide +kernel
def t49465 : CertTree := (.branch false t85446 [(3,t85447),(5,t85448),(7,t85449),(8,t85450)])
theorem t49465_ok : checkTreeNode 12 85 10 [1,8,5,0,2,0,6,0,0,3,4] [] [] t49465 = true := by
  dsimp only [t49465, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t85446_ok,t85447_ok,t85448_ok,t85449_ok,t85450_ok]
  decide +kernel
def t49464 : CertTree := (.dual 10001 [(1667,p 0x5511ce60e728d14830e1882),(833,p 0x1544739839ca14840e1882)] [])
theorem t49464_ok : checkTreeNode 12 85 10 [1,0,5,0,2,6,0,0,9,3,4] [] [] t49464 = true := by
  decide +kernel
def t49463 : CertTree := (.branch false t85441 [(1,t85442),(3,t85443),(6,t85444),(8,t85445)])
theorem t49463_ok : checkTreeNode 12 85 10 [1,0,5,0,2,6,0,9,0,3,4] [] [] t49463 = true := by
  dsimp only [t49463, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t85441_ok,t85442_ok,t85443_ok,t85444_ok,t85445_ok]
  decide +kernel
def t49462 : CertTree := (.branch false t85436 [(1,t85437),(3,t85438),(7,t85439),(8,t85440)])
theorem t49462_ok : checkTreeNode 12 85 10 [1,0,5,0,2,6,9,0,0,3,4] [] [] t49462 = true := by
  dsimp only [t49462, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t85436_ok,t85437_ok,t85438_ok,t85439_ok,t85440_ok]
  decide +kernel
def t49461 : CertTree := (.dual 48 [(2,p 0x5d75c939841ca1ce4162882),(1,p 0x2eba641cc1ce5122082),(2,p 0x2eba241cc1ce5122082),(3,p 0x174511ce60e1882),(1,p 0x111ce70a1082)] [])
theorem t49461_ok : checkTreeNode 12 85 10 [1,0,5,9,2,6,0,0,0,3,4] [] [] t49461 = true := by
  decide +kernel
def t49460 : CertTree := (.advance 0 2 t85435)
theorem t49460_ok : checkTreeNode 12 85 10 [1,9,5,0,2,6,0,0,0,3,4] [] [] t49460 = true := by
  dsimp only [t49460, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t85435_ok]
  decide +kernel
def t49459 : CertTree := (.dual 48 [(2,p 0x175d724e610728f1883162882),(1,p 0x175d320e60e728d1483122082),(2,p 0x175d120e60e728d1083122082),(3,p 0x2e8a239cc14840e1882),(1,p 0x2239ce10840a1082)] [])
theorem t49459_ok : checkTreeNode 12 85 10 [1,0,5,0,2,6,0,0,0,3,4] [9] [] t49459 = true := by
  decide +kernel
def t49349 : CertTree := (.branch false t85262 [(2,t85263),(3,t85264),(5,t85265),(7,t85266)])
theorem t49349_ok : checkTreeNode 12 85 10 [1,7,0,0,2,0,3,0,6,5,4] [] [] t49349 = true := by
  dsimp only [t49349, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t85262_ok,t85263_ok,t85264_ok,t85265_ok,t85266_ok]
  decide +kernel
def t49348 : CertTree := (.branch false t85257 [(3,t85258),(5,t85259),(7,t85260),(8,t85261)])
theorem t49348_ok : checkTreeNode 12 85 10 [1,7,6,0,2,0,3,0,0,5,4] [] [] t49348 = true := by
  dsimp only [t49348, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t85257_ok,t85258_ok,t85259_ok,t85260_ok,t85261_ok]
  decide +kernel
def t49347 : CertTree := (.branch false t85252 [(2,t85253),(3,t85254),(5,t85255),(7,t85256)])
theorem t49347_ok : checkTreeNode 12 85 10 [1,6,0,0,2,0,3,0,8,5,4] [] [] t49347 = true := by
  dsimp only [t49347, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t85252_ok,t85253_ok,t85254_ok,t85255_ok,t85256_ok]
  decide +kernel
def t49346 : CertTree := (.branch false t85247 [(2,t85248),(3,t85249),(5,t85250),(8,t85251)])
theorem t49346_ok : checkTreeNode 12 85 10 [1,6,0,0,2,0,3,8,0,5,4] [] [] t49346 = true := by
  dsimp only [t49346, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t85247_ok,t85248_ok,t85249_ok,t85250_ok,t85251_ok]
  decide +kernel
def t49345 : CertTree := (.advance 3 5 t85246)
theorem t49345_ok : checkTreeNode 12 85 10 [1,6,0,8,2,0,3,0,0,5,4] [] [] t49345 = true := by
  dsimp only [t49345, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t85246_ok]
  decide +kernel
def t49344 : CertTree := (.branch false t85241 [(3,t85242),(5,t85243),(7,t85244),(8,t85245)])
theorem t49344_ok : checkTreeNode 12 85 10 [1,6,8,0,2,0,3,0,0,5,4] [] [] t49344 = true := by
  dsimp only [t49344, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t85241_ok,t85242_ok,t85243_ok,t85244_ok,t85245_ok]
  decide +kernel
def t25565 : CertTree := (.dual 10000 [(833,p 0x2688e628b14830e1882),(1667,p 0x2278c628b14830e1882)] [])
theorem t25565_ok : checkTreeNode 12 85 9 [1,0,5,0,2,0,0,6,8,3,4] [] [] t25565 = true := by
  decide +kernel
def t25564 : CertTree := (.branch false t49477 [(1,t49478),(3,t49479),(5,t49480),(8,t49481)])
theorem t25564_ok : checkTreeNode 12 85 9 [1,0,5,0,2,0,8,6,0,3,4] [] [] t25564 = true := by
  dsimp only [t25564, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t49477_ok,t49478_ok,t49479_ok,t49480_ok,t49481_ok]
  decide +kernel
def t25563 : CertTree := (.branch false t49472 [(1,t49473),(3,t49474),(6,t49475),(8,t49476)])
theorem t25563_ok : checkTreeNode 12 85 9 [1,0,5,0,2,8,0,6,0,3,4] [] [] t25563 = true := by
  dsimp only [t25563, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t49472_ok,t49473_ok,t49474_ok,t49475_ok,t49476_ok]
  decide +kernel
def t25562 : CertTree := (.dual 10001 [(417,p 0xb9694174c8314398818c3162882),(833,p 0xb969413447314318818c3162882)] [])
theorem t25562_ok : checkTreeNode 12 85 9 [1,0,5,8,2,0,0,6,0,3,4] [] [] t25562 = true := by
  decide +kernel
def t25561 : CertTree := (.advance 0 2 t49471)
theorem t25561_ok : checkTreeNode 12 85 9 [1,8,5,0,2,0,0,6,0,3,4] [] [] t25561 = true := by
  dsimp only [t25561, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t49471_ok]
  decide +kernel
def t25560 : CertTree := (.dual 48 [(2,p 0x172d282e990628f1883162882),(1,p 0x172d282688e628d1483122082),(2,p 0x172d282288e628d1083122082),(3,p 0xb4a489e318a14840e1882),(1,p 0x1e318c10840a1082)] [])
theorem t25560_ok : checkTreeNode 12 85 9 [1,0,5,0,2,0,0,6,0,3,4] [8] [] t25560 = true := by
  decide +kernel
def t25559 : CertTree := (.dual 4 [(1,p 0x54841c78e628b14830e1882)] [])
theorem t25559_ok : checkTreeNode 12 85 9 [1,0,5,0,2,0,6,0,8,3,4] [] [] t25559 = true := by
  decide +kernel
def t25558 : CertTree := (.branch false t49466 [(1,t49467),(3,t49468),(5,t49469),(8,t49470)])
theorem t25558_ok : checkTreeNode 12 85 9 [1,0,5,0,2,0,6,8,0,3,4] [] [] t25558 = true := by
  dsimp only [t25558, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t49466_ok,t49467_ok,t49468_ok,t49469_ok,t49470_ok]
  decide +kernel
def t25557 : CertTree := (.dual 10006 [(417,p 0xbae5a0e2d0616829120831e3882),(1250,p 0xba2420e14840e1882)] [])
theorem t25557_ok : checkTreeNode 12 85 9 [1,0,5,0,2,8,6,0,0,3,4] [] [] t25557 = true := by
  decide +kernel
def t25556 : CertTree := (.dual 10000 [(106,p 0xbae5a0e5cb314418820c31e3882),(639,p 0x5d72d0722418a1cc4162882),(851,p 0x2e890838f18c50e1882),(106,p 0x25290a1082)] [])
theorem t25556_ok : checkTreeNode 12 85 9 [1,0,5,8,2,0,6,0,0,3,4] [] [] t25556 = true := by
  decide +kernel
def t25555 : CertTree := (.advance 0 2 t49465)
theorem t25555_ok : checkTreeNode 12 85 9 [1,8,5,0,2,0,6,0,0,3,4] [] [] t25555 = true := by
  dsimp only [t25555, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t49465_ok]
  decide +kernel
def t25554 : CertTree := (.dual 48 [(2,p 0x175cb41c990628f1883162882),(1,p 0x175c941c88e628d1483122082),(2,p 0x175c841c88e628d1083122082),(3,p 0x5d121071e318a14840e1882),(1,p 0x8420318c10840a1082)] [])
theorem t25554_ok : checkTreeNode 12 85 9 [1,0,5,0,2,0,6,0,0,3,4] [8] [] t25554 = true := by
  decide +kernel
def t25553 : CertTree := (.branch false t49459 [(1,t49460),(3,t49461),(6,t49462),(7,t49463),(8,t49464)])
theorem t25553_ok : checkTreeNode 12 85 9 [1,0,5,0,2,6,0,0,0,3,4] [] [] t25553 = true := by
  dsimp only [t25553, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t49459_ok,t49460_ok,t49461_ok,t49462_ok,t49463_ok,t49464_ok]
  decide +kernel
def t25461 : CertTree := (.advance 9 11 t49349)
theorem t25461_ok : checkTreeNode 12 85 9 [1,7,0,0,2,0,3,0,6,5,4] [] [] t25461 = true := by
  dsimp only [t25461, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t49349_ok]
  decide +kernel
def t25460 : CertTree := (.advance 9 11 t49348)
theorem t25460_ok : checkTreeNode 12 85 9 [1,7,6,0,2,0,3,0,0,5,4] [] [] t25460 = true := by
  dsimp only [t25460, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t49348_ok]
  decide +kernel
def t25459 : CertTree := (.advance 9 11 t49347)
theorem t25459_ok : checkTreeNode 12 85 9 [1,6,0,0,2,0,3,0,8,5,4] [] [] t25459 = true := by
  dsimp only [t25459, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t49347_ok]
  decide +kernel
def t25458 : CertTree := (.advance 9 11 t49346)
theorem t25458_ok : checkTreeNode 12 85 9 [1,6,0,0,2,0,3,8,0,5,4] [] [] t25458 = true := by
  dsimp only [t25458, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t49346_ok]
  decide +kernel
def t25457 : CertTree := (.dual 25 [(1,p 0xbae5a0e29061482913c618830c2),(2,p 0x2e990838d1c318818c2),(2,p 0x2a890838b1c318818c2)] [])
theorem t25457_ok : checkTreeNode 12 85 9 [1,6,0,0,2,8,3,0,0,5,4] [] [] t25457 = true := by
  decide +kernel
def t25456 : CertTree := (.advance 9 11 t49345)
theorem t25456_ok : checkTreeNode 12 85 9 [1,6,0,8,2,0,3,0,0,5,4] [] [] t25456 = true := by
  dsimp only [t25456, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t49345_ok]
  decide +kernel
def t25455 : CertTree := (.advance 9 11 t49344)
theorem t25455_ok : checkTreeNode 12 85 9 [1,6,8,0,2,0,3,0,0,5,4] [] [] t25455 = true := by
  dsimp only [t25455, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t49344_ok]
  decide +kernel
def t25454 : CertTree := (.dual 48 [(2,p 0x175cb41c990628f34518828c2),(1,p 0x175c941c88e628d2c418820c2),(2,p 0x175c841c88e628d24418820c2),(3,p 0x1744841c78c628b1c318818c2),(1,p 0x1084063182108)] [])
theorem t25454_ok : checkTreeNode 12 85 9 [1,6,0,0,2,0,3,0,0,5,4] [8] [] t25454 = true := by
  decide +kernel
def t12573 : CertTree := (.branch false t25560 [(1,t25561),(3,t25562),(5,t25563),(6,t25564),(8,t25565)])
theorem t12573_ok : checkTreeNode 12 85 8 [1,0,5,0,2,0,0,6,0,3,4] [] [] t12573 = true := by
  dsimp only [t12573, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t25560_ok,t25561_ok,t25562_ok,t25563_ok,t25564_ok,t25565_ok]
  decide +kernel
def t12572 : CertTree := (.branch false t25554 [(1,t25555),(3,t25556),(5,t25557),(7,t25558),(8,t25559)])
theorem t12572_ok : checkTreeNode 12 85 8 [1,0,5,0,2,0,6,0,0,3,4] [] [] t12572 = true := by
  dsimp only [t12572, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t25554_ok,t25555_ok,t25556_ok,t25557_ok,t25558_ok,t25559_ok]
  decide +kernel
def t12571 : CertTree := (.advance 4 6 t25553)
theorem t12571_ok : checkTreeNode 12 85 8 [1,0,5,0,2,6,0,0,0,3,4] [] [] t12571 = true := by
  dsimp only [t12571, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t25553_ok]
  decide +kernel
def t12475 : CertTree := (.dual 48 [(2,p 0x1320c51e6962882),(1,p 0x111cc51a5922082),(2,p 0x111cc51a4922082),(3,p 0xf18c51638e1882),(1,p 0x318c10840a1082)] [])
theorem t12475_ok : checkTreeNode 12 85 8 [1,0,0,0,2,0,3,7,6,5,4] [] [] t12475 = true := by
  decide +kernel
def t12474 : CertTree := (.conflictDup 4 6 9 11)
theorem t12474_ok : checkTreeNode 12 85 8 [1,0,0,0,2,7,3,0,6,5,4] [] [] t12474 = true := by
  decide +kernel
def t12473 : CertTree := (.conflictDup 3 5 9 11)
theorem t12473_ok : checkTreeNode 12 85 8 [1,0,0,7,2,0,3,0,6,5,4] [] [] t12473 = true := by
  decide +kernel
def t12472 : CertTree := (.dual 4 [(1,p 0x4c941c78e628b14830e1882)] [])
theorem t12472_ok : checkTreeNode 12 85 8 [1,0,7,0,2,0,3,0,6,5,4] [] [] t12472 = true := by
  decide +kernel
def t12471 : CertTree := (.advance 0 2 t25461)
theorem t12471_ok : checkTreeNode 12 85 8 [1,7,0,0,2,0,3,0,6,5,4] [] [] t12471 = true := by
  dsimp only [t12471, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t25461_ok]
  decide +kernel
def t12470 : CertTree := (.dual 48 [(2,p 0xb96839320c51e6962882),(1,p 0xb9283911cc51a5922082),(2,p 0xb9083911cc51a4922082),(3,p 0x890838f18c51638e1882),(1,p 0x8420318c10840a1082)] [])
theorem t12470_ok : checkTreeNode 12 85 8 [1,0,0,0,2,0,3,0,6,5,4] [7] [] t12470 = true := by
  decide +kernel
def t12469 : CertTree := (.dual 4 [(1,p 0x4c941c78e628b14830e1882)] [])
theorem t12469_ok : checkTreeNode 12 85 8 [1,0,6,0,2,0,3,0,7,5,4] [] [] t12469 = true := by
  decide +kernel
def t12468 : CertTree := (.dual 9998 [(833,p 0xb96940b49c990628f1883162882),(278,p 0xb94940949c890628b10830e1882),(1111,p 0xa1082)] [])
theorem t12468_ok : checkTreeNode 12 85 8 [1,0,6,0,2,0,3,7,0,5,4] [] [] t12468 = true := by
  decide +kernel
def t12467 : CertTree := (.conflictDup 4 6 9 11)
theorem t12467_ok : checkTreeNode 12 85 8 [1,0,6,0,2,7,3,0,0,5,4] [] [] t12467 = true := by
  decide +kernel
def t12466 : CertTree := (.conflictDup 3 5 9 11)
theorem t12466_ok : checkTreeNode 12 85 8 [1,0,6,7,2,0,3,0,0,5,4] [] [] t12466 = true := by
  decide +kernel
def t12465 : CertTree := (.advance 0 2 t25460)
theorem t12465_ok : checkTreeNode 12 85 8 [1,7,6,0,2,0,3,0,0,5,4] [] [] t12465 = true := by
  dsimp only [t12465, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t25460_ok]
  decide +kernel
def t12464 : CertTree := (.dual 48 [(2,p 0x175cb41c990628f1883162882),(1,p 0x175c941c88e628d1483122082),(2,p 0x175c841c88e628d1083122082),(3,p 0x5d121071e318a14840e1882),(1,p 0x8420318c10840a1082)] [])
theorem t12464_ok : checkTreeNode 12 85 8 [1,0,6,0,2,0,3,0,0,5,4] [7] [] t12464 = true := by
  decide +kernel
def t12463 : CertTree := (.branch false t25454 [(2,t25455),(3,t25456),(5,t25457),(7,t25458),(8,t25459)])
theorem t12463_ok : checkTreeNode 12 85 8 [1,6,0,0,2,0,3,0,0,5,4] [] [] t12463 = true := by
  dsimp only [t12463, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t25454_ok,t25455_ok,t25456_ok,t25457_ok,t25458_ok,t25459_ok]
  decide +kernel
def t5402 : CertTree := (.dual 4 [(1,p 0xaa278e628b14830e1882)] [])
theorem t5402_ok : checkTreeNode 12 85 7 [1,0,5,0,2,0,0,0,6,3,4] [] [] t5402 = true := by
  decide +kernel
def t5401 : CertTree := (.advance 9 11 t12573)
theorem t5401_ok : checkTreeNode 12 85 7 [1,0,5,0,2,0,0,6,0,3,4] [] [] t5401 = true := by
  dsimp only [t5401, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t12573_ok]
  decide +kernel
def t5400 : CertTree := (.advance 9 11 t12572)
theorem t5400_ok : checkTreeNode 12 85 7 [1,0,5,0,2,0,6,0,0,3,4] [] [] t5400 = true := by
  dsimp only [t5400, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t12572_ok]
  decide +kernel
def t5399 : CertTree := (.advance 9 11 t12571)
theorem t5399_ok : checkTreeNode 12 85 7 [1,0,5,0,2,6,0,0,0,3,4] [] [] t5399 = true := by
  dsimp only [t5399, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t12571_ok]
  decide +kernel
def t5398 : CertTree := (.dual 48 [(2,p 0x175d74c8314398818c3162882),(1,p 0xbae9a2398a18c4122082),(2,p 0xbae8a2398a18c4122082),(3,p 0x5d144f18c50e1882),(1,p 0x44f18c60a1082)] [])
theorem t5398_ok : checkTreeNode 12 85 7 [1,0,5,6,2,0,0,0,0,3,4] [] [] t5398 = true := by
  decide +kernel
def t5397 : CertTree := (.conflictDup 0 2 9 11)
theorem t5397_ok : checkTreeNode 12 85 7 [1,6,5,0,2,0,0,0,0,3,4] [] [] t5397 = true := by
  decide +kernel
def t5396 : CertTree := (.dual 48 [(2,p 0x2ebae990628f1883162882),(1,p 0x2eba688e628d1483122082),(2,p 0x2eba288e628d1083122082),(3,p 0xba289e318a14840e1882),(1,p 0x89e318c10840a1082)] [])
theorem t5396_ok : checkTreeNode 12 85 7 [1,0,5,0,2,0,0,0,0,3,4] [6] [] t5396 = true := by
  decide +kernel
def t5313 : CertTree := (.branch false t12470 [(1,t12471),(2,t12472),(3,t12473),(5,t12474),(7,t12475)])
theorem t5313_ok : checkTreeNode 12 85 7 [1,0,0,0,2,0,3,0,6,5,4] [] [] t5313 = true := by
  dsimp only [t5313, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t12470_ok,t12471_ok,t12472_ok,t12473_ok,t12474_ok,t12475_ok]
  decide +kernel
def t5312 : CertTree := (.conflictDup 6 8 9 11)
theorem t5312_ok : checkTreeNode 12 85 7 [1,0,0,0,2,0,3,6,0,5,4] [] [] t5312 = true := by
  decide +kernel
def t5311 : CertTree := (.conflictDup 5 7 9 11)
theorem t5311_ok : checkTreeNode 12 85 7 [1,0,0,0,2,6,3,0,0,5,4] [] [] t5311 = true := by
  decide +kernel
def t5310 : CertTree := (.dual 20 [(1,p 0x175cb41c89062883106962882),(1,p 0x175cb41c88e62873106962882),(2,p 0x4a5218c60a1082)] [])
theorem t5310_ok : checkTreeNode 12 85 7 [1,0,0,6,2,0,3,0,0,5,4] [] [] t5310 = true := by
  decide +kernel
def t5309 : CertTree := (.branch false t12464 [(1,t12465),(3,t12466),(5,t12467),(7,t12468),(8,t12469)])
theorem t5309_ok : checkTreeNode 12 85 7 [1,0,6,0,2,0,3,0,0,5,4] [] [] t5309 = true := by
  dsimp only [t5309, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t12464_ok,t12465_ok,t12466_ok,t12467_ok,t12468_ok,t12469_ok]
  decide +kernel
def t5308 : CertTree := (.advance 0 2 t12463)
theorem t5308_ok : checkTreeNode 12 85 7 [1,6,0,0,2,0,3,0,0,5,4] [] [] t5308 = true := by
  dsimp only [t5308, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t12463_ok]
  decide +kernel
def t5307 : CertTree := (.dual 48 [(2,p 0x2eb96839320c51e6962882),(1,p 0x2eb9283911cc51a5922082),(2,p 0x2eb9083911cc51a4922082),(3,p 0x2e890838f18c51638e1882),(1,p 0x8420318c10840a1082)] [])
theorem t5307_ok : checkTreeNode 12 85 7 [1,0,0,0,2,0,3,0,0,5,4] [6] [] t5307 = true := by
  decide +kernel
def t1959 : CertTree := (.conflictDup 4 6 9 11)
theorem t1959_ok : checkTreeNode 12 85 6 [1,0,0,0,2,5,0,0,0,3,4] [] [] t1959 = true := by
  decide +kernel
def t1958 : CertTree := (.conflictDup 3 5 9 11)
theorem t1958_ok : checkTreeNode 12 85 6 [1,0,0,5,2,0,0,0,0,3,4] [] [] t1958 = true := by
  decide +kernel
def t1957 : CertTree := (.branch false t5396 [(1,t5397),(3,t5398),(5,t5399),(6,t5400),(7,t5401),(8,t5402)])
theorem t1957_ok : checkTreeNode 12 85 6 [1,0,5,0,2,0,0,0,0,3,4] [] [] t1957 = true := by
  dsimp only [t1957, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t5396_ok,t5397_ok,t5398_ok,t5399_ok,t5400_ok,t5401_ok,t5402_ok]
  decide +kernel
def t1955 : CertTree := (.dual 48 [(2,p 0x5d75d320c51e6962882),(1,p 0x5d74d11cc51a5922082),(2,p 0x5d74511cc51a4922082),(3,p 0x5d144f18c51638e1882),(1,p 0x89e318c10840a1082)] [])
theorem t1955_ok : checkTreeNode 12 85 6 [1,0,0,0,2,0,0,0,0,3,4] [5] [] t1955 = true := by
  decide +kernel
def t1889 : CertTree := (.branch false t5307 [(1,t5308),(2,t5309),(3,t5310),(5,t5311),(7,t5312),(8,t5313)])
theorem t1889_ok : checkTreeNode 12 85 6 [1,0,0,0,2,0,3,0,0,5,4] [] [] t1889 = true := by
  dsimp only [t1889, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t5307_ok,t5308_ok,t5309_ok,t5310_ok,t5311_ok,t5312_ok,t5313_ok]
  decide +kernel
end Pure12L85
