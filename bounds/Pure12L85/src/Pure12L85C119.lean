import Pure12L85C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000

namespace Pure12L85
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge
open LeapsInBounds.Golomb
def t207813 : CertTree := (.conflictDup 1 5 7 11)
theorem t207813_ok : checkTreeNode 12 85 15 [2,6,13,10,1,0,5,14,9,3,4] [] [] t207813 = true := by
  decide +kernel
def t207812 : CertTree := (.conflictDup 1 3 5 7)
theorem t207812_ok : checkTreeNode 12 85 15 [2,6,13,10,1,14,5,0,9,3,4] [] [] t207812 = true := by
  decide +kernel
def t207811 : CertTree := (.dual 48 [(2,p 0x5cb41c99062873103186),(1,p 0x2e4a0e4473143188),(2,p 0x2e420e4473143188),(3,p 0x1121071e318a),(1,p 0x8420318c)] [])
theorem t207811_ok : checkTreeNode 12 85 15 [2,6,13,10,1,0,5,0,9,3,4] [14] [] t207811 = true := by
  decide +kernel
def t201168 : CertTree := (.conflictDup 5 7 8 11)
theorem t201168_ok : checkTreeNode 12 85 14 [2,6,10,0,1,11,9,5,13,3,4] [] [] t201168 = true := by
  decide +kernel
def t201167 : CertTree := (.conflictDup 3 5 6 8)
theorem t201167_ok : checkTreeNode 12 85 14 [2,6,10,13,1,11,9,5,0,3,4] [] [] t201167 = true := by
  decide +kernel
def t201166 : CertTree := (.dual 48 [(2,p 0x172d2816938949878c41852082902),(1,p 0xb96940949c68a41842082102),(2,p 0x5cb4a068841842082102),(3,p 0xb4a42908),(1,p 0x2108)] [])
theorem t201166_ok : checkTreeNode 12 85 14 [2,6,10,0,1,11,9,5,0,3,4] [13] [] t201166 = true := by
  decide +kernel
def t201165 : CertTree := (.conflictDup 3 6 7 10)
theorem t201165_ok : checkTreeNode 12 85 14 [2,6,0,11,1,9,0,5,13,3,4] [] [] t201165 = true := by
  decide +kernel
def t201164 : CertTree := (.dual 10001 [(455,p 0x172d2816938a498524a34618830c2),(454,p 0x5cb4a05a4e34518828c2)] [])
theorem t201164_ok : checkTreeNode 12 85 14 [2,6,0,11,1,9,13,5,0,3,4] [] [] t201164 = true := by
  decide +kernel
def t201163 : CertTree := (.conflictDup 0 3 3 6)
theorem t201163_ok : checkTreeNode 12 85 14 [2,6,13,11,1,9,0,5,0,3,4] [] [] t201163 = true := by
  decide +kernel
def t201162 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c834518828c2),(1,p 0x2e5a504c839839ca2c418820c2),(2,p 0x2e5a5044839839ca24418820c2),(3,p 0x2d292239cc1c318818c2),(1,p 0x39ce)] [])
theorem t201162_ok : checkTreeNode 12 85 14 [2,6,0,11,1,9,0,5,0,3,4] [13] [] t201162 = true := by
  decide +kernel
def t201161 : CertTree := (.dual 10003 [(526,p 0x4c8314418834518828c2),(527,p 0x44831439882c518828c2)] [])
theorem t201161_ok : checkTreeNode 12 85 14 [2,6,0,10,1,0,5,13,9,3,4] [] [] t201161 = true := by
  decide +kernel
def t201160 : CertTree := (.dual 1 [(1,p 0x842018c6)] [])
theorem t201160_ok : checkTreeNode 12 85 14 [2,6,0,10,1,13,5,0,9,3,4] [] [] t201160 = true := by
  decide +kernel
def t201159 : CertTree := (.branch false t207811 [(5,t207812),(7,t207813)])
theorem t201159_ok : checkTreeNode 12 85 14 [2,6,13,10,1,0,5,0,9,3,4] [] [] t201159 = true := by
  dsimp only [t201159, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t207811_ok,t207812_ok,t207813_ok]
  decide +kernel
def t201158 : CertTree := (.dual 48 [(2,p 0x2e5a0e4c8314398834518828c2),(1,p 0x2e4a0e44731431882c418820c2),(2,p 0x2e420e447314318824418820c2),(3,p 0x1121071e318a1c318818c2),(1,p 0x8420318c)] [])
theorem t201158_ok : checkTreeNode 12 85 14 [2,6,0,10,1,0,5,0,9,3,4] [13] [] t201158 = true := by
  decide +kernel
def t185549 : CertTree := (.conflictDup 5 7 8 11)
theorem t185549_ok : checkTreeNode 12 85 13 [2,6,0,0,1,10,9,5,12,3,4] [] [] t185549 = true := by
  decide +kernel
def t185548 : CertTree := (.dual 10003 [(566,p 0x172d2816938b4985a4a3c718830c2),(189,p 0x5cb4a0524e34618828c2)] [])
theorem t185548_ok : checkTreeNode 12 85 13 [2,6,0,12,1,10,9,5,0,3,4] [] [] t185548 = true := by
  decide +kernel
def t185547 : CertTree := (.conflictDup 0 3 4 7)
theorem t185547_ok : checkTreeNode 12 85 13 [2,6,12,0,1,10,9,5,0,3,4] [] [] t185547 = true := by
  decide +kernel
def t185546 : CertTree := (.dual 48 [(2,p 0x2e5a502d2712930f34518828c2),(1,p 0x172d2812938d2c418820c2),(2,p 0xb96940d24418820c2),(3,p 0x16948b1c318818c2),(1,p 0x2108)] [])
theorem t185546_ok : checkTreeNode 12 85 13 [2,6,0,0,1,10,9,5,0,3,4] [12] [] t185546 = true := by
  decide +kernel
def t185545 : CertTree := (.branch false t201166 [(3,t201167),(8,t201168)])
theorem t185545_ok : checkTreeNode 12 85 13 [2,6,10,0,1,11,9,5,0,3,4] [] [] t185545 = true := by
  dsimp only [t185545, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t201166_ok,t201167_ok,t201168_ok]
  decide +kernel
def t185544 : CertTree := (.conflictDup 5 7 7 10)
theorem t185544_ok : checkTreeNode 12 85 13 [2,6,0,0,1,9,11,5,12,3,4] [] [] t185544 = true := by
  decide +kernel
def t185543 : CertTree := (.dual 10 [(1,p 0xb96940b49c4a4c34518828c2)] [])
theorem t185543_ok : checkTreeNode 12 85 13 [2,6,0,12,1,9,11,5,0,3,4] [] [] t185543 = true := by
  decide +kernel
def t185542 : CertTree := (.conflictDup 0 3 5 7)
theorem t185542_ok : checkTreeNode 12 85 13 [2,6,12,0,1,9,11,5,0,3,4] [] [] t185542 = true := by
  decide +kernel
def t185541 : CertTree := (.dual 48 [(2,p 0x2e5a502d2712930f34518828c2),(1,p 0x172d2812938d2c418820c2),(2,p 0xb96940d24418820c2),(3,p 0x16948b1c318818c2),(1,p 0x2108)] [])
theorem t185541_ok : checkTreeNode 12 85 13 [2,6,0,0,1,9,11,5,0,3,4] [12] [] t185541 = true := by
  decide +kernel
def t185540 : CertTree := (.branch false t201162 [(2,t201163),(6,t201164),(8,t201165)])
theorem t185540_ok : checkTreeNode 12 85 13 [2,6,0,11,1,9,0,5,0,3,4] [] [] t185540 = true := by
  dsimp only [t185540, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t201162_ok,t201163_ok,t201164_ok,t201165_ok]
  decide +kernel
def t185539 : CertTree := (.conflictDup 0 3 8 11)
theorem t185539_ok : checkTreeNode 12 85 13 [2,6,11,0,1,9,0,5,12,3,4] [] [] t185539 = true := by
  decide +kernel
def t185538 : CertTree := (.conflictDup 1 3 6 8)
theorem t185538_ok : checkTreeNode 12 85 13 [2,6,11,0,1,9,12,5,0,3,4] [] [] t185538 = true := by
  decide +kernel
def t185537 : CertTree := (.dual 8 [(1,p 0x5cb4a0990730839439c8),(1,p 0x4a52)] [])
theorem t185537_ok : checkTreeNode 12 85 13 [2,6,11,12,1,9,0,5,0,3,4] [] [] t185537 = true := by
  decide +kernel
def t185536 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839478c41852082902),(1,p 0x5cb4a0990730739468a41842082102),(2,p 0x5cb4a0890730739468841842082102),(3,p 0x5a524473982908),(1,p 0x739c2108)] [])
theorem t185536_ok : checkTreeNode 12 85 13 [2,6,11,0,1,9,0,5,0,3,4] [12] [] t185536 = true := by
  decide +kernel
def t185535 : CertTree := (.conflictDup 1 3 8 10)
theorem t185535_ok : checkTreeNode 12 85 13 [2,6,9,0,1,10,0,5,12,3,4] [] [] t185535 = true := by
  decide +kernel
def t185534 : CertTree := (.conflictDup 0 3 6 8)
theorem t185534_ok : checkTreeNode 12 85 13 [2,6,9,0,1,10,12,5,0,3,4] [] [] t185534 = true := by
  decide +kernel
def t185533 : CertTree := (.dual 8 [(1,p 0x5cb4a0990730839439c8),(1,p 0x4a52)] [])
theorem t185533_ok : checkTreeNode 12 85 13 [2,6,9,12,1,10,0,5,0,3,4] [] [] t185533 = true := by
  decide +kernel
def t185532 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839478c41852082902),(1,p 0x5cb4a0990730739468a41842082102),(2,p 0x5cb4a0890730739468841842082102),(3,p 0x5a524473982908),(1,p 0x739c2108)] [])
theorem t185532_ok : checkTreeNode 12 85 13 [2,6,9,0,1,10,0,5,0,3,4] [12] [] t185532 = true := by
  decide +kernel
def t185531 : CertTree := (.conflictDup 0 3 7 10)
theorem t185531_ok : checkTreeNode 12 85 13 [2,8,11,0,1,0,5,12,6,3,4] [] [] t185531 = true := by
  decide +kernel
def t185530 : CertTree := (.conflictDup 4 6 8 11)
theorem t185530_ok : checkTreeNode 12 85 13 [2,8,11,0,1,12,5,0,6,3,4] [] [] t185530 = true := by
  decide +kernel
def t185529 : CertTree := (.conflictDup 3 5 8 11)
theorem t185529_ok : checkTreeNode 12 85 13 [2,8,11,12,1,0,5,0,6,3,4] [] [] t185529 = true := by
  decide +kernel
def t185528 : CertTree := (.dual 48 [(2,p 0x2e5a0e4c831478c41852082902),(1,p 0x2e4a0e44731468a41842082102),(2,p 0x2e420e44731468841842082102),(3,p 0x22420e3c63142908),(1,p 0x1084063182108)] [])
theorem t185528_ok : checkTreeNode 12 85 13 [2,8,11,0,1,0,5,0,6,3,4] [12] [] t185528 = true := by
  decide +kernel
def t185527 : CertTree := (.branch false t201158 [(2,t201159),(5,t201160),(7,t201161)])
theorem t185527_ok : checkTreeNode 12 85 13 [2,6,0,10,1,0,5,0,9,3,4] [] [] t185527 = true := by
  dsimp only [t185527, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t201158_ok,t201159_ok,t201160_ok,t201161_ok]
  decide +kernel
def t185526 : CertTree := (.conflictDup 6 8 8 11)
theorem t185526_ok : checkTreeNode 12 85 13 [2,6,5,0,1,0,10,9,12,3,4] [] [] t185526 = true := by
  decide +kernel
def t185525 : CertTree := (.conflictDup 0 3 4 6)
theorem t185525_ok : checkTreeNode 12 85 13 [2,6,5,0,1,12,10,9,0,3,4] [] [] t185525 = true := by
  decide +kernel
def t185524 : CertTree := (.conflictDup 0 3 3 5)
theorem t185524_ok : checkTreeNode 12 85 13 [2,6,5,12,1,0,10,9,0,3,4] [] [] t185524 = true := by
  decide +kernel
def t185523 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e4c831478c41852082902),(1,p 0x5cb4a04a4e44731468a41842082102),(2,p 0x2e5a5044731468841842082102),(3,p 0x5a523c63142908),(1,p 0x63182108)] [])
theorem t185523_ok : checkTreeNode 12 85 13 [2,6,5,0,1,0,10,9,0,3,4] [12] [] t185523 = true := by
  decide +kernel
def t185522 : CertTree := (.conflictDup 6 8 8 11)
theorem t185522_ok : checkTreeNode 12 85 13 [2,6,5,0,1,0,9,10,12,3,4] [] [] t185522 = true := by
  decide +kernel
def t185521 : CertTree := (.conflictDup 0 3 4 6)
theorem t185521_ok : checkTreeNode 12 85 13 [2,6,5,0,1,12,9,10,0,3,4] [] [] t185521 = true := by
  decide +kernel
def t185520 : CertTree := (.conflictDup 0 3 3 5)
theorem t185520_ok : checkTreeNode 12 85 13 [2,6,5,12,1,0,9,10,0,3,4] [] [] t185520 = true := by
  decide +kernel
def t185519 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e4c831478c41852082902),(1,p 0x5cb4a04a4e44731468a41842082102),(2,p 0x2e5a5044731468841842082102),(3,p 0x5a523c63142908),(1,p 0x63182108)] [])
theorem t185519_ok : checkTreeNode 12 85 13 [2,6,5,0,1,0,9,10,0,3,4] [12] [] t185519 = true := by
  decide +kernel
def t156753 : CertTree := (.branch false t185546 [(2,t185547),(3,t185548),(8,t185549)])
theorem t156753_ok : checkTreeNode 12 85 12 [2,6,0,0,1,10,9,5,0,3,4] [] [] t156753 = true := by
  dsimp only [t156753, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t185546_ok,t185547_ok,t185548_ok,t185549_ok]
  decide +kernel
def t156752 : CertTree := (.conflictDup 0 3 8 11)
theorem t156752_ok : checkTreeNode 12 85 12 [2,6,10,0,1,0,9,5,11,3,4] [] [] t156752 = true := by
  decide +kernel
def t156751 : CertTree := (.advance 4 6 t185545)
theorem t156751_ok : checkTreeNode 12 85 12 [2,6,10,0,1,11,9,5,0,3,4] [] [] t156751 = true := by
  dsimp only [t156751, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t185545_ok]
  decide +kernel
def t156750 : CertTree := (.dual 9 [(1,p 0x5cb4a05a4e4483143988),(1,p 0x318c)] [])
theorem t156750_ok : checkTreeNode 12 85 12 [2,6,10,11,1,0,9,5,0,3,4] [] [] t156750 = true := by
  decide +kernel
def t156749 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e4c831478c41852082902),(1,p 0x5cb4a04a4e44731468a41842082102),(2,p 0x2e5a5044731468841842082102),(3,p 0x5a523c63142908),(1,p 0x63182108)] [])
theorem t156749_ok : checkTreeNode 12 85 12 [2,6,10,0,1,0,9,5,0,3,4] [11] [] t156749 = true := by
  decide +kernel
def t156748 : CertTree := (.dual 10000 [(1667,p 0x111ce60e728d1c318818c2),(1666,p 0x10738d1c318818c2)] [])
theorem t156748_ok : checkTreeNode 12 85 12 [2,6,0,0,1,9,0,5,11,3,4] [] [] t156748 = true := by
  decide +kernel
def t156747 : CertTree := (.branch false t185541 [(2,t185542),(3,t185543),(8,t185544)])
theorem t156747_ok : checkTreeNode 12 85 12 [2,6,0,0,1,9,11,5,0,3,4] [] [] t156747 = true := by
  dsimp only [t156747, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t185541_ok,t185542_ok,t185543_ok,t185544_ok]
  decide +kernel
def t156746 : CertTree := (.advance 3 5 t185540)
theorem t156746_ok : checkTreeNode 12 85 12 [2,6,0,11,1,9,0,5,0,3,4] [] [] t156746 = true := by
  dsimp only [t156746, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t185540_ok]
  decide +kernel
def t156745 : CertTree := (.branch false t185536 [(3,t185537),(6,t185538),(8,t185539)])
theorem t156745_ok : checkTreeNode 12 85 12 [2,6,11,0,1,9,0,5,0,3,4] [] [] t156745 = true := by
  dsimp only [t156745, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t185536_ok,t185537_ok,t185538_ok,t185539_ok]
  decide +kernel
def t156744 : CertTree := (.dual 48 [(2,p 0xb96941724e610728f34518828c2),(1,p 0xb96941320e60e728d2c418820c2),(2,p 0xb96941120e60e728d24418820c2),(3,p 0xb4a488e730b1c318818c2),(1,p 0x739c2108)] [])
theorem t156744_ok : checkTreeNode 12 85 12 [2,6,0,0,1,9,0,5,0,3,4] [11] [] t156744 = true := by
  decide +kernel
def t156743 : CertTree := (.branch false t185532 [(3,t185533),(6,t185534),(8,t185535)])
theorem t156743_ok : checkTreeNode 12 85 12 [2,6,9,0,1,10,0,5,0,3,4] [] [] t156743 = true := by
  dsimp only [t156743, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t185532_ok,t185533_ok,t185534_ok,t185535_ok]
  decide +kernel
def t156742 : CertTree := (.dual 48 [(2,p 0x990628f34518828c2),(1,p 0x88e628d2c418820c2),(2,p 0x88e628d24418820c2),(3,p 0x78c628b1c318818c2),(1,p 0x63182108)] [])
theorem t156742_ok : checkTreeNode 12 85 12 [2,8,0,0,1,0,5,11,6,3,4] [] [] t156742 = true := by
  decide +kernel
def t156741 : CertTree := (.dual 10000 [(3333,p 0x890838b1c318818c2),(3334,p 0x84202108)] [])
theorem t156741_ok : checkTreeNode 12 85 12 [2,8,0,0,1,11,5,0,6,3,4] [] [] t156741 = true := by
  decide +kernel
def t156740 : CertTree := (.dual 9998 [(476,p 0x2e5a0e4c8314398834518828c2),(476,p 0x2e5a0e448314398834518828c2),(477,p 0x34631418c6)] [])
theorem t156740_ok : checkTreeNode 12 85 12 [2,8,0,11,1,0,5,0,6,3,4] [] [] t156740 = true := by
  decide +kernel
def t156739 : CertTree := (.branch false t185528 [(3,t185529),(5,t185530),(7,t185531)])
theorem t156739_ok : checkTreeNode 12 85 12 [2,8,11,0,1,0,5,0,6,3,4] [] [] t156739 = true := by
  dsimp only [t156739, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t185528_ok,t185529_ok,t185530_ok,t185531_ok]
  decide +kernel
def t156738 : CertTree := (.dual 48 [(2,p 0x5cb41c990628f34518828c2),(1,p 0x5c941c88e628d2c418820c2),(2,p 0x5c841c88e628d24418820c2),(3,p 0x44841c78c628b1c318818c2),(1,p 0x1084063182108)] [])
theorem t156738_ok : checkTreeNode 12 85 12 [2,8,0,0,1,0,5,0,6,3,4] [11] [] t156738 = true := by
  decide +kernel
def t156737 : CertTree := (.advance 8 10 t185527)
theorem t156737_ok : checkTreeNode 12 85 12 [2,6,0,10,1,0,5,0,9,3,4] [] [] t156737 = true := by
  dsimp only [t156737, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t185527_ok]
  decide +kernel
def t156736 : CertTree := (.conflictDup 0 3 8 11)
theorem t156736_ok : checkTreeNode 12 85 12 [2,6,10,0,1,0,5,9,11,3,4] [] [] t156736 = true := by
  decide +kernel
def t156735 : CertTree := (.conflictDup 1 3 5 7)
theorem t156735_ok : checkTreeNode 12 85 12 [2,6,10,0,1,11,5,9,0,3,4] [] [] t156735 = true := by
  decide +kernel
def t156734 : CertTree := (.dual 9 [(1,p 0x5cb4a05a4e4483143988),(1,p 0x318c)] [])
theorem t156734_ok : checkTreeNode 12 85 12 [2,6,10,11,1,0,5,9,0,3,4] [] [] t156734 = true := by
  decide +kernel
def t156733 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e4c831478c41852082902),(1,p 0x5cb4a04a4e44731468a41842082102),(2,p 0x2e5a5044731468841842082102),(3,p 0x5a523c63142908),(1,p 0x63182108)] [])
theorem t156733_ok : checkTreeNode 12 85 12 [2,6,10,0,1,0,5,9,0,3,4] [11] [] t156733 = true := by
  decide +kernel
def t156732 : CertTree := (.branch false t185523 [(3,t185524),(5,t185525),(8,t185526)])
theorem t156732_ok : checkTreeNode 12 85 12 [2,6,5,0,1,0,10,9,0,3,4] [] [] t156732 = true := by
  dsimp only [t156732, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t185523_ok,t185524_ok,t185525_ok,t185526_ok]
  decide +kernel
def t156731 : CertTree := (.branch false t185519 [(3,t185520),(5,t185521),(8,t185522)])
theorem t156731_ok : checkTreeNode 12 85 12 [2,6,5,0,1,0,9,10,0,3,4] [] [] t156731 = true := by
  dsimp only [t156731, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t185519_ok,t185520_ok,t185521_ok,t185522_ok]
  decide +kernel
def t116752 : CertTree := (.dual 11 [(1,p 0x890628f2c518820c2),(1,p 0x78c628b1c318818c2)] [])
theorem t116752_ok : checkTreeNode 12 85 11 [2,6,0,0,1,0,9,5,10,3,4] [] [] t116752 = true := by
  decide +kernel
def t116751 : CertTree := (.advance 4 6 t156753)
theorem t116751_ok : checkTreeNode 12 85 11 [2,6,0,0,1,10,9,5,0,3,4] [] [] t116751 = true := by
  dsimp only [t116751, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t156753_ok]
  decide +kernel
def t116750 : CertTree := (.dual 10000 [(741,p 0x5cb4a05a4e448314418834518828c2),(370,p 0x5cb4a05a4e44731439882c418820c2)] [])
theorem t116750_ok : checkTreeNode 12 85 11 [2,6,0,10,1,0,9,5,0,3,4] [] [] t116750 = true := by
  decide +kernel
def t116749 : CertTree := (.branch false t156749 [(3,t156750),(5,t156751),(8,t156752)])
theorem t116749_ok : checkTreeNode 12 85 11 [2,6,10,0,1,0,9,5,0,3,4] [] [] t116749 = true := by
  dsimp only [t116749, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t156749_ok,t156750_ok,t156751_ok,t156752_ok]
  decide +kernel
def t116748 : CertTree := (.dual 48 [(2,p 0xb96940b49c990628f34518828c2),(1,p 0xb96940949c88e628d2c418820c2),(2,p 0x5cb4a088e628d24418820c2),(3,p 0xb4a478c628b1c318818c2),(1,p 0x63182108)] [])
theorem t116748_ok : checkTreeNode 12 85 11 [2,6,0,0,1,0,9,5,0,3,4] [10] [] t116748 = true := by
  decide +kernel
def t116747 : CertTree := (.branch false t156744 [(2,t156745),(3,t156746),(6,t156747),(8,t156748)])
theorem t116747_ok : checkTreeNode 12 85 11 [2,6,0,0,1,9,0,5,0,3,4] [] [] t116747 = true := by
  dsimp only [t116747, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t156744_ok,t156745_ok,t156746_ok,t156747_ok,t156748_ok]
  decide +kernel
def t116746 : CertTree := (.conflictDup 0 3 8 11)
theorem t116746_ok : checkTreeNode 12 85 11 [2,6,9,0,1,0,0,5,10,3,4] [] [] t116746 = true := by
  decide +kernel
def t116745 : CertTree := (.conflictDup 1 3 6 8)
theorem t116745_ok : checkTreeNode 12 85 11 [2,6,9,0,1,0,10,5,0,3,4] [] [] t116745 = true := by
  decide +kernel
def t116744 : CertTree := (.advance 4 6 t156743)
theorem t116744_ok : checkTreeNode 12 85 11 [2,6,9,0,1,10,0,5,0,3,4] [] [] t116744 = true := by
  dsimp only [t116744, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t156743_ok]
  decide +kernel
def t116743 : CertTree := (.dual 10003 [(455,p 0xb9694154483143188),(909,p 0xb9694134483143188),(454,p 0x318c)] [])
theorem t116743_ok : checkTreeNode 12 85 11 [2,6,9,10,1,0,0,5,0,3,4] [] [] t116743 = true := by
  decide +kernel
def t116742 : CertTree := (.dual 48 [(2,p 0xb9694174c831478c41852082902),(1,p 0xb96941344731468a41842082102),(2,p 0xb96941144731468841842082102),(3,p 0x1694913c63142908),(1,p 0x3c63182108)] [])
theorem t116742_ok : checkTreeNode 12 85 11 [2,6,9,0,1,0,0,5,0,3,4] [10] [] t116742 = true := by
  decide +kernel
def t116741 : CertTree := (.branch false t156738 [(2,t156739),(3,t156740),(5,t156741),(7,t156742)])
theorem t116741_ok : checkTreeNode 12 85 11 [2,8,0,0,1,0,5,0,6,3,4] [] [] t116741 = true := by
  dsimp only [t116741, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t156738_ok,t156739_ok,t156740_ok,t156741_ok,t156742_ok]
  decide +kernel
def t116740 : CertTree := (.dual 11 [(1,p 0x890628f2c518820c2),(1,p 0x78c628b1c318818c2)] [])
theorem t116740_ok : checkTreeNode 12 85 11 [2,6,0,0,1,0,5,10,9,3,4] [] [] t116740 = true := by
  decide +kernel
def t116739 : CertTree := (.conflictDup 4 7 8 11)
theorem t116739_ok : checkTreeNode 12 85 11 [2,6,0,0,1,10,5,0,9,3,4] [] [] t116739 = true := by
  decide +kernel
def t116738 : CertTree := (.advance 3 5 t156737)
theorem t116738_ok : checkTreeNode 12 85 11 [2,6,0,10,1,0,5,0,9,3,4] [] [] t116738 = true := by
  dsimp only [t116738, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t156737_ok]
  decide +kernel
def t116737 : CertTree := (.conflictDup 1 3 8 11)
theorem t116737_ok : checkTreeNode 12 85 11 [2,6,10,0,1,0,5,0,9,3,4] [] [] t116737 = true := by
  decide +kernel
def t116736 : CertTree := (.dual 48 [(2,p 0x5cb41c990628f34518828c2),(1,p 0x5c941c88e628d2c418820c2),(2,p 0x5c841c88e628d24418820c2),(3,p 0x44841c78c628b1c318818c2),(1,p 0x1084063182108)] [])
theorem t116736_ok : checkTreeNode 12 85 11 [2,6,0,0,1,0,5,0,9,3,4] [10] [] t116736 = true := by
  decide +kernel
def t116735 : CertTree := (.dual 11 [(1,p 0x890628f2c518820c2),(1,p 0x78c628b1c318818c2)] [])
theorem t116735_ok : checkTreeNode 12 85 11 [2,6,0,0,1,0,5,9,10,3,4] [] [] t116735 = true := by
  decide +kernel
def t116734 : CertTree := (.dual 2 [(1,p 0xa4a458e18c4)] [])
theorem t116734_ok : checkTreeNode 12 85 11 [2,6,0,0,1,10,5,9,0,3,4] [] [] t116734 = true := by
  decide +kernel
def t116733 : CertTree := (.dual 10000 [(741,p 0x5cb4a05a4e448314418834518828c2),(370,p 0x5cb4a05a4e44731439882c418820c2)] [])
theorem t116733_ok : checkTreeNode 12 85 11 [2,6,0,10,1,0,5,9,0,3,4] [] [] t116733 = true := by
  decide +kernel
def t116732 : CertTree := (.branch false t156733 [(3,t156734),(5,t156735),(8,t156736)])
theorem t116732_ok : checkTreeNode 12 85 11 [2,6,10,0,1,0,5,9,0,3,4] [] [] t116732 = true := by
  dsimp only [t116732, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t156733_ok,t156734_ok,t156735_ok,t156736_ok]
  decide +kernel
def t116731 : CertTree := (.dual 48 [(2,p 0xb96940b49c990628f34518828c2),(1,p 0xb96940949c88e628d2c418820c2),(2,p 0x5cb4a088e628d24418820c2),(3,p 0xb4a478c628b1c318818c2),(1,p 0x63182108)] [])
theorem t116731_ok : checkTreeNode 12 85 11 [2,6,0,0,1,0,5,9,0,3,4] [10] [] t116731 = true := by
  decide +kernel
def t116730 : CertTree := (.conflictDup 0 3 8 11)
theorem t116730_ok : checkTreeNode 12 85 11 [2,6,9,0,1,0,5,0,10,3,4] [] [] t116730 = true := by
  decide +kernel
def t116729 : CertTree := (.conflictDup 1 3 6 8)
theorem t116729_ok : checkTreeNode 12 85 11 [2,6,9,0,1,0,5,10,0,3,4] [] [] t116729 = true := by
  decide +kernel
def t116728 : CertTree := (.conflictDup 1 3 5 7)
theorem t116728_ok : checkTreeNode 12 85 11 [2,6,9,0,1,10,5,0,0,3,4] [] [] t116728 = true := by
  decide +kernel
def t116727 : CertTree := (.dual 8 [(1,p 0xbae520e4473143988),(1,p 0x318c)] [])
theorem t116727_ok : checkTreeNode 12 85 11 [2,6,9,10,1,0,5,0,0,3,4] [] [] t116727 = true := by
  decide +kernel
def t116726 : CertTree := (.dual 48 [(2,p 0xbae5a0e4c831478c41852082902),(1,p 0xbae4a0e44731468a41842082102),(2,p 0xbae420e44731468841842082102),(3,p 0xba2420e3c63142908),(1,p 0x1084063182108)] [])
theorem t116726_ok : checkTreeNode 12 85 11 [2,6,9,0,1,0,5,0,0,3,4] [10] [] t116726 = true := by
  decide +kernel
def t116725 : CertTree := (.conflictDup 0 3 8 10)
theorem t116725_ok : checkTreeNode 12 85 11 [2,6,5,0,1,0,0,9,10,3,4] [] [] t116725 = true := by
  decide +kernel
def t116724 : CertTree := (.advance 1 3 t156732)
theorem t116724_ok : checkTreeNode 12 85 11 [2,6,5,0,1,0,10,9,0,3,4] [] [] t116724 = true := by
  dsimp only [t116724, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t156732_ok]
  decide +kernel
def t116723 : CertTree := (.conflictDup 1 3 4 6)
theorem t116723_ok : checkTreeNode 12 85 11 [2,6,5,0,1,10,0,9,0,3,4] [] [] t116723 = true := by
  decide +kernel
def t116722 : CertTree := (.conflictDup 1 3 3 5)
theorem t116722_ok : checkTreeNode 12 85 11 [2,6,5,10,1,0,0,9,0,3,4] [] [] t116722 = true := by
  decide +kernel
def t116721 : CertTree := (.dual 48 [(2,p 0xb9694174c831478c41852082902),(1,p 0xb96941344731468a41842082102),(2,p 0xb96941144731468841842082102),(3,p 0x1694913c63142908),(1,p 0x3c63182108)] [])
theorem t116721_ok : checkTreeNode 12 85 11 [2,6,5,0,1,0,0,9,0,3,4] [10] [] t116721 = true := by
  decide +kernel
def t116720 : CertTree := (.conflictDup 0 3 8 10)
theorem t116720_ok : checkTreeNode 12 85 11 [2,6,5,0,1,0,9,0,10,3,4] [] [] t116720 = true := by
  decide +kernel
def t116719 : CertTree := (.advance 1 3 t156731)
theorem t116719_ok : checkTreeNode 12 85 11 [2,6,5,0,1,0,9,10,0,3,4] [] [] t116719 = true := by
  dsimp only [t116719, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t156731_ok]
  decide +kernel
def t116718 : CertTree := (.conflictDup 1 3 4 6)
theorem t116718_ok : checkTreeNode 12 85 11 [2,6,5,0,1,10,9,0,0,3,4] [] [] t116718 = true := by
  decide +kernel
def t116717 : CertTree := (.conflictDup 1 3 3 5)
theorem t116717_ok : checkTreeNode 12 85 11 [2,6,5,10,1,0,9,0,0,3,4] [] [] t116717 = true := by
  decide +kernel
def t116716 : CertTree := (.dual 48 [(2,p 0xbae5a0e4c831478c41852082902),(1,p 0xbae4a0e44731468a41842082102),(2,p 0xbae420e44731468841842082102),(3,p 0xba2420e3c63142908),(1,p 0x1084063182108)] [])
theorem t116716_ok : checkTreeNode 12 85 11 [2,6,5,0,1,0,9,0,0,3,4] [10] [] t116716 = true := by
  decide +kernel
def t77666 : CertTree := (.conflictDup 0 3 8 11)
theorem t77666_ok : checkTreeNode 12 85 10 [2,8,6,0,1,0,0,5,9,3,4] [] [] t77666 = true := by
  decide +kernel
def t77665 : CertTree := (.conflictDup 1 3 6 8)
theorem t77665_ok : checkTreeNode 12 85 10 [2,8,6,0,1,0,9,5,0,3,4] [] [] t77665 = true := by
  decide +kernel
def t77664 : CertTree := (.conflictDup 0 2 4 6)
theorem t77664_ok : checkTreeNode 12 85 10 [2,8,6,0,1,9,0,5,0,3,4] [] [] t77664 = true := by
  decide +kernel
def t77663 : CertTree := (.conflictDup 0 2 3 5)
theorem t77663_ok : checkTreeNode 12 85 10 [2,8,6,9,1,0,0,5,0,3,4] [] [] t77663 = true := by
  decide +kernel
def t77662 : CertTree := (.dual 48 [(2,p 0xb9694174c831478c41852082902),(1,p 0xb96941344731468a41842082102),(2,p 0xb96941144731468841842082102),(3,p 0x1694913c63142908),(1,p 0x3c63182108)] [])
theorem t77662_ok : checkTreeNode 12 85 10 [2,8,6,0,1,0,0,5,0,3,4] [9] [] t77662 = true := by
  decide +kernel
def t77661 : CertTree := (.dual 10000 [(625,p 0x2a890628f2c518828c2),(1250,p 0x2278c628b1c318818c2),(208,p 0x1e68c628b1c318818c2),(417,p 0xf3463142908)] [])
theorem t77661_ok : checkTreeNode 12 85 10 [2,6,0,0,1,0,0,5,9,3,4] [] [] t77661 = true := by
  decide +kernel
def t77660 : CertTree := (.branch false t116748 [(2,t116749),(3,t116750),(5,t116751),(8,t116752)])
theorem t77660_ok : checkTreeNode 12 85 10 [2,6,0,0,1,0,9,5,0,3,4] [] [] t77660 = true := by
  dsimp only [t77660, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t116748_ok,t116749_ok,t116750_ok,t116751_ok,t116752_ok]
  decide +kernel
def t77659 : CertTree := (.advance 4 6 t116747)
theorem t77659_ok : checkTreeNode 12 85 10 [2,6,0,0,1,9,0,5,0,3,4] [] [] t77659 = true := by
  dsimp only [t77659, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t116747_ok]
  decide +kernel
def t77658 : CertTree := (.dual 10002 [(968,p 0xb969417448314398834518828c2),(322,p 0xa92940f34631418c6),(323,p 0x25291a318a)] [])
theorem t77658_ok : checkTreeNode 12 85 10 [2,6,0,9,1,0,0,5,0,3,4] [] [] t77658 = true := by
  decide +kernel
def t77657 : CertTree := (.branch false t116742 [(3,t116743),(5,t116744),(6,t116745),(8,t116746)])
theorem t77657_ok : checkTreeNode 12 85 10 [2,6,9,0,1,0,0,5,0,3,4] [] [] t77657 = true := by
  dsimp only [t77657, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t116742_ok,t116743_ok,t116744_ok,t116745_ok,t116746_ok]
  decide +kernel
def t77656 : CertTree := (.dual 48 [(2,p 0x172d282e990628f34518828c2),(1,p 0x172d282688e628d2c418820c2),(2,p 0x172d282288e628d24418820c2),(3,p 0x2d292278c628b1c318818c2),(1,p 0x3c63182108)] [])
theorem t77656_ok : checkTreeNode 12 85 10 [2,6,0,0,1,0,0,5,0,3,4] [9] [] t77656 = true := by
  decide +kernel
def t77655 : CertTree := (.advance 0 2 t116741)
theorem t77655_ok : checkTreeNode 12 85 10 [2,8,0,0,1,0,5,0,6,3,4] [] [] t77655 = true := by
  dsimp only [t77655, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t116741_ok]
  decide +kernel
def t77654 : CertTree := (.conflictDup 0 3 8 11)
theorem t77654_ok : checkTreeNode 12 85 10 [2,8,6,0,1,0,5,0,9,3,4] [] [] t77654 = true := by
  decide +kernel
def t77653 : CertTree := (.conflictDup 1 3 6 8)
theorem t77653_ok : checkTreeNode 12 85 10 [2,8,6,0,1,0,5,9,0,3,4] [] [] t77653 = true := by
  decide +kernel
def t77652 : CertTree := (.conflictDup 1 3 5 7)
theorem t77652_ok : checkTreeNode 12 85 10 [2,8,6,0,1,9,5,0,0,3,4] [] [] t77652 = true := by
  decide +kernel
def t77651 : CertTree := (.conflictDup 0 2 3 5)
theorem t77651_ok : checkTreeNode 12 85 10 [2,8,6,9,1,0,5,0,0,3,4] [] [] t77651 = true := by
  decide +kernel
def t77650 : CertTree := (.dual 48 [(2,p 0xbae5a0e4c831478c41852082902),(1,p 0xbae4a0e44731468a41842082102),(2,p 0xbae420e44731468841842082102),(3,p 0xba2420e3c63142908),(1,p 0x1084063182108)] [])
theorem t77650_ok : checkTreeNode 12 85 10 [2,8,6,0,1,0,5,0,0,3,4] [9] [] t77650 = true := by
  decide +kernel
def t77649 : CertTree := (.branch false t116736 [(2,t116737),(3,t116738),(5,t116739),(7,t116740)])
theorem t77649_ok : checkTreeNode 12 85 10 [2,6,0,0,1,0,5,0,9,3,4] [] [] t77649 = true := by
  dsimp only [t77649, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t116736_ok,t116737_ok,t116738_ok,t116739_ok,t116740_ok]
  decide +kernel
def t77648 : CertTree := (.branch false t116731 [(2,t116732),(3,t116733),(5,t116734),(8,t116735)])
theorem t77648_ok : checkTreeNode 12 85 10 [2,6,0,0,1,0,5,9,0,3,4] [] [] t77648 = true := by
  dsimp only [t77648, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t116731_ok,t116732_ok,t116733_ok,t116734_ok,t116735_ok]
  decide +kernel
def t77647 : CertTree := (.dual 9994 [(169,p 0xbae5a0e2d061682913c718830c2),(170,p 0xbae5a0e29061482913c718830c2),(169,p 0xbae5a0e29061482913c618830c2),(1017,p 0x2e890838b1c318818c2)] [])
theorem t77647_ok : checkTreeNode 12 85 10 [2,6,0,0,1,9,5,0,0,3,4] [] [] t77647 = true := by
  decide +kernel
def t77646 : CertTree := (.dual 10003 [(256,p 0xbae5a0e448314398834518828c2),(513,p 0xbae520e448314398834518828c2),(257,p 0xbae520e44831439882c518828c2),(512,p 0x1521081a318a),(513,p 0x4a52)] [])
theorem t77646_ok : checkTreeNode 12 85 10 [2,6,0,9,1,0,5,0,0,3,4] [] [] t77646 = true := by
  decide +kernel
def t77645 : CertTree := (.branch false t116726 [(3,t116727),(5,t116728),(7,t116729),(8,t116730)])
theorem t77645_ok : checkTreeNode 12 85 10 [2,6,9,0,1,0,5,0,0,3,4] [] [] t77645 = true := by
  dsimp only [t77645, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t116726_ok,t116727_ok,t116728_ok,t116729_ok,t116730_ok]
  decide +kernel
def t77644 : CertTree := (.dual 48 [(2,p 0x175cb41c990628f34518828c2),(1,p 0x175c941c88e628d2c418820c2),(2,p 0x175c841c88e628d24418820c2),(3,p 0x1744841c78c628b1c318818c2),(1,p 0x1084063182108)] [])
theorem t77644_ok : checkTreeNode 12 85 10 [2,6,0,0,1,0,5,0,0,3,4] [9] [] t77644 = true := by
  decide +kernel
def t77643 : CertTree := (.conflictDup 0 3 7 9)
theorem t77643_ok : checkTreeNode 12 85 10 [2,8,5,0,1,0,0,6,9,3,4] [] [] t77643 = true := by
  decide +kernel
def t77642 : CertTree := (.conflictDup 0 3 6 8)
theorem t77642_ok : checkTreeNode 12 85 10 [2,8,5,0,1,0,9,6,0,3,4] [] [] t77642 = true := by
  decide +kernel
def t77641 : CertTree := (.conflictDup 0 2 4 6)
theorem t77641_ok : checkTreeNode 12 85 10 [2,8,5,0,1,9,0,6,0,3,4] [] [] t77641 = true := by
  decide +kernel
def t77640 : CertTree := (.conflictDup 0 2 3 5)
theorem t77640_ok : checkTreeNode 12 85 10 [2,8,5,9,1,0,0,6,0,3,4] [] [] t77640 = true := by
  decide +kernel
def t77639 : CertTree := (.dual 48 [(2,p 0xb9694174c831478c41852082902),(1,p 0xb96941344731468a41842082102),(2,p 0xb96941144731468841842082102),(3,p 0x1694913c63142908),(1,p 0x3c63182108)] [])
theorem t77639_ok : checkTreeNode 12 85 10 [2,8,5,0,1,0,0,6,0,3,4] [9] [] t77639 = true := by
  decide +kernel
def t77638 : CertTree := (.dual 48 [(2,p 0x990628f1883162882),(1,p 0x88e628d1483122082),(2,p 0x88e628d1083122082),(3,p 0x1e318a14840e1882),(1,p 0x318c10840a1082)] [])
theorem t77638_ok : checkTreeNode 12 85 10 [2,0,5,0,1,0,6,8,9,3,4] [] [] t77638 = true := by
  decide +kernel
def t77637 : CertTree := (.dual 20 [(1,p 0x5cb4a05a4e2d2616929120831a3082),(1,p 0xb94940b14830e1882),(3,p 0x1884)] [])
theorem t77637_ok : checkTreeNode 12 85 10 [2,0,5,0,1,9,6,8,0,3,4] [] [] t77637 = true := by
  decide +kernel
def t77636 : CertTree := (.conflictDup 2 4 6 8)
theorem t77636_ok : checkTreeNode 12 85 10 [2,0,5,9,1,0,6,8,0,3,4] [] [] t77636 = true := by
  decide +kernel
def t77635 : CertTree := (.conflictDup 1 3 6 8)
theorem t77635_ok : checkTreeNode 12 85 10 [2,9,5,0,1,0,6,8,0,3,4] [] [] t77635 = true := by
  decide +kernel
def t77634 : CertTree := (.dual 48 [(2,p 0xb96940b49c990628f1883162882),(1,p 0xb96940949c88e628d1483122082),(2,p 0x5cb4a088e628d1083122082),(3,p 0x2d291e318a14840e1882),(1,p 0x318c10840a1082)] [])
theorem t77634_ok : checkTreeNode 12 85 10 [2,0,5,0,1,0,6,8,0,3,4] [9] [] t77634 = true := by
  decide +kernel
def t77633 : CertTree := (.dual 8 [(1,p 0xa92838f1cc5162906),(1,p 0x990838f1cc5162906)] [])
theorem t77633_ok : checkTreeNode 12 85 10 [2,8,5,0,1,0,6,0,9,3,4] [] [] t77633 = true := by
  decide +kernel
def t77632 : CertTree := (.conflictDup 0 3 6 8)
theorem t77632_ok : checkTreeNode 12 85 10 [2,8,5,0,1,0,6,9,0,3,4] [] [] t77632 = true := by
  decide +kernel
def t77631 : CertTree := (.conflictDup 0 3 5 7)
theorem t77631_ok : checkTreeNode 12 85 10 [2,8,5,0,1,9,6,0,0,3,4] [] [] t77631 = true := by
  decide +kernel
def t77630 : CertTree := (.conflictDup 0 2 3 5)
theorem t77630_ok : checkTreeNode 12 85 10 [2,8,5,9,1,0,6,0,0,3,4] [] [] t77630 = true := by
  decide +kernel
def t77629 : CertTree := (.dual 48 [(2,p 0xbae5a0e4c831478c41852082902),(1,p 0xbae4a0e44731468a41842082102),(2,p 0xbae420e44731468841842082102),(3,p 0xba2420e3c63142908),(1,p 0x1084063182108)] [])
theorem t77629_ok : checkTreeNode 12 85 10 [2,8,5,0,1,0,6,0,0,3,4] [9] [] t77629 = true := by
  decide +kernel
def t77628 : CertTree := (.dual 1 [(1,p 0x113c63182108)] [])
theorem t77628_ok : checkTreeNode 12 85 10 [2,6,5,0,1,0,0,0,9,3,4] [] [] t77628 = true := by
  decide +kernel
def t77627 : CertTree := (.branch false t116721 [(3,t116722),(5,t116723),(6,t116724),(8,t116725)])
theorem t77627_ok : checkTreeNode 12 85 10 [2,6,5,0,1,0,0,9,0,3,4] [] [] t77627 = true := by
  dsimp only [t77627, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t116721_ok,t116722_ok,t116723_ok,t116724_ok,t116725_ok]
  decide +kernel
def t77626 : CertTree := (.branch false t116716 [(3,t116717),(5,t116718),(7,t116719),(8,t116720)])
theorem t77626_ok : checkTreeNode 12 85 10 [2,6,5,0,1,0,9,0,0,3,4] [] [] t77626 = true := by
  dsimp only [t77626, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t116716_ok,t116717_ok,t116718_ok,t116719_ok,t116720_ok]
  decide +kernel
def t77625 : CertTree := (.dual 10000 [(3333,p 0x1744739c2108),(6667,p 0x44739c2108)] [])
theorem t77625_ok : checkTreeNode 12 85 10 [2,6,5,0,1,9,0,0,0,3,4] [] [] t77625 = true := by
  decide +kernel
def t77624 : CertTree := (.dual 48 [(2,p 0x2ebae99062873103186),(1,p 0x175d34473143188),(2,p 0x175d14473143188),(3,p 0xba289e318a),(1,p 0x89e318c)] [])
theorem t77624_ok : checkTreeNode 12 85 10 [2,6,5,9,1,0,0,0,0,3,4] [] [] t77624 = true := by
  decide +kernel
def t77623 : CertTree := (.dual 48 [(2,p 0x175d74c831478c41852082902),(1,p 0x175d344731468a41842082102),(2,p 0x175d144731468841842082102),(3,p 0x174513c63142908),(1,p 0x113c63182108)] [])
theorem t77623_ok : checkTreeNode 12 85 10 [2,6,5,0,1,0,0,0,0,3,4] [9] [] t77623 = true := by
  decide +kernel
def t42095 : CertTree := (.dual 10003 [(93,p 0x2e992628f1883162882),(561,p 0x2e990628f1883162882),(94,p 0x2e990628f1483162882),(327,p 0x79e398a14840e1882),(514,p 0x79a318a14840e1882),(93,p 0x79a318a14840a1082),(94,p 0x1ce70a1082),(280,p 0x1084)] [])
theorem t42095_ok : checkTreeNode 12 85 9 [2,0,6,0,1,0,0,5,8,3,4] [] [] t42095 = true := by
  decide +kernel
def t42094 : CertTree := (.dual 10001 [(667,p 0xb96940b49c890628f1883162882),(333,p 0xb96940949c890628b14830e1882),(333,p 0x5ca4a0890628b14830e1882)] [])
theorem t42094_ok : checkTreeNode 12 85 9 [2,0,6,0,1,0,8,5,0,3,4] [] [] t42094 = true := by
  decide +kernel
def t42093 : CertTree := (.dual 10000 [(345,p 0xb96941720e610728d1883162882),(345,p 0xb96941520e610728d1483162882),(689,p 0xb96941120e610728d14830e1882),(1724,p 0x1084)] [])
theorem t42093_ok : checkTreeNode 12 85 9 [2,0,6,0,1,8,0,5,0,3,4] [] [] t42093 = true := by
  decide +kernel
def t42092 : CertTree := (.dual 48 [(2,p 0xb9694174c8314398818c3162882),(1,p 0x5cb4a09a2398a18c4122082),(2,p 0x5cb4a08a2398a18c4122082),(3,p 0x5a5244f18c50e1882),(1,p 0xf18c60a1082)] [])
theorem t42092_ok : checkTreeNode 12 85 9 [2,0,6,8,1,0,0,5,0,3,4] [] [] t42092 = true := by
  decide +kernel
def t42091 : CertTree := (.branch false t77662 [(3,t77663),(5,t77664),(6,t77665),(8,t77666)])
theorem t42091_ok : checkTreeNode 12 85 9 [2,8,6,0,1,0,0,5,0,3,4] [] [] t42091 = true := by
  dsimp only [t42091, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t77662_ok,t77663_ok,t77664_ok,t77665_ok,t77666_ok]
  decide +kernel
def t42090 : CertTree := (.dual 48 [(2,p 0x172d282e990628f1883162882),(1,p 0x172d282688e628d1483122082),(2,p 0x172d282288e628d1083122082),(3,p 0xb4a489e318a14840e1882),(1,p 0x1e318c10840a1082)] [])
theorem t42090_ok : checkTreeNode 12 85 9 [2,0,6,0,1,0,0,5,0,3,4] [8] [] t42090 = true := by
  decide +kernel
def t42089 : CertTree := (.branch false t77656 [(2,t77657),(3,t77658),(5,t77659),(6,t77660),(8,t77661)])
theorem t42089_ok : checkTreeNode 12 85 9 [2,6,0,0,1,0,0,5,0,3,4] [] [] t42089 = true := by
  dsimp only [t42089, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t77656_ok,t77657_ok,t77658_ok,t77659_ok,t77660_ok,t77661_ok]
  decide +kernel
def t42088 : CertTree := (.conflictDup 6 8 8 11)
theorem t42088_ok : checkTreeNode 12 85 9 [2,0,0,0,1,0,5,8,6,3,4] [] [] t42088 = true := by
  decide +kernel
def t42087 : CertTree := (.conflictDup 5 7 8 11)
theorem t42087_ok : checkTreeNode 12 85 9 [2,0,0,0,1,8,5,0,6,3,4] [] [] t42087 = true := by
  decide +kernel
def t42086 : CertTree := (.conflictDup 3 5 8 10)
theorem t42086_ok : checkTreeNode 12 85 9 [2,0,0,8,1,0,5,0,6,3,4] [] [] t42086 = true := by
  decide +kernel
def t42085 : CertTree := (.dual 10000 [(833,p 0x5c941c78e628b14830e1882),(1667,p 0x4c841c78e628b14830e1882)] [])
theorem t42085_ok : checkTreeNode 12 85 9 [2,0,8,0,1,0,5,0,6,3,4] [] [] t42085 = true := by
  decide +kernel
def t42084 : CertTree := (.advance 8 10 t77655)
theorem t42084_ok : checkTreeNode 12 85 9 [2,8,0,0,1,0,5,0,6,3,4] [] [] t42084 = true := by
  dsimp only [t42084, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t77655_ok]
  decide +kernel
def t42083 : CertTree := (.dual 48 [(2,p 0xb96839320c51e6962882),(1,p 0xb9283911cc51a5922082),(2,p 0xb9083911cc51a4922082),(3,p 0x890838f18c51638e1882),(1,p 0x8420318c10840a1082)] [])
theorem t42083_ok : checkTreeNode 12 85 9 [2,0,0,0,1,0,5,0,6,3,4] [8] [] t42083 = true := by
  decide +kernel
def t42082 : CertTree := (.dual 10000 [(833,p 0x5c941c78e628b14830e1882),(1667,p 0x4c841c78e628b14830e1882)] [])
theorem t42082_ok : checkTreeNode 12 85 9 [2,0,6,0,1,0,5,0,8,3,4] [] [] t42082 = true := by
  decide +kernel
def t42081 : CertTree := (.dual 10001 [(667,p 0xb96940b49c890628f1883162882),(333,p 0xb96940949c890628b14830e1882),(333,p 0x5ca4a0890628b14830e1882)] [])
theorem t42081_ok : checkTreeNode 12 85 9 [2,0,6,0,1,0,5,8,0,3,4] [] [] t42081 = true := by
  decide +kernel
def t42080 : CertTree := (.dual 101 [(3,p 0xbae5a0e2d0616829120831e3082),(2,p 0xbae5a0e290610828f1c831a3082),(11,p 0x2e890838910830e1882),(1,p 0x1321080e1882)] [])
theorem t42080_ok : checkTreeNode 12 85 9 [2,0,6,0,1,8,5,0,0,3,4] [] [] t42080 = true := by
  decide +kernel
def t42079 : CertTree := (.dual 48 [(2,p 0xbae5a0e4c8314398818c3162882),(1,p 0x5d7250722398a18c4122082),(2,p 0x5d7210722398a18c4122082),(3,p 0x2e890838f18c50e1882),(1,p 0x421018c60a1082)] [])
theorem t42079_ok : checkTreeNode 12 85 9 [2,0,6,8,1,0,5,0,0,3,4] [] [] t42079 = true := by
  decide +kernel
def t42078 : CertTree := (.branch false t77650 [(3,t77651),(5,t77652),(7,t77653),(8,t77654)])
theorem t42078_ok : checkTreeNode 12 85 9 [2,8,6,0,1,0,5,0,0,3,4] [] [] t42078 = true := by
  dsimp only [t42078, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t77650_ok,t77651_ok,t77652_ok,t77653_ok,t77654_ok]
  decide +kernel
def t42077 : CertTree := (.dual 48 [(2,p 0x175cb41c990628f1883162882),(1,p 0x175c941c88e628d1483122082),(2,p 0x175c841c88e628d1083122082),(3,p 0x5d121071e318a14840e1882),(1,p 0x8420318c10840a1082)] [])
theorem t42077_ok : checkTreeNode 12 85 9 [2,0,6,0,1,0,5,0,0,3,4] [8] [] t42077 = true := by
  decide +kernel
def t42076 : CertTree := (.branch false t77644 [(2,t77645),(3,t77646),(5,t77647),(7,t77648),(8,t77649)])
theorem t42076_ok : checkTreeNode 12 85 9 [2,6,0,0,1,0,5,0,0,3,4] [] [] t42076 = true := by
  dsimp only [t42076, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t77644_ok,t77645_ok,t77646_ok,t77647_ok,t77648_ok,t77649_ok]
  decide +kernel
def t42075 : CertTree := (.dual 10000 [(588,p 0x2e990628f1883162882),(294,p 0x2a890628d1883162882),(147,p 0x2278e628b14830e1882),(589,p 0x3cd18c50e1882)] [])
theorem t42075_ok : checkTreeNode 12 85 9 [2,0,5,0,1,0,0,6,8,3,4] [] [] t42075 = true := by
  decide +kernel
def t42074 : CertTree := (.dual 10001 [(667,p 0xb96940b49c890628f1883162882),(333,p 0xb96940949c890628b14830e1882),(333,p 0x5ca4a0890628b14830e1882)] [])
theorem t42074_ok : checkTreeNode 12 85 9 [2,0,5,0,1,0,8,6,0,3,4] [] [] t42074 = true := by
  decide +kernel
def t42073 : CertTree := (.dual 10000 [(345,p 0xb96941720e610728d1883162882),(345,p 0xb96941520e610728d1483162882),(689,p 0xb96941120e610728d14830e1882),(1724,p 0x1084)] [])
theorem t42073_ok : checkTreeNode 12 85 9 [2,0,5,0,1,8,0,6,0,3,4] [] [] t42073 = true := by
  decide +kernel
def t42072 : CertTree := (.dual 48 [(2,p 0xb9694174c8314398818c3162882),(1,p 0x5cb4a09a2398a18c4122082),(2,p 0x5cb4a08a2398a18c4122082),(3,p 0x5a5244f18c50e1882),(1,p 0xf18c60a1082)] [])
theorem t42072_ok : checkTreeNode 12 85 9 [2,0,5,8,1,0,0,6,0,3,4] [] [] t42072 = true := by
  decide +kernel
def t42071 : CertTree := (.branch false t77639 [(3,t77640),(5,t77641),(6,t77642),(8,t77643)])
theorem t42071_ok : checkTreeNode 12 85 9 [2,8,5,0,1,0,0,6,0,3,4] [] [] t42071 = true := by
  dsimp only [t42071, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t77639_ok,t77640_ok,t77641_ok,t77642_ok,t77643_ok]
  decide +kernel
def t42070 : CertTree := (.dual 48 [(2,p 0x172d282e990628f1883162882),(1,p 0x172d282688e628d1483122082),(2,p 0x172d282288e628d1083122082),(3,p 0xb4a489e318a14840e1882),(1,p 0x1e318c10840a1082)] [])
theorem t42070_ok : checkTreeNode 12 85 9 [2,0,5,0,1,0,0,6,0,3,4] [8] [] t42070 = true := by
  decide +kernel
def t42069 : CertTree := (.dual 10000 [(833,p 0x5c941c78e628b14830e1882),(1667,p 0x4c841c78e628b14830e1882)] [])
theorem t42069_ok : checkTreeNode 12 85 9 [2,0,5,0,1,0,6,0,8,3,4] [] [] t42069 = true := by
  decide +kernel
def t42068 : CertTree := (.branch false t77634 [(1,t77635),(3,t77636),(5,t77637),(8,t77638)])
theorem t42068_ok : checkTreeNode 12 85 9 [2,0,5,0,1,0,6,8,0,3,4] [] [] t42068 = true := by
  dsimp only [t42068, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t77634_ok,t77635_ok,t77636_ok,t77637_ok,t77638_ok]
  decide +kernel
def t42067 : CertTree := (.dual 101 [(3,p 0xbae5a0e2d0616829120831e3082),(2,p 0xbae5a0e290610828f1c831a3082),(11,p 0x2e890838910830e1882),(1,p 0x1321080e1882)] [])
theorem t42067_ok : checkTreeNode 12 85 9 [2,0,5,0,1,8,6,0,0,3,4] [] [] t42067 = true := by
  decide +kernel
def t42066 : CertTree := (.dual 48 [(2,p 0xbae5a0e4c8314398818c3162882),(1,p 0x5d7250722398a18c4122082),(2,p 0x5d7210722398a18c4122082),(3,p 0x2e890838f18c50e1882),(1,p 0x421018c60a1082)] [])
theorem t42066_ok : checkTreeNode 12 85 9 [2,0,5,8,1,0,6,0,0,3,4] [] [] t42066 = true := by
  decide +kernel
def t42065 : CertTree := (.branch false t77629 [(3,t77630),(5,t77631),(7,t77632),(8,t77633)])
theorem t42065_ok : checkTreeNode 12 85 9 [2,8,5,0,1,0,6,0,0,3,4] [] [] t42065 = true := by
  dsimp only [t42065, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t77629_ok,t77630_ok,t77631_ok,t77632_ok,t77633_ok]
  decide +kernel
def t42064 : CertTree := (.dual 48 [(2,p 0x175cb41c990628f1883162882),(1,p 0x175c941c88e628d1483122082),(2,p 0x175c841c88e628d1083122082),(3,p 0x5d121071e318a14840e1882),(1,p 0x8420318c10840a1082)] [])
theorem t42064_ok : checkTreeNode 12 85 9 [2,0,5,0,1,0,6,0,0,3,4] [8] [] t42064 = true := by
  decide +kernel
def t42063 : CertTree := (.branch false t77623 [(3,t77624),(5,t77625),(6,t77626),(7,t77627),(8,t77628)])
theorem t42063_ok : checkTreeNode 12 85 9 [2,6,5,0,1,0,0,0,0,3,4] [] [] t42063 = true := by
  dsimp only [t42063, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t77623_ok,t77624_ok,t77625_ok,t77626_ok,t77627_ok,t77628_ok]
  decide +kernel
def t20927 : CertTree := (.branch false t42090 [(1,t42091),(3,t42092),(5,t42093),(6,t42094),(8,t42095)])
theorem t20927_ok : checkTreeNode 12 85 8 [2,0,6,0,1,0,0,5,0,3,4] [] [] t20927 = true := by
  dsimp only [t20927, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t42090_ok,t42091_ok,t42092_ok,t42093_ok,t42094_ok,t42095_ok]
  decide +kernel
def t20926 : CertTree := (.advance 0 2 t42089)
theorem t20926_ok : checkTreeNode 12 85 8 [2,6,0,0,1,0,0,5,0,3,4] [] [] t20926 = true := by
  dsimp only [t20926, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t42089_ok]
  decide +kernel
def t20925 : CertTree := (.branch false t42083 [(1,t42084),(2,t42085),(3,t42086),(5,t42087),(7,t42088)])
theorem t20925_ok : checkTreeNode 12 85 8 [2,0,0,0,1,0,5,0,6,3,4] [] [] t20925 = true := by
  dsimp only [t20925, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t42083_ok,t42084_ok,t42085_ok,t42086_ok,t42087_ok,t42088_ok]
  decide +kernel
def t20924 : CertTree := (.branch false t42077 [(1,t42078),(3,t42079),(5,t42080),(7,t42081),(8,t42082)])
theorem t20924_ok : checkTreeNode 12 85 8 [2,0,6,0,1,0,5,0,0,3,4] [] [] t20924 = true := by
  dsimp only [t20924, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t42077_ok,t42078_ok,t42079_ok,t42080_ok,t42081_ok,t42082_ok]
  decide +kernel
def t20923 : CertTree := (.advance 0 2 t42076)
theorem t20923_ok : checkTreeNode 12 85 8 [2,6,0,0,1,0,5,0,0,3,4] [] [] t20923 = true := by
  dsimp only [t20923, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t42076_ok]
  decide +kernel
def t20922 : CertTree := (.branch false t42070 [(1,t42071),(3,t42072),(5,t42073),(6,t42074),(8,t42075)])
theorem t20922_ok : checkTreeNode 12 85 8 [2,0,5,0,1,0,0,6,0,3,4] [] [] t20922 = true := by
  dsimp only [t20922, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t42070_ok,t42071_ok,t42072_ok,t42073_ok,t42074_ok,t42075_ok]
  decide +kernel
def t20921 : CertTree := (.branch false t42064 [(1,t42065),(3,t42066),(5,t42067),(7,t42068),(8,t42069)])
theorem t20921_ok : checkTreeNode 12 85 8 [2,0,5,0,1,0,6,0,0,3,4] [] [] t20921 = true := by
  dsimp only [t20921, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t42064_ok,t42065_ok,t42066_ok,t42067_ok,t42068_ok,t42069_ok]
  decide +kernel
def t20920 : CertTree := (.advance 0 2 t42063)
theorem t20920_ok : checkTreeNode 12 85 8 [2,6,5,0,1,0,0,0,0,3,4] [] [] t20920 = true := by
  dsimp only [t20920, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t42063_ok]
  decide +kernel
def t9880 : CertTree := (.dual 48 [(2,p 0x5d320c51e6962882),(1,p 0x4d11cc51a5922082),(2,p 0x4511cc51a4922082),(3,p 0x44f18c51638e1882),(1,p 0x1e318c10840a1082)] [])
theorem t9880_ok : checkTreeNode 12 85 7 [2,0,0,0,1,0,0,5,6,3,4] [] [] t9880 = true := by
  decide +kernel
def t9879 : CertTree := (.dual 10003 [(163,p 0x172d281693972cc52289e3882),(598,p 0x172d2816939120c51e5962882),(272,p 0x172d2814939120c51658e1882),(652,p 0x38a1082)] [])
theorem t9879_ok : checkTreeNode 12 85 7 [2,0,0,0,1,0,6,5,0,3,4] [] [] t9879 = true := by
  decide +kernel
def t9878 : CertTree := (.conflictDup 4 6 9 11)
theorem t9878_ok : checkTreeNode 12 85 7 [2,0,0,0,1,6,0,5,0,3,4] [] [] t9878 = true := by
  decide +kernel
def t9877 : CertTree := (.conflictDup 3 5 9 11)
theorem t9877_ok : checkTreeNode 12 85 7 [2,0,0,6,1,0,0,5,0,3,4] [] [] t9877 = true := by
  decide +kernel
def t9876 : CertTree := (.advance 9 11 t20927)
theorem t9876_ok : checkTreeNode 12 85 7 [2,0,6,0,1,0,0,5,0,3,4] [] [] t9876 = true := by
  dsimp only [t9876, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t20927_ok]
  decide +kernel
def t9875 : CertTree := (.advance 9 11 t20926)
theorem t9875_ok : checkTreeNode 12 85 7 [2,6,0,0,1,0,0,5,0,3,4] [] [] t9875 = true := by
  dsimp only [t9875, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t20926_ok]
  decide +kernel
def t9874 : CertTree := (.dual 48 [(2,p 0x2e5a505d320c51e6962882),(1,p 0x2e5a504d11cc51a5922082),(2,p 0x2e5a504511cc51a4922082),(3,p 0x5a5244f18c51638e1882),(1,p 0x1e318c10840a1082)] [])
theorem t9874_ok : checkTreeNode 12 85 7 [2,0,0,0,1,0,0,5,0,3,4] [6] [] t9874 = true := by
  decide +kernel
def t9873 : CertTree := (.advance 9 11 t20925)
theorem t9873_ok : checkTreeNode 12 85 7 [2,0,0,0,1,0,5,0,6,3,4] [] [] t9873 = true := by
  dsimp only [t9873, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t20925_ok]
  decide +kernel
def t9872 : CertTree := (.dual 10003 [(163,p 0x172d281693972cc52289e3882),(598,p 0x172d2816939120c51e5962882),(272,p 0x172d2814939120c51658e1882),(652,p 0x38a1082)] [])
theorem t9872_ok : checkTreeNode 12 85 7 [2,0,0,0,1,0,5,6,0,3,4] [] [] t9872 = true := by
  decide +kernel
def t9871 : CertTree := (.conflictDup 4 6 9 11)
theorem t9871_ok : checkTreeNode 12 85 7 [2,0,0,0,1,6,5,0,0,3,4] [] [] t9871 = true := by
  decide +kernel
def t9870 : CertTree := (.conflictDup 3 5 9 11)
theorem t9870_ok : checkTreeNode 12 85 7 [2,0,0,6,1,0,5,0,0,3,4] [] [] t9870 = true := by
  decide +kernel
def t9869 : CertTree := (.advance 9 11 t20924)
theorem t9869_ok : checkTreeNode 12 85 7 [2,0,6,0,1,0,5,0,0,3,4] [] [] t9869 = true := by
  dsimp only [t9869, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t20924_ok]
  decide +kernel
def t9868 : CertTree := (.advance 9 11 t20923)
theorem t9868_ok : checkTreeNode 12 85 7 [2,6,0,0,1,0,5,0,0,3,4] [] [] t9868 = true := by
  dsimp only [t9868, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t20923_ok]
  decide +kernel
def t9867 : CertTree := (.dual 48 [(2,p 0x2eb96839320c51e6962882),(1,p 0x2eb9283911cc51a5922082),(2,p 0x2eb9083911cc51a4922082),(3,p 0x2e890838f18c51638e1882),(1,p 0x8420318c10840a1082)] [])
theorem t9867_ok : checkTreeNode 12 85 7 [2,0,0,0,1,0,5,0,0,3,4] [6] [] t9867 = true := by
  decide +kernel
def t9866 : CertTree := (.dual 10001 [(71,p 0xba278e628d1883162882),(429,p 0xba278e628d14830e1882),(1214,p 0xba278e628b14830e1882),(286,p 0x9a278e628b14830e1882),(143,p 0x99e78e628b14830e1882),(286,p 0x2279e318a14840e1882)] [])
theorem t9866_ok : checkTreeNode 12 85 7 [2,0,5,0,1,0,0,0,6,3,4] [] [] t9866 = true := by
  decide +kernel
def t9865 : CertTree := (.advance 9 11 t20922)
theorem t9865_ok : checkTreeNode 12 85 7 [2,0,5,0,1,0,0,6,0,3,4] [] [] t9865 = true := by
  dsimp only [t9865, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t20922_ok]
  decide +kernel
def t9864 : CertTree := (.advance 9 11 t20921)
theorem t9864_ok : checkTreeNode 12 85 7 [2,0,5,0,1,0,6,0,0,3,4] [] [] t9864 = true := by
  dsimp only [t9864, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t20921_ok]
  decide +kernel
def t9863 : CertTree := (.conflictDup 4 6 9 11)
theorem t9863_ok : checkTreeNode 12 85 7 [2,0,5,0,1,6,0,0,0,3,4] [] [] t9863 = true := by
  decide +kernel
def t9862 : CertTree := (.conflictDup 3 5 9 11)
theorem t9862_ok : checkTreeNode 12 85 7 [2,0,5,6,1,0,0,0,0,3,4] [] [] t9862 = true := by
  decide +kernel
def t9861 : CertTree := (.advance 9 11 t20920)
theorem t9861_ok : checkTreeNode 12 85 7 [2,6,5,0,1,0,0,0,0,3,4] [] [] t9861 = true := by
  dsimp only [t9861, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t20920_ok]
  decide +kernel
def t9860 : CertTree := (.dual 48 [(2,p 0x2ebae990628f1883162882),(1,p 0x2eba688e628d1483122082),(2,p 0x2eba288e628d1083122082),(3,p 0xba289e318a14840e1882),(1,p 0x89e318c10840a1082)] [])
theorem t9860_ok : checkTreeNode 12 85 7 [2,0,5,0,1,0,0,0,0,3,4] [6] [] t9860 = true := by
  decide +kernel
def t3971 : CertTree := (.dual 10001 [(714,p 0x1754f1cc51a58e1882),(238,p 0x1544f1cc51a58e1882),(715,p 0x1544f1cc51658e1882),(1190,p 0x113cd18c51638a1082),(476,p 0x739c38a1082)] [])
theorem t3971_ok : checkTreeNode 12 85 6 [2,0,0,0,1,0,0,0,5,3,4] [] [] t3971 = true := by
  decide +kernel
def t3970 : CertTree := (.branch false t9874 [(1,t9875),(2,t9876),(3,t9877),(5,t9878),(6,t9879),(8,t9880)])
theorem t3970_ok : checkTreeNode 12 85 6 [2,0,0,0,1,0,0,5,0,3,4] [] [] t3970 = true := by
  dsimp only [t3970, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t9874_ok,t9875_ok,t9876_ok,t9877_ok,t9878_ok,t9879_ok,t9880_ok]
  decide +kernel
def t3969 : CertTree := (.branch false t9867 [(1,t9868),(2,t9869),(3,t9870),(5,t9871),(7,t9872),(8,t9873)])
theorem t3969_ok : checkTreeNode 12 85 6 [2,0,0,0,1,0,5,0,0,3,4] [] [] t3969 = true := by
  dsimp only [t3969, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t9867_ok,t9868_ok,t9869_ok,t9870_ok,t9871_ok,t9872_ok,t9873_ok]
  decide +kernel
def t3968 : CertTree := (.dual 10000 [(152,p 0x2ebae59cc2ce52279a3082),(151,p 0x2ebae51cc28e52279a3082),(909,p 0x2eaa239cc1ce51a58e1882),(303,p 0x2e9a239cc1ce51a38e1882),(606,p 0x842038a1082),(909,p 0x1084)] [])
theorem t3968_ok : checkTreeNode 12 85 6 [2,0,0,0,1,5,0,0,0,3,4] [] [] t3968 = true := by
  decide +kernel
def t3967 : CertTree := (.dual 10 [(1,p 0x2ebaa89062873106962882),(1,p 0x1544f18c60a1082)] [])
theorem t3967_ok : checkTreeNode 12 85 6 [2,0,0,5,1,0,0,0,0,3,4] [] [] t3967 = true := by
  decide +kernel
def t3966 : CertTree := (.branch false t9860 [(1,t9861),(3,t9862),(5,t9863),(6,t9864),(7,t9865),(8,t9866)])
theorem t3966_ok : checkTreeNode 12 85 6 [2,0,5,0,1,0,0,0,0,3,4] [] [] t3966 = true := by
  dsimp only [t3966, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t9860_ok,t9861_ok,t9862_ok,t9863_ok,t9864_ok,t9865_ok,t9866_ok]
  decide +kernel
def t3965 : CertTree := (.conflictDup 0 2 9 11)
theorem t3965_ok : checkTreeNode 12 85 6 [2,5,0,0,1,0,0,0,0,3,4] [] [] t3965 = true := by
  decide +kernel
def t3964 : CertTree := (.dual 48 [(2,p 0x5d75d320c51e6962882),(1,p 0x5d74d11cc51a5922082),(2,p 0x5d74511cc51a4922082),(3,p 0x5d144f18c51638e1882),(1,p 0x89e318c10840a1082)] [])
theorem t3964_ok : checkTreeNode 12 85 6 [2,0,0,0,1,0,0,0,0,3,4] [5] [] t3964 = true := by
  decide +kernel
def t1331 : CertTree := (.dual 48 [(2,p 0x175d75d320c51e6962882),(1,p 0x175d74d11cc51a5922082),(2,p 0x175d74511cc51a4922082),(3,p 0x175d144f18c51638e1882),(1,p 0xb52889e318c10840a1082)] [])
theorem t1331_ok : checkTreeNode 12 85 5 [2,0,0,0,1,0,0,0,0,0,3] [4] [] t1331 = true := by
  decide +kernel
def t1330 : CertTree := (.branch false t3964 [(1,t3965),(2,t3966),(3,t3967),(5,t3968),(6,t3969),(7,t3970),(8,t3971)])
theorem t1330_ok : checkTreeNode 12 85 5 [2,0,0,0,1,0,0,0,0,3,4] [] [] t1330 = true := by
  dsimp only [t1330, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t3964_ok,t3965_ok,t3966_ok,t3967_ok,t3968_ok,t3969_ok,t3970_ok,t3971_ok]
  decide +kernel
end Pure12L85
