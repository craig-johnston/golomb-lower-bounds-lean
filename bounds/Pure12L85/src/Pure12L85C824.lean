import Pure12L85C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000

namespace Pure12L85
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge
open LeapsInBounds.Golomb
def t209272 : CertTree := (.conflictDup 4 6 6 8)
theorem t209272_ok : checkTreeNode 12 85 16 [1,4,0,9,3,15,11,7,6,8,2] [] [] t209272 = true := by
  decide +kernel
def t209271 : CertTree := (.conflictDup 0 5 6 10)
theorem t209271_ok : checkTreeNode 12 85 16 [1,4,15,9,3,0,11,7,6,8,2] [] [] t209271 = true := by
  decide +kernel
def t209270 : CertTree := (.dual 48 [(2,p 0x4c8314398834518828c2),(1,p 0x44731431882c418820c2),(2,p 0x447314318824418820c2),(3,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t209270_ok : checkTreeNode 12 85 16 [1,4,0,9,3,0,11,7,6,8,2] [15] [] t209270 = true := by
  decide +kernel
def t205205 : CertTree := (.conflictDup 5 7 7 9)
theorem t205205_ok : checkTreeNode 12 85 15 [1,4,7,0,3,13,10,9,14,6,2] [] [] t205205 = true := by
  decide +kernel
def t205204 : CertTree := (.conflictDup 0 4 4 7)
theorem t205204_ok : checkTreeNode 12 85 15 [1,4,7,14,3,13,10,9,0,6,2] [] [] t205204 = true := by
  decide +kernel
def t205203 : CertTree := (.dual 48 [(2,p 0x172d2816938949878c41852082902),(1,p 0xb96940949c68a41842082102),(2,p 0x5cb4a068841842082102),(3,p 0xb4a42908),(1,p 0x2108)] [])
theorem t205203_ok : checkTreeNode 12 85 15 [1,4,7,0,3,13,10,9,0,6,2] [14] [] t205203 = true := by
  decide +kernel
def t205202 : CertTree := (.conflictDup 2 4 8 10)
theorem t205202_ok : checkTreeNode 12 85 15 [1,4,7,13,3,0,10,9,14,6,2] [] [] t205202 = true := by
  decide +kernel
def t205201 : CertTree := (.conflictDup 1 4 5 7)
theorem t205201_ok : checkTreeNode 12 85 15 [1,4,7,13,3,14,10,9,0,6,2] [] [] t205201 = true := by
  decide +kernel
def t205200 : CertTree := (.dual 48 [(2,p 0xb96940b49c99062873103186),(1,p 0x5cb4a04a4e4473143188),(2,p 0x2e5a504473143188),(3,p 0x2d291e318a),(1,p 0x318c)] [])
theorem t205200_ok : checkTreeNode 12 85 15 [1,4,7,13,3,0,10,9,0,6,2] [14] [] t205200 = true := by
  decide +kernel
def t205199 : CertTree := (.conflictDup 5 7 8 11)
theorem t205199_ok : checkTreeNode 12 85 15 [1,4,7,0,3,13,9,10,14,6,2] [] [] t205199 = true := by
  decide +kernel
def t205198 : CertTree := (.conflictDup 1 4 4 7)
theorem t205198_ok : checkTreeNode 12 85 15 [1,4,7,14,3,13,9,10,0,6,2] [] [] t205198 = true := by
  decide +kernel
def t205197 : CertTree := (.dual 48 [(2,p 0x172d2816938949878c41852082902),(1,p 0xb96940949c68a41842082102),(2,p 0x5cb4a068841842082102),(3,p 0xb4a42908),(1,p 0x2108)] [])
theorem t205197_ok : checkTreeNode 12 85 15 [1,4,7,0,3,13,9,10,0,6,2] [14] [] t205197 = true := by
  decide +kernel
def t205196 : CertTree := (.conflictDup 2 4 8 10)
theorem t205196_ok : checkTreeNode 12 85 15 [1,4,7,13,3,0,9,10,14,6,2] [] [] t205196 = true := by
  decide +kernel
def t205195 : CertTree := (.conflictDup 2 5 5 7)
theorem t205195_ok : checkTreeNode 12 85 15 [1,4,7,13,3,14,9,10,0,6,2] [] [] t205195 = true := by
  decide +kernel
def t205194 : CertTree := (.dual 48 [(2,p 0xb96940b49c99062873103186),(1,p 0x5cb4a04a4e4473143188),(2,p 0x2e5a504473143188),(3,p 0x2d291e318a),(1,p 0x318c)] [])
theorem t205194_ok : checkTreeNode 12 85 15 [1,4,7,13,3,0,9,10,0,6,2] [14] [] t205194 = true := by
  decide +kernel
def t205193 : CertTree := (.conflictDup 3 6 7 11)
theorem t205193_ok : checkTreeNode 12 85 15 [1,4,0,8,3,14,12,10,6,7,2] [] [] t205193 = true := by
  decide +kernel
def t205192 : CertTree := (.conflictDup 2 5 7 11)
theorem t205192_ok : checkTreeNode 12 85 15 [1,4,14,8,3,0,12,10,6,7,2] [] [] t205192 = true := by
  decide +kernel
def t205191 : CertTree := (.dual 48 [(2,p 0x4c8314398834518828c2),(1,p 0x44731431882c418820c2),(2,p 0x447314318824418820c2),(3,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t205191_ok : checkTreeNode 12 85 15 [1,4,0,8,3,0,12,10,6,7,2] [14] [] t205191 = true := by
  decide +kernel
def t205190 : CertTree := (.conflictDup 4 7 7 11)
theorem t205190_ok : checkTreeNode 12 85 15 [1,4,0,8,3,14,10,12,6,7,2] [] [] t205190 = true := by
  decide +kernel
def t205189 : CertTree := (.conflictDup 0 4 7 11)
theorem t205189_ok : checkTreeNode 12 85 15 [1,4,14,8,3,0,10,12,6,7,2] [] [] t205189 = true := by
  decide +kernel
def t205188 : CertTree := (.dual 48 [(2,p 0x4c8314398834518828c2),(1,p 0x44731431882c418820c2),(2,p 0x447314318824418820c2),(3,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t205188_ok : checkTreeNode 12 85 15 [1,4,0,8,3,0,10,12,6,7,2] [14] [] t205188 = true := by
  decide +kernel
def t205187 : CertTree := (.branch false t209270 [(2,t209271),(5,t209272)])
theorem t205187_ok : checkTreeNode 12 85 15 [1,4,0,9,3,0,11,7,6,8,2] [] [] t205187 = true := by
  dsimp only [t205187, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t209270_ok,t209271_ok,t209272_ok]
  decide +kernel
def t194431 : CertTree := (.conflictDup 6 8 8 10)
theorem t194431_ok : checkTreeNode 12 85 14 [1,4,7,0,3,0,10,9,13,6,2] [] [] t194431 = true := by
  decide +kernel
def t194430 : CertTree := (.branch false t205203 [(3,t205204),(8,t205205)])
theorem t194430_ok : checkTreeNode 12 85 14 [1,4,7,0,3,13,10,9,0,6,2] [] [] t194430 = true := by
  dsimp only [t194430, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t205203_ok,t205204_ok,t205205_ok]
  decide +kernel
def t194429 : CertTree := (.branch false t205200 [(5,t205201),(8,t205202)])
theorem t194429_ok : checkTreeNode 12 85 14 [1,4,7,13,3,0,10,9,0,6,2] [] [] t194429 = true := by
  dsimp only [t194429, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t205200_ok,t205201_ok,t205202_ok]
  decide +kernel
def t194428 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e4c831478c41852082902),(1,p 0x5cb4a04a4e44731468a41842082102),(2,p 0x2e5a5044731468841842082102),(3,p 0x5a523c63142908),(1,p 0x63182108)] [])
theorem t194428_ok : checkTreeNode 12 85 14 [1,4,7,0,3,0,10,9,0,6,2] [13] [] t194428 = true := by
  decide +kernel
def t194427 : CertTree := (.conflictDup 6 8 8 10)
theorem t194427_ok : checkTreeNode 12 85 14 [1,4,7,0,3,0,9,10,13,6,2] [] [] t194427 = true := by
  decide +kernel
def t194426 : CertTree := (.branch false t205197 [(3,t205198),(8,t205199)])
theorem t194426_ok : checkTreeNode 12 85 14 [1,4,7,0,3,13,9,10,0,6,2] [] [] t194426 = true := by
  dsimp only [t194426, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t205197_ok,t205198_ok,t205199_ok]
  decide +kernel
def t194425 : CertTree := (.branch false t205194 [(5,t205195),(8,t205196)])
theorem t194425_ok : checkTreeNode 12 85 14 [1,4,7,13,3,0,9,10,0,6,2] [] [] t194425 = true := by
  dsimp only [t194425, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t205194_ok,t205195_ok,t205196_ok]
  decide +kernel
def t194424 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e4c831478c41852082902),(1,p 0x5cb4a04a4e44731468a41842082102),(2,p 0x2e5a5044731468841842082102),(3,p 0x5a523c63142908),(1,p 0x63182108)] [])
theorem t194424_ok : checkTreeNode 12 85 14 [1,4,7,0,3,0,9,10,0,6,2] [13] [] t194424 = true := by
  decide +kernel
def t194423 : CertTree := (.branch false t205191 [(2,t205192),(5,t205193)])
theorem t194423_ok : checkTreeNode 12 85 14 [1,4,0,8,3,0,12,10,6,7,2] [] [] t194423 = true := by
  dsimp only [t194423, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t205191_ok,t205192_ok,t205193_ok]
  decide +kernel
def t194422 : CertTree := (.branch false t205188 [(2,t205189),(5,t205190)])
theorem t194422_ok : checkTreeNode 12 85 14 [1,4,0,8,3,0,10,12,6,7,2] [] [] t194422 = true := by
  dsimp only [t194422, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t205188_ok,t205189_ok,t205190_ok]
  decide +kernel
def t194421 : CertTree := (.advance 8 10 t205187)
theorem t194421_ok : checkTreeNode 12 85 14 [1,4,0,9,3,0,11,7,6,8,2] [] [] t194421 = true := by
  dsimp only [t194421, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t205187_ok]
  decide +kernel
def t194420 : CertTree := (.conflictDup 4 6 8 11)
theorem t194420_ok : checkTreeNode 12 85 14 [1,4,0,9,3,13,7,11,6,8,2] [] [] t194420 = true := by
  decide +kernel
def t194419 : CertTree := (.conflictDup 0 4 7 11)
theorem t194419_ok : checkTreeNode 12 85 14 [1,4,13,9,3,0,7,11,6,8,2] [] [] t194419 = true := by
  decide +kernel
def t194418 : CertTree := (.dual 48 [(2,p 0x4c8314398834518828c2),(1,p 0x44731431882c418820c2),(2,p 0x447314318824418820c2),(3,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t194418_ok : checkTreeNode 12 85 14 [1,4,0,9,3,0,7,11,6,8,2] [13] [] t194418 = true := by
  decide +kernel
def t172846 : CertTree := (.branch false t194428 [(3,t194429),(5,t194430),(8,t194431)])
theorem t172846_ok : checkTreeNode 12 85 13 [1,4,7,0,3,0,10,9,0,6,2] [] [] t172846 = true := by
  dsimp only [t172846, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t194428_ok,t194429_ok,t194430_ok,t194431_ok]
  decide +kernel
def t172845 : CertTree := (.branch false t194424 [(3,t194425),(5,t194426),(8,t194427)])
theorem t172845_ok : checkTreeNode 12 85 13 [1,4,7,0,3,0,9,10,0,6,2] [] [] t172845 = true := by
  dsimp only [t172845, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t194424_ok,t194425_ok,t194426_ok,t194427_ok]
  decide +kernel
def t172844 : CertTree := (.conflictDup 4 6 8 11)
theorem t172844_ok : checkTreeNode 12 85 13 [1,4,0,11,3,12,8,10,6,7,2] [] [] t172844 = true := by
  decide +kernel
def t172843 : CertTree := (.conflictDup 2 4 7 10)
theorem t172843_ok : checkTreeNode 12 85 13 [1,4,12,11,3,0,8,10,6,7,2] [] [] t172843 = true := by
  decide +kernel
def t172842 : CertTree := (.dual 48 [(2,p 0x4c8314398834518828c2),(1,p 0x44731431882c418820c2),(2,p 0x447314318824418820c2),(3,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t172842_ok : checkTreeNode 12 85 13 [1,4,0,11,3,0,8,10,6,7,2] [12] [] t172842 = true := by
  decide +kernel
def t172841 : CertTree := (.conflictDup 4 7 7 10)
theorem t172841_ok : checkTreeNode 12 85 13 [1,4,0,0,3,8,12,10,6,7,2] [] [] t172841 = true := by
  decide +kernel
def t172840 : CertTree := (.conflictDup 3 5 8 11)
theorem t172840_ok : checkTreeNode 12 85 13 [1,4,0,12,3,8,0,10,6,7,2] [] [] t172840 = true := by
  decide +kernel
def t172839 : CertTree := (.conflictDup 1 3 7 9)
theorem t172839_ok : checkTreeNode 12 85 13 [1,4,12,0,3,8,0,10,6,7,2] [] [] t172839 = true := by
  decide +kernel
def t172838 : CertTree := (.dual 48 [(2,p 0x1724e610728f34518828c2),(1,p 0x1320e60e728d2c418820c2),(2,p 0x1120e60e728d24418820c2),(3,p 0x88e730b1c318818c2),(1,p 0x739c2108)] [])
theorem t172838_ok : checkTreeNode 12 85 13 [1,4,0,0,3,8,0,10,6,7,2] [12] [] t172838 = true := by
  decide +kernel
def t172837 : CertTree := (.conflictDup 5 7 7 9)
theorem t172837_ok : checkTreeNode 12 85 13 [1,4,0,0,3,8,10,12,6,7,2] [] [] t172837 = true := by
  decide +kernel
def t172836 : CertTree := (.conflictDup 3 5 8 11)
theorem t172836_ok : checkTreeNode 12 85 13 [1,4,0,12,3,8,10,0,6,7,2] [] [] t172836 = true := by
  decide +kernel
def t172835 : CertTree := (.dual 2 [(1,p 0x84202908)] [])
theorem t172835_ok : checkTreeNode 12 85 13 [1,4,12,0,3,8,10,0,6,7,2] [] [] t172835 = true := by
  decide +kernel
def t172834 : CertTree := (.dual 48 [(2,p 0x2e5a0e250610828f34518828c2),(1,p 0x17250710830d2c418820c2),(2,p 0x17210710830d24418820c2),(3,p 0x890838b1c318818c2),(1,p 0x84202108)] [])
theorem t172834_ok : checkTreeNode 12 85 13 [1,4,0,0,3,8,10,0,6,7,2] [12] [] t172834 = true := by
  decide +kernel
def t172833 : CertTree := (.advance 8 10 t194423)
theorem t172833_ok : checkTreeNode 12 85 13 [1,4,0,8,3,0,12,10,6,7,2] [] [] t172833 = true := by
  dsimp only [t172833, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t194423_ok]
  decide +kernel
def t172832 : CertTree := (.conflictDup 4 6 8 11)
theorem t172832_ok : checkTreeNode 12 85 13 [1,4,0,8,3,12,0,10,6,7,2] [] [] t172832 = true := by
  decide +kernel
def t172831 : CertTree := (.conflictDup 0 4 7 11)
theorem t172831_ok : checkTreeNode 12 85 13 [1,4,12,8,3,0,0,10,6,7,2] [] [] t172831 = true := by
  decide +kernel
def t172830 : CertTree := (.dual 48 [(2,p 0x174c8314398834518828c2),(1,p 0x1344731431882c418820c2),(2,p 0x11447314318824418820c2),(3,p 0x89e318a1c318818c2),(1,p 0x1e318c)] [])
theorem t172830_ok : checkTreeNode 12 85 13 [1,4,0,8,3,0,0,10,6,7,2] [12] [] t172830 = true := by
  decide +kernel
def t172829 : CertTree := (.advance 8 10 t194422)
theorem t172829_ok : checkTreeNode 12 85 13 [1,4,0,8,3,0,10,12,6,7,2] [] [] t172829 = true := by
  dsimp only [t172829, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t194422_ok]
  decide +kernel
def t172828 : CertTree := (.conflictDup 4 6 8 11)
theorem t172828_ok : checkTreeNode 12 85 13 [1,4,0,8,3,12,10,0,6,7,2] [] [] t172828 = true := by
  decide +kernel
def t172827 : CertTree := (.dual 5 [(1,p 0x2e420e3c73143188)] [])
theorem t172827_ok : checkTreeNode 12 85 13 [1,4,12,8,3,0,10,0,6,7,2] [] [] t172827 = true := by
  decide +kernel
def t172826 : CertTree := (.dual 48 [(2,p 0x2e5a0e4c8314398834518828c2),(1,p 0x2e4a0e44731431882c418820c2),(2,p 0x2e420e447314318824418820c2),(3,p 0x1121071e318a1c318818c2),(1,p 0x8420318c)] [])
theorem t172826_ok : checkTreeNode 12 85 13 [1,4,0,8,3,0,10,0,6,7,2] [12] [] t172826 = true := by
  decide +kernel
def t172825 : CertTree := (.advance 7 9 t194421)
theorem t172825_ok : checkTreeNode 12 85 13 [1,4,0,9,3,0,11,7,6,8,2] [] [] t172825 = true := by
  dsimp only [t172825, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t194421_ok]
  decide +kernel
def t172824 : CertTree := (.branch false t194418 [(2,t194419),(5,t194420)])
theorem t172824_ok : checkTreeNode 12 85 13 [1,4,0,9,3,0,7,11,6,8,2] [] [] t172824 = true := by
  dsimp only [t172824, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t194418_ok,t194419_ok,t194420_ok]
  decide +kernel
def t138591 : CertTree := (.advance 0 3 t172846)
theorem t138591_ok : checkTreeNode 12 85 12 [1,4,7,0,3,0,10,9,0,6,2] [] [] t138591 = true := by
  dsimp only [t138591, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t172846_ok]
  decide +kernel
def t138590 : CertTree := (.advance 0 3 t172845)
theorem t138590_ok : checkTreeNode 12 85 12 [1,4,7,0,3,0,9,10,0,6,2] [] [] t138590 = true := by
  dsimp only [t138590, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t172845_ok]
  decide +kernel
def t138589 : CertTree := (.conflictDup 5 7 7 10)
theorem t138589_ok : checkTreeNode 12 85 12 [1,4,0,0,3,11,10,8,6,7,2] [] [] t138589 = true := by
  decide +kernel
def t138588 : CertTree := (.conflictDup 3 5 7 9)
theorem t138588_ok : checkTreeNode 12 85 12 [1,4,0,11,3,0,10,8,6,7,2] [] [] t138588 = true := by
  decide +kernel
def t138587 : CertTree := (.conflictDup 1 3 8 11)
theorem t138587_ok : checkTreeNode 12 85 12 [1,4,11,0,3,0,10,8,6,7,2] [] [] t138587 = true := by
  decide +kernel
def t138586 : CertTree := (.dual 48 [(2,p 0x990628f34518828c2),(1,p 0x88e628d2c418820c2),(2,p 0x88e628d24418820c2),(3,p 0x78c628b1c318818c2),(1,p 0x63182108)] [])
theorem t138586_ok : checkTreeNode 12 85 12 [1,4,0,0,3,0,10,8,6,7,2] [11] [] t138586 = true := by
  decide +kernel
def t138585 : CertTree := (.dual 4 [(1,p 0xb1c318818c2),(1,p 0x1618c6)] [])
theorem t138585_ok : checkTreeNode 12 85 12 [1,4,0,0,3,11,8,10,6,7,2] [] [] t138585 = true := by
  decide +kernel
def t138584 : CertTree := (.branch false t172842 [(2,t172843),(5,t172844)])
theorem t138584_ok : checkTreeNode 12 85 12 [1,4,0,11,3,0,8,10,6,7,2] [] [] t138584 = true := by
  dsimp only [t138584, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t172842_ok,t172843_ok,t172844_ok]
  decide +kernel
def t138583 : CertTree := (.conflictDup 1 3 8 11)
theorem t138583_ok : checkTreeNode 12 85 12 [1,4,11,0,3,0,8,10,6,7,2] [] [] t138583 = true := by
  decide +kernel
def t138582 : CertTree := (.dual 48 [(2,p 0x990628f34518828c2),(1,p 0x88e628d2c418820c2),(2,p 0x88e628d24418820c2),(3,p 0x78c628b1c318818c2),(1,p 0x63182108)] [])
theorem t138582_ok : checkTreeNode 12 85 12 [1,4,0,0,3,0,8,10,6,7,2] [11] [] t138582 = true := by
  decide +kernel
def t138581 : CertTree := (.branch false t172838 [(2,t172839),(3,t172840),(6,t172841)])
theorem t138581_ok : checkTreeNode 12 85 12 [1,4,0,0,3,8,0,10,6,7,2] [] [] t138581 = true := by
  dsimp only [t138581, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t172838_ok,t172839_ok,t172840_ok,t172841_ok]
  decide +kernel
def t138580 : CertTree := (.branch false t172834 [(2,t172835),(3,t172836),(7,t172837)])
theorem t138580_ok : checkTreeNode 12 85 12 [1,4,0,0,3,8,10,0,6,7,2] [] [] t138580 = true := by
  dsimp only [t138580, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t172834_ok,t172835_ok,t172836_ok,t172837_ok]
  decide +kernel
def t138579 : CertTree := (.branch false t172830 [(2,t172831),(5,t172832),(6,t172833)])
theorem t138579_ok : checkTreeNode 12 85 12 [1,4,0,8,3,0,0,10,6,7,2] [] [] t138579 = true := by
  dsimp only [t138579, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t172830_ok,t172831_ok,t172832_ok,t172833_ok]
  decide +kernel
def t138578 : CertTree := (.branch false t172826 [(2,t172827),(5,t172828),(7,t172829)])
theorem t138578_ok : checkTreeNode 12 85 12 [1,4,0,8,3,0,10,0,6,7,2] [] [] t138578 = true := by
  dsimp only [t138578, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t172826_ok,t172827_ok,t172828_ok,t172829_ok]
  decide +kernel
def t138577 : CertTree := (.conflictDup 4 7 7 11)
theorem t138577_ok : checkTreeNode 12 85 12 [1,4,0,0,3,9,11,7,6,8,2] [] [] t138577 = true := by
  decide +kernel
def t138576 : CertTree := (.conflictDup 3 5 8 10)
theorem t138576_ok : checkTreeNode 12 85 12 [1,4,0,11,3,9,0,7,6,8,2] [] [] t138576 = true := by
  decide +kernel
def t138575 : CertTree := (.conflictDup 0 3 8 11)
theorem t138575_ok : checkTreeNode 12 85 12 [1,4,11,0,3,9,0,7,6,8,2] [] [] t138575 = true := by
  decide +kernel
def t138574 : CertTree := (.dual 48 [(2,p 0x1724e610728f34518828c2),(1,p 0x1320e60e728d2c418820c2),(2,p 0x1120e60e728d24418820c2),(3,p 0x88e730b1c318818c2),(1,p 0x739c2108)] [])
theorem t138574_ok : checkTreeNode 12 85 12 [1,4,0,0,3,9,0,7,6,8,2] [11] [] t138574 = true := by
  decide +kernel
def t138573 : CertTree := (.advance 3 5 t172825)
theorem t138573_ok : checkTreeNode 12 85 12 [1,4,0,9,3,0,11,7,6,8,2] [] [] t138573 = true := by
  dsimp only [t138573, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t172825_ok]
  decide +kernel
def t138572 : CertTree := (.conflictDup 4 6 8 10)
theorem t138572_ok : checkTreeNode 12 85 12 [1,4,0,9,3,11,0,7,6,8,2] [] [] t138572 = true := by
  decide +kernel
def t138571 : CertTree := (.conflictDup 0 3 8 11)
theorem t138571_ok : checkTreeNode 12 85 12 [1,4,11,9,3,0,0,7,6,8,2] [] [] t138571 = true := by
  decide +kernel
def t138570 : CertTree := (.dual 48 [(2,p 0x174c8314398834518828c2),(1,p 0x1344731431882c418820c2),(2,p 0x11447314318824418820c2),(3,p 0x89e318a1c318818c2),(1,p 0x1e318c)] [])
theorem t138570_ok : checkTreeNode 12 85 12 [1,4,0,9,3,0,0,7,6,8,2] [11] [] t138570 = true := by
  decide +kernel
def t138569 : CertTree := (.advance 3 5 t172824)
theorem t138569_ok : checkTreeNode 12 85 12 [1,4,0,9,3,0,7,11,6,8,2] [] [] t138569 = true := by
  dsimp only [t138569, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t172824_ok]
  decide +kernel
def t138568 : CertTree := (.conflictDup 4 6 8 10)
theorem t138568_ok : checkTreeNode 12 85 12 [1,4,0,9,3,11,7,0,6,8,2] [] [] t138568 = true := by
  decide +kernel
def t138567 : CertTree := (.conflictDup 0 3 8 11)
theorem t138567_ok : checkTreeNode 12 85 12 [1,4,11,9,3,0,7,0,6,8,2] [] [] t138567 = true := by
  decide +kernel
def t138566 : CertTree := (.dual 48 [(2,p 0x2e5a0e4c8314398834518828c2),(1,p 0x2e4a0e44731431882c418820c2),(2,p 0x2e420e447314318824418820c2),(3,p 0x1121071e318a1c318818c2),(1,p 0x8420318c)] [])
theorem t138566_ok : checkTreeNode 12 85 12 [1,4,0,9,3,0,7,0,6,8,2] [11] [] t138566 = true := by
  decide +kernel
def t99916 : CertTree := (.dual 2 [(1,p 0xf3463142908),(1,p 0x39ce)] [])
theorem t99916_ok : checkTreeNode 12 85 11 [1,4,7,0,3,0,0,9,10,6,2] [] [] t99916 = true := by
  decide +kernel
def t99915 : CertTree := (.advance 1 3 t138591)
theorem t99915_ok : checkTreeNode 12 85 11 [1,4,7,0,3,0,10,9,0,6,2] [] [] t99915 = true := by
  dsimp only [t99915, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t138591_ok]
  decide +kernel
def t99914 : CertTree := (.dual 1 [(1,p 0x12948739c2108)] [])
theorem t99914_ok : checkTreeNode 12 85 11 [1,4,7,0,3,10,0,9,0,6,2] [] [] t99914 = true := by
  decide +kernel
def t99913 : CertTree := (.dual 48 [(2,p 0x172d282e99062873103186),(1,p 0xb9694134473143188),(2,p 0xb9694114473143188),(3,p 0xb4a489e318a),(1,p 0x1e318c)] [])
theorem t99913_ok : checkTreeNode 12 85 11 [1,4,7,10,3,0,0,9,0,6,2] [] [] t99913 = true := by
  decide +kernel
def t99912 : CertTree := (.dual 48 [(2,p 0xb9694174c831478c41852082902),(1,p 0xb96941344731468a41842082102),(2,p 0xb96941144731468841842082102),(3,p 0x1694913c63142908),(1,p 0x3c63182108)] [])
theorem t99912_ok : checkTreeNode 12 85 11 [1,4,7,0,3,0,0,9,0,6,2] [10] [] t99912 = true := by
  decide +kernel
def t99911 : CertTree := (.dual 2 [(1,p 0x42103463142908),(1,p 0x4210)] [])
theorem t99911_ok : checkTreeNode 12 85 11 [1,4,7,0,3,0,9,0,10,6,2] [] [] t99911 = true := by
  decide +kernel
def t99910 : CertTree := (.advance 1 3 t138590)
theorem t99910_ok : checkTreeNode 12 85 11 [1,4,7,0,3,0,9,10,0,6,2] [] [] t99910 = true := by
  dsimp only [t99910, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t138590_ok]
  decide +kernel
def t99909 : CertTree := (.dual 1 [(1,p 0x4c84202108)] [])
theorem t99909_ok : checkTreeNode 12 85 11 [1,4,7,0,3,10,9,0,0,6,2] [] [] t99909 = true := by
  decide +kernel
def t99908 : CertTree := (.dual 48 [(2,p 0x175cb41c99062873103186),(1,p 0xbae4a0e4473143188),(2,p 0xbae420e4473143188),(3,p 0x5d121071e318a),(1,p 0x8420318c)] [])
theorem t99908_ok : checkTreeNode 12 85 11 [1,4,7,10,3,0,9,0,0,6,2] [] [] t99908 = true := by
  decide +kernel
def t99907 : CertTree := (.dual 48 [(2,p 0xbae5a0e4c831478c41852082902),(1,p 0xbae4a0e44731468a41842082102),(2,p 0xbae420e44731468841842082102),(3,p 0xba2420e3c63142908),(1,p 0x1084063182108)] [])
theorem t99907_ok : checkTreeNode 12 85 11 [1,4,7,0,3,0,9,0,0,6,2] [10] [] t99907 = true := by
  decide +kernel
def t99906 : CertTree := (.branch false t138586 [(2,t138587),(3,t138588),(5,t138589)])
theorem t99906_ok : checkTreeNode 12 85 11 [1,4,0,0,3,0,10,8,6,7,2] [] [] t99906 = true := by
  dsimp only [t99906, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t138586_ok,t138587_ok,t138588_ok,t138589_ok]
  decide +kernel
def t99905 : CertTree := (.conflictDup 4 6 8 10)
theorem t99905_ok : checkTreeNode 12 85 11 [1,4,0,0,3,10,0,8,6,7,2] [] [] t99905 = true := by
  decide +kernel
def t99904 : CertTree := (.conflictDup 3 5 8 10)
theorem t99904_ok : checkTreeNode 12 85 11 [1,4,0,10,3,0,0,8,6,7,2] [] [] t99904 = true := by
  decide +kernel
def t99903 : CertTree := (.conflictDup 0 3 8 11)
theorem t99903_ok : checkTreeNode 12 85 11 [1,4,10,0,3,0,0,8,6,7,2] [] [] t99903 = true := by
  decide +kernel
def t99902 : CertTree := (.dual 48 [(2,p 0x2e990628f34518828c2),(1,p 0x2688e628d2c418820c2),(2,p 0x2288e628d24418820c2),(3,p 0x2278c628b1c318818c2),(1,p 0x3c63182108)] [])
theorem t99902_ok : checkTreeNode 12 85 11 [1,4,0,0,3,0,0,8,6,7,2] [10] [] t99902 = true := by
  decide +kernel
def t99901 : CertTree := (.branch false t138582 [(2,t138583),(3,t138584),(5,t138585)])
theorem t99901_ok : checkTreeNode 12 85 11 [1,4,0,0,3,0,8,10,6,7,2] [] [] t99901 = true := by
  dsimp only [t99901, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t138582_ok,t138583_ok,t138584_ok,t138585_ok]
  decide +kernel
def t99900 : CertTree := (.conflictDup 4 6 8 10)
theorem t99900_ok : checkTreeNode 12 85 11 [1,4,0,0,3,10,8,0,6,7,2] [] [] t99900 = true := by
  decide +kernel
def t99899 : CertTree := (.conflictDup 3 5 8 10)
theorem t99899_ok : checkTreeNode 12 85 11 [1,4,0,10,3,0,8,0,6,7,2] [] [] t99899 = true := by
  decide +kernel
def t99898 : CertTree := (.conflictDup 0 3 8 11)
theorem t99898_ok : checkTreeNode 12 85 11 [1,4,10,0,3,0,8,0,6,7,2] [] [] t99898 = true := by
  decide +kernel
def t99897 : CertTree := (.dual 48 [(2,p 0x5cb41c990628f34518828c2),(1,p 0x5c941c88e628d2c418820c2),(2,p 0x5c841c88e628d24418820c2),(3,p 0x44841c78c628b1c318818c2),(1,p 0x1084063182108)] [])
theorem t99897_ok : checkTreeNode 12 85 11 [1,4,0,0,3,0,8,0,6,7,2] [10] [] t99897 = true := by
  decide +kernel
def t99896 : CertTree := (.advance 4 6 t138581)
theorem t99896_ok : checkTreeNode 12 85 11 [1,4,0,0,3,8,0,10,6,7,2] [] [] t99896 = true := by
  dsimp only [t99896, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t138581_ok]
  decide +kernel
def t99895 : CertTree := (.advance 4 6 t138580)
theorem t99895_ok : checkTreeNode 12 85 11 [1,4,0,0,3,8,10,0,6,7,2] [] [] t99895 = true := by
  dsimp only [t99895, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t138580_ok]
  decide +kernel
def t99894 : CertTree := (.conflictDup 3 5 8 10)
theorem t99894_ok : checkTreeNode 12 85 11 [1,4,0,10,3,8,0,0,6,7,2] [] [] t99894 = true := by
  decide +kernel
def t99893 : CertTree := (.conflictDup 0 3 8 11)
theorem t99893_ok : checkTreeNode 12 85 11 [1,4,10,0,3,8,0,0,6,7,2] [] [] t99893 = true := by
  decide +kernel
def t99892 : CertTree := (.dual 48 [(2,p 0x5d724e610728f34518828c2),(1,p 0x5d320e60e728d2c418820c2),(2,p 0x5d120e60e728d24418820c2),(3,p 0x2288e730b1c318818c2),(1,p 0x44739c2108)] [])
theorem t99892_ok : checkTreeNode 12 85 11 [1,4,0,0,3,8,0,0,6,7,2] [10] [] t99892 = true := by
  decide +kernel
def t99891 : CertTree := (.advance 3 5 t138579)
theorem t99891_ok : checkTreeNode 12 85 11 [1,4,0,8,3,0,0,10,6,7,2] [] [] t99891 = true := by
  dsimp only [t99891, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t138579_ok]
  decide +kernel
def t99890 : CertTree := (.advance 3 5 t138578)
theorem t99890_ok : checkTreeNode 12 85 11 [1,4,0,8,3,0,10,0,6,7,2] [] [] t99890 = true := by
  dsimp only [t99890, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t138578_ok]
  decide +kernel
def t99889 : CertTree := (.conflictDup 4 6 8 10)
theorem t99889_ok : checkTreeNode 12 85 11 [1,4,0,8,3,10,0,0,6,7,2] [] [] t99889 = true := by
  decide +kernel
def t99888 : CertTree := (.conflictDup 0 3 8 11)
theorem t99888_ok : checkTreeNode 12 85 11 [1,4,10,8,3,0,0,0,6,7,2] [] [] t99888 = true := by
  decide +kernel
def t99887 : CertTree := (.dual 48 [(2,p 0x5d74c8314398834518828c2),(1,p 0x5d344731431882c418820c2),(2,p 0x5d1447314318824418820c2),(3,p 0x2289e318a1c318818c2),(1,p 0x89e318c)] [])
theorem t99887_ok : checkTreeNode 12 85 11 [1,4,0,8,3,0,0,0,6,7,2] [10] [] t99887 = true := by
  decide +kernel
def t99886 : CertTree := (.branch false t138574 [(2,t138575),(3,t138576),(6,t138577)])
theorem t99886_ok : checkTreeNode 12 85 11 [1,4,0,0,3,9,0,7,6,8,2] [] [] t99886 = true := by
  dsimp only [t99886, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t138574_ok,t138575_ok,t138576_ok,t138577_ok]
  decide +kernel
def t99885 : CertTree := (.branch false t138570 [(2,t138571),(5,t138572),(6,t138573)])
theorem t99885_ok : checkTreeNode 12 85 11 [1,4,0,9,3,0,0,7,6,8,2] [] [] t99885 = true := by
  dsimp only [t99885, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t138570_ok,t138571_ok,t138572_ok,t138573_ok]
  decide +kernel
def t99884 : CertTree := (.conflictDup 3 5 9 11)
theorem t99884_ok : checkTreeNode 12 85 11 [1,4,0,9,3,8,0,7,6,10,2] [] [] t99884 = true := by
  decide +kernel
def t99883 : CertTree := (.dual 48 [(2,p 0xb96a48b5205a8e34518828c2),(1,p 0x5cb5245a902c418820c2),(2,p 0x5cb5245a9024418820c2),(3,p 0x2e5a921c318818c2),(1,p 0x5a94)] [])
theorem t99883_ok : checkTreeNode 12 85 11 [1,4,0,9,3,8,10,7,6,0,2] [] [] t99883 = true := by
  decide +kernel
def t99882 : CertTree := (.dual 48 [(2,p 0xb96a48b520b92730839439c8),(1,p 0x5cb5245a904c839839ca),(2,p 0x5cb5245a9044839839ca),(3,p 0x172d492239cc),(1,p 0xb52839ce)] [])
theorem t99882_ok : checkTreeNode 12 85 11 [1,4,10,9,3,8,0,7,6,0,2] [] [] t99882 = true := by
  decide +kernel
def t99881 : CertTree := (.dual 48 [(2,p 0xb96a48b520b92730839439c834518828c2),(1,p 0x5cb5245a904c839839ca2c418820c2),(2,p 0x5cb5245a9044839839ca24418820c2),(3,p 0x172d492239cc1c318818c2),(1,p 0xb52839ce)] [])
theorem t99881_ok : checkTreeNode 12 85 11 [1,4,0,9,3,8,0,7,6,0,2] [10] [] t99881 = true := by
  decide +kernel
def t99880 : CertTree := (.conflictDup 4 6 9 11)
theorem t99880_ok : checkTreeNode 12 85 11 [1,4,0,8,3,9,0,7,6,10,2] [] [] t99880 = true := by
  decide +kernel
def t99879 : CertTree := (.dual 9998 [(769,p 0xb96a48b520528e3c618830c2),(769,p 0x5a94),(3077,p 0x5294)] [])
theorem t99879_ok : checkTreeNode 12 85 11 [1,4,0,8,3,9,10,7,6,0,2] [] [] t99879 = true := by
  decide +kernel
def t99878 : CertTree := (.dual 48 [(2,p 0xb96a48b520b92730839439c8),(1,p 0x5cb5245a904c839839ca),(2,p 0x5cb5245a9044839839ca),(3,p 0x172d492239cc),(1,p 0xb52839ce)] [])
theorem t99878_ok : checkTreeNode 12 85 11 [1,4,10,8,3,9,0,7,6,0,2] [] [] t99878 = true := by
  decide +kernel
def t99877 : CertTree := (.dual 48 [(2,p 0xb96a48b520b92730839439c834518828c2),(1,p 0x5cb5245a904c839839ca2c418820c2),(2,p 0x5cb5245a9044839839ca24418820c2),(3,p 0x172d492239cc1c318818c2),(1,p 0xb52839ce)] [])
theorem t99877_ok : checkTreeNode 12 85 11 [1,4,0,8,3,9,0,7,6,0,2] [10] [] t99877 = true := by
  decide +kernel
def t99876 : CertTree := (.branch false t138566 [(2,t138567),(5,t138568),(7,t138569)])
theorem t99876_ok : checkTreeNode 12 85 11 [1,4,0,9,3,0,7,0,6,8,2] [] [] t99876 = true := by
  dsimp only [t99876, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t138566_ok,t138567_ok,t138568_ok,t138569_ok]
  decide +kernel
def t99875 : CertTree := (.conflictDup 3 5 9 11)
theorem t99875_ok : checkTreeNode 12 85 11 [1,4,0,9,3,8,7,0,6,10,2] [] [] t99875 = true := by
  decide +kernel
def t99874 : CertTree := (.dual 48 [(2,p 0xb96a48b5205a8e34518828c2),(1,p 0x5cb5245a902c418820c2),(2,p 0x5cb5245a9024418820c2),(3,p 0x2e5a921c318818c2),(1,p 0x5a94)] [])
theorem t99874_ok : checkTreeNode 12 85 11 [1,4,0,9,3,8,7,10,6,0,2] [] [] t99874 = true := by
  decide +kernel
def t99873 : CertTree := (.conflictDup 0 3 5 7)
theorem t99873_ok : checkTreeNode 12 85 11 [1,4,10,9,3,8,7,0,6,0,2] [] [] t99873 = true := by
  decide +kernel
def t99872 : CertTree := (.dual 48 [(2,p 0x5cb524b968389418420a34518828c2),(1,p 0x2e5a925c941c420c2c418820c2),(2,p 0x2e5a925c841c420c24418820c2),(3,p 0x172d4922420e1c318818c2),(1,p 0xb5284210)] [])
theorem t99872_ok : checkTreeNode 12 85 11 [1,4,0,9,3,8,7,0,6,0,2] [10] [] t99872 = true := by
  decide +kernel
def t99871 : CertTree := (.conflictDup 4 7 8 11)
theorem t99871_ok : checkTreeNode 12 85 11 [1,4,9,0,3,8,7,0,6,10,2] [] [] t99871 = true := by
  decide +kernel
def t99870 : CertTree := (.dual 9998 [(714,p 0x172d4916a40b51c78c41852082902),(2143,p 0xb5282108)] [])
theorem t99870_ok : checkTreeNode 12 85 11 [1,4,9,0,3,8,7,10,6,0,2] [] [] t99870 = true := by
  decide +kernel
def t99869 : CertTree := (.conflictDup 1 3 3 5)
theorem t99869_ok : checkTreeNode 12 85 11 [1,4,9,10,3,8,7,0,6,0,2] [] [] t99869 = true := by
  decide +kernel
def t99868 : CertTree := (.dual 48 [(2,p 0xb96a4972d0712830841478c41852082902),(1,p 0x5cb524b92838841868a41842082102),(2,p 0x5cb524b90838841868841842082102),(3,p 0x2e5a9244841c2908),(1,p 0x16a5084202108)] [])
theorem t99868_ok : checkTreeNode 12 85 11 [1,4,9,0,3,8,7,0,6,0,2] [10] [] t99868 = true := by
  decide +kernel
def t99867 : CertTree := (.conflictDup 4 6 9 11)
theorem t99867_ok : checkTreeNode 12 85 11 [1,4,0,8,3,9,7,0,6,10,2] [] [] t99867 = true := by
  decide +kernel
def t99866 : CertTree := (.conflictDup 5 7 7 9)
theorem t99866_ok : checkTreeNode 12 85 11 [1,4,0,8,3,9,7,10,6,0,2] [] [] t99866 = true := by
  decide +kernel
def t99865 : CertTree := (.dual 48 [(2,p 0x5cb524b968389418420a),(1,p 0x2e5a925c941c420c),(2,p 0x2e5a925c841c420c),(3,p 0x172d4922420e),(1,p 0xb5284210)] [])
theorem t99865_ok : checkTreeNode 12 85 11 [1,4,10,8,3,9,7,0,6,0,2] [] [] t99865 = true := by
  decide +kernel
def t99864 : CertTree := (.dual 48 [(2,p 0x5cb524b968389418420a34518828c2),(1,p 0x2e5a925c941c420c2c418820c2),(2,p 0x2e5a925c841c420c24418820c2),(3,p 0x172d4922420e1c318818c2),(1,p 0xb5284210)] [])
theorem t99864_ok : checkTreeNode 12 85 11 [1,4,0,8,3,9,7,0,6,0,2] [10] [] t99864 = true := by
  decide +kernel
def t99863 : CertTree := (.conflictDup 6 8 8 11)
theorem t99863_ok : checkTreeNode 12 85 11 [1,4,8,0,3,0,7,10,6,9,2] [] [] t99863 = true := by
  decide +kernel
def t99862 : CertTree := (.conflictDup 5 7 8 11)
theorem t99862_ok : checkTreeNode 12 85 11 [1,4,8,0,3,10,7,0,6,9,2] [] [] t99862 = true := by
  decide +kernel
def t99861 : CertTree := (.conflictDup 0 3 3 5)
theorem t99861_ok : checkTreeNode 12 85 11 [1,4,8,10,3,0,7,0,6,9,2] [] [] t99861 = true := by
  decide +kernel
def t99860 : CertTree := (.dual 48 [(2,p 0x2e5a0e4c831478c41852082902),(1,p 0x2e4a0e44731468a41842082102),(2,p 0x2e420e44731468841842082102),(3,p 0x22420e3c63142908),(1,p 0x1084063182108)] [])
theorem t99860_ok : checkTreeNode 12 85 11 [1,4,8,0,3,0,7,0,6,9,2] [10] [] t99860 = true := by
  decide +kernel
def t99859 : CertTree := (.conflictDup 1 3 9 11)
theorem t99859_ok : checkTreeNode 12 85 11 [1,4,8,0,3,0,7,9,6,10,2] [] [] t99859 = true := by
  decide +kernel
def t99858 : CertTree := (.conflictDup 0 3 4 6)
theorem t99858_ok : checkTreeNode 12 85 11 [1,4,8,0,3,10,7,9,6,0,2] [] [] t99858 = true := by
  decide +kernel
def t99857 : CertTree := (.conflictDup 1 4 6 9)
theorem t99857_ok : checkTreeNode 12 85 11 [1,4,8,10,3,0,7,9,6,0,2] [] [] t99857 = true := by
  decide +kernel
def t99856 : CertTree := (.dual 48 [(2,p 0xb96a48b5205a8e4c831478c41852082902),(1,p 0x5cb5245a9044731468a41842082102),(2,p 0x5cb5245a9044731468841842082102),(3,p 0x2e5a923c63142908),(1,p 0x16a5063182108)] [])
theorem t99856_ok : checkTreeNode 12 85 11 [1,4,8,0,3,0,7,9,6,0,2] [10] [] t99856 = true := by
  decide +kernel
def t62006 : CertTree := (.dual 1 [(1,p 0x113c63182108)] [])
theorem t62006_ok : checkTreeNode 12 85 10 [1,4,7,0,3,0,0,0,9,6,2] [] [] t62006 = true := by
  decide +kernel
def t62005 : CertTree := (.branch false t99912 [(3,t99913),(5,t99914),(6,t99915),(8,t99916)])
theorem t62005_ok : checkTreeNode 12 85 10 [1,4,7,0,3,0,0,9,0,6,2] [] [] t62005 = true := by
  dsimp only [t62005, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t99912_ok,t99913_ok,t99914_ok,t99915_ok,t99916_ok]
  decide +kernel
def t62004 : CertTree := (.branch false t99907 [(3,t99908),(5,t99909),(7,t99910),(8,t99911)])
theorem t62004_ok : checkTreeNode 12 85 10 [1,4,7,0,3,0,9,0,0,6,2] [] [] t62004 = true := by
  dsimp only [t62004, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t99907_ok,t99908_ok,t99909_ok,t99910_ok,t99911_ok]
  decide +kernel
def t62003 : CertTree := (.conflictDup 0 3 4 6)
theorem t62003_ok : checkTreeNode 12 85 10 [1,4,7,0,3,9,0,0,0,6,2] [] [] t62003 = true := by
  decide +kernel
def t62002 : CertTree := (.conflictDup 0 3 3 5)
theorem t62002_ok : checkTreeNode 12 85 10 [1,4,7,9,3,0,0,0,0,6,2] [] [] t62002 = true := by
  decide +kernel
def t62001 : CertTree := (.dual 48 [(2,p 0x175d74c831478c41852082902),(1,p 0x175d344731468a41842082102),(2,p 0x175d144731468841842082102),(3,p 0x174513c63142908),(1,p 0x113c63182108)] [])
theorem t62001_ok : checkTreeNode 12 85 10 [1,4,7,0,3,0,0,0,0,6,2] [9] [] t62001 = true := by
  decide +kernel
def t62000 : CertTree := (.branch false t99902 [(2,t99903),(3,t99904),(5,t99905),(6,t99906)])
theorem t62000_ok : checkTreeNode 12 85 10 [1,4,0,0,3,0,0,8,6,7,2] [] [] t62000 = true := by
  dsimp only [t62000, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t99902_ok,t99903_ok,t99904_ok,t99905_ok,t99906_ok]
  decide +kernel
def t61999 : CertTree := (.branch false t99897 [(2,t99898),(3,t99899),(5,t99900),(7,t99901)])
theorem t61999_ok : checkTreeNode 12 85 10 [1,4,0,0,3,0,8,0,6,7,2] [] [] t61999 = true := by
  dsimp only [t61999, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t99897_ok,t99898_ok,t99899_ok,t99900_ok,t99901_ok]
  decide +kernel
def t61998 : CertTree := (.branch false t99892 [(2,t99893),(3,t99894),(6,t99895),(7,t99896)])
theorem t61998_ok : checkTreeNode 12 85 10 [1,4,0,0,3,8,0,0,6,7,2] [] [] t61998 = true := by
  dsimp only [t61998, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t99892_ok,t99893_ok,t99894_ok,t99895_ok,t99896_ok]
  decide +kernel
def t61997 : CertTree := (.branch false t99887 [(2,t99888),(5,t99889),(6,t99890),(7,t99891)])
theorem t61997_ok : checkTreeNode 12 85 10 [1,4,0,8,3,0,0,0,6,7,2] [] [] t61997 = true := by
  dsimp only [t61997, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t99887_ok,t99888_ok,t99889_ok,t99890_ok,t99891_ok]
  decide +kernel
def t61996 : CertTree := (.conflictDup 6 8 8 11)
theorem t61996_ok : checkTreeNode 12 85 10 [1,4,0,0,3,0,9,7,6,8,2] [] [] t61996 = true := by
  decide +kernel
def t61995 : CertTree := (.advance 9 11 t99886)
theorem t61995_ok : checkTreeNode 12 85 10 [1,4,0,0,3,9,0,7,6,8,2] [] [] t61995 = true := by
  dsimp only [t61995, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t99886_ok]
  decide +kernel
def t61994 : CertTree := (.advance 9 11 t99885)
theorem t61994_ok : checkTreeNode 12 85 10 [1,4,0,9,3,0,0,7,6,8,2] [] [] t61994 = true := by
  dsimp only [t61994, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t99885_ok]
  decide +kernel
def t61993 : CertTree := (.conflictDup 0 3 8 10)
theorem t61993_ok : checkTreeNode 12 85 10 [1,4,9,0,3,0,0,7,6,8,2] [] [] t61993 = true := by
  decide +kernel
def t61992 : CertTree := (.dual 48 [(2,p 0x2e990628f34518828c2),(1,p 0x2688e628d2c418820c2),(2,p 0x2288e628d24418820c2),(3,p 0x2278c628b1c318818c2),(1,p 0x3c63182108)] [])
theorem t61992_ok : checkTreeNode 12 85 10 [1,4,0,0,3,0,0,7,6,8,2] [9] [] t61992 = true := by
  decide +kernel
def t61991 : CertTree := (.conflictDup 6 8 8 10)
theorem t61991_ok : checkTreeNode 12 85 10 [1,4,0,0,3,0,8,7,6,9,2] [] [] t61991 = true := by
  decide +kernel
def t61990 : CertTree := (.dual 10000 [(833,p 0x2e5a922d4816a38f2c518828c2),(834,p 0xb96a48b1c318818c2)] [])
theorem t61990_ok : checkTreeNode 12 85 10 [1,4,0,0,3,9,8,7,6,0,2] [] [] t61990 = true := by
  decide +kernel
def t61989 : CertTree := (.dual 9 [(1,p 0xb96a48b5205a8e4c831439882c518828c2),(1,p 0x5294)] [])
theorem t61989_ok : checkTreeNode 12 85 10 [1,4,0,9,3,0,8,7,6,0,2] [] [] t61989 = true := by
  decide +kernel
def t61988 : CertTree := (.conflictDup 1 3 7 9)
theorem t61988_ok : checkTreeNode 12 85 10 [1,4,9,0,3,0,8,7,6,0,2] [] [] t61988 = true := by
  decide +kernel
def t61987 : CertTree := (.dual 48 [(2,p 0x172d4916a40b51c990628f34518828c2),(1,p 0xb96a48b52088e628d2c418820c2),(2,p 0xb96a48b52088e628d24418820c2),(3,p 0x5cb52478c628b1c318818c2),(1,p 0x16a5063182108)] [])
theorem t61987_ok : checkTreeNode 12 85 10 [1,4,0,0,3,0,8,7,6,0,2] [9] [] t61987 = true := by
  decide +kernel
def t61986 : CertTree := (.conflictDup 4 6 9 11)
theorem t61986_ok : checkTreeNode 12 85 10 [1,4,0,0,3,8,0,7,6,9,2] [] [] t61986 = true := by
  decide +kernel
def t61985 : CertTree := (.dual 10000 [(833,p 0x2e5a922d4816a38f2c518828c2),(834,p 0xb96a48b1c318818c2)] [])
theorem t61985_ok : checkTreeNode 12 85 10 [1,4,0,0,3,8,9,7,6,0,2] [] [] t61985 = true := by
  decide +kernel
def t61984 : CertTree := (.branch false t99881 [(2,t99882),(6,t99883),(9,t99884)])
theorem t61984_ok : checkTreeNode 12 85 10 [1,4,0,9,3,8,0,7,6,0,2] [] [] t61984 = true := by
  dsimp only [t61984, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t99881_ok,t99882_ok,t99883_ok,t99884_ok]
  decide +kernel
def t61983 : CertTree := (.conflictDup 1 3 7 9)
theorem t61983_ok : checkTreeNode 12 85 10 [1,4,9,0,3,8,0,7,6,0,2] [] [] t61983 = true := by
  decide +kernel
def t61982 : CertTree := (.dual 48 [(2,p 0x172d4916a41724e610728f34518828c2),(1,p 0x172d4916a41320e60e728d2c418820c2),(2,p 0x172d4916a41120e60e728d24418820c2),(3,p 0x5cb52488e730b1c318818c2),(1,p 0x16a50739c2108)] [])
theorem t61982_ok : checkTreeNode 12 85 10 [1,4,0,0,3,8,0,7,6,0,2] [9] [] t61982 = true := by
  decide +kernel
def t61981 : CertTree := (.conflictDup 3 5 9 11)
theorem t61981_ok : checkTreeNode 12 85 10 [1,4,0,8,3,0,0,7,6,9,2] [] [] t61981 = true := by
  decide +kernel
def t61980 : CertTree := (.dual 9 [(1,p 0xb96a48b5205a8e4c831439882c518828c2),(1,p 0x5294)] [])
theorem t61980_ok : checkTreeNode 12 85 10 [1,4,0,8,3,0,9,7,6,0,2] [] [] t61980 = true := by
  decide +kernel
def t61979 : CertTree := (.branch false t99877 [(2,t99878),(6,t99879),(9,t99880)])
theorem t61979_ok : checkTreeNode 12 85 10 [1,4,0,8,3,9,0,7,6,0,2] [] [] t61979 = true := by
  dsimp only [t61979, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t99877_ok,t99878_ok,t99879_ok,t99880_ok]
  decide +kernel
def t61978 : CertTree := (.conflictDup 1 3 7 9)
theorem t61978_ok : checkTreeNode 12 85 10 [1,4,9,8,3,0,0,7,6,0,2] [] [] t61978 = true := by
  decide +kernel
def t61977 : CertTree := (.dual 48 [(2,p 0x172d4916a4174c8314398834518828c2),(1,p 0x172d4916a41344731431882c418820c2),(2,p 0x172d4916a411447314318824418820c2),(3,p 0x5cb52489e318a1c318818c2),(1,p 0x2d4a1e318c)] [])
theorem t61977_ok : checkTreeNode 12 85 10 [1,4,0,8,3,0,0,7,6,0,2] [9] [] t61977 = true := by
  decide +kernel
def t61976 : CertTree := (.conflictDup 6 8 8 11)
theorem t61976_ok : checkTreeNode 12 85 10 [1,4,0,0,3,0,7,9,6,8,2] [] [] t61976 = true := by
  decide +kernel
def t61975 : CertTree := (.conflictDup 5 7 8 11)
theorem t61975_ok : checkTreeNode 12 85 10 [1,4,0,0,3,9,7,0,6,8,2] [] [] t61975 = true := by
  decide +kernel
def t61974 : CertTree := (.advance 9 11 t99876)
theorem t61974_ok : checkTreeNode 12 85 10 [1,4,0,9,3,0,7,0,6,8,2] [] [] t61974 = true := by
  dsimp only [t61974, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t99876_ok]
  decide +kernel
def t61973 : CertTree := (.conflictDup 0 3 8 10)
theorem t61973_ok : checkTreeNode 12 85 10 [1,4,9,0,3,0,7,0,6,8,2] [] [] t61973 = true := by
  decide +kernel
def t61972 : CertTree := (.dual 48 [(2,p 0x5cb41c990628f34518828c2),(1,p 0x5c941c88e628d2c418820c2),(2,p 0x5c841c88e628d24418820c2),(3,p 0x44841c78c628b1c318818c2),(1,p 0x1084063182108)] [])
theorem t61972_ok : checkTreeNode 12 85 10 [1,4,0,0,3,0,7,0,6,8,2] [9] [] t61972 = true := by
  decide +kernel
def t61971 : CertTree := (.conflictDup 6 8 8 10)
theorem t61971_ok : checkTreeNode 12 85 10 [1,4,0,0,3,0,7,8,6,9,2] [] [] t61971 = true := by
  decide +kernel
def t61970 : CertTree := (.dual 10006 [(556,p 0x5cb5245a902d4716a31134618830c2),(1111,p 0xb96a48b1c318818c2)] [])
theorem t61970_ok : checkTreeNode 12 85 10 [1,4,0,0,3,9,7,8,6,0,2] [] [] t61970 = true := by
  decide +kernel
def t61969 : CertTree := (.dual 9 [(1,p 0xb96a48b5205a8e4c831439882c518828c2),(1,p 0x5294)] [])
theorem t61969_ok : checkTreeNode 12 85 10 [1,4,0,9,3,0,7,8,6,0,2] [] [] t61969 = true := by
  decide +kernel
def t61968 : CertTree := (.conflictDup 0 3 7 9)
theorem t61968_ok : checkTreeNode 12 85 10 [1,4,9,0,3,0,7,8,6,0,2] [] [] t61968 = true := by
  decide +kernel
def t61967 : CertTree := (.dual 48 [(2,p 0x172d4916a40b51c990628f34518828c2),(1,p 0xb96a48b52088e628d2c418820c2),(2,p 0xb96a48b52088e628d24418820c2),(3,p 0x5cb52478c628b1c318818c2),(1,p 0x16a5063182108)] [])
theorem t61967_ok : checkTreeNode 12 85 10 [1,4,0,0,3,0,7,8,6,0,2] [9] [] t61967 = true := by
  decide +kernel
def t61966 : CertTree := (.conflictDup 4 6 9 11)
theorem t61966_ok : checkTreeNode 12 85 10 [1,4,0,0,3,8,7,0,6,9,2] [] [] t61966 = true := by
  decide +kernel
def t61965 : CertTree := (.conflictDup 5 7 7 9)
theorem t61965_ok : checkTreeNode 12 85 10 [1,4,0,0,3,8,7,9,6,0,2] [] [] t61965 = true := by
  decide +kernel
def t61964 : CertTree := (.branch false t99872 [(2,t99873),(7,t99874),(9,t99875)])
theorem t61964_ok : checkTreeNode 12 85 10 [1,4,0,9,3,8,7,0,6,0,2] [] [] t61964 = true := by
  dsimp only [t61964, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t99872_ok,t99873_ok,t99874_ok,t99875_ok]
  decide +kernel
def t61963 : CertTree := (.branch false t99868 [(3,t99869),(7,t99870),(9,t99871)])
theorem t61963_ok : checkTreeNode 12 85 10 [1,4,9,0,3,8,7,0,6,0,2] [] [] t61963 = true := by
  dsimp only [t61963, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t99868_ok,t99869_ok,t99870_ok,t99871_ok]
  decide +kernel
def t61962 : CertTree := (.dual 48 [(2,p 0x172d492e5a0e250610828f34518828c2),(1,p 0xb96a497250710830d2c418820c2),(2,p 0xb96a497210710830d24418820c2),(3,p 0x5cb524890838b1c318818c2),(1,p 0x16a5084202108)] [])
theorem t61962_ok : checkTreeNode 12 85 10 [1,4,0,0,3,8,7,0,6,0,2] [9] [] t61962 = true := by
  decide +kernel
def t61961 : CertTree := (.conflictDup 3 5 9 11)
theorem t61961_ok : checkTreeNode 12 85 10 [1,4,0,8,3,0,7,0,6,9,2] [] [] t61961 = true := by
  decide +kernel
def t61960 : CertTree := (.dual 9 [(1,p 0xb96a48b5205a8e4c831439882c518828c2),(1,p 0x5294)] [])
theorem t61960_ok : checkTreeNode 12 85 10 [1,4,0,8,3,0,7,9,6,0,2] [] [] t61960 = true := by
  decide +kernel
def t61959 : CertTree := (.branch false t99864 [(2,t99865),(7,t99866),(9,t99867)])
theorem t61959_ok : checkTreeNode 12 85 10 [1,4,0,8,3,9,7,0,6,0,2] [] [] t61959 = true := by
  dsimp only [t61959, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t99864_ok,t99865_ok,t99866_ok,t99867_ok]
  decide +kernel
def t61958 : CertTree := (.dual 48 [(2,p 0x2e5a925cb41c99062873103186),(1,p 0x172d492e4a0e4473143188),(2,p 0x172d492e420e4473143188),(3,p 0xb96a49121071e318a),(1,p 0x16a508420318c)] [])
theorem t61958_ok : checkTreeNode 12 85 10 [1,4,9,8,3,0,7,0,6,0,2] [] [] t61958 = true := by
  decide +kernel
def t61957 : CertTree := (.dual 48 [(2,p 0x172d492e5a0e4c8314398834518828c2),(1,p 0x172d492e4a0e44731431882c418820c2),(2,p 0x172d492e420e447314318824418820c2),(3,p 0xb96a49121071e318a1c318818c2),(1,p 0x16a508420318c)] [])
theorem t61957_ok : checkTreeNode 12 85 10 [1,4,0,8,3,0,7,0,6,0,2] [9] [] t61957 = true := by
  decide +kernel
def t61956 : CertTree := (.branch false t99860 [(3,t99861),(5,t99862),(7,t99863)])
theorem t61956_ok : checkTreeNode 12 85 10 [1,4,8,0,3,0,7,0,6,9,2] [] [] t61956 = true := by
  dsimp only [t61956, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t99860_ok,t99861_ok,t99862_ok,t99863_ok]
  decide +kernel
def t61955 : CertTree := (.branch false t99856 [(3,t99857),(5,t99858),(9,t99859)])
theorem t61955_ok : checkTreeNode 12 85 10 [1,4,8,0,3,0,7,9,6,0,2] [] [] t61955 = true := by
  dsimp only [t61955, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t99856_ok,t99857_ok,t99858_ok,t99859_ok]
  decide +kernel
def t61954 : CertTree := (.conflictDup 1 3 4 6)
theorem t61954_ok : checkTreeNode 12 85 10 [1,4,8,0,3,9,7,0,6,0,2] [] [] t61954 = true := by
  decide +kernel
def t61953 : CertTree := (.conflictDup 1 3 3 5)
theorem t61953_ok : checkTreeNode 12 85 10 [1,4,8,9,3,0,7,0,6,0,2] [] [] t61953 = true := by
  decide +kernel
def t61952 : CertTree := (.dual 48 [(2,p 0x172d492e5a0e4c831478c41852082902),(1,p 0x172d492e4a0e44731468a41842082102),(2,p 0x172d492e420e44731468841842082102),(3,p 0x172d4922420e3c63142908),(1,p 0x2d4a1084063182108)] [])
theorem t61952_ok : checkTreeNode 12 85 10 [1,4,8,0,3,0,7,0,6,0,2] [9] [] t61952 = true := by
  decide +kernel
def t32940 : CertTree := (.branch false t62001 [(3,t62002),(5,t62003),(6,t62004),(7,t62005),(8,t62006)])
theorem t32940_ok : checkTreeNode 12 85 9 [1,4,7,0,3,0,0,0,0,6,2] [] [] t32940 = true := by
  dsimp only [t32940, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t62001_ok,t62002_ok,t62003_ok,t62004_ok,t62005_ok,t62006_ok]
  decide +kernel
def t32939 : CertTree := (.advance 9 11 t62000)
theorem t32939_ok : checkTreeNode 12 85 9 [1,4,0,0,3,0,0,8,6,7,2] [] [] t32939 = true := by
  dsimp only [t32939, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t62000_ok]
  decide +kernel
def t32938 : CertTree := (.advance 9 11 t61999)
theorem t32938_ok : checkTreeNode 12 85 9 [1,4,0,0,3,0,8,0,6,7,2] [] [] t32938 = true := by
  dsimp only [t32938, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t61999_ok]
  decide +kernel
def t32937 : CertTree := (.advance 9 11 t61998)
theorem t32937_ok : checkTreeNode 12 85 9 [1,4,0,0,3,8,0,0,6,7,2] [] [] t32937 = true := by
  dsimp only [t32937, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t61998_ok]
  decide +kernel
def t32936 : CertTree := (.advance 9 11 t61997)
theorem t32936_ok : checkTreeNode 12 85 9 [1,4,0,8,3,0,0,0,6,7,2] [] [] t32936 = true := by
  dsimp only [t32936, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t61997_ok]
  decide +kernel
def t32935 : CertTree := (.conflictDup 0 3 8 10)
theorem t32935_ok : checkTreeNode 12 85 9 [1,4,8,0,3,0,0,0,6,7,2] [] [] t32935 = true := by
  decide +kernel
def t32934 : CertTree := (.dual 48 [(2,p 0xbae990628f34518828c2),(1,p 0xba688e628d2c418820c2),(2,p 0xba288e628d24418820c2),(3,p 0x8a278c628b1c318818c2),(1,p 0x113c63182108)] [])
theorem t32934_ok : checkTreeNode 12 85 9 [1,4,0,0,3,0,0,0,6,7,2] [8] [] t32934 = true := by
  decide +kernel
def t32933 : CertTree := (.branch false t61992 [(2,t61993),(3,t61994),(5,t61995),(6,t61996)])
theorem t32933_ok : checkTreeNode 12 85 9 [1,4,0,0,3,0,0,7,6,8,2] [] [] t32933 = true := by
  dsimp only [t32933, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t61992_ok,t61993_ok,t61994_ok,t61995_ok,t61996_ok]
  decide +kernel
def t32932 : CertTree := (.branch false t61987 [(2,t61988),(3,t61989),(5,t61990),(9,t61991)])
theorem t32932_ok : checkTreeNode 12 85 9 [1,4,0,0,3,0,8,7,6,0,2] [] [] t32932 = true := by
  dsimp only [t32932, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t61987_ok,t61988_ok,t61989_ok,t61990_ok,t61991_ok]
  decide +kernel
def t32931 : CertTree := (.branch false t61982 [(2,t61983),(3,t61984),(6,t61985),(9,t61986)])
theorem t32931_ok : checkTreeNode 12 85 9 [1,4,0,0,3,8,0,7,6,0,2] [] [] t32931 = true := by
  dsimp only [t32931, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t61982_ok,t61983_ok,t61984_ok,t61985_ok,t61986_ok]
  decide +kernel
def t32930 : CertTree := (.branch false t61977 [(2,t61978),(5,t61979),(6,t61980),(9,t61981)])
theorem t32930_ok : checkTreeNode 12 85 9 [1,4,0,8,3,0,0,7,6,0,2] [] [] t32930 = true := by
  dsimp only [t32930, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t61977_ok,t61978_ok,t61979_ok,t61980_ok,t61981_ok]
  decide +kernel
def t32929 : CertTree := (.conflictDup 0 3 7 9)
theorem t32929_ok : checkTreeNode 12 85 9 [1,4,8,0,3,0,0,7,6,0,2] [] [] t32929 = true := by
  decide +kernel
def t32928 : CertTree := (.dual 48 [(2,p 0x2e5a922d482e990628f34518828c2),(1,p 0x2e5a922d482688e628d2c418820c2),(2,p 0x2e5a922d482288e628d24418820c2),(3,p 0x172d492278c628b1c318818c2),(1,p 0x5a943c63182108)] [])
theorem t32928_ok : checkTreeNode 12 85 9 [1,4,0,0,3,0,0,7,6,0,2] [8] [] t32928 = true := by
  decide +kernel
def t32927 : CertTree := (.branch false t61972 [(2,t61973),(3,t61974),(5,t61975),(7,t61976)])
theorem t32927_ok : checkTreeNode 12 85 9 [1,4,0,0,3,0,7,0,6,8,2] [] [] t32927 = true := by
  dsimp only [t32927, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t61972_ok,t61973_ok,t61974_ok,t61975_ok,t61976_ok]
  decide +kernel
def t32926 : CertTree := (.branch false t61967 [(2,t61968),(3,t61969),(5,t61970),(9,t61971)])
theorem t32926_ok : checkTreeNode 12 85 9 [1,4,0,0,3,0,7,8,6,0,2] [] [] t32926 = true := by
  dsimp only [t32926, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t61967_ok,t61968_ok,t61969_ok,t61970_ok,t61971_ok]
  decide +kernel
def t32925 : CertTree := (.branch false t61962 [(2,t61963),(3,t61964),(7,t61965),(9,t61966)])
theorem t32925_ok : checkTreeNode 12 85 9 [1,4,0,0,3,8,7,0,6,0,2] [] [] t32925 = true := by
  dsimp only [t32925, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t61962_ok,t61963_ok,t61964_ok,t61965_ok,t61966_ok]
  decide +kernel
def t32924 : CertTree := (.branch false t61957 [(2,t61958),(5,t61959),(7,t61960),(9,t61961)])
theorem t32924_ok : checkTreeNode 12 85 9 [1,4,0,8,3,0,7,0,6,0,2] [] [] t32924 = true := by
  dsimp only [t32924, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t61957_ok,t61958_ok,t61959_ok,t61960_ok,t61961_ok]
  decide +kernel
def t32923 : CertTree := (.branch false t61952 [(3,t61953),(5,t61954),(7,t61955),(9,t61956)])
theorem t32923_ok : checkTreeNode 12 85 9 [1,4,8,0,3,0,7,0,6,0,2] [] [] t32923 = true := by
  dsimp only [t32923, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t61952_ok,t61953_ok,t61954_ok,t61955_ok,t61956_ok]
  decide +kernel
def t32922 : CertTree := (.dual 48 [(2,p 0x2e5a925cb41c990628f34518828c2),(1,p 0x2e5a925c941c88e628d2c418820c2),(2,p 0x2e5a925c841c88e628d24418820c2),(3,p 0x2e5a9244841c78c628b1c318818c2),(1,p 0x2d4a1084063182108)] [])
theorem t32922_ok : checkTreeNode 12 85 9 [1,4,0,0,3,0,7,0,6,0,2] [8] [] t32922 = true := by
  decide +kernel
def t16481 : CertTree := (.advance 9 11 t32940)
theorem t16481_ok : checkTreeNode 12 85 8 [1,4,7,0,3,0,0,0,0,6,2] [] [] t16481 = true := by
  dsimp only [t16481, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t32940_ok]
  decide +kernel
def t16480 : CertTree := (.dual 48 [(2,p 0x2ebae990628f34518828c2),(1,p 0x2eba688e628d2c418820c2),(2,p 0x2eba288e628d24418820c2),(3,p 0x2e8a278c628b1c318818c2),(1,p 0x113c63182108)] [])
theorem t16480_ok : checkTreeNode 12 85 8 [1,4,0,0,3,0,0,0,0,6,2] [7] [] t16480 = true := by
  decide +kernel
def t16479 : CertTree := (.branch false t32934 [(2,t32935),(3,t32936),(5,t32937),(6,t32938),(7,t32939)])
theorem t16479_ok : checkTreeNode 12 85 8 [1,4,0,0,3,0,0,0,6,7,2] [] [] t16479 = true := by
  dsimp only [t16479, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t32934_ok,t32935_ok,t32936_ok,t32937_ok,t32938_ok,t32939_ok]
  decide +kernel
def t16478 : CertTree := (.branch false t32928 [(2,t32929),(3,t32930),(5,t32931),(6,t32932),(9,t32933)])
theorem t16478_ok : checkTreeNode 12 85 8 [1,4,0,0,3,0,0,7,6,0,2] [] [] t16478 = true := by
  dsimp only [t16478, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t32928_ok,t32929_ok,t32930_ok,t32931_ok,t32932_ok,t32933_ok]
  decide +kernel
def t16477 : CertTree := (.branch false t32922 [(2,t32923),(3,t32924),(5,t32925),(7,t32926),(9,t32927)])
theorem t16477_ok : checkTreeNode 12 85 8 [1,4,0,0,3,0,7,0,6,0,2] [] [] t16477 = true := by
  dsimp only [t16477, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t32922_ok,t32923_ok,t32924_ok,t32925_ok,t32926_ok,t32927_ok]
  decide +kernel
end Pure12L85
