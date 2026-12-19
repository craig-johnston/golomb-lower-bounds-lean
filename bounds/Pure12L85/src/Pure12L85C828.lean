import Pure12L85C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000

namespace Pure12L85
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge
open LeapsInBounds.Golomb
def t209373 : CertTree := (.conflictDup 0 3 7 10)
theorem t209373_ok : checkTreeNode 12 85 16 [1,7,15,9,3,10,11,5,14,4,2] [] [] t209373 = true := by
  decide +kernel
def t209372 : CertTree := (.dual 48 [(2,p 0x34518828c2),(1,p 0x2c418820c2),(2,p 0x24418820c2),(3,p 0x1c318818c2)] [])
theorem t209372_ok : checkTreeNode 12 85 16 [1,7,0,9,3,10,11,5,14,4,2] [15] [] t209372 = true := by
  decide +kernel
def t205391 : CertTree := (.conflictDup 5 7 8 11)
theorem t205391_ok : checkTreeNode 12 85 15 [1,7,0,10,3,9,11,5,14,4,2] [] [] t205391 = true := by
  decide +kernel
def t205390 : CertTree := (.conflictDup 0 3 3 6)
theorem t205390_ok : checkTreeNode 12 85 15 [1,7,14,10,3,9,11,5,0,4,2] [] [] t205390 = true := by
  decide +kernel
def t205389 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t205389_ok : checkTreeNode 12 85 15 [1,7,0,10,3,9,11,5,0,4,2] [14] [] t205389 = true := by
  decide +kernel
def t205388 : CertTree := (.conflictDup 1 3 8 10)
theorem t205388_ok : checkTreeNode 12 85 15 [1,7,11,10,3,9,0,5,14,4,2] [] [] t205388 = true := by
  decide +kernel
def t205387 : CertTree := (.conflictDup 0 3 6 8)
theorem t205387_ok : checkTreeNode 12 85 15 [1,7,11,10,3,9,14,5,0,4,2] [] [] t205387 = true := by
  decide +kernel
def t205386 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c8),(1,p 0x2e5a504c839839ca),(2,p 0x2e5a5044839839ca),(3,p 0x2d292239cc),(1,p 0x39ce)] [])
theorem t205386_ok : checkTreeNode 12 85 15 [1,7,11,10,3,9,0,5,0,4,2] [14] [] t205386 = true := by
  decide +kernel
def t205385 : CertTree := (.branch false t209372 [(2,t209373)])
theorem t205385_ok : checkTreeNode 12 85 15 [1,7,0,9,3,10,11,5,14,4,2] [] [] t205385 = true := by
  dsimp only [t205385, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t209372_ok,t209373_ok]
  decide +kernel
def t205384 : CertTree := (.conflictDup 2 5 5 8)
theorem t205384_ok : checkTreeNode 12 85 15 [1,7,14,9,3,10,11,5,0,4,2] [] [] t205384 = true := by
  decide +kernel
def t205383 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t205383_ok : checkTreeNode 12 85 15 [1,7,0,9,3,10,11,5,0,4,2] [14] [] t205383 = true := by
  decide +kernel
def t205382 : CertTree := (.conflictDup 2 4 8 11)
theorem t205382_ok : checkTreeNode 12 85 15 [1,7,11,9,3,10,0,5,14,4,2] [] [] t205382 = true := by
  decide +kernel
def t205381 : CertTree := (.conflictDup 0 3 6 8)
theorem t205381_ok : checkTreeNode 12 85 15 [1,7,11,9,3,10,14,5,0,4,2] [] [] t205381 = true := by
  decide +kernel
def t205380 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c8),(1,p 0x2e5a504c839839ca),(2,p 0x2e5a5044839839ca),(3,p 0x2d292239cc),(1,p 0x39ce)] [])
theorem t205380_ok : checkTreeNode 12 85 15 [1,7,11,9,3,10,0,5,0,4,2] [14] [] t205380 = true := by
  decide +kernel
def t194899 : CertTree := (.conflictDup 3 6 7 10)
theorem t194899_ok : checkTreeNode 12 85 14 [1,8,0,12,3,7,11,5,13,4,2] [] [] t194899 = true := by
  decide +kernel
def t194898 : CertTree := (.conflictDup 1 3 4 7)
theorem t194898_ok : checkTreeNode 12 85 14 [1,8,13,12,3,7,11,5,0,4,2] [] [] t194898 = true := by
  decide +kernel
def t194897 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t194897_ok : checkTreeNode 12 85 14 [1,8,0,12,3,7,11,5,0,4,2] [13] [] t194897 = true := by
  decide +kernel
def t194896 : CertTree := (.conflictDup 5 7 8 11)
theorem t194896_ok : checkTreeNode 12 85 14 [1,8,0,11,3,7,12,5,13,4,2] [] [] t194896 = true := by
  decide +kernel
def t194895 : CertTree := (.conflictDup 2 4 5 8)
theorem t194895_ok : checkTreeNode 12 85 14 [1,8,13,11,3,7,12,5,0,4,2] [] [] t194895 = true := by
  decide +kernel
def t194894 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t194894_ok : checkTreeNode 12 85 14 [1,8,0,11,3,7,12,5,0,4,2] [13] [] t194894 = true := by
  decide +kernel
def t194893 : CertTree := (.conflictDup 6 8 8 11)
theorem t194893_ok : checkTreeNode 12 85 14 [1,8,11,0,3,7,13,5,12,4,2] [] [] t194893 = true := by
  decide +kernel
def t194892 : CertTree := (.conflictDup 3 5 8 10)
theorem t194892_ok : checkTreeNode 12 85 14 [1,8,11,13,3,7,0,5,12,4,2] [] [] t194892 = true := by
  decide +kernel
def t194891 : CertTree := (.dual 48 [(2,p 0xb92730839478c41852082902),(1,p 0x990730739468a41842082102),(2,p 0x890730739468841842082102),(3,p 0x4473982908),(1,p 0x739c2108)] [])
theorem t194891_ok : checkTreeNode 12 85 14 [1,8,11,0,3,7,0,5,12,4,2] [13] [] t194891 = true := by
  decide +kernel
def t194890 : CertTree := (.conflictDup 1 3 8 11)
theorem t194890_ok : checkTreeNode 12 85 14 [1,8,11,12,3,7,0,5,13,4,2] [] [] t194890 = true := by
  decide +kernel
def t194889 : CertTree := (.conflictDup 0 3 5 7)
theorem t194889_ok : checkTreeNode 12 85 14 [1,8,11,12,3,7,13,5,0,4,2] [] [] t194889 = true := by
  decide +kernel
def t194888 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c8),(1,p 0x2e5a504c839839ca),(2,p 0x2e5a5044839839ca),(3,p 0x2d292239cc),(1,p 0x39ce)] [])
theorem t194888_ok : checkTreeNode 12 85 14 [1,8,11,12,3,7,0,5,0,4,2] [13] [] t194888 = true := by
  decide +kernel
def t194887 : CertTree := (.conflictDup 3 6 7 10)
theorem t194887_ok : checkTreeNode 12 85 14 [1,8,0,7,3,12,11,5,13,4,2] [] [] t194887 = true := by
  decide +kernel
def t194886 : CertTree := (.conflictDup 1 4 5 8)
theorem t194886_ok : checkTreeNode 12 85 14 [1,8,13,7,3,12,11,5,0,4,2] [] [] t194886 = true := by
  decide +kernel
def t194885 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t194885_ok : checkTreeNode 12 85 14 [1,8,0,7,3,12,11,5,0,4,2] [13] [] t194885 = true := by
  decide +kernel
def t194884 : CertTree := (.conflictDup 2 4 8 11)
theorem t194884_ok : checkTreeNode 12 85 14 [1,8,12,7,3,0,11,5,13,4,2] [] [] t194884 = true := by
  decide +kernel
def t194883 : CertTree := (.conflictDup 4 6 6 8)
theorem t194883_ok : checkTreeNode 12 85 14 [1,8,12,7,3,13,11,5,0,4,2] [] [] t194883 = true := by
  decide +kernel
def t194882 : CertTree := (.dual 48 [(2,p 0xb96940b49c99062873103186),(1,p 0x5cb4a04a4e4473143188),(2,p 0x2e5a504473143188),(3,p 0x2d291e318a),(1,p 0x318c)] [])
theorem t194882_ok : checkTreeNode 12 85 14 [1,8,12,7,3,0,11,5,0,4,2] [13] [] t194882 = true := by
  decide +kernel
def t194881 : CertTree := (.conflictDup 6 8 8 10)
theorem t194881_ok : checkTreeNode 12 85 14 [1,8,0,7,3,11,12,5,13,4,2] [] [] t194881 = true := by
  decide +kernel
def t194880 : CertTree := (.conflictDup 1 4 5 8)
theorem t194880_ok : checkTreeNode 12 85 14 [1,8,13,7,3,11,12,5,0,4,2] [] [] t194880 = true := by
  decide +kernel
def t194879 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t194879_ok : checkTreeNode 12 85 14 [1,8,0,7,3,11,12,5,0,4,2] [13] [] t194879 = true := by
  decide +kernel
def t194878 : CertTree := (.conflictDup 1 3 8 11)
theorem t194878_ok : checkTreeNode 12 85 14 [1,8,11,7,3,0,12,5,13,4,2] [] [] t194878 = true := by
  decide +kernel
def t194877 : CertTree := (.conflictDup 0 5 5 8)
theorem t194877_ok : checkTreeNode 12 85 14 [1,8,11,7,3,13,12,5,0,4,2] [] [] t194877 = true := by
  decide +kernel
def t194876 : CertTree := (.dual 48 [(2,p 0xb96940b49c99062873103186),(1,p 0x5cb4a04a4e4473143188),(2,p 0x2e5a504473143188),(3,p 0x2d291e318a),(1,p 0x318c)] [])
theorem t194876_ok : checkTreeNode 12 85 14 [1,8,11,7,3,0,12,5,0,4,2] [13] [] t194876 = true := by
  decide +kernel
def t194875 : CertTree := (.conflictDup 5 7 8 11)
theorem t194875_ok : checkTreeNode 12 85 14 [1,7,0,11,3,9,10,5,13,4,2] [] [] t194875 = true := by
  decide +kernel
def t194874 : CertTree := (.conflictDup 2 4 5 8)
theorem t194874_ok : checkTreeNode 12 85 14 [1,7,13,11,3,9,10,5,0,4,2] [] [] t194874 = true := by
  decide +kernel
def t194873 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t194873_ok : checkTreeNode 12 85 14 [1,7,0,11,3,9,10,5,0,4,2] [13] [] t194873 = true := by
  decide +kernel
def t194872 : CertTree := (.branch false t205389 [(2,t205390),(8,t205391)])
theorem t194872_ok : checkTreeNode 12 85 14 [1,7,0,10,3,9,11,5,0,4,2] [] [] t194872 = true := by
  dsimp only [t194872, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t205389_ok,t205390_ok,t205391_ok]
  decide +kernel
def t194871 : CertTree := (.branch false t205386 [(6,t205387),(8,t205388)])
theorem t194871_ok : checkTreeNode 12 85 14 [1,7,11,10,3,9,0,5,0,4,2] [] [] t194871 = true := by
  dsimp only [t194871, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t205386_ok,t205387_ok,t205388_ok]
  decide +kernel
def t194870 : CertTree := (.conflictDup 1 3 8 10)
theorem t194870_ok : checkTreeNode 12 85 14 [1,7,10,0,3,9,11,5,13,4,2] [] [] t194870 = true := by
  decide +kernel
def t194869 : CertTree := (.conflictDup 3 5 6 8)
theorem t194869_ok : checkTreeNode 12 85 14 [1,7,10,13,3,9,11,5,0,4,2] [] [] t194869 = true := by
  decide +kernel
def t194868 : CertTree := (.dual 48 [(2,p 0x172d2816938949878c41852082902),(1,p 0xb96940949c68a41842082102),(2,p 0x5cb4a068841842082102),(3,p 0xb4a42908),(1,p 0x2108)] [])
theorem t194868_ok : checkTreeNode 12 85 14 [1,7,10,0,3,9,11,5,0,4,2] [13] [] t194868 = true := by
  decide +kernel
def t194867 : CertTree := (.conflictDup 1 3 8 10)
theorem t194867_ok : checkTreeNode 12 85 14 [1,7,10,11,3,9,0,5,13,4,2] [] [] t194867 = true := by
  decide +kernel
def t194866 : CertTree := (.conflictDup 0 3 6 8)
theorem t194866_ok : checkTreeNode 12 85 14 [1,7,10,11,3,9,13,5,0,4,2] [] [] t194866 = true := by
  decide +kernel
def t194865 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c8),(1,p 0x2e5a504c839839ca),(2,p 0x2e5a5044839839ca),(3,p 0x2d292239cc),(1,p 0x39ce)] [])
theorem t194865_ok : checkTreeNode 12 85 14 [1,7,10,11,3,9,0,5,0,4,2] [13] [] t194865 = true := by
  decide +kernel
def t194864 : CertTree := (.conflictDup 4 7 7 11)
theorem t194864_ok : checkTreeNode 12 85 14 [1,7,0,9,3,11,10,5,13,4,2] [] [] t194864 = true := by
  decide +kernel
def t194863 : CertTree := (.conflictDup 0 3 5 7)
theorem t194863_ok : checkTreeNode 12 85 14 [1,7,13,9,3,11,10,5,0,4,2] [] [] t194863 = true := by
  decide +kernel
def t194862 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t194862_ok : checkTreeNode 12 85 14 [1,7,0,9,3,11,10,5,0,4,2] [13] [] t194862 = true := by
  decide +kernel
def t194861 : CertTree := (.conflictDup 0 3 8 11)
theorem t194861_ok : checkTreeNode 12 85 14 [1,7,11,9,3,0,10,5,13,4,2] [] [] t194861 = true := by
  decide +kernel
def t194860 : CertTree := (.conflictDup 0 4 5 8)
theorem t194860_ok : checkTreeNode 12 85 14 [1,7,11,9,3,13,10,5,0,4,2] [] [] t194860 = true := by
  decide +kernel
def t194859 : CertTree := (.dual 48 [(2,p 0xb96940b49c99062873103186),(1,p 0x5cb4a04a4e4473143188),(2,p 0x2e5a504473143188),(3,p 0x2d291e318a),(1,p 0x318c)] [])
theorem t194859_ok : checkTreeNode 12 85 14 [1,7,11,9,3,0,10,5,0,4,2] [13] [] t194859 = true := by
  decide +kernel
def t194858 : CertTree := (.branch false t205383 [(2,t205384),(8,t205385)])
theorem t194858_ok : checkTreeNode 12 85 14 [1,7,0,9,3,10,11,5,0,4,2] [] [] t194858 = true := by
  dsimp only [t194858, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t205383_ok,t205384_ok,t205385_ok]
  decide +kernel
def t194857 : CertTree := (.branch false t205380 [(6,t205381),(8,t205382)])
theorem t194857_ok : checkTreeNode 12 85 14 [1,7,11,9,3,10,0,5,0,4,2] [] [] t194857 = true := by
  dsimp only [t194857, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t205380_ok,t205381_ok,t205382_ok]
  decide +kernel
def t194856 : CertTree := (.conflictDup 2 4 8 11)
theorem t194856_ok : checkTreeNode 12 85 14 [1,7,10,9,3,0,11,5,13,4,2] [] [] t194856 = true := by
  decide +kernel
def t194855 : CertTree := (.conflictDup 4 6 6 8)
theorem t194855_ok : checkTreeNode 12 85 14 [1,7,10,9,3,13,11,5,0,4,2] [] [] t194855 = true := by
  decide +kernel
def t194854 : CertTree := (.dual 48 [(2,p 0xb96940b49c99062873103186),(1,p 0x5cb4a04a4e4473143188),(2,p 0x2e5a504473143188),(3,p 0x2d291e318a),(1,p 0x318c)] [])
theorem t194854_ok : checkTreeNode 12 85 14 [1,7,10,9,3,0,11,5,0,4,2] [13] [] t194854 = true := by
  decide +kernel
def t173605 : CertTree := (.conflictDup 6 8 8 11)
theorem t173605_ok : checkTreeNode 12 85 13 [1,8,0,0,3,7,12,5,11,4,2] [] [] t173605 = true := by
  decide +kernel
def t173604 : CertTree := (.conflictDup 3 5 8 10)
theorem t173604_ok : checkTreeNode 12 85 13 [1,8,0,12,3,7,0,5,11,4,2] [] [] t173604 = true := by
  decide +kernel
def t173603 : CertTree := (.conflictDup 1 3 7 10)
theorem t173603_ok : checkTreeNode 12 85 13 [1,8,12,0,3,7,0,5,11,4,2] [] [] t173603 = true := by
  decide +kernel
def t173602 : CertTree := (.dual 48 [(2,p 0x1724e610728f34518828c2),(1,p 0x1320e60e728d2c418820c2),(2,p 0x1120e60e728d24418820c2),(3,p 0x88e730b1c318818c2),(1,p 0x739c2108)] [])
theorem t173602_ok : checkTreeNode 12 85 13 [1,8,0,0,3,7,0,5,11,4,2] [12] [] t173602 = true := by
  decide +kernel
def t173601 : CertTree := (.conflictDup 5 7 8 11)
theorem t173601_ok : checkTreeNode 12 85 13 [1,8,0,0,3,7,11,5,12,4,2] [] [] t173601 = true := by
  decide +kernel
def t173600 : CertTree := (.branch false t194897 [(2,t194898),(8,t194899)])
theorem t173600_ok : checkTreeNode 12 85 13 [1,8,0,12,3,7,11,5,0,4,2] [] [] t173600 = true := by
  dsimp only [t173600, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t194897_ok,t194898_ok,t194899_ok]
  decide +kernel
def t173599 : CertTree := (.conflictDup 0 3 4 7)
theorem t173599_ok : checkTreeNode 12 85 13 [1,8,12,0,3,7,11,5,0,4,2] [] [] t173599 = true := by
  decide +kernel
def t173598 : CertTree := (.dual 48 [(2,p 0x2e5a502d2712930f34518828c2),(1,p 0x172d2812938d2c418820c2),(2,p 0xb96940d24418820c2),(3,p 0x16948b1c318818c2),(1,p 0x2108)] [])
theorem t173598_ok : checkTreeNode 12 85 13 [1,8,0,0,3,7,11,5,0,4,2] [12] [] t173598 = true := by
  decide +kernel
def t173597 : CertTree := (.conflictDup 3 6 7 10)
theorem t173597_ok : checkTreeNode 12 85 13 [1,8,0,11,3,7,0,5,12,4,2] [] [] t173597 = true := by
  decide +kernel
def t173596 : CertTree := (.branch false t194894 [(2,t194895),(8,t194896)])
theorem t173596_ok : checkTreeNode 12 85 13 [1,8,0,11,3,7,12,5,0,4,2] [] [] t173596 = true := by
  dsimp only [t173596, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t194894_ok,t194895_ok,t194896_ok]
  decide +kernel
def t173595 : CertTree := (.conflictDup 0 3 3 6)
theorem t173595_ok : checkTreeNode 12 85 13 [1,8,12,11,3,7,0,5,0,4,2] [] [] t173595 = true := by
  decide +kernel
def t173594 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c834518828c2),(1,p 0x2e5a504c839839ca2c418820c2),(2,p 0x2e5a5044839839ca24418820c2),(3,p 0x2d292239cc1c318818c2),(1,p 0x39ce)] [])
theorem t173594_ok : checkTreeNode 12 85 13 [1,8,0,11,3,7,0,5,0,4,2] [12] [] t173594 = true := by
  decide +kernel
def t173593 : CertTree := (.branch false t194891 [(3,t194892),(6,t194893)])
theorem t173593_ok : checkTreeNode 12 85 13 [1,8,11,0,3,7,0,5,12,4,2] [] [] t173593 = true := by
  dsimp only [t173593, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t194891_ok,t194892_ok,t194893_ok]
  decide +kernel
def t173592 : CertTree := (.conflictDup 1 3 5 7)
theorem t173592_ok : checkTreeNode 12 85 13 [1,8,11,0,3,7,12,5,0,4,2] [] [] t173592 = true := by
  decide +kernel
def t173591 : CertTree := (.branch false t194888 [(6,t194889),(8,t194890)])
theorem t173591_ok : checkTreeNode 12 85 13 [1,8,11,12,3,7,0,5,0,4,2] [] [] t173591 = true := by
  dsimp only [t173591, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t194888_ok,t194889_ok,t194890_ok]
  decide +kernel
def t173590 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839478c41852082902),(1,p 0x5cb4a0990730739468a41842082102),(2,p 0x5cb4a0890730739468841842082102),(3,p 0x5a524473982908),(1,p 0x739c2108)] [])
theorem t173590_ok : checkTreeNode 12 85 13 [1,8,11,0,3,7,0,5,0,4,2] [12] [] t173590 = true := by
  decide +kernel
def t173589 : CertTree := (.conflictDup 6 8 8 11)
theorem t173589_ok : checkTreeNode 12 85 13 [1,8,0,7,3,0,12,5,11,4,2] [] [] t173589 = true := by
  decide +kernel
def t173588 : CertTree := (.conflictDup 4 6 8 10)
theorem t173588_ok : checkTreeNode 12 85 13 [1,8,0,7,3,12,0,5,11,4,2] [] [] t173588 = true := by
  decide +kernel
def t173587 : CertTree := (.conflictDup 2 5 7 11)
theorem t173587_ok : checkTreeNode 12 85 13 [1,8,12,7,3,0,0,5,11,4,2] [] [] t173587 = true := by
  decide +kernel
def t173586 : CertTree := (.dual 48 [(2,p 0x174c8314398834518828c2),(1,p 0x1344731431882c418820c2),(2,p 0x11447314318824418820c2),(3,p 0x89e318a1c318818c2),(1,p 0x1e318c)] [])
theorem t173586_ok : checkTreeNode 12 85 13 [1,8,0,7,3,0,0,5,11,4,2] [12] [] t173586 = true := by
  decide +kernel
def t173585 : CertTree := (.conflictDup 6 8 8 10)
theorem t173585_ok : checkTreeNode 12 85 13 [1,8,0,7,3,0,11,5,12,4,2] [] [] t173585 = true := by
  decide +kernel
def t173584 : CertTree := (.branch false t194885 [(2,t194886),(8,t194887)])
theorem t173584_ok : checkTreeNode 12 85 13 [1,8,0,7,3,12,11,5,0,4,2] [] [] t173584 = true := by
  dsimp only [t173584, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t194885_ok,t194886_ok,t194887_ok]
  decide +kernel
def t173583 : CertTree := (.branch false t194882 [(5,t194883),(8,t194884)])
theorem t173583_ok : checkTreeNode 12 85 13 [1,8,12,7,3,0,11,5,0,4,2] [] [] t173583 = true := by
  dsimp only [t173583, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t194882_ok,t194883_ok,t194884_ok]
  decide +kernel
def t173582 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e4c8314398834518828c2),(1,p 0x5cb4a04a4e44731431882c418820c2),(2,p 0x2e5a50447314318824418820c2),(3,p 0x2d291e318a1c318818c2),(1,p 0x318c)] [])
theorem t173582_ok : checkTreeNode 12 85 13 [1,8,0,7,3,0,11,5,0,4,2] [12] [] t173582 = true := by
  decide +kernel
def t173581 : CertTree := (.conflictDup 3 6 7 10)
theorem t173581_ok : checkTreeNode 12 85 13 [1,8,0,7,3,11,0,5,12,4,2] [] [] t173581 = true := by
  decide +kernel
def t173580 : CertTree := (.branch false t194879 [(2,t194880),(8,t194881)])
theorem t173580_ok : checkTreeNode 12 85 13 [1,8,0,7,3,11,12,5,0,4,2] [] [] t173580 = true := by
  dsimp only [t173580, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t194879_ok,t194880_ok,t194881_ok]
  decide +kernel
def t173579 : CertTree := (.conflictDup 0 3 3 6)
theorem t173579_ok : checkTreeNode 12 85 13 [1,8,12,7,3,11,0,5,0,4,2] [] [] t173579 = true := by
  decide +kernel
def t173578 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c834518828c2),(1,p 0x2e5a504c839839ca2c418820c2),(2,p 0x2e5a5044839839ca24418820c2),(3,p 0x2d292239cc1c318818c2),(1,p 0x39ce)] [])
theorem t173578_ok : checkTreeNode 12 85 13 [1,8,0,7,3,11,0,5,0,4,2] [12] [] t173578 = true := by
  decide +kernel
def t173577 : CertTree := (.conflictDup 2 4 8 11)
theorem t173577_ok : checkTreeNode 12 85 13 [1,8,11,7,3,0,0,5,12,4,2] [] [] t173577 = true := by
  decide +kernel
def t173576 : CertTree := (.branch false t194876 [(5,t194877),(8,t194878)])
theorem t173576_ok : checkTreeNode 12 85 13 [1,8,11,7,3,0,12,5,0,4,2] [] [] t173576 = true := by
  dsimp only [t173576, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t194876_ok,t194877_ok,t194878_ok]
  decide +kernel
def t173575 : CertTree := (.dual 10003 [(455,p 0x2e5a5054839841ca),(909,p 0x2e5a504c839841ca)] [])
theorem t173575_ok : checkTreeNode 12 85 13 [1,8,11,7,3,12,0,5,0,4,2] [] [] t173575 = true := by
  decide +kernel
def t173574 : CertTree := (.dual 48 [(2,p 0x172d282e99062873103186),(1,p 0xb9694134473143188),(2,p 0xb9694114473143188),(3,p 0xb4a489e318a),(1,p 0x1e318c)] [])
theorem t173574_ok : checkTreeNode 12 85 13 [1,8,11,7,3,0,0,5,0,4,2] [12] [] t173574 = true := by
  decide +kernel
def t173573 : CertTree := (.conflictDup 1 3 8 10)
theorem t173573_ok : checkTreeNode 12 85 13 [1,9,7,0,3,11,8,5,12,4,2] [] [] t173573 = true := by
  decide +kernel
def t173572 : CertTree := (.conflictDup 2 4 5 7)
theorem t173572_ok : checkTreeNode 12 85 13 [1,9,7,12,3,11,8,5,0,4,2] [] [] t173572 = true := by
  decide +kernel
def t173571 : CertTree := (.dual 48 [(2,p 0x172d2816938949878c41852082902),(1,p 0xb96940949c68a41842082102),(2,p 0x5cb4a068841842082102),(3,p 0xb4a42908),(1,p 0x2108)] [])
theorem t173571_ok : checkTreeNode 12 85 13 [1,9,7,0,3,11,8,5,0,4,2] [12] [] t173571 = true := by
  decide +kernel
def t173570 : CertTree := (.conflictDup 1 3 8 10)
theorem t173570_ok : checkTreeNode 12 85 13 [1,9,7,0,3,8,0,5,12,4,2] [] [] t173570 = true := by
  decide +kernel
def t173569 : CertTree := (.conflictDup 0 3 6 8)
theorem t173569_ok : checkTreeNode 12 85 13 [1,9,7,0,3,8,12,5,0,4,2] [] [] t173569 = true := by
  decide +kernel
def t173568 : CertTree := (.dual 10003 [(455,p 0x2e5a5054839841ca),(909,p 0x2e5a504c839841ca)] [])
theorem t173568_ok : checkTreeNode 12 85 13 [1,9,7,12,3,8,0,5,0,4,2] [] [] t173568 = true := by
  decide +kernel
def t173567 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839478c41852082902),(1,p 0x5cb4a0990730739468a41842082102),(2,p 0x5cb4a0890730739468841842082102),(3,p 0x5a524473982908),(1,p 0x739c2108)] [])
theorem t173567_ok : checkTreeNode 12 85 13 [1,9,7,0,3,8,0,5,0,4,2] [12] [] t173567 = true := by
  decide +kernel
def t173566 : CertTree := (.conflictDup 4 6 8 10)
theorem t173566_ok : checkTreeNode 12 85 13 [1,7,0,10,3,12,9,5,11,4,2] [] [] t173566 = true := by
  decide +kernel
def t173565 : CertTree := (.conflictDup 2 4 7 11)
theorem t173565_ok : checkTreeNode 12 85 13 [1,7,12,10,3,0,9,5,11,4,2] [] [] t173565 = true := by
  decide +kernel
def t173564 : CertTree := (.dual 48 [(2,p 0x4c8314398834518828c2),(1,p 0x44731431882c418820c2),(2,p 0x447314318824418820c2),(3,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t173564_ok : checkTreeNode 12 85 13 [1,7,0,10,3,0,9,5,11,4,2] [12] [] t173564 = true := by
  decide +kernel
def t173563 : CertTree := (.conflictDup 1 3 8 11)
theorem t173563_ok : checkTreeNode 12 85 13 [1,7,11,10,3,0,9,5,12,4,2] [] [] t173563 = true := by
  decide +kernel
def t173562 : CertTree := (.conflictDup 2 4 5 7)
theorem t173562_ok : checkTreeNode 12 85 13 [1,7,11,10,3,12,9,5,0,4,2] [] [] t173562 = true := by
  decide +kernel
def t173561 : CertTree := (.dual 48 [(2,p 0xb96940b49c99062873103186),(1,p 0x5cb4a04a4e4473143188),(2,p 0x2e5a504473143188),(3,p 0x2d291e318a),(1,p 0x318c)] [])
theorem t173561_ok : checkTreeNode 12 85 13 [1,7,11,10,3,0,9,5,0,4,2] [12] [] t173561 = true := by
  decide +kernel
def t173560 : CertTree := (.branch false t194873 [(2,t194874),(8,t194875)])
theorem t173560_ok : checkTreeNode 12 85 13 [1,7,0,11,3,9,10,5,0,4,2] [] [] t173560 = true := by
  dsimp only [t173560, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t194873_ok,t194874_ok,t194875_ok]
  decide +kernel
def t173559 : CertTree := (.advance 3 5 t194872)
theorem t173559_ok : checkTreeNode 12 85 13 [1,7,0,10,3,9,11,5,0,4,2] [] [] t173559 = true := by
  dsimp only [t173559, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t194872_ok]
  decide +kernel
def t173558 : CertTree := (.advance 3 5 t194871)
theorem t173558_ok : checkTreeNode 12 85 13 [1,7,11,10,3,9,0,5,0,4,2] [] [] t173558 = true := by
  dsimp only [t173558, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t194871_ok]
  decide +kernel
def t173557 : CertTree := (.branch false t194868 [(3,t194869),(8,t194870)])
theorem t173557_ok : checkTreeNode 12 85 13 [1,7,10,0,3,9,11,5,0,4,2] [] [] t173557 = true := by
  dsimp only [t173557, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t194868_ok,t194869_ok,t194870_ok]
  decide +kernel
def t173556 : CertTree := (.branch false t194865 [(6,t194866),(8,t194867)])
theorem t173556_ok : checkTreeNode 12 85 13 [1,7,10,11,3,9,0,5,0,4,2] [] [] t173556 = true := by
  dsimp only [t173556, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t194865_ok,t194866_ok,t194867_ok]
  decide +kernel
def t173555 : CertTree := (.branch false t194862 [(2,t194863),(8,t194864)])
theorem t173555_ok : checkTreeNode 12 85 13 [1,7,0,9,3,11,10,5,0,4,2] [] [] t173555 = true := by
  dsimp only [t173555, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t194862_ok,t194863_ok,t194864_ok]
  decide +kernel
def t173554 : CertTree := (.branch false t194859 [(5,t194860),(8,t194861)])
theorem t173554_ok : checkTreeNode 12 85 13 [1,7,11,9,3,0,10,5,0,4,2] [] [] t173554 = true := by
  dsimp only [t173554, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t194859_ok,t194860_ok,t194861_ok]
  decide +kernel
def t173553 : CertTree := (.advance 4 6 t194858)
theorem t173553_ok : checkTreeNode 12 85 13 [1,7,0,9,3,10,11,5,0,4,2] [] [] t173553 = true := by
  dsimp only [t173553, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t194858_ok]
  decide +kernel
def t173552 : CertTree := (.advance 4 6 t194857)
theorem t173552_ok : checkTreeNode 12 85 13 [1,7,11,9,3,10,0,5,0,4,2] [] [] t173552 = true := by
  dsimp only [t173552, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t194857_ok]
  decide +kernel
def t173551 : CertTree := (.branch false t194854 [(5,t194855),(8,t194856)])
theorem t173551_ok : checkTreeNode 12 85 13 [1,7,10,9,3,0,11,5,0,4,2] [] [] t173551 = true := by
  dsimp only [t173551, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t194854_ok,t194855_ok,t194856_ok]
  decide +kernel
def t173550 : CertTree := (.conflictDup 1 3 8 10)
theorem t173550_ok : checkTreeNode 12 85 13 [1,7,9,0,3,11,10,5,12,4,2] [] [] t173550 = true := by
  decide +kernel
def t173549 : CertTree := (.conflictDup 3 5 6 8)
theorem t173549_ok : checkTreeNode 12 85 13 [1,7,9,12,3,11,10,5,0,4,2] [] [] t173549 = true := by
  decide +kernel
def t173548 : CertTree := (.dual 48 [(2,p 0x172d2816938949878c41852082902),(1,p 0xb96940949c68a41842082102),(2,p 0x5cb4a068841842082102),(3,p 0xb4a42908),(1,p 0x2108)] [])
theorem t173548_ok : checkTreeNode 12 85 13 [1,7,9,0,3,11,10,5,0,4,2] [12] [] t173548 = true := by
  decide +kernel
def t173547 : CertTree := (.conflictDup 1 3 8 10)
theorem t173547_ok : checkTreeNode 12 85 13 [1,7,9,11,3,0,10,5,12,4,2] [] [] t173547 = true := by
  decide +kernel
def t173546 : CertTree := (.conflictDup 4 6 6 8)
theorem t173546_ok : checkTreeNode 12 85 13 [1,7,9,11,3,12,10,5,0,4,2] [] [] t173546 = true := by
  decide +kernel
def t173545 : CertTree := (.dual 48 [(2,p 0xb96940b49c99062873103186),(1,p 0x5cb4a04a4e4473143188),(2,p 0x2e5a504473143188),(3,p 0x2d291e318a),(1,p 0x318c)] [])
theorem t173545_ok : checkTreeNode 12 85 13 [1,7,9,11,3,0,10,5,0,4,2] [12] [] t173545 = true := by
  decide +kernel
def t173544 : CertTree := (.conflictDup 1 3 8 10)
theorem t173544_ok : checkTreeNode 12 85 13 [1,7,9,11,3,10,0,5,12,4,2] [] [] t173544 = true := by
  decide +kernel
def t173543 : CertTree := (.conflictDup 0 3 6 8)
theorem t173543_ok : checkTreeNode 12 85 13 [1,7,9,11,3,10,12,5,0,4,2] [] [] t173543 = true := by
  decide +kernel
def t173542 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c8),(1,p 0x2e5a504c839839ca),(2,p 0x2e5a5044839839ca),(3,p 0x2d292239cc),(1,p 0x39ce)] [])
theorem t173542_ok : checkTreeNode 12 85 13 [1,7,9,11,3,10,0,5,0,4,2] [12] [] t173542 = true := by
  decide +kernel
def t139460 : CertTree := (.conflictDup 5 7 7 9)
theorem t139460_ok : checkTreeNode 12 85 12 [1,0,8,0,3,7,9,5,11,4,2] [] [] t139460 = true := by
  decide +kernel
def t139459 : CertTree := (.conflictDup 3 5 6 8)
theorem t139459_ok : checkTreeNode 12 85 12 [1,0,8,11,3,7,9,5,0,4,2] [] [] t139459 = true := by
  decide +kernel
def t139458 : CertTree := (.conflictDup 1 3 4 7)
theorem t139458_ok : checkTreeNode 12 85 12 [1,11,8,0,3,7,9,5,0,4,2] [] [] t139458 = true := by
  decide +kernel
def t139457 : CertTree := (.dual 48 [(2,p 0x2e5a502d2712930f1883162882),(1,p 0x172d2812938d1483122082),(2,p 0xb96940d1083122082),(3,p 0x5a5214840e1882),(1,p 0x10840a1082)] [])
theorem t139457_ok : checkTreeNode 12 85 12 [1,0,8,0,3,7,9,5,0,4,2] [11] [] t139457 = true := by
  decide +kernel
def t139456 : CertTree := (.branch false t173602 [(2,t173603),(3,t173604),(6,t173605)])
theorem t139456_ok : checkTreeNode 12 85 12 [1,8,0,0,3,7,0,5,11,4,2] [] [] t139456 = true := by
  dsimp only [t139456, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t173602_ok,t173603_ok,t173604_ok,t173605_ok]
  decide +kernel
def t139455 : CertTree := (.branch false t173598 [(2,t173599),(3,t173600),(8,t173601)])
theorem t139455_ok : checkTreeNode 12 85 12 [1,8,0,0,3,7,11,5,0,4,2] [] [] t139455 = true := by
  dsimp only [t139455, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t173598_ok,t173599_ok,t173600_ok,t173601_ok]
  decide +kernel
def t139454 : CertTree := (.branch false t173594 [(2,t173595),(6,t173596),(8,t173597)])
theorem t139454_ok : checkTreeNode 12 85 12 [1,8,0,11,3,7,0,5,0,4,2] [] [] t139454 = true := by
  dsimp only [t139454, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t173594_ok,t173595_ok,t173596_ok,t173597_ok]
  decide +kernel
def t139453 : CertTree := (.branch false t173590 [(3,t173591),(6,t173592),(8,t173593)])
theorem t139453_ok : checkTreeNode 12 85 12 [1,8,11,0,3,7,0,5,0,4,2] [] [] t139453 = true := by
  dsimp only [t139453, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t173590_ok,t173591_ok,t173592_ok,t173593_ok]
  decide +kernel
def t139452 : CertTree := (.dual 48 [(2,p 0xb96941724e610728f34518828c2),(1,p 0xb96941320e60e728d2c418820c2),(2,p 0xb96941120e60e728d24418820c2),(3,p 0xb4a488e730b1c318818c2),(1,p 0x739c2108)] [])
theorem t139452_ok : checkTreeNode 12 85 12 [1,8,0,0,3,7,0,5,0,4,2] [11] [] t139452 = true := by
  decide +kernel
def t139451 : CertTree := (.branch false t173586 [(2,t173587),(5,t173588),(6,t173589)])
theorem t139451_ok : checkTreeNode 12 85 12 [1,8,0,7,3,0,0,5,11,4,2] [] [] t139451 = true := by
  dsimp only [t139451, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t173586_ok,t173587_ok,t173588_ok,t173589_ok]
  decide +kernel
def t139450 : CertTree := (.branch false t173582 [(2,t173583),(5,t173584),(8,t173585)])
theorem t139450_ok : checkTreeNode 12 85 12 [1,8,0,7,3,0,11,5,0,4,2] [] [] t139450 = true := by
  dsimp only [t139450, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t173582_ok,t173583_ok,t173584_ok,t173585_ok]
  decide +kernel
def t139449 : CertTree := (.branch false t173578 [(2,t173579),(6,t173580),(8,t173581)])
theorem t139449_ok : checkTreeNode 12 85 12 [1,8,0,7,3,11,0,5,0,4,2] [] [] t139449 = true := by
  dsimp only [t139449, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t173578_ok,t173579_ok,t173580_ok,t173581_ok]
  decide +kernel
def t139448 : CertTree := (.branch false t173574 [(5,t173575),(6,t173576),(8,t173577)])
theorem t139448_ok : checkTreeNode 12 85 12 [1,8,11,7,3,0,0,5,0,4,2] [] [] t139448 = true := by
  dsimp only [t139448, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t173574_ok,t173575_ok,t173576_ok,t173577_ok]
  decide +kernel
def t139447 : CertTree := (.dual 48 [(2,p 0xb9694174c8314398834518828c2),(1,p 0xb96941344731431882c418820c2),(2,p 0xb969411447314318824418820c2),(3,p 0xb4a489e318a1c318818c2),(1,p 0x1e318c)] [])
theorem t139447_ok : checkTreeNode 12 85 12 [1,8,0,7,3,0,0,5,0,4,2] [11] [] t139447 = true := by
  decide +kernel
def t139446 : CertTree := (.conflictDup 0 3 8 11)
theorem t139446_ok : checkTreeNode 12 85 12 [1,9,7,0,3,0,8,5,11,4,2] [] [] t139446 = true := by
  decide +kernel
def t139445 : CertTree := (.branch false t173571 [(3,t173572),(8,t173573)])
theorem t139445_ok : checkTreeNode 12 85 12 [1,9,7,0,3,11,8,5,0,4,2] [] [] t139445 = true := by
  dsimp only [t139445, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t173571_ok,t173572_ok,t173573_ok]
  decide +kernel
def t139444 : CertTree := (.dual 9 [(1,p 0xb96940b49c89062873103186)] [])
theorem t139444_ok : checkTreeNode 12 85 12 [1,9,7,11,3,0,8,5,0,4,2] [] [] t139444 = true := by
  decide +kernel
def t139443 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e4c831478c41852082902),(1,p 0x5cb4a04a4e44731468a41842082102),(2,p 0x2e5a5044731468841842082102),(3,p 0x5a523c63142908),(1,p 0x63182108)] [])
theorem t139443_ok : checkTreeNode 12 85 12 [1,9,7,0,3,0,8,5,0,4,2] [11] [] t139443 = true := by
  decide +kernel
def t139442 : CertTree := (.branch false t173567 [(3,t173568),(6,t173569),(8,t173570)])
theorem t139442_ok : checkTreeNode 12 85 12 [1,9,7,0,3,8,0,5,0,4,2] [] [] t139442 = true := by
  dsimp only [t139442, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t173567_ok,t173568_ok,t173569_ok,t173570_ok]
  decide +kernel
def t139441 : CertTree := (.conflictDup 1 3 8 10)
theorem t139441_ok : checkTreeNode 12 85 12 [1,8,7,0,3,10,0,5,11,4,2] [] [] t139441 = true := by
  decide +kernel
def t139440 : CertTree := (.conflictDup 0 3 6 8)
theorem t139440_ok : checkTreeNode 12 85 12 [1,8,7,0,3,10,11,5,0,4,2] [] [] t139440 = true := by
  decide +kernel
def t139439 : CertTree := (.dual 6 [(1,p 0x2e5a5044839839ca)] [])
theorem t139439_ok : checkTreeNode 12 85 12 [1,8,7,11,3,10,0,5,0,4,2] [] [] t139439 = true := by
  decide +kernel
def t139438 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839478c41852082902),(1,p 0x5cb4a0990730739468a41842082102),(2,p 0x5cb4a0890730739468841842082102),(3,p 0x5a524473982908),(1,p 0x739c2108)] [])
theorem t139438_ok : checkTreeNode 12 85 12 [1,8,7,0,3,10,0,5,0,4,2] [11] [] t139438 = true := by
  decide +kernel
def t139437 : CertTree := (.conflictDup 4 7 7 11)
theorem t139437_ok : checkTreeNode 12 85 12 [1,7,0,0,3,10,9,5,11,4,2] [] [] t139437 = true := by
  decide +kernel
def t139436 : CertTree := (.conflictDup 3 5 6 8)
theorem t139436_ok : checkTreeNode 12 85 12 [1,7,0,11,3,10,9,5,0,4,2] [] [] t139436 = true := by
  decide +kernel
def t139435 : CertTree := (.conflictDup 0 3 5 7)
theorem t139435_ok : checkTreeNode 12 85 12 [1,7,11,0,3,10,9,5,0,4,2] [] [] t139435 = true := by
  decide +kernel
def t139434 : CertTree := (.dual 48 [(2,p 0x2e5a502d2712930f34518828c2),(1,p 0x172d2812938d2c418820c2),(2,p 0xb96940d24418820c2),(3,p 0x16948b1c318818c2),(1,p 0x2108)] [])
theorem t139434_ok : checkTreeNode 12 85 12 [1,7,0,0,3,10,9,5,0,4,2] [11] [] t139434 = true := by
  decide +kernel
def t139433 : CertTree := (.branch false t173564 [(2,t173565),(5,t173566)])
theorem t139433_ok : checkTreeNode 12 85 12 [1,7,0,10,3,0,9,5,11,4,2] [] [] t139433 = true := by
  dsimp only [t139433, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t173564_ok,t173565_ok,t173566_ok]
  decide +kernel
def t139432 : CertTree := (.conflictDup 4 6 6 8)
theorem t139432_ok : checkTreeNode 12 85 12 [1,7,0,10,3,11,9,5,0,4,2] [] [] t139432 = true := by
  decide +kernel
def t139431 : CertTree := (.branch false t173561 [(5,t173562),(8,t173563)])
theorem t139431_ok : checkTreeNode 12 85 12 [1,7,11,10,3,0,9,5,0,4,2] [] [] t139431 = true := by
  dsimp only [t139431, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t173561_ok,t173562_ok,t173563_ok]
  decide +kernel
def t139430 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e4c8314398834518828c2),(1,p 0x5cb4a04a4e44731431882c418820c2),(2,p 0x2e5a50447314318824418820c2),(3,p 0x2d291e318a1c318818c2),(1,p 0x318c)] [])
theorem t139430_ok : checkTreeNode 12 85 12 [1,7,0,10,3,0,9,5,0,4,2] [11] [] t139430 = true := by
  decide +kernel
def t139429 : CertTree := (.conflictDup 1 3 8 11)
theorem t139429_ok : checkTreeNode 12 85 12 [1,7,10,0,3,0,9,5,11,4,2] [] [] t139429 = true := by
  decide +kernel
def t139428 : CertTree := (.conflictDup 4 6 6 8)
theorem t139428_ok : checkTreeNode 12 85 12 [1,7,10,0,3,11,9,5,0,4,2] [] [] t139428 = true := by
  decide +kernel
def t139427 : CertTree := (.conflictDup 3 5 6 8)
theorem t139427_ok : checkTreeNode 12 85 12 [1,7,10,11,3,0,9,5,0,4,2] [] [] t139427 = true := by
  decide +kernel
def t139426 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e4c831478c41852082902),(1,p 0x5cb4a04a4e44731468a41842082102),(2,p 0x2e5a5044731468841842082102),(3,p 0x5a523c63142908),(1,p 0x63182108)] [])
theorem t139426_ok : checkTreeNode 12 85 12 [1,7,10,0,3,0,9,5,0,4,2] [11] [] t139426 = true := by
  decide +kernel
def t139425 : CertTree := (.conflictDup 6 8 8 11)
theorem t139425_ok : checkTreeNode 12 85 12 [1,7,0,0,3,9,11,5,10,4,2] [] [] t139425 = true := by
  decide +kernel
def t139424 : CertTree := (.conflictDup 3 5 8 10)
theorem t139424_ok : checkTreeNode 12 85 12 [1,7,0,11,3,9,0,5,10,4,2] [] [] t139424 = true := by
  decide +kernel
def t139423 : CertTree := (.conflictDup 0 3 7 10)
theorem t139423_ok : checkTreeNode 12 85 12 [1,7,11,0,3,9,0,5,10,4,2] [] [] t139423 = true := by
  decide +kernel
def t139422 : CertTree := (.dual 48 [(2,p 0x1724e610728f34518828c2),(1,p 0x1320e60e728d2c418820c2),(2,p 0x1120e60e728d24418820c2),(3,p 0x88e730b1c318818c2),(1,p 0x739c2108)] [])
theorem t139422_ok : checkTreeNode 12 85 12 [1,7,0,0,3,9,0,5,10,4,2] [11] [] t139422 = true := by
  decide +kernel
def t139421 : CertTree := (.conflictDup 6 8 8 10)
theorem t139421_ok : checkTreeNode 12 85 12 [1,7,0,0,3,9,10,5,11,4,2] [] [] t139421 = true := by
  decide +kernel
def t139420 : CertTree := (.advance 4 6 t173560)
theorem t139420_ok : checkTreeNode 12 85 12 [1,7,0,11,3,9,10,5,0,4,2] [] [] t139420 = true := by
  dsimp only [t139420, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t173560_ok]
  decide +kernel
def t139419 : CertTree := (.conflictDup 0 3 5 7)
theorem t139419_ok : checkTreeNode 12 85 12 [1,7,11,0,3,9,10,5,0,4,2] [] [] t139419 = true := by
  decide +kernel
def t139418 : CertTree := (.dual 48 [(2,p 0x2e5a502d2712930f34518828c2),(1,p 0x172d2812938d2c418820c2),(2,p 0xb96940d24418820c2),(3,p 0x16948b1c318818c2),(1,p 0x2108)] [])
theorem t139418_ok : checkTreeNode 12 85 12 [1,7,0,0,3,9,10,5,0,4,2] [11] [] t139418 = true := by
  decide +kernel
def t139417 : CertTree := (.conflictDup 3 6 7 11)
theorem t139417_ok : checkTreeNode 12 85 12 [1,7,0,10,3,9,0,5,11,4,2] [] [] t139417 = true := by
  decide +kernel
def t139416 : CertTree := (.advance 4 6 t173559)
theorem t139416_ok : checkTreeNode 12 85 12 [1,7,0,10,3,9,11,5,0,4,2] [] [] t139416 = true := by
  dsimp only [t139416, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t173559_ok]
  decide +kernel
def t139415 : CertTree := (.advance 4 6 t173558)
theorem t139415_ok : checkTreeNode 12 85 12 [1,7,11,10,3,9,0,5,0,4,2] [] [] t139415 = true := by
  dsimp only [t139415, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t173558_ok]
  decide +kernel
def t139414 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c834518828c2),(1,p 0x2e5a504c839839ca2c418820c2),(2,p 0x2e5a5044839839ca24418820c2),(3,p 0x2d292239cc1c318818c2),(1,p 0x39ce)] [])
theorem t139414_ok : checkTreeNode 12 85 12 [1,7,0,10,3,9,0,5,0,4,2] [11] [] t139414 = true := by
  decide +kernel
def t139413 : CertTree := (.conflictDup 1 3 8 11)
theorem t139413_ok : checkTreeNode 12 85 12 [1,7,10,0,3,9,0,5,11,4,2] [] [] t139413 = true := by
  decide +kernel
def t139412 : CertTree := (.advance 4 6 t173557)
theorem t139412_ok : checkTreeNode 12 85 12 [1,7,10,0,3,9,11,5,0,4,2] [] [] t139412 = true := by
  dsimp only [t139412, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t173557_ok]
  decide +kernel
def t139411 : CertTree := (.advance 4 6 t173556)
theorem t139411_ok : checkTreeNode 12 85 12 [1,7,10,11,3,9,0,5,0,4,2] [] [] t139411 = true := by
  dsimp only [t139411, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t173556_ok]
  decide +kernel
def t139410 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839478c41852082902),(1,p 0x5cb4a0990730739468a41842082102),(2,p 0x5cb4a0890730739468841842082102),(3,p 0x5a524473982908),(1,p 0x739c2108)] [])
theorem t139410_ok : checkTreeNode 12 85 12 [1,7,10,0,3,9,0,5,0,4,2] [11] [] t139410 = true := by
  decide +kernel
def t139409 : CertTree := (.conflictDup 6 8 8 11)
theorem t139409_ok : checkTreeNode 12 85 12 [1,7,0,9,3,0,11,5,10,4,2] [] [] t139409 = true := by
  decide +kernel
def t139408 : CertTree := (.conflictDup 4 6 8 10)
theorem t139408_ok : checkTreeNode 12 85 12 [1,7,0,9,3,11,0,5,10,4,2] [] [] t139408 = true := by
  decide +kernel
def t139407 : CertTree := (.conflictDup 0 3 7 10)
theorem t139407_ok : checkTreeNode 12 85 12 [1,7,11,9,3,0,0,5,10,4,2] [] [] t139407 = true := by
  decide +kernel
def t139406 : CertTree := (.dual 48 [(2,p 0x174c8314398834518828c2),(1,p 0x1344731431882c418820c2),(2,p 0x11447314318824418820c2),(3,p 0x89e318a1c318818c2),(1,p 0x1e318c)] [])
theorem t139406_ok : checkTreeNode 12 85 12 [1,7,0,9,3,0,0,5,10,4,2] [11] [] t139406 = true := by
  decide +kernel
def t139405 : CertTree := (.conflictDup 6 8 8 10)
theorem t139405_ok : checkTreeNode 12 85 12 [1,7,0,9,3,0,10,5,11,4,2] [] [] t139405 = true := by
  decide +kernel
def t139404 : CertTree := (.advance 3 5 t173555)
theorem t139404_ok : checkTreeNode 12 85 12 [1,7,0,9,3,11,10,5,0,4,2] [] [] t139404 = true := by
  dsimp only [t139404, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t173555_ok]
  decide +kernel
def t139403 : CertTree := (.advance 3 5 t173554)
theorem t139403_ok : checkTreeNode 12 85 12 [1,7,11,9,3,0,10,5,0,4,2] [] [] t139403 = true := by
  dsimp only [t139403, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t173554_ok]
  decide +kernel
def t139402 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e4c8314398834518828c2),(1,p 0x5cb4a04a4e44731431882c418820c2),(2,p 0x2e5a50447314318824418820c2),(3,p 0x2d291e318a1c318818c2),(1,p 0x318c)] [])
theorem t139402_ok : checkTreeNode 12 85 12 [1,7,0,9,3,0,10,5,0,4,2] [11] [] t139402 = true := by
  decide +kernel
def t139401 : CertTree := (.conflictDup 3 6 7 11)
theorem t139401_ok : checkTreeNode 12 85 12 [1,7,0,9,3,10,0,5,11,4,2] [] [] t139401 = true := by
  decide +kernel
def t139400 : CertTree := (.advance 3 5 t173553)
theorem t139400_ok : checkTreeNode 12 85 12 [1,7,0,9,3,10,11,5,0,4,2] [] [] t139400 = true := by
  dsimp only [t139400, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t173553_ok]
  decide +kernel
def t139399 : CertTree := (.advance 3 5 t173552)
theorem t139399_ok : checkTreeNode 12 85 12 [1,7,11,9,3,10,0,5,0,4,2] [] [] t139399 = true := by
  dsimp only [t139399, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t173552_ok]
  decide +kernel
def t139398 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c834518828c2),(1,p 0x2e5a504c839839ca2c418820c2),(2,p 0x2e5a5044839839ca24418820c2),(3,p 0x2d292239cc1c318818c2),(1,p 0x39ce)] [])
theorem t139398_ok : checkTreeNode 12 85 12 [1,7,0,9,3,10,0,5,0,4,2] [11] [] t139398 = true := by
  decide +kernel
def t139397 : CertTree := (.conflictDup 1 3 8 11)
theorem t139397_ok : checkTreeNode 12 85 12 [1,7,10,9,3,0,0,5,11,4,2] [] [] t139397 = true := by
  decide +kernel
def t139396 : CertTree := (.advance 3 5 t173551)
theorem t139396_ok : checkTreeNode 12 85 12 [1,7,10,9,3,0,11,5,0,4,2] [] [] t139396 = true := by
  dsimp only [t139396, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t173551_ok]
  decide +kernel
def t139395 : CertTree := (.dual 7 [(1,p 0x2e5a504c839841ca)] [])
theorem t139395_ok : checkTreeNode 12 85 12 [1,7,10,9,3,11,0,5,0,4,2] [] [] t139395 = true := by
  decide +kernel
def t139394 : CertTree := (.dual 48 [(2,p 0x172d282e99062873103186),(1,p 0xb9694134473143188),(2,p 0xb9694114473143188),(3,p 0xb4a489e318a),(1,p 0x1e318c)] [])
theorem t139394_ok : checkTreeNode 12 85 12 [1,7,10,9,3,0,0,5,0,4,2] [11] [] t139394 = true := by
  decide +kernel
def t139393 : CertTree := (.conflictDup 0 3 8 11)
theorem t139393_ok : checkTreeNode 12 85 12 [1,7,9,0,3,0,10,5,11,4,2] [] [] t139393 = true := by
  decide +kernel
def t139392 : CertTree := (.branch false t173548 [(3,t173549),(8,t173550)])
theorem t139392_ok : checkTreeNode 12 85 12 [1,7,9,0,3,11,10,5,0,4,2] [] [] t139392 = true := by
  dsimp only [t139392, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t173548_ok,t173549_ok,t173550_ok]
  decide +kernel
def t139391 : CertTree := (.branch false t173545 [(5,t173546),(8,t173547)])
theorem t139391_ok : checkTreeNode 12 85 12 [1,7,9,11,3,0,10,5,0,4,2] [] [] t139391 = true := by
  dsimp only [t139391, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t173545_ok,t173546_ok,t173547_ok]
  decide +kernel
def t139390 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e4c831478c41852082902),(1,p 0x5cb4a04a4e44731468a41842082102),(2,p 0x2e5a5044731468841842082102),(3,p 0x5a523c63142908),(1,p 0x63182108)] [])
theorem t139390_ok : checkTreeNode 12 85 12 [1,7,9,0,3,0,10,5,0,4,2] [11] [] t139390 = true := by
  decide +kernel
def t139389 : CertTree := (.conflictDup 0 3 8 11)
theorem t139389_ok : checkTreeNode 12 85 12 [1,7,9,0,3,10,0,5,11,4,2] [] [] t139389 = true := by
  decide +kernel
def t139388 : CertTree := (.conflictDup 1 3 6 8)
theorem t139388_ok : checkTreeNode 12 85 12 [1,7,9,0,3,10,11,5,0,4,2] [] [] t139388 = true := by
  decide +kernel
def t139387 : CertTree := (.branch false t173542 [(6,t173543),(8,t173544)])
theorem t139387_ok : checkTreeNode 12 85 12 [1,7,9,11,3,10,0,5,0,4,2] [] [] t139387 = true := by
  dsimp only [t139387, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t173542_ok,t173543_ok,t173544_ok]
  decide +kernel
def t139386 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839478c41852082902),(1,p 0x5cb4a0990730739468a41842082102),(2,p 0x5cb4a0890730739468841842082102),(3,p 0x5a524473982908),(1,p 0x739c2108)] [])
theorem t139386_ok : checkTreeNode 12 85 12 [1,7,9,0,3,10,0,5,0,4,2] [11] [] t139386 = true := by
  decide +kernel
def t139385 : CertTree := (.conflictDup 0 3 8 11)
theorem t139385_ok : checkTreeNode 12 85 12 [1,7,9,10,3,0,0,5,11,4,2] [] [] t139385 = true := by
  decide +kernel
def t139384 : CertTree := (.conflictDup 1 3 6 8)
theorem t139384_ok : checkTreeNode 12 85 12 [1,7,9,10,3,0,11,5,0,4,2] [] [] t139384 = true := by
  decide +kernel
def t139383 : CertTree := (.dual 7 [(1,p 0x2e5a504c839841ca)] [])
theorem t139383_ok : checkTreeNode 12 85 12 [1,7,9,10,3,11,0,5,0,4,2] [] [] t139383 = true := by
  decide +kernel
def t139382 : CertTree := (.dual 48 [(2,p 0x172d282e99062873103186),(1,p 0xb9694134473143188),(2,p 0xb9694114473143188),(3,p 0xb4a489e318a),(1,p 0x1e318c)] [])
theorem t139382_ok : checkTreeNode 12 85 12 [1,7,9,10,3,0,0,5,0,4,2] [11] [] t139382 = true := by
  decide +kernel
def t100727 : CertTree := (.branch false t139457 [(1,t139458),(3,t139459),(8,t139460)])
theorem t100727_ok : checkTreeNode 12 85 11 [1,0,8,0,3,7,9,5,0,4,2] [] [] t100727 = true := by
  dsimp only [t100727, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t139457_ok,t139458_ok,t139459_ok,t139460_ok]
  decide +kernel
def t100726 : CertTree := (.branch false t139452 [(2,t139453),(3,t139454),(6,t139455),(8,t139456)])
theorem t100726_ok : checkTreeNode 12 85 11 [1,8,0,0,3,7,0,5,0,4,2] [] [] t100726 = true := by
  dsimp only [t100726, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t139452_ok,t139453_ok,t139454_ok,t139455_ok,t139456_ok]
  decide +kernel
def t100725 : CertTree := (.branch false t139447 [(2,t139448),(5,t139449),(6,t139450),(8,t139451)])
theorem t100725_ok : checkTreeNode 12 85 11 [1,8,0,7,3,0,0,5,0,4,2] [] [] t100725 = true := by
  dsimp only [t100725, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t139447_ok,t139448_ok,t139449_ok,t139450_ok,t139451_ok]
  decide +kernel
def t100724 : CertTree := (.dual 48 [(2,p 0xf1883162882),(1,p 0xd1483122082),(2,p 0xd1083122082),(3,p 0x14840e1882),(1,p 0x10840a1082)] [])
theorem t100724_ok : checkTreeNode 12 85 11 [1,0,7,0,3,9,8,5,10,4,2] [] [] t100724 = true := by
  decide +kernel
def t100723 : CertTree := (.conflictDup 3 5 6 8)
theorem t100723_ok : checkTreeNode 12 85 11 [1,0,7,10,3,9,8,5,0,4,2] [] [] t100723 = true := by
  decide +kernel
def t100722 : CertTree := (.conflictDup 1 3 5 7)
theorem t100722_ok : checkTreeNode 12 85 11 [1,10,7,0,3,9,8,5,0,4,2] [] [] t100722 = true := by
  decide +kernel
def t100721 : CertTree := (.dual 48 [(2,p 0x2e5a502d2712930f1883162882),(1,p 0x172d2812938d1483122082),(2,p 0xb96940d1083122082),(3,p 0x5a5214840e1882),(1,p 0x10840a1082)] [])
theorem t100721_ok : checkTreeNode 12 85 11 [1,0,7,0,3,9,8,5,0,4,2] [10] [] t100721 = true := by
  decide +kernel
def t100720 : CertTree := (.branch false t139443 [(3,t139444),(5,t139445),(8,t139446)])
theorem t100720_ok : checkTreeNode 12 85 11 [1,9,7,0,3,0,8,5,0,4,2] [] [] t100720 = true := by
  dsimp only [t100720, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t139443_ok,t139444_ok,t139445_ok,t139446_ok]
  decide +kernel
def t100719 : CertTree := (.conflictDup 6 8 8 10)
theorem t100719_ok : checkTreeNode 12 85 11 [1,0,7,0,3,8,9,5,10,4,2] [] [] t100719 = true := by
  decide +kernel
def t100718 : CertTree := (.conflictDup 2 4 5 7)
theorem t100718_ok : checkTreeNode 12 85 11 [1,0,7,10,3,8,9,5,0,4,2] [] [] t100718 = true := by
  decide +kernel
def t100717 : CertTree := (.conflictDup 1 3 5 7)
theorem t100717_ok : checkTreeNode 12 85 11 [1,10,7,0,3,8,9,5,0,4,2] [] [] t100717 = true := by
  decide +kernel
def t100716 : CertTree := (.dual 48 [(2,p 0x2e5a502d2712930f1883162882),(1,p 0x172d2812938d1483122082),(2,p 0xb96940d1083122082),(3,p 0x5a5214840e1882),(1,p 0x10840a1082)] [])
theorem t100716_ok : checkTreeNode 12 85 11 [1,0,7,0,3,8,9,5,0,4,2] [10] [] t100716 = true := by
  decide +kernel
def t100715 : CertTree := (.advance 4 6 t139442)
theorem t100715_ok : checkTreeNode 12 85 11 [1,9,7,0,3,8,0,5,0,4,2] [] [] t100715 = true := by
  dsimp only [t100715, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t139442_ok]
  decide +kernel
def t100714 : CertTree := (.conflictDup 0 3 8 11)
theorem t100714_ok : checkTreeNode 12 85 11 [1,8,7,0,3,0,0,5,10,4,2] [] [] t100714 = true := by
  decide +kernel
def t100713 : CertTree := (.conflictDup 1 3 6 8)
theorem t100713_ok : checkTreeNode 12 85 11 [1,8,7,0,3,0,10,5,0,4,2] [] [] t100713 = true := by
  decide +kernel
def t100712 : CertTree := (.branch false t139438 [(3,t139439),(6,t139440),(8,t139441)])
theorem t100712_ok : checkTreeNode 12 85 11 [1,8,7,0,3,10,0,5,0,4,2] [] [] t100712 = true := by
  dsimp only [t100712, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t139438_ok,t139439_ok,t139440_ok,t139441_ok]
  decide +kernel
def t100711 : CertTree := (.dual 8 [(1,p 0x172d282a89062863103186)] [])
theorem t100711_ok : checkTreeNode 12 85 11 [1,8,7,10,3,0,0,5,0,4,2] [] [] t100711 = true := by
  decide +kernel
def t100710 : CertTree := (.dual 48 [(2,p 0xb9694174c831478c41852082902),(1,p 0xb96941344731468a41842082102),(2,p 0xb96941144731468841842082102),(3,p 0x1694913c63142908),(1,p 0x3c63182108)] [])
theorem t100710_ok : checkTreeNode 12 85 11 [1,8,7,0,3,0,0,5,0,4,2] [10] [] t100710 = true := by
  decide +kernel
def t100709 : CertTree := (.conflictDup 6 8 8 10)
theorem t100709_ok : checkTreeNode 12 85 11 [1,7,0,0,3,0,9,5,10,4,2] [] [] t100709 = true := by
  decide +kernel
def t100708 : CertTree := (.branch false t139434 [(2,t139435),(3,t139436),(8,t139437)])
theorem t100708_ok : checkTreeNode 12 85 11 [1,7,0,0,3,10,9,5,0,4,2] [] [] t100708 = true := by
  dsimp only [t100708, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t139434_ok,t139435_ok,t139436_ok,t139437_ok]
  decide +kernel
def t100707 : CertTree := (.branch false t139430 [(2,t139431),(5,t139432),(8,t139433)])
theorem t100707_ok : checkTreeNode 12 85 11 [1,7,0,10,3,0,9,5,0,4,2] [] [] t100707 = true := by
  dsimp only [t100707, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t139430_ok,t139431_ok,t139432_ok,t139433_ok]
  decide +kernel
def t100706 : CertTree := (.branch false t139426 [(3,t139427),(5,t139428),(8,t139429)])
theorem t100706_ok : checkTreeNode 12 85 11 [1,7,10,0,3,0,9,5,0,4,2] [] [] t100706 = true := by
  dsimp only [t100706, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t139426_ok,t139427_ok,t139428_ok,t139429_ok]
  decide +kernel
def t100705 : CertTree := (.dual 48 [(2,p 0xb96940b49c990628f34518828c2),(1,p 0xb96940949c88e628d2c418820c2),(2,p 0x5cb4a088e628d24418820c2),(3,p 0xb4a478c628b1c318818c2),(1,p 0x63182108)] [])
theorem t100705_ok : checkTreeNode 12 85 11 [1,7,0,0,3,0,9,5,0,4,2] [10] [] t100705 = true := by
  decide +kernel
def t100704 : CertTree := (.branch false t139422 [(2,t139423),(3,t139424),(6,t139425)])
theorem t100704_ok : checkTreeNode 12 85 11 [1,7,0,0,3,9,0,5,10,4,2] [] [] t100704 = true := by
  dsimp only [t100704, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t139422_ok,t139423_ok,t139424_ok,t139425_ok]
  decide +kernel
def t100703 : CertTree := (.branch false t139418 [(2,t139419),(3,t139420),(8,t139421)])
theorem t100703_ok : checkTreeNode 12 85 11 [1,7,0,0,3,9,10,5,0,4,2] [] [] t100703 = true := by
  dsimp only [t100703, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t139418_ok,t139419_ok,t139420_ok,t139421_ok]
  decide +kernel
def t100702 : CertTree := (.branch false t139414 [(2,t139415),(6,t139416),(8,t139417)])
theorem t100702_ok : checkTreeNode 12 85 11 [1,7,0,10,3,9,0,5,0,4,2] [] [] t100702 = true := by
  dsimp only [t100702, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t139414_ok,t139415_ok,t139416_ok,t139417_ok]
  decide +kernel
def t100701 : CertTree := (.branch false t139410 [(3,t139411),(6,t139412),(8,t139413)])
theorem t100701_ok : checkTreeNode 12 85 11 [1,7,10,0,3,9,0,5,0,4,2] [] [] t100701 = true := by
  dsimp only [t100701, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t139410_ok,t139411_ok,t139412_ok,t139413_ok]
  decide +kernel
def t100700 : CertTree := (.dual 48 [(2,p 0xb96941724e610728f34518828c2),(1,p 0xb96941320e60e728d2c418820c2),(2,p 0xb96941120e60e728d24418820c2),(3,p 0xb4a488e730b1c318818c2),(1,p 0x739c2108)] [])
theorem t100700_ok : checkTreeNode 12 85 11 [1,7,0,0,3,9,0,5,0,4,2] [10] [] t100700 = true := by
  decide +kernel
def t100699 : CertTree := (.branch false t139406 [(2,t139407),(5,t139408),(6,t139409)])
theorem t100699_ok : checkTreeNode 12 85 11 [1,7,0,9,3,0,0,5,10,4,2] [] [] t100699 = true := by
  dsimp only [t100699, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t139406_ok,t139407_ok,t139408_ok,t139409_ok]
  decide +kernel
def t100698 : CertTree := (.branch false t139402 [(2,t139403),(5,t139404),(8,t139405)])
theorem t100698_ok : checkTreeNode 12 85 11 [1,7,0,9,3,0,10,5,0,4,2] [] [] t100698 = true := by
  dsimp only [t100698, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t139402_ok,t139403_ok,t139404_ok,t139405_ok]
  decide +kernel
def t100697 : CertTree := (.branch false t139398 [(2,t139399),(6,t139400),(8,t139401)])
theorem t100697_ok : checkTreeNode 12 85 11 [1,7,0,9,3,10,0,5,0,4,2] [] [] t100697 = true := by
  dsimp only [t100697, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t139398_ok,t139399_ok,t139400_ok,t139401_ok]
  decide +kernel
def t100696 : CertTree := (.branch false t139394 [(5,t139395),(6,t139396),(8,t139397)])
theorem t100696_ok : checkTreeNode 12 85 11 [1,7,10,9,3,0,0,5,0,4,2] [] [] t100696 = true := by
  dsimp only [t100696, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t139394_ok,t139395_ok,t139396_ok,t139397_ok]
  decide +kernel
def t100695 : CertTree := (.dual 48 [(2,p 0xb9694174c8314398834518828c2),(1,p 0xb96941344731431882c418820c2),(2,p 0xb969411447314318824418820c2),(3,p 0xb4a489e318a1c318818c2),(1,p 0x1e318c)] [])
theorem t100695_ok : checkTreeNode 12 85 11 [1,7,0,9,3,0,0,5,0,4,2] [10] [] t100695 = true := by
  decide +kernel
def t100694 : CertTree := (.conflictDup 1 3 8 11)
theorem t100694_ok : checkTreeNode 12 85 11 [1,7,9,0,3,0,0,5,10,4,2] [] [] t100694 = true := by
  decide +kernel
def t100693 : CertTree := (.branch false t139390 [(3,t139391),(5,t139392),(8,t139393)])
theorem t100693_ok : checkTreeNode 12 85 11 [1,7,9,0,3,0,10,5,0,4,2] [] [] t100693 = true := by
  dsimp only [t100693, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t139390_ok,t139391_ok,t139392_ok,t139393_ok]
  decide +kernel
def t100692 : CertTree := (.branch false t139386 [(3,t139387),(6,t139388),(8,t139389)])
theorem t100692_ok : checkTreeNode 12 85 11 [1,7,9,0,3,10,0,5,0,4,2] [] [] t100692 = true := by
  dsimp only [t100692, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t139386_ok,t139387_ok,t139388_ok,t139389_ok]
  decide +kernel
def t100691 : CertTree := (.branch false t139382 [(5,t139383),(6,t139384),(8,t139385)])
theorem t100691_ok : checkTreeNode 12 85 11 [1,7,9,10,3,0,0,5,0,4,2] [] [] t100691 = true := by
  dsimp only [t100691, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t139382_ok,t139383_ok,t139384_ok,t139385_ok]
  decide +kernel
def t100690 : CertTree := (.dual 48 [(2,p 0xb9694174c831478c41852082902),(1,p 0xb96941344731468a41842082102),(2,p 0xb96941144731468841842082102),(3,p 0x1694913c63142908),(1,p 0x3c63182108)] [])
theorem t100690_ok : checkTreeNode 12 85 11 [1,7,9,0,3,0,0,5,0,4,2] [10] [] t100690 = true := by
  decide +kernel
def t62820 : CertTree := (.conflictDup 3 6 7 10)
theorem t62820_ok : checkTreeNode 12 85 10 [1,0,0,8,3,7,0,5,9,4,2] [] [] t62820 = true := by
  decide +kernel
def t62819 : CertTree := (.dual 9999 [(597,p 0x2e5a502d2716930b49489a3082),(149,p 0xb96940949c38e1882),(1194,p 0x38a1082)] [])
theorem t62819_ok : checkTreeNode 12 85 10 [1,0,0,8,3,7,9,5,0,4,2] [] [] t62819 = true := by
  decide +kernel
def t62818 : CertTree := (.dual 6 [(1,p 0x172d282241cc20e5122082)] [])
theorem t62818_ok : checkTreeNode 12 85 10 [1,0,9,8,3,7,0,5,0,4,2] [] [] t62818 = true := by
  decide +kernel
def t62817 : CertTree := (.conflictDup 0 2 4 6)
theorem t62817_ok : checkTreeNode 12 85 10 [1,9,0,8,3,7,0,5,0,4,2] [] [] t62817 = true := by
  decide +kernel
def t62816 : CertTree := (.dual 48 [(2,p 0xb96941724e61072873906962882),(1,p 0x5cb4a099073073945922082),(2,p 0x5cb4a089073073944922082),(3,p 0x5a5244739838e1882),(1,p 0x1ce70a1082)] [])
theorem t62816_ok : checkTreeNode 12 85 10 [1,0,0,8,3,7,0,5,0,4,2] [9] [] t62816 = true := by
  decide +kernel
def t62815 : CertTree := (.dual 8 [(1,p 0x111ce60e728d14830e1882),(1,p 0x111ce60e728b10830e1882)] [])
theorem t62815_ok : checkTreeNode 12 85 10 [1,0,8,0,3,7,0,5,9,4,2] [] [] t62815 = true := by
  decide +kernel
def t62814 : CertTree := (.advance 4 6 t100727)
theorem t62814_ok : checkTreeNode 12 85 10 [1,0,8,0,3,7,9,5,0,4,2] [] [] t62814 = true := by
  dsimp only [t62814, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t100727_ok]
  decide +kernel
def t62813 : CertTree := (.dual 6 [(1,p 0x172d282241cc20e5122082)] [])
theorem t62813_ok : checkTreeNode 12 85 10 [1,0,8,9,3,7,0,5,0,4,2] [] [] t62813 = true := by
  decide +kernel
def t62812 : CertTree := (.conflictDup 0 2 4 6)
theorem t62812_ok : checkTreeNode 12 85 10 [1,9,8,0,3,7,0,5,0,4,2] [] [] t62812 = true := by
  decide +kernel
def t62811 : CertTree := (.dual 48 [(2,p 0xb96941724e610728f1883162882),(1,p 0xb96941320e60e728d1483122082),(2,p 0xb96941120e60e728d1083122082),(3,p 0x2d292239cc14840e1882),(1,p 0x39ce10840a1082)] [])
theorem t62811_ok : checkTreeNode 12 85 10 [1,0,8,0,3,7,0,5,0,4,2] [9] [] t62811 = true := by
  decide +kernel
def t62810 : CertTree := (.advance 4 6 t100726)
theorem t62810_ok : checkTreeNode 12 85 10 [1,8,0,0,3,7,0,5,0,4,2] [] [] t62810 = true := by
  dsimp only [t62810, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t100726_ok]
  decide +kernel
def t62809 : CertTree := (.conflictDup 3 6 7 10)
theorem t62809_ok : checkTreeNode 12 85 10 [1,0,0,7,3,8,0,5,9,4,2] [] [] t62809 = true := by
  decide +kernel
def t62808 : CertTree := (.dual 9999 [(597,p 0x2e5a502d2716930b49489a3082),(149,p 0xb96940949c38e1882),(1194,p 0x38a1082)] [])
theorem t62808_ok : checkTreeNode 12 85 10 [1,0,0,7,3,8,9,5,0,4,2] [] [] t62808 = true := by
  decide +kernel
def t62807 : CertTree := (.dual 6 [(1,p 0x172d282241cc20e5122082)] [])
theorem t62807_ok : checkTreeNode 12 85 10 [1,0,9,7,3,8,0,5,0,4,2] [] [] t62807 = true := by
  decide +kernel
def t62806 : CertTree := (.conflictDup 0 2 3 5)
theorem t62806_ok : checkTreeNode 12 85 10 [1,9,0,7,3,8,0,5,0,4,2] [] [] t62806 = true := by
  decide +kernel
def t62805 : CertTree := (.dual 48 [(2,p 0xb96941724e61072873906962882),(1,p 0x5cb4a099073073945922082),(2,p 0x5cb4a089073073944922082),(3,p 0x5a5244739838e1882),(1,p 0x1ce70a1082)] [])
theorem t62805_ok : checkTreeNode 12 85 10 [1,0,0,7,3,8,0,5,0,4,2] [9] [] t62805 = true := by
  decide +kernel
def t62804 : CertTree := (.advance 3 5 t100725)
theorem t62804_ok : checkTreeNode 12 85 10 [1,8,0,7,3,0,0,5,0,4,2] [] [] t62804 = true := by
  dsimp only [t62804, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t100725_ok]
  decide +kernel
def t62803 : CertTree := (.conflictDup 6 8 8 10)
theorem t62803_ok : checkTreeNode 12 85 10 [1,0,7,0,3,0,8,5,9,4,2] [] [] t62803 = true := by
  decide +kernel
def t62802 : CertTree := (.branch false t100721 [(1,t100722),(3,t100723),(8,t100724)])
theorem t62802_ok : checkTreeNode 12 85 10 [1,0,7,0,3,9,8,5,0,4,2] [] [] t62802 = true := by
  dsimp only [t62802, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t100721_ok,t100722_ok,t100723_ok,t100724_ok]
  decide +kernel
def t62801 : CertTree := (.dual 10000 [(1111,p 0x5cb4a05a4e448314398818c3162882),(556,p 0xa1082)] [])
theorem t62801_ok : checkTreeNode 12 85 10 [1,0,7,9,3,0,8,5,0,4,2] [] [] t62801 = true := by
  decide +kernel
def t62800 : CertTree := (.advance 0 2 t100720)
theorem t62800_ok : checkTreeNode 12 85 10 [1,9,7,0,3,0,8,5,0,4,2] [] [] t62800 = true := by
  dsimp only [t62800, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t100720_ok]
  decide +kernel
def t62799 : CertTree := (.dual 48 [(2,p 0xb96940b49c990628f1883162882),(1,p 0xb96940949c88e628d1483122082),(2,p 0x5cb4a088e628d1083122082),(3,p 0x2d291e318a14840e1882),(1,p 0x318c10840a1082)] [])
theorem t62799_ok : checkTreeNode 12 85 10 [1,0,7,0,3,0,8,5,0,4,2] [9] [] t62799 = true := by
  decide +kernel
def t62798 : CertTree := (.dual 8 [(1,p 0x111ce60e728d14830e1882),(1,p 0x111ce60e728b10830e1882)] [])
theorem t62798_ok : checkTreeNode 12 85 10 [1,0,7,0,3,8,0,5,9,4,2] [] [] t62798 = true := by
  decide +kernel
def t62797 : CertTree := (.branch false t100716 [(1,t100717),(3,t100718),(8,t100719)])
theorem t62797_ok : checkTreeNode 12 85 10 [1,0,7,0,3,8,9,5,0,4,2] [] [] t62797 = true := by
  dsimp only [t62797, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t100716_ok,t100717_ok,t100718_ok,t100719_ok]
  decide +kernel
def t62796 : CertTree := (.dual 6 [(1,p 0x172d282241cc20e5122082)] [])
theorem t62796_ok : checkTreeNode 12 85 10 [1,0,7,9,3,8,0,5,0,4,2] [] [] t62796 = true := by
  decide +kernel
def t62795 : CertTree := (.advance 0 2 t100715)
theorem t62795_ok : checkTreeNode 12 85 10 [1,9,7,0,3,8,0,5,0,4,2] [] [] t62795 = true := by
  dsimp only [t62795, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t100715_ok]
  decide +kernel
def t62794 : CertTree := (.dual 48 [(2,p 0xb96941724e610728f1883162882),(1,p 0xb96941320e60e728d1483122082),(2,p 0xb96941120e60e728d1083122082),(3,p 0x2d292239cc14840e1882),(1,p 0x39ce10840a1082)] [])
theorem t62794_ok : checkTreeNode 12 85 10 [1,0,7,0,3,8,0,5,0,4,2] [9] [] t62794 = true := by
  decide +kernel
def t62793 : CertTree := (.branch false t100710 [(3,t100711),(5,t100712),(6,t100713),(8,t100714)])
theorem t62793_ok : checkTreeNode 12 85 10 [1,8,7,0,3,0,0,5,0,4,2] [] [] t62793 = true := by
  dsimp only [t62793, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t100710_ok,t100711_ok,t100712_ok,t100713_ok,t100714_ok]
  decide +kernel
def t62792 : CertTree := (.dual 10 [(1,p 0x2678c628b2c318818c2),(1,p 0x2268c628b1c318818c2),(2,p 0x44d18c51618c6)] [])
theorem t62792_ok : checkTreeNode 12 85 10 [1,7,0,0,3,0,0,5,9,4,2] [] [] t62792 = true := by
  decide +kernel
def t62791 : CertTree := (.branch false t100705 [(2,t100706),(3,t100707),(5,t100708),(8,t100709)])
theorem t62791_ok : checkTreeNode 12 85 10 [1,7,0,0,3,0,9,5,0,4,2] [] [] t62791 = true := by
  dsimp only [t62791, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t100705_ok,t100706_ok,t100707_ok,t100708_ok,t100709_ok]
  decide +kernel
def t62790 : CertTree := (.branch false t100700 [(2,t100701),(3,t100702),(6,t100703),(8,t100704)])
theorem t62790_ok : checkTreeNode 12 85 10 [1,7,0,0,3,9,0,5,0,4,2] [] [] t62790 = true := by
  dsimp only [t62790, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t100700_ok,t100701_ok,t100702_ok,t100703_ok,t100704_ok]
  decide +kernel
def t62789 : CertTree := (.branch false t100695 [(2,t100696),(5,t100697),(6,t100698),(8,t100699)])
theorem t62789_ok : checkTreeNode 12 85 10 [1,7,0,9,3,0,0,5,0,4,2] [] [] t62789 = true := by
  dsimp only [t62789, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t100695_ok,t100696_ok,t100697_ok,t100698_ok,t100699_ok]
  decide +kernel
def t62788 : CertTree := (.branch false t100690 [(3,t100691),(5,t100692),(6,t100693),(8,t100694)])
theorem t62788_ok : checkTreeNode 12 85 10 [1,7,9,0,3,0,0,5,0,4,2] [] [] t62788 = true := by
  dsimp only [t62788, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t100690_ok,t100691_ok,t100692_ok,t100693_ok,t100694_ok]
  decide +kernel
def t62787 : CertTree := (.dual 48 [(2,p 0x172d282e990628f34518828c2),(1,p 0x172d282688e628d2c418820c2),(2,p 0x172d282288e628d24418820c2),(3,p 0x2d292278c628b1c318818c2),(1,p 0x3c63182108)] [])
theorem t62787_ok : checkTreeNode 12 85 10 [1,7,0,0,3,0,0,5,0,4,2] [9] [] t62787 = true := by
  decide +kernel
def t33478 : CertTree := (.dual 4 [(1,p 0x2239cc1ce51a48e1882)] [])
theorem t33478_ok : checkTreeNode 12 85 9 [1,0,0,0,3,7,0,5,8,4,2] [] [] t33478 = true := by
  decide +kernel
def t33477 : CertTree := (.dual 10005 [(667,p 0xb96940b49c5a4c2d252279a3082),(1333,p 0x38a1082),(333,p 0xa1082)] [])
theorem t33477_ok : checkTreeNode 12 85 9 [1,0,0,0,3,7,8,5,0,4,2] [] [] t33477 = true := by
  decide +kernel
def t33476 : CertTree := (.branch false t62816 [(1,t62817),(2,t62818),(6,t62819),(8,t62820)])
theorem t33476_ok : checkTreeNode 12 85 9 [1,0,0,8,3,7,0,5,0,4,2] [] [] t33476 = true := by
  dsimp only [t33476, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t62816_ok,t62817_ok,t62818_ok,t62819_ok,t62820_ok]
  decide +kernel
def t33475 : CertTree := (.branch false t62811 [(1,t62812),(3,t62813),(6,t62814),(8,t62815)])
theorem t33475_ok : checkTreeNode 12 85 9 [1,0,8,0,3,7,0,5,0,4,2] [] [] t33475 = true := by
  dsimp only [t33475, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t62811_ok,t62812_ok,t62813_ok,t62814_ok,t62815_ok]
  decide +kernel
def t33474 : CertTree := (.advance 0 2 t62810)
theorem t33474_ok : checkTreeNode 12 85 9 [1,8,0,0,3,7,0,5,0,4,2] [] [] t33474 = true := by
  dsimp only [t33474, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t62810_ok]
  decide +kernel
def t33473 : CertTree := (.dual 48 [(2,p 0x172d282e49cc20e51e6962882),(1,p 0x172d282641cc1ce51a5922082),(2,p 0x172d282241cc1ce51a4922082),(3,p 0x1694911ce61638e1882),(1,p 0x39ce10840a1082)] [])
theorem t33473_ok : checkTreeNode 12 85 9 [1,0,0,0,3,7,0,5,0,4,2] [8] [] t33473 = true := by
  decide +kernel
def t33472 : CertTree := (.dual 4 [(1,p 0x2268c628631048a1082),(1,p 0x44631848a1082)] [])
theorem t33472_ok : checkTreeNode 12 85 9 [1,0,0,7,3,0,0,5,8,4,2] [] [] t33472 = true := by
  decide +kernel
def t33471 : CertTree := (.dual 9 [(1,p 0xb96940b49c89062883105962882)] [])
theorem t33471_ok : checkTreeNode 12 85 9 [1,0,0,7,3,0,8,5,0,4,2] [] [] t33471 = true := by
  decide +kernel
def t33470 : CertTree := (.branch false t62805 [(1,t62806),(2,t62807),(6,t62808),(8,t62809)])
theorem t33470_ok : checkTreeNode 12 85 9 [1,0,0,7,3,8,0,5,0,4,2] [] [] t33470 = true := by
  dsimp only [t33470, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t62805_ok,t62806_ok,t62807_ok,t62808_ok,t62809_ok]
  decide +kernel
def t33469 : CertTree := (.dual 16 [(1,p 0xb969417448314318818c3162882),(1,p 0xb969413448314318818c3162882)] [])
theorem t33469_ok : checkTreeNode 12 85 9 [1,0,8,7,3,0,0,5,0,4,2] [] [] t33469 = true := by
  decide +kernel
def t33468 : CertTree := (.advance 0 2 t62804)
theorem t33468_ok : checkTreeNode 12 85 9 [1,8,0,7,3,0,0,5,0,4,2] [] [] t33468 = true := by
  dsimp only [t33468, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t62804_ok]
  decide +kernel
def t33467 : CertTree := (.dual 48 [(2,p 0x172d282e99062873106962882),(1,p 0x172d282688e62863105922082),(2,p 0x172d282288e62863104922082),(3,p 0x1694913c631438e1882),(1,p 0xf18c60a1082)] [])
theorem t33467_ok : checkTreeNode 12 85 9 [1,0,0,7,3,0,0,5,0,4,2] [8] [] t33467 = true := by
  decide +kernel
def t33466 : CertTree := (.dual 10000 [(909,p 0x2678e628d14830e1882),(909,p 0x2278e628b14830e1882),(227,p 0x2278c628b14830e1882),(228,p 0x89e318a14840e1882),(227,p 0x89a318a14840e1882)] [])
theorem t33466_ok : checkTreeNode 12 85 9 [1,0,7,0,3,0,0,5,8,4,2] [] [] t33466 = true := by
  decide +kernel
def t33465 : CertTree := (.branch false t62799 [(1,t62800),(3,t62801),(5,t62802),(8,t62803)])
theorem t33465_ok : checkTreeNode 12 85 9 [1,0,7,0,3,0,8,5,0,4,2] [] [] t33465 = true := by
  dsimp only [t33465, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t62799_ok,t62800_ok,t62801_ok,t62802_ok,t62803_ok]
  decide +kernel
def t33464 : CertTree := (.branch false t62794 [(1,t62795),(3,t62796),(6,t62797),(8,t62798)])
theorem t33464_ok : checkTreeNode 12 85 9 [1,0,7,0,3,8,0,5,0,4,2] [] [] t33464 = true := by
  dsimp only [t33464, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t62794_ok,t62795_ok,t62796_ok,t62797_ok,t62798_ok]
  decide +kernel
def t33463 : CertTree := (.dual 16 [(1,p 0xb969417448314318818c3162882),(1,p 0xb969413448314318818c3162882)] [])
theorem t33463_ok : checkTreeNode 12 85 9 [1,0,7,8,3,0,0,5,0,4,2] [] [] t33463 = true := by
  decide +kernel
def t33462 : CertTree := (.advance 0 2 t62793)
theorem t33462_ok : checkTreeNode 12 85 9 [1,8,7,0,3,0,0,5,0,4,2] [] [] t33462 = true := by
  dsimp only [t33462, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t62793_ok]
  decide +kernel
def t33461 : CertTree := (.dual 48 [(2,p 0x172d282e990628f1883162882),(1,p 0x172d282688e628d1483122082),(2,p 0x172d282288e628d1083122082),(3,p 0xb4a489e318a14840e1882),(1,p 0x1e318c10840a1082)] [])
theorem t33461_ok : checkTreeNode 12 85 9 [1,0,7,0,3,0,0,5,0,4,2] [8] [] t33461 = true := by
  decide +kernel
def t33460 : CertTree := (.branch false t62787 [(2,t62788),(3,t62789),(5,t62790),(6,t62791),(8,t62792)])
theorem t33460_ok : checkTreeNode 12 85 9 [1,7,0,0,3,0,0,5,0,4,2] [] [] t33460 = true := by
  dsimp only [t33460, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t62787_ok,t62788_ok,t62789_ok,t62790_ok,t62791_ok,t62792_ok]
  decide +kernel
def t16827 : CertTree := (.branch false t33473 [(1,t33474),(2,t33475),(3,t33476),(6,t33477),(8,t33478)])
theorem t16827_ok : checkTreeNode 12 85 8 [1,0,0,0,3,7,0,5,0,4,2] [] [] t16827 = true := by
  dsimp only [t16827, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t33473_ok,t33474_ok,t33475_ok,t33476_ok,t33477_ok,t33478_ok]
  decide +kernel
def t16826 : CertTree := (.branch false t33467 [(1,t33468),(2,t33469),(5,t33470),(6,t33471),(8,t33472)])
theorem t16826_ok : checkTreeNode 12 85 8 [1,0,0,7,3,0,0,5,0,4,2] [] [] t16826 = true := by
  dsimp only [t16826, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t33467_ok,t33468_ok,t33469_ok,t33470_ok,t33471_ok,t33472_ok]
  decide +kernel
def t16825 : CertTree := (.branch false t33461 [(1,t33462),(3,t33463),(5,t33464),(6,t33465),(8,t33466)])
theorem t16825_ok : checkTreeNode 12 85 8 [1,0,7,0,3,0,0,5,0,4,2] [] [] t16825 = true := by
  dsimp only [t16825, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t33461_ok,t33462_ok,t33463_ok,t33464_ok,t33465_ok,t33466_ok]
  decide +kernel
def t16824 : CertTree := (.advance 0 2 t33460)
theorem t16824_ok : checkTreeNode 12 85 8 [1,7,0,0,3,0,0,5,0,4,2] [] [] t16824 = true := by
  dsimp only [t16824, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t33460_ok]
  decide +kernel
end Pure12L85
