import Pure12L85C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000

namespace Pure12L85
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge
open LeapsInBounds.Golomb
def t203537 : CertTree := (.conflictDup 6 8 8 10)
theorem t203537_ok : checkTreeNode 12 85 15 [1,8,4,0,11,7,10,6,14,2,3] [] [] t203537 = true := by
  decide +kernel
def t203536 : CertTree := (.conflictDup 2 4 4 6)
theorem t203536_ok : checkTreeNode 12 85 15 [1,8,4,14,11,7,10,6,0,2,3] [] [] t203536 = true := by
  decide +kernel
def t203535 : CertTree := (.dual 48 [(2,p 0x172d2816938949878c41852082902),(1,p 0xb96940949c68a41842082102),(2,p 0x5cb4a068841842082102),(3,p 0xb4a42908),(1,p 0x2108)] [])
theorem t203535_ok : checkTreeNode 12 85 15 [1,8,4,0,11,7,10,6,0,2,3] [14] [] t203535 = true := by
  decide +kernel
def t203534 : CertTree := (.conflictDup 2 5 7 11)
theorem t203534_ok : checkTreeNode 12 85 15 [1,8,4,11,10,7,0,6,14,2,3] [] [] t203534 = true := by
  decide +kernel
def t203533 : CertTree := (.conflictDup 3 5 5 7)
theorem t203533_ok : checkTreeNode 12 85 15 [1,8,4,11,10,7,14,6,0,2,3] [] [] t203533 = true := by
  decide +kernel
def t203532 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c8),(1,p 0x2e5a504c839839ca),(2,p 0x2e5a5044839839ca),(3,p 0x2d292239cc),(1,p 0x39ce)] [])
theorem t203532_ok : checkTreeNode 12 85 15 [1,8,4,11,10,7,0,6,0,2,3] [14] [] t203532 = true := by
  decide +kernel
def t203531 : CertTree := (.conflictDup 6 8 8 10)
theorem t203531_ok : checkTreeNode 12 85 15 [1,8,4,0,7,11,10,6,14,2,3] [] [] t203531 = true := by
  decide +kernel
def t203530 : CertTree := (.conflictDup 0 4 5 8)
theorem t203530_ok : checkTreeNode 12 85 15 [1,8,4,14,7,11,10,6,0,2,3] [] [] t203530 = true := by
  decide +kernel
def t203529 : CertTree := (.dual 48 [(2,p 0x172d2816938949878c41852082902),(1,p 0xb96940949c68a41842082102),(2,p 0x5cb4a068841842082102),(3,p 0xb4a42908),(1,p 0x2108)] [])
theorem t203529_ok : checkTreeNode 12 85 15 [1,8,4,0,7,11,10,6,0,2,3] [14] [] t203529 = true := by
  decide +kernel
def t203528 : CertTree := (.conflictDup 6 8 8 10)
theorem t203528_ok : checkTreeNode 12 85 15 [1,8,4,11,7,0,10,6,14,2,3] [] [] t203528 = true := by
  decide +kernel
def t203527 : CertTree := (.conflictDup 1 5 5 8)
theorem t203527_ok : checkTreeNode 12 85 15 [1,8,4,11,7,14,10,6,0,2,3] [] [] t203527 = true := by
  decide +kernel
def t203526 : CertTree := (.dual 48 [(2,p 0xb96940b49c99062873103186),(1,p 0x5cb4a04a4e4473143188),(2,p 0x2e5a504473143188),(3,p 0x2d291e318a),(1,p 0x318c)] [])
theorem t203526_ok : checkTreeNode 12 85 15 [1,8,4,11,7,0,10,6,0,2,3] [14] [] t203526 = true := by
  decide +kernel
def t203525 : CertTree := (.conflictDup 6 8 8 10)
theorem t203525_ok : checkTreeNode 12 85 15 [1,7,4,0,9,13,10,6,14,2,3] [] [] t203525 = true := by
  decide +kernel
def t203524 : CertTree := (.conflictDup 3 5 5 7)
theorem t203524_ok : checkTreeNode 12 85 15 [1,7,4,14,9,13,10,6,0,2,3] [] [] t203524 = true := by
  decide +kernel
def t203523 : CertTree := (.dual 48 [(2,p 0x172d2816938949878c41852082902),(1,p 0xb96940949c68a41842082102),(2,p 0x5cb4a068841842082102),(3,p 0xb4a42908),(1,p 0x2108)] [])
theorem t203523_ok : checkTreeNode 12 85 15 [1,7,4,0,9,13,10,6,0,2,3] [14] [] t203523 = true := by
  decide +kernel
def t191030 : CertTree := (.branch false t203535 [(3,t203536),(8,t203537)])
theorem t191030_ok : checkTreeNode 12 85 14 [1,8,4,0,11,7,10,6,0,2,3] [] [] t191030 = true := by
  dsimp only [t191030, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t203535_ok,t203536_ok,t203537_ok]
  decide +kernel
def t191029 : CertTree := (.branch false t203532 [(6,t203533),(8,t203534)])
theorem t191029_ok : checkTreeNode 12 85 14 [1,8,4,11,10,7,0,6,0,2,3] [] [] t191029 = true := by
  dsimp only [t191029, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t203532_ok,t203533_ok,t203534_ok]
  decide +kernel
def t191028 : CertTree := (.branch false t203529 [(3,t203530),(8,t203531)])
theorem t191028_ok : checkTreeNode 12 85 14 [1,8,4,0,7,11,10,6,0,2,3] [] [] t191028 = true := by
  dsimp only [t191028, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t203529_ok,t203530_ok,t203531_ok]
  decide +kernel
def t191027 : CertTree := (.branch false t203526 [(5,t203527),(8,t203528)])
theorem t191027_ok : checkTreeNode 12 85 14 [1,8,4,11,7,0,10,6,0,2,3] [] [] t191027 = true := by
  dsimp only [t191027, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t203526_ok,t203527_ok,t203528_ok]
  decide +kernel
def t191026 : CertTree := (.conflictDup 4 6 7 9)
theorem t191026_ok : checkTreeNode 12 85 14 [1,7,4,0,10,9,0,6,13,2,3] [] [] t191026 = true := by
  decide +kernel
def t191025 : CertTree := (.conflictDup 4 6 6 8)
theorem t191025_ok : checkTreeNode 12 85 14 [1,7,4,0,10,9,13,6,0,2,3] [] [] t191025 = true := by
  decide +kernel
def t191024 : CertTree := (.dual 6 [(1,p 0x172d282241cc)] [])
theorem t191024_ok : checkTreeNode 12 85 14 [1,7,4,13,10,9,0,6,0,2,3] [] [] t191024 = true := by
  decide +kernel
def t191023 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839478c41852082902),(1,p 0x5cb4a0990730739468a41842082102),(2,p 0x5cb4a0890730739468841842082102),(3,p 0x5a524473982908),(1,p 0x739c2108)] [])
theorem t191023_ok : checkTreeNode 12 85 14 [1,7,4,0,10,9,0,6,0,2,3] [13] [] t191023 = true := by
  decide +kernel
def t191022 : CertTree := (.dual 6 [(1,p 0x3c631458a41842082102)] [])
theorem t191022_ok : checkTreeNode 12 85 14 [1,7,4,0,9,0,10,6,13,2,3] [] [] t191022 = true := by
  decide +kernel
def t191021 : CertTree := (.branch false t203523 [(3,t203524),(8,t203525)])
theorem t191021_ok : checkTreeNode 12 85 14 [1,7,4,0,9,13,10,6,0,2,3] [] [] t191021 = true := by
  dsimp only [t191021, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t203523_ok,t203524_ok,t203525_ok]
  decide +kernel
def t191020 : CertTree := (.dual 2 [(1,p 0xa4a4318c)] [])
theorem t191020_ok : checkTreeNode 12 85 14 [1,7,4,13,9,0,10,6,0,2,3] [] [] t191020 = true := by
  decide +kernel
def t191019 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e4c831478c41852082902),(1,p 0x5cb4a04a4e44731468a41842082102),(2,p 0x2e5a5044731468841842082102),(3,p 0x5a523c63142908),(1,p 0x63182108)] [])
theorem t191019_ok : checkTreeNode 12 85 14 [1,7,4,0,9,0,10,6,0,2,3] [13] [] t191019 = true := by
  decide +kernel
def t191018 : CertTree := (.conflictDup 4 6 7 9)
theorem t191018_ok : checkTreeNode 12 85 14 [1,7,4,0,9,10,0,6,13,2,3] [] [] t191018 = true := by
  decide +kernel
def t191017 : CertTree := (.conflictDup 4 6 6 8)
theorem t191017_ok : checkTreeNode 12 85 14 [1,7,4,0,9,10,13,6,0,2,3] [] [] t191017 = true := by
  decide +kernel
def t191016 : CertTree := (.dual 6 [(1,p 0x172d282241cc)] [])
theorem t191016_ok : checkTreeNode 12 85 14 [1,7,4,13,9,10,0,6,0,2,3] [] [] t191016 = true := by
  decide +kernel
def t191015 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839478c41852082902),(1,p 0x5cb4a0990730739468a41842082102),(2,p 0x5cb4a0890730739468841842082102),(3,p 0x5a524473982908),(1,p 0x739c2108)] [])
theorem t191015_ok : checkTreeNode 12 85 14 [1,7,4,0,9,10,0,6,0,2,3] [13] [] t191015 = true := by
  decide +kernel
def t166097 : CertTree := (.conflictDup 4 6 8 11)
theorem t166097_ok : checkTreeNode 12 85 13 [1,10,4,0,8,9,7,6,12,2,3] [] [] t166097 = true := by
  decide +kernel
def t166096 : CertTree := (.conflictDup 2 4 5 7)
theorem t166096_ok : checkTreeNode 12 85 13 [1,10,4,12,8,9,7,6,0,2,3] [] [] t166096 = true := by
  decide +kernel
def t166095 : CertTree := (.dual 48 [(2,p 0x172d2816938949878c41852082902),(1,p 0xb96940949c68a41842082102),(2,p 0x5cb4a068841842082102),(3,p 0xb4a42908),(1,p 0x2108)] [])
theorem t166095_ok : checkTreeNode 12 85 13 [1,10,4,0,8,9,7,6,0,2,3] [12] [] t166095 = true := by
  decide +kernel
def t166094 : CertTree := (.conflictDup 6 8 8 11)
theorem t166094_ok : checkTreeNode 12 85 13 [1,9,4,0,8,7,11,6,12,2,3] [] [] t166094 = true := by
  decide +kernel
def t166093 : CertTree := (.conflictDup 2 5 5 8)
theorem t166093_ok : checkTreeNode 12 85 13 [1,9,4,12,8,7,11,6,0,2,3] [] [] t166093 = true := by
  decide +kernel
def t166092 : CertTree := (.dual 48 [(2,p 0x172d2816938949878c41852082902),(1,p 0xb96940949c68a41842082102),(2,p 0x5cb4a068841842082102),(3,p 0xb4a42908),(1,p 0x2108)] [])
theorem t166092_ok : checkTreeNode 12 85 13 [1,9,4,0,8,7,11,6,0,2,3] [12] [] t166092 = true := by
  decide +kernel
def t166091 : CertTree := (.advance 0 3 t191030)
theorem t166091_ok : checkTreeNode 12 85 13 [1,8,4,0,11,7,10,6,0,2,3] [] [] t166091 = true := by
  dsimp only [t166091, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t191030_ok]
  decide +kernel
def t166090 : CertTree := (.advance 0 3 t191029)
theorem t166090_ok : checkTreeNode 12 85 13 [1,8,4,11,10,7,0,6,0,2,3] [] [] t166090 = true := by
  dsimp only [t166090, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t191029_ok]
  decide +kernel
def t166089 : CertTree := (.conflictDup 6 8 8 11)
theorem t166089_ok : checkTreeNode 12 85 13 [1,9,4,0,7,8,11,6,12,2,3] [] [] t166089 = true := by
  decide +kernel
def t166088 : CertTree := (.conflictDup 1 4 5 8)
theorem t166088_ok : checkTreeNode 12 85 13 [1,9,4,12,7,8,11,6,0,2,3] [] [] t166088 = true := by
  decide +kernel
def t166087 : CertTree := (.dual 48 [(2,p 0x172d2816938949878c41852082902),(1,p 0xb96940949c68a41842082102),(2,p 0x5cb4a068841842082102),(3,p 0xb4a42908),(1,p 0x2108)] [])
theorem t166087_ok : checkTreeNode 12 85 13 [1,9,4,0,7,8,11,6,0,2,3] [12] [] t166087 = true := by
  decide +kernel
def t166086 : CertTree := (.advance 0 3 t191028)
theorem t166086_ok : checkTreeNode 12 85 13 [1,8,4,0,7,11,10,6,0,2,3] [] [] t166086 = true := by
  dsimp only [t166086, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t191028_ok]
  decide +kernel
def t166085 : CertTree := (.advance 0 3 t191027)
theorem t166085_ok : checkTreeNode 12 85 13 [1,8,4,11,7,0,10,6,0,2,3] [] [] t166085 = true := by
  dsimp only [t166085, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t191027_ok]
  decide +kernel
def t166084 : CertTree := (.branch false t191023 [(3,t191024),(6,t191025),(8,t191026)])
theorem t166084_ok : checkTreeNode 12 85 13 [1,7,4,0,10,9,0,6,0,2,3] [] [] t166084 = true := by
  dsimp only [t166084, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t191023_ok,t191024_ok,t191025_ok,t191026_ok]
  decide +kernel
def t166083 : CertTree := (.branch false t191019 [(3,t191020),(5,t191021),(8,t191022)])
theorem t166083_ok : checkTreeNode 12 85 13 [1,7,4,0,9,0,10,6,0,2,3] [] [] t166083 = true := by
  dsimp only [t166083, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t191019_ok,t191020_ok,t191021_ok,t191022_ok]
  decide +kernel
def t166082 : CertTree := (.branch false t191015 [(3,t191016),(6,t191017),(8,t191018)])
theorem t166082_ok : checkTreeNode 12 85 13 [1,7,4,0,9,10,0,6,0,2,3] [] [] t166082 = true := by
  dsimp only [t166082, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t191015_ok,t191016_ok,t191017_ok,t191018_ok]
  decide +kernel
def t130048 : CertTree := (.branch false t166095 [(3,t166096),(8,t166097)])
theorem t130048_ok : checkTreeNode 12 85 12 [1,10,4,0,8,9,7,6,0,2,3] [] [] t130048 = true := by
  dsimp only [t130048, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t166095_ok,t166096_ok,t166097_ok]
  decide +kernel
def t130047 : CertTree := (.conflictDup 1 3 8 10)
theorem t130047_ok : checkTreeNode 12 85 12 [1,9,4,0,8,7,0,6,11,2,3] [] [] t130047 = true := by
  decide +kernel
def t130046 : CertTree := (.branch false t166092 [(3,t166093),(8,t166094)])
theorem t130046_ok : checkTreeNode 12 85 12 [1,9,4,0,8,7,11,6,0,2,3] [] [] t130046 = true := by
  dsimp only [t130046, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t166092_ok,t166093_ok,t166094_ok]
  decide +kernel
def t130045 : CertTree := (.conflictDup 2 4 4 6)
theorem t130045_ok : checkTreeNode 12 85 12 [1,9,4,11,8,7,0,6,0,2,3] [] [] t130045 = true := by
  decide +kernel
def t130044 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839478c41852082902),(1,p 0x5cb4a0990730739468a41842082102),(2,p 0x5cb4a0890730739468841842082102),(3,p 0x5a524473982908),(1,p 0x739c2108)] [])
theorem t130044_ok : checkTreeNode 12 85 12 [1,9,4,0,8,7,0,6,0,2,3] [11] [] t130044 = true := by
  decide +kernel
def t130043 : CertTree := (.conflictDup 6 8 8 11)
theorem t130043_ok : checkTreeNode 12 85 12 [1,8,4,0,0,7,10,6,11,2,3] [] [] t130043 = true := by
  decide +kernel
def t130042 : CertTree := (.advance 1 3 t166091)
theorem t130042_ok : checkTreeNode 12 85 12 [1,8,4,0,11,7,10,6,0,2,3] [] [] t130042 = true := by
  dsimp only [t130042, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t166091_ok]
  decide +kernel
def t130041 : CertTree := (.conflictDup 1 4 5 8)
theorem t130041_ok : checkTreeNode 12 85 12 [1,8,4,11,0,7,10,6,0,2,3] [] [] t130041 = true := by
  decide +kernel
def t130040 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e25262278c41852082902),(1,p 0x2e5a5025271e68a41842082102),(2,p 0x172d281e68841842082102),(3,p 0x2d291a2908),(1,p 0x162108)] [])
theorem t130040_ok : checkTreeNode 12 85 12 [1,8,4,0,0,7,10,6,0,2,3] [11] [] t130040 = true := by
  decide +kernel
def t130039 : CertTree := (.conflictDup 0 3 8 10)
theorem t130039_ok : checkTreeNode 12 85 12 [1,8,4,0,10,7,0,6,11,2,3] [] [] t130039 = true := by
  decide +kernel
def t130038 : CertTree := (.conflictDup 4 6 6 8)
theorem t130038_ok : checkTreeNode 12 85 12 [1,8,4,0,10,7,11,6,0,2,3] [] [] t130038 = true := by
  decide +kernel
def t130037 : CertTree := (.advance 1 3 t166090)
theorem t130037_ok : checkTreeNode 12 85 12 [1,8,4,11,10,7,0,6,0,2,3] [] [] t130037 = true := by
  dsimp only [t130037, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t166090_ok]
  decide +kernel
def t130036 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839478c41852082902),(1,p 0x5cb4a0990730739468a41842082102),(2,p 0x5cb4a0890730739468841842082102),(3,p 0x5a524473982908),(1,p 0x739c2108)] [])
theorem t130036_ok : checkTreeNode 12 85 12 [1,8,4,0,10,7,0,6,0,2,3] [11] [] t130036 = true := by
  decide +kernel
def t130035 : CertTree := (.conflictDup 1 3 8 10)
theorem t130035_ok : checkTreeNode 12 85 12 [1,9,4,0,7,8,0,6,11,2,3] [] [] t130035 = true := by
  decide +kernel
def t130034 : CertTree := (.branch false t166087 [(3,t166088),(8,t166089)])
theorem t130034_ok : checkTreeNode 12 85 12 [1,9,4,0,7,8,11,6,0,2,3] [] [] t130034 = true := by
  dsimp only [t130034, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t166087_ok,t166088_ok,t166089_ok]
  decide +kernel
def t130033 : CertTree := (.conflictDup 2 4 4 6)
theorem t130033_ok : checkTreeNode 12 85 12 [1,9,4,11,7,8,0,6,0,2,3] [] [] t130033 = true := by
  decide +kernel
def t130032 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839478c41852082902),(1,p 0x5cb4a0990730739468a41842082102),(2,p 0x5cb4a0890730739468841842082102),(3,p 0x5a524473982908),(1,p 0x739c2108)] [])
theorem t130032_ok : checkTreeNode 12 85 12 [1,9,4,0,7,8,0,6,0,2,3] [11] [] t130032 = true := by
  decide +kernel
def t130031 : CertTree := (.conflictDup 6 8 8 11)
theorem t130031_ok : checkTreeNode 12 85 12 [1,8,4,0,7,0,10,6,11,2,3] [] [] t130031 = true := by
  decide +kernel
def t130030 : CertTree := (.advance 1 3 t166086)
theorem t130030_ok : checkTreeNode 12 85 12 [1,8,4,0,7,11,10,6,0,2,3] [] [] t130030 = true := by
  dsimp only [t130030, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t166086_ok]
  decide +kernel
def t130029 : CertTree := (.advance 1 3 t166085)
theorem t130029_ok : checkTreeNode 12 85 12 [1,8,4,11,7,0,10,6,0,2,3] [] [] t130029 = true := by
  dsimp only [t130029, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t166085_ok]
  decide +kernel
def t130028 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e4c831478c41852082902),(1,p 0x5cb4a04a4e44731468a41842082102),(2,p 0x2e5a5044731468841842082102),(3,p 0x5a523c63142908),(1,p 0x63182108)] [])
theorem t130028_ok : checkTreeNode 12 85 12 [1,8,4,0,7,0,10,6,0,2,3] [11] [] t130028 = true := by
  decide +kernel
def t130027 : CertTree := (.conflictDup 0 3 8 10)
theorem t130027_ok : checkTreeNode 12 85 12 [1,8,4,0,7,10,0,6,11,2,3] [] [] t130027 = true := by
  decide +kernel
def t130026 : CertTree := (.conflictDup 4 6 6 8)
theorem t130026_ok : checkTreeNode 12 85 12 [1,8,4,0,7,10,11,6,0,2,3] [] [] t130026 = true := by
  decide +kernel
def t130025 : CertTree := (.dual 10002 [(1667,p 0x172d282241cc),(3333,p 0x39ce)] [])
theorem t130025_ok : checkTreeNode 12 85 12 [1,8,4,11,7,10,0,6,0,2,3] [] [] t130025 = true := by
  decide +kernel
def t130024 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839478c41852082902),(1,p 0x5cb4a0990730739468a41842082102),(2,p 0x5cb4a0890730739468841842082102),(3,p 0x5a524473982908),(1,p 0x739c2108)] [])
theorem t130024_ok : checkTreeNode 12 85 12 [1,8,4,0,7,10,0,6,0,2,3] [11] [] t130024 = true := by
  decide +kernel
def t130023 : CertTree := (.advance 0 3 t166084)
theorem t130023_ok : checkTreeNode 12 85 12 [1,7,4,0,10,9,0,6,0,2,3] [] [] t130023 = true := by
  dsimp only [t130023, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t166084_ok]
  decide +kernel
def t130022 : CertTree := (.advance 0 3 t166083)
theorem t130022_ok : checkTreeNode 12 85 12 [1,7,4,0,9,0,10,6,0,2,3] [] [] t130022 = true := by
  dsimp only [t130022, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t166083_ok]
  decide +kernel
def t130021 : CertTree := (.advance 0 3 t166082)
theorem t130021_ok : checkTreeNode 12 85 12 [1,7,4,0,9,10,0,6,0,2,3] [] [] t130021 = true := by
  dsimp only [t130021, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t166082_ok]
  decide +kernel
def t92433 : CertTree := (.conflictDup 5 7 8 11)
theorem t92433_ok : checkTreeNode 12 85 11 [1,0,4,0,9,8,7,6,10,2,3] [] [] t92433 = true := by
  decide +kernel
def t92432 : CertTree := (.dual 9999 [(909,p 0x5cb4a05a4e29261a3082),(227,p 0xe1882)] [])
theorem t92432_ok : checkTreeNode 12 85 11 [1,0,4,10,9,8,7,6,0,2,3] [] [] t92432 = true := by
  decide +kernel
def t92431 : CertTree := (.conflictDup 0 3 5 7)
theorem t92431_ok : checkTreeNode 12 85 11 [1,10,4,0,9,8,7,6,0,2,3] [] [] t92431 = true := by
  decide +kernel
def t92430 : CertTree := (.dual 48 [(2,p 0x2e5a502d2712930f1883162882),(1,p 0x172d2812938d1483122082),(2,p 0xb96940d1083122082),(3,p 0x5a5214840e1882),(1,p 0x10840a1082)] [])
theorem t92430_ok : checkTreeNode 12 85 11 [1,0,4,0,9,8,7,6,0,2,3] [10] [] t92430 = true := by
  decide +kernel
def t92429 : CertTree := (.conflictDup 5 7 7 9)
theorem t92429_ok : checkTreeNode 12 85 11 [1,0,4,0,8,9,7,6,10,2,3] [] [] t92429 = true := by
  decide +kernel
def t92428 : CertTree := (.conflictDup 2 5 5 8)
theorem t92428_ok : checkTreeNode 12 85 11 [1,0,4,10,8,9,7,6,0,2,3] [] [] t92428 = true := by
  decide +kernel
def t92427 : CertTree := (.advance 0 2 t130048)
theorem t92427_ok : checkTreeNode 12 85 11 [1,10,4,0,8,9,7,6,0,2,3] [] [] t92427 = true := by
  dsimp only [t92427, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t130048_ok]
  decide +kernel
def t92426 : CertTree := (.dual 48 [(2,p 0x2e5a502d2712930f1883162882),(1,p 0x172d2812938d1483122082),(2,p 0xb96940d1083122082),(3,p 0x5a5214840e1882),(1,p 0x10840a1082)] [])
theorem t92426_ok : checkTreeNode 12 85 11 [1,0,4,0,8,9,7,6,0,2,3] [10] [] t92426 = true := by
  decide +kernel
def t92425 : CertTree := (.conflictDup 2 4 8 10)
theorem t92425_ok : checkTreeNode 12 85 11 [1,0,4,8,0,9,7,6,10,2,3] [] [] t92425 = true := by
  decide +kernel
def t92424 : CertTree := (.conflictDup 2 5 5 8)
theorem t92424_ok : checkTreeNode 12 85 11 [1,0,4,8,10,9,7,6,0,2,3] [] [] t92424 = true := by
  decide +kernel
def t92423 : CertTree := (.conflictDup 1 4 5 8)
theorem t92423_ok : checkTreeNode 12 85 11 [1,10,4,8,0,9,7,6,0,2,3] [] [] t92423 = true := by
  decide +kernel
def t92422 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e252622394818a3162882),(1,p 0x2e5a5025271e314814a3122082),(2,p 0xb96940f18a4122082),(3,p 0x16948d14a40e1882),(1,p 0x14a50a1082)] [])
theorem t92422_ok : checkTreeNode 12 85 11 [1,0,4,8,0,9,7,6,0,2,3] [10] [] t92422 = true := by
  decide +kernel
def t92421 : CertTree := (.conflictDup 5 7 8 11)
theorem t92421_ok : checkTreeNode 12 85 11 [1,0,4,0,9,7,8,6,10,2,3] [] [] t92421 = true := by
  decide +kernel
def t92420 : CertTree := (.conflictDup 2 4 6 8)
theorem t92420_ok : checkTreeNode 12 85 11 [1,0,4,10,9,7,8,6,0,2,3] [] [] t92420 = true := by
  decide +kernel
def t92419 : CertTree := (.conflictDup 1 3 6 8)
theorem t92419_ok : checkTreeNode 12 85 11 [1,10,4,0,9,7,8,6,0,2,3] [] [] t92419 = true := by
  decide +kernel
def t92418 : CertTree := (.dual 48 [(2,p 0x2e5a502d2712930f1883162882),(1,p 0x172d2812938d1483122082),(2,p 0xb96940d1083122082),(3,p 0x5a5214840e1882),(1,p 0x10840a1082)] [])
theorem t92418_ok : checkTreeNode 12 85 11 [1,0,4,0,9,7,8,6,0,2,3] [10] [] t92418 = true := by
  decide +kernel
def t92417 : CertTree := (.conflictDup 5 7 8 11)
theorem t92417_ok : checkTreeNode 12 85 11 [1,0,4,9,0,7,8,6,10,2,3] [] [] t92417 = true := by
  decide +kernel
def t92416 : CertTree := (.dual 9999 [(909,p 0x5cb4a05a4e29261a3082),(227,p 0xe1882)] [])
theorem t92416_ok : checkTreeNode 12 85 11 [1,0,4,9,10,7,8,6,0,2,3] [] [] t92416 = true := by
  decide +kernel
def t92415 : CertTree := (.conflictDup 1 3 6 8)
theorem t92415_ok : checkTreeNode 12 85 11 [1,10,4,9,0,7,8,6,0,2,3] [] [] t92415 = true := by
  decide +kernel
def t92414 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e252622394818a3162882),(1,p 0x2e5a5025271e314814a3122082),(2,p 0xb96940f18a4122082),(3,p 0x16948d14a40e1882),(1,p 0x14a50a1082)] [])
theorem t92414_ok : checkTreeNode 12 85 11 [1,0,4,9,0,7,8,6,0,2,3] [10] [] t92414 = true := by
  decide +kernel
def t92413 : CertTree := (.branch false t130044 [(3,t130045),(6,t130046),(8,t130047)])
theorem t92413_ok : checkTreeNode 12 85 11 [1,9,4,0,8,7,0,6,0,2,3] [] [] t92413 = true := by
  dsimp only [t92413, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t130044_ok,t130045_ok,t130046_ok,t130047_ok]
  decide +kernel
def t92412 : CertTree := (.conflictDup 6 8 8 11)
theorem t92412_ok : checkTreeNode 12 85 11 [1,0,4,8,0,7,9,6,10,2,3] [] [] t92412 = true := by
  decide +kernel
def t92411 : CertTree := (.conflictDup 2 5 5 8)
theorem t92411_ok : checkTreeNode 12 85 11 [1,0,4,8,10,7,9,6,0,2,3] [] [] t92411 = true := by
  decide +kernel
def t92410 : CertTree := (.conflictDup 0 3 6 8)
theorem t92410_ok : checkTreeNode 12 85 11 [1,10,4,8,0,7,9,6,0,2,3] [] [] t92410 = true := by
  decide +kernel
def t92409 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e252622394818a3162882),(1,p 0x2e5a5025271e314814a3122082),(2,p 0xb96940f18a4122082),(3,p 0x16948d14a40e1882),(1,p 0x14a50a1082)] [])
theorem t92409_ok : checkTreeNode 12 85 11 [1,0,4,8,0,7,9,6,0,2,3] [10] [] t92409 = true := by
  decide +kernel
def t92408 : CertTree := (.conflictDup 1 3 8 10)
theorem t92408_ok : checkTreeNode 12 85 11 [1,8,4,0,0,7,0,6,10,2,3] [] [] t92408 = true := by
  decide +kernel
def t92407 : CertTree := (.branch false t130040 [(3,t130041),(4,t130042),(8,t130043)])
theorem t92407_ok : checkTreeNode 12 85 11 [1,8,4,0,0,7,10,6,0,2,3] [] [] t92407 = true := by
  dsimp only [t92407, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t130040_ok,t130041_ok,t130042_ok,t130043_ok]
  decide +kernel
def t92406 : CertTree := (.branch false t130036 [(3,t130037),(6,t130038),(8,t130039)])
theorem t92406_ok : checkTreeNode 12 85 11 [1,8,4,0,10,7,0,6,0,2,3] [] [] t92406 = true := by
  dsimp only [t92406, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t130036_ok,t130037_ok,t130038_ok,t130039_ok]
  decide +kernel
def t92405 : CertTree := (.dual 10002 [(1667,p 0x172d282241cc3452902946),(3333,p 0x739c294a)] [])
theorem t92405_ok : checkTreeNode 12 85 11 [1,8,4,10,0,7,0,6,0,2,3] [] [] t92405 = true := by
  decide +kernel
def t92404 : CertTree := (.dual 48 [(2,p 0xb96941724e62278c41852082902),(1,p 0xb96941320e61e68a41842082102),(2,p 0xb96941120e61e68841842082102),(3,p 0x1694911ce61a2908),(1,p 0x1ce7162108)] [])
theorem t92404_ok : checkTreeNode 12 85 11 [1,8,4,0,0,7,0,6,0,2,3] [10] [] t92404 = true := by
  decide +kernel
def t92403 : CertTree := (.conflictDup 4 6 7 9)
theorem t92403_ok : checkTreeNode 12 85 11 [1,0,4,0,7,9,8,6,10,2,3] [] [] t92403 = true := by
  decide +kernel
def t92402 : CertTree := (.conflictDup 2 4 6 8)
theorem t92402_ok : checkTreeNode 12 85 11 [1,0,4,10,7,9,8,6,0,2,3] [] [] t92402 = true := by
  decide +kernel
def t92401 : CertTree := (.conflictDup 1 3 6 8)
theorem t92401_ok : checkTreeNode 12 85 11 [1,10,4,0,7,9,8,6,0,2,3] [] [] t92401 = true := by
  decide +kernel
def t92400 : CertTree := (.dual 48 [(2,p 0x2e5a502d2712930f1883162882),(1,p 0x172d2812938d1483122082),(2,p 0xb96940d1083122082),(3,p 0x5a5214840e1882),(1,p 0x10840a1082)] [])
theorem t92400_ok : checkTreeNode 12 85 11 [1,0,4,0,7,9,8,6,0,2,3] [10] [] t92400 = true := by
  decide +kernel
def t92399 : CertTree := (.branch false t130032 [(3,t130033),(6,t130034),(8,t130035)])
theorem t92399_ok : checkTreeNode 12 85 11 [1,9,4,0,7,8,0,6,0,2,3] [] [] t92399 = true := by
  dsimp only [t92399, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t130032_ok,t130033_ok,t130034_ok,t130035_ok]
  decide +kernel
def t92398 : CertTree := (.conflictDup 1 3 8 10)
theorem t92398_ok : checkTreeNode 12 85 11 [1,8,4,0,7,0,0,6,10,2,3] [] [] t92398 = true := by
  decide +kernel
def t92397 : CertTree := (.branch false t130028 [(3,t130029),(5,t130030),(8,t130031)])
theorem t92397_ok : checkTreeNode 12 85 11 [1,8,4,0,7,0,10,6,0,2,3] [] [] t92397 = true := by
  dsimp only [t92397, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t130028_ok,t130029_ok,t130030_ok,t130031_ok]
  decide +kernel
def t92396 : CertTree := (.branch false t130024 [(3,t130025),(6,t130026),(8,t130027)])
theorem t92396_ok : checkTreeNode 12 85 11 [1,8,4,0,7,10,0,6,0,2,3] [] [] t92396 = true := by
  dsimp only [t92396, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t130024_ok,t130025_ok,t130026_ok,t130027_ok]
  decide +kernel
def t92395 : CertTree := (.dual 10003 [(1429,p 0xb9694134473143188),(1428,p 0x1e318c)] [])
theorem t92395_ok : checkTreeNode 12 85 11 [1,8,4,10,7,0,0,6,0,2,3] [] [] t92395 = true := by
  decide +kernel
def t92394 : CertTree := (.dual 48 [(2,p 0xb9694174c831478c41852082902),(1,p 0xb96941344731468a41842082102),(2,p 0xb96941144731468841842082102),(3,p 0x1694913c63142908),(1,p 0x3c63182108)] [])
theorem t92394_ok : checkTreeNode 12 85 11 [1,8,4,0,7,0,0,6,0,2,3] [10] [] t92394 = true := by
  decide +kernel
def t92393 : CertTree := (.dual 48 [(2,p 0x22394818a3162882),(1,p 0x1e314814a3122082),(2,p 0xf18a4122082),(3,p 0xd14a40e1882),(1,p 0x14a50a1082)] [])
theorem t92393_ok : checkTreeNode 12 85 11 [1,0,4,7,0,9,8,6,10,2,3] [] [] t92393 = true := by
  decide +kernel
def t92392 : CertTree := (.conflictDup 3 5 5 7)
theorem t92392_ok : checkTreeNode 12 85 11 [1,0,4,7,10,9,8,6,0,2,3] [] [] t92392 = true := by
  decide +kernel
def t92391 : CertTree := (.conflictDup 1 3 6 8)
theorem t92391_ok : checkTreeNode 12 85 11 [1,10,4,7,0,9,8,6,0,2,3] [] [] t92391 = true := by
  decide +kernel
def t92390 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e252622394818a3162882),(1,p 0x2e5a5025271e314814a3122082),(2,p 0xb96940f18a4122082),(3,p 0x16948d14a40e1882),(1,p 0x14a50a1082)] [])
theorem t92390_ok : checkTreeNode 12 85 11 [1,0,4,7,0,9,8,6,0,2,3] [10] [] t92390 = true := by
  decide +kernel
def t92389 : CertTree := (.conflictDup 6 8 8 11)
theorem t92389_ok : checkTreeNode 12 85 11 [1,0,4,7,0,8,9,6,10,2,3] [] [] t92389 = true := by
  decide +kernel
def t92388 : CertTree := (.conflictDup 3 5 5 7)
theorem t92388_ok : checkTreeNode 12 85 11 [1,0,4,7,10,8,9,6,0,2,3] [] [] t92388 = true := by
  decide +kernel
def t92387 : CertTree := (.conflictDup 0 3 6 8)
theorem t92387_ok : checkTreeNode 12 85 11 [1,10,4,7,0,8,9,6,0,2,3] [] [] t92387 = true := by
  decide +kernel
def t92386 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e252622394818a3162882),(1,p 0x2e5a5025271e314814a3122082),(2,p 0xb96940f18a4122082),(3,p 0x16948d14a40e1882),(1,p 0x14a50a1082)] [])
theorem t92386_ok : checkTreeNode 12 85 11 [1,0,4,7,0,8,9,6,0,2,3] [10] [] t92386 = true := by
  decide +kernel
def t92385 : CertTree := (.conflictDup 0 3 8 10)
theorem t92385_ok : checkTreeNode 12 85 11 [1,7,4,0,0,9,0,6,10,2,3] [] [] t92385 = true := by
  decide +kernel
def t92384 : CertTree := (.dual 10002 [(1667,p 0x172d281a58841842082102),(1666,p 0x162108),(3334,p 0x294a)] [])
theorem t92384_ok : checkTreeNode 12 85 11 [1,7,4,0,0,9,10,6,0,2,3] [] [] t92384 = true := by
  decide +kernel
def t92383 : CertTree := (.advance 1 3 t130023)
theorem t92383_ok : checkTreeNode 12 85 11 [1,7,4,0,10,9,0,6,0,2,3] [] [] t92383 = true := by
  dsimp only [t92383, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t130023_ok]
  decide +kernel
def t92382 : CertTree := (.dual 10002 [(1667,p 0x172d282241cc3462902946),(1666,p 0x739c294a)] [])
theorem t92382_ok : checkTreeNode 12 85 11 [1,7,4,10,0,9,0,6,0,2,3] [] [] t92382 = true := by
  decide +kernel
def t92381 : CertTree := (.dual 48 [(2,p 0xb96941724e62278c41852082902),(1,p 0xb96941320e61e68a41842082102),(2,p 0xb96941120e61e68841842082102),(3,p 0x1694911ce61a2908),(1,p 0x1ce7162108)] [])
theorem t92381_ok : checkTreeNode 12 85 11 [1,7,4,0,0,9,0,6,0,2,3] [10] [] t92381 = true := by
  decide +kernel
def t92380 : CertTree := (.conflictDup 0 3 8 10)
theorem t92380_ok : checkTreeNode 12 85 11 [1,7,4,0,9,0,0,6,10,2,3] [] [] t92380 = true := by
  decide +kernel
def t92379 : CertTree := (.advance 1 3 t130022)
theorem t92379_ok : checkTreeNode 12 85 11 [1,7,4,0,9,0,10,6,0,2,3] [] [] t92379 = true := by
  dsimp only [t92379, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t130022_ok]
  decide +kernel
def t92378 : CertTree := (.advance 1 3 t130021)
theorem t92378_ok : checkTreeNode 12 85 11 [1,7,4,0,9,10,0,6,0,2,3] [] [] t92378 = true := by
  dsimp only [t92378, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t130021_ok]
  decide +kernel
def t92377 : CertTree := (.dual 10003 [(1429,p 0xb9694134473143188),(1428,p 0x1e318c)] [])
theorem t92377_ok : checkTreeNode 12 85 11 [1,7,4,10,9,0,0,6,0,2,3] [] [] t92377 = true := by
  decide +kernel
def t92376 : CertTree := (.dual 48 [(2,p 0xb9694174c831478c41852082902),(1,p 0xb96941344731468a41842082102),(2,p 0xb96941144731468841842082102),(3,p 0x1694913c63142908),(1,p 0x3c63182108)] [])
theorem t92376_ok : checkTreeNode 12 85 11 [1,7,4,0,9,0,0,6,0,2,3] [10] [] t92376 = true := by
  decide +kernel
def t55964 : CertTree := (.conflictDup 5 7 7 9)
theorem t55964_ok : checkTreeNode 12 85 10 [1,0,4,0,0,8,7,6,9,2,3] [] [] t55964 = true := by
  decide +kernel
def t55963 : CertTree := (.branch false t92430 [(1,t92431),(3,t92432),(8,t92433)])
theorem t55963_ok : checkTreeNode 12 85 10 [1,0,4,0,9,8,7,6,0,2,3] [] [] t55963 = true := by
  dsimp only [t55963, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t92430_ok,t92431_ok,t92432_ok,t92433_ok]
  decide +kernel
def t55962 : CertTree := (.conflictDup 2 4 6 8)
theorem t55962_ok : checkTreeNode 12 85 10 [1,0,4,9,0,8,7,6,0,2,3] [] [] t55962 = true := by
  decide +kernel
def t55961 : CertTree := (.conflictDup 1 3 6 8)
theorem t55961_ok : checkTreeNode 12 85 10 [1,9,4,0,0,8,7,6,0,2,3] [] [] t55961 = true := by
  decide +kernel
def t55960 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c44f1883162882),(1,p 0x5cb4a04a4e3cd1483122082),(2,p 0x2e5a503cd1083122082),(3,p 0x16948d14840e1882),(1,p 0xb10840a1082)] [])
theorem t55960_ok : checkTreeNode 12 85 10 [1,0,4,0,0,8,7,6,0,2,3] [9] [] t55960 = true := by
  decide +kernel
def t55959 : CertTree := (.dual 48 [(2,p 0x990628f1883162882),(1,p 0x88e628d1483122082),(2,p 0x88e628d1083122082),(3,p 0x1e318a14840e1882),(1,p 0x318c10840a1082)] [])
theorem t55959_ok : checkTreeNode 12 85 10 [1,0,4,0,8,0,7,6,9,2,3] [] [] t55959 = true := by
  decide +kernel
def t55958 : CertTree := (.branch false t92426 [(1,t92427),(3,t92428),(8,t92429)])
theorem t55958_ok : checkTreeNode 12 85 10 [1,0,4,0,8,9,7,6,0,2,3] [] [] t55958 = true := by
  dsimp only [t55958, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t92426_ok,t92427_ok,t92428_ok,t92429_ok]
  decide +kernel
def t55957 : CertTree := (.conflictDup 2 4 6 8)
theorem t55957_ok : checkTreeNode 12 85 10 [1,0,4,9,8,0,7,6,0,2,3] [] [] t55957 = true := by
  decide +kernel
def t55956 : CertTree := (.conflictDup 1 3 6 8)
theorem t55956_ok : checkTreeNode 12 85 10 [1,9,4,0,8,0,7,6,0,2,3] [] [] t55956 = true := by
  decide +kernel
def t55955 : CertTree := (.dual 48 [(2,p 0xb96940b49c990628f1883162882),(1,p 0xb96940949c88e628d1483122082),(2,p 0x5cb4a088e628d1083122082),(3,p 0x2d291e318a14840e1882),(1,p 0x318c10840a1082)] [])
theorem t55955_ok : checkTreeNode 12 85 10 [1,0,4,0,8,0,7,6,0,2,3] [9] [] t55955 = true := by
  decide +kernel
def t55954 : CertTree := (.dual 48 [(2,p 0x9a2394818a3162882),(1,p 0x89e314814a3122082),(2,p 0x44f18a4122082),(3,p 0x3cd14a40e1882),(1,p 0xd14a50a1082)] [])
theorem t55954_ok : checkTreeNode 12 85 10 [1,0,4,8,0,0,7,6,9,2,3] [] [] t55954 = true := by
  decide +kernel
def t55953 : CertTree := (.branch false t92422 [(1,t92423),(4,t92424),(8,t92425)])
theorem t55953_ok : checkTreeNode 12 85 10 [1,0,4,8,0,9,7,6,0,2,3] [] [] t55953 = true := by
  dsimp only [t55953, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t92422_ok,t92423_ok,t92424_ok,t92425_ok]
  decide +kernel
def t55952 : CertTree := (.dual 10001 [(1042,p 0x5cb4a05a4e448314398818c3162882),(69,p 0x172d281693911cc5162882),(278,p 0x18c60e1882)] [])
theorem t55952_ok : checkTreeNode 12 85 10 [1,0,4,8,9,0,7,6,0,2,3] [] [] t55952 = true := by
  decide +kernel
def t55951 : CertTree := (.conflictDup 1 3 6 8)
theorem t55951_ok : checkTreeNode 12 85 10 [1,9,4,8,0,0,7,6,0,2,3] [] [] t55951 = true := by
  decide +kernel
def t55950 : CertTree := (.dual 48 [(2,p 0xb96940b49c9a2394818a3162882),(1,p 0xb96940949c89e314814a3122082),(2,p 0x2e5a5044f18a4122082),(3,p 0x5a523cd14a40e1882),(1,p 0xd14a50a1082)] [])
theorem t55950_ok : checkTreeNode 12 85 10 [1,0,4,8,0,0,7,6,0,2,3] [9] [] t55950 = true := by
  decide +kernel
def t55949 : CertTree := (.conflictDup 6 8 8 11)
theorem t55949_ok : checkTreeNode 12 85 10 [1,0,4,0,0,7,8,6,9,2,3] [] [] t55949 = true := by
  decide +kernel
def t55948 : CertTree := (.branch false t92418 [(1,t92419),(3,t92420),(8,t92421)])
theorem t55948_ok : checkTreeNode 12 85 10 [1,0,4,0,9,7,8,6,0,2,3] [] [] t55948 = true := by
  dsimp only [t55948, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t92418_ok,t92419_ok,t92420_ok,t92421_ok]
  decide +kernel
def t55947 : CertTree := (.branch false t92414 [(1,t92415),(4,t92416),(8,t92417)])
theorem t55947_ok : checkTreeNode 12 85 10 [1,0,4,9,0,7,8,6,0,2,3] [] [] t55947 = true := by
  dsimp only [t55947, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t92414_ok,t92415_ok,t92416_ok,t92417_ok]
  decide +kernel
def t55946 : CertTree := (.conflictDup 0 3 6 8)
theorem t55946_ok : checkTreeNode 12 85 10 [1,9,4,0,0,7,8,6,0,2,3] [] [] t55946 = true := by
  decide +kernel
def t55945 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c44f1883162882),(1,p 0x5cb4a04a4e3cd1483122082),(2,p 0x2e5a503cd1083122082),(3,p 0x16948d14840e1882),(1,p 0xb10840a1082)] [])
theorem t55945_ok : checkTreeNode 12 85 10 [1,0,4,0,0,7,8,6,0,2,3] [9] [] t55945 = true := by
  decide +kernel
def t55944 : CertTree := (.conflictDup 4 6 7 9)
theorem t55944_ok : checkTreeNode 12 85 10 [1,0,4,0,8,7,0,6,9,2,3] [] [] t55944 = true := by
  decide +kernel
def t55943 : CertTree := (.conflictDup 4 6 6 8)
theorem t55943_ok : checkTreeNode 12 85 10 [1,0,4,0,8,7,9,6,0,2,3] [] [] t55943 = true := by
  decide +kernel
def t55942 : CertTree := (.dual 10002 [(294,p 0x5cb4a0b92730839441c820e31a3082),(1177,p 0x172d282241cc1ce5122082)] [])
theorem t55942_ok : checkTreeNode 12 85 10 [1,0,4,9,8,7,0,6,0,2,3] [] [] t55942 = true := by
  decide +kernel
def t55941 : CertTree := (.advance 0 2 t92413)
theorem t55941_ok : checkTreeNode 12 85 10 [1,9,4,0,8,7,0,6,0,2,3] [] [] t55941 = true := by
  dsimp only [t55941, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t92413_ok]
  decide +kernel
def t55940 : CertTree := (.dual 48 [(2,p 0xb96941724e610728f1883162882),(1,p 0xb96941320e60e728d1483122082),(2,p 0xb96941120e60e728d1083122082),(3,p 0x2d292239cc14840e1882),(1,p 0x39ce10840a1082)] [])
theorem t55940_ok : checkTreeNode 12 85 10 [1,0,4,0,8,7,0,6,0,2,3] [9] [] t55940 = true := by
  decide +kernel
def t55939 : CertTree := (.dual 10001 [(196,p 0x1724e622394818a3162882),(196,p 0x1320e622314814a3122082),(784,p 0x1320e61e314814a3122082),(197,p 0x1120e61e294814a3121882),(392,p 0x41ce18a50e1882)] [])
theorem t55939_ok : checkTreeNode 12 85 10 [1,0,4,8,0,7,0,6,9,2,3] [] [] t55939 = true := by
  decide +kernel
def t55938 : CertTree := (.branch false t92409 [(1,t92410),(4,t92411),(8,t92412)])
theorem t55938_ok : checkTreeNode 12 85 10 [1,0,4,8,0,7,9,6,0,2,3] [] [] t55938 = true := by
  dsimp only [t55938, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t92409_ok,t92410_ok,t92411_ok,t92412_ok]
  decide +kernel
def t55937 : CertTree := (.dual 10002 [(294,p 0x5cb4a0b92730839441c820e31a3082),(1177,p 0x172d282241cc1ce5122082)] [])
theorem t55937_ok : checkTreeNode 12 85 10 [1,0,4,8,9,7,0,6,0,2,3] [] [] t55937 = true := by
  decide +kernel
def t55936 : CertTree := (.dual 5 [(1,p 0x1729282241cc3452902946),(1,p 0x739c294a)] [])
theorem t55936_ok : checkTreeNode 12 85 10 [1,9,4,8,0,7,0,6,0,2,3] [] [] t55936 = true := by
  decide +kernel
def t55935 : CertTree := (.dual 48 [(2,p 0xb96941724e622394818a3162882),(1,p 0xb96941320e61e314814a3122082),(2,p 0x5cb4a0890730f18a4122082),(3,p 0xb4a488e730d14a40e1882),(1,p 0x39ce14a50a1082)] [])
theorem t55935_ok : checkTreeNode 12 85 10 [1,0,4,8,0,7,0,6,0,2,3] [9] [] t55935 = true := by
  decide +kernel
def t55934 : CertTree := (.branch false t92404 [(3,t92405),(4,t92406),(6,t92407),(8,t92408)])
theorem t55934_ok : checkTreeNode 12 85 10 [1,8,4,0,0,7,0,6,0,2,3] [] [] t55934 = true := by
  dsimp only [t55934, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t92404_ok,t92405_ok,t92406_ok,t92407_ok,t92408_ok]
  decide +kernel
def t55933 : CertTree := (.conflictDup 6 8 8 11)
theorem t55933_ok : checkTreeNode 12 85 10 [1,0,4,0,7,0,8,6,9,2,3] [] [] t55933 = true := by
  decide +kernel
def t55932 : CertTree := (.branch false t92400 [(1,t92401),(3,t92402),(8,t92403)])
theorem t55932_ok : checkTreeNode 12 85 10 [1,0,4,0,7,9,8,6,0,2,3] [] [] t55932 = true := by
  dsimp only [t55932, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t92400_ok,t92401_ok,t92402_ok,t92403_ok]
  decide +kernel
def t55931 : CertTree := (.dual 10001 [(1042,p 0x5cb4a05a4e448314398818c3162882),(69,p 0x172d281693911cc5162882),(278,p 0x18c60e1882)] [])
theorem t55931_ok : checkTreeNode 12 85 10 [1,0,4,9,7,0,8,6,0,2,3] [] [] t55931 = true := by
  decide +kernel
def t55930 : CertTree := (.conflictDup 0 3 6 8)
theorem t55930_ok : checkTreeNode 12 85 10 [1,9,4,0,7,0,8,6,0,2,3] [] [] t55930 = true := by
  decide +kernel
def t55929 : CertTree := (.dual 48 [(2,p 0xb96940b49c990628f1883162882),(1,p 0xb96940949c88e628d1483122082),(2,p 0x5cb4a088e628d1083122082),(3,p 0x2d291e318a14840e1882),(1,p 0x318c10840a1082)] [])
theorem t55929_ok : checkTreeNode 12 85 10 [1,0,4,0,7,0,8,6,0,2,3] [9] [] t55929 = true := by
  decide +kernel
def t55928 : CertTree := (.conflictDup 4 6 7 9)
theorem t55928_ok : checkTreeNode 12 85 10 [1,0,4,0,7,8,0,6,9,2,3] [] [] t55928 = true := by
  decide +kernel
def t55927 : CertTree := (.conflictDup 4 6 6 8)
theorem t55927_ok : checkTreeNode 12 85 10 [1,0,4,0,7,8,9,6,0,2,3] [] [] t55927 = true := by
  decide +kernel
def t55926 : CertTree := (.dual 10002 [(294,p 0x5cb4a0b92730839441c820e31a3082),(1177,p 0x172d282241cc1ce5122082)] [])
theorem t55926_ok : checkTreeNode 12 85 10 [1,0,4,9,7,8,0,6,0,2,3] [] [] t55926 = true := by
  decide +kernel
def t55925 : CertTree := (.advance 0 2 t92399)
theorem t55925_ok : checkTreeNode 12 85 10 [1,9,4,0,7,8,0,6,0,2,3] [] [] t55925 = true := by
  dsimp only [t55925, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t92399_ok]
  decide +kernel
def t55924 : CertTree := (.dual 48 [(2,p 0xb96941724e610728f1883162882),(1,p 0xb96941320e60e728d1483122082),(2,p 0xb96941120e60e728d1083122082),(3,p 0x2d292239cc14840e1882),(1,p 0x39ce10840a1082)] [])
theorem t55924_ok : checkTreeNode 12 85 10 [1,0,4,0,7,8,0,6,0,2,3] [9] [] t55924 = true := by
  decide +kernel
def t55923 : CertTree := (.branch false t92394 [(3,t92395),(5,t92396),(6,t92397),(8,t92398)])
theorem t55923_ok : checkTreeNode 12 85 10 [1,8,4,0,7,0,0,6,0,2,3] [] [] t55923 = true := by
  dsimp only [t55923, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t92394_ok,t92395_ok,t92396_ok,t92397_ok,t92398_ok]
  decide +kernel
def t55922 : CertTree := (.conflictDup 6 8 8 11)
theorem t55922_ok : checkTreeNode 12 85 10 [1,0,4,7,0,0,8,6,9,2,3] [] [] t55922 = true := by
  decide +kernel
def t55921 : CertTree := (.branch false t92390 [(1,t92391),(4,t92392),(8,t92393)])
theorem t55921_ok : checkTreeNode 12 85 10 [1,0,4,7,0,9,8,6,0,2,3] [] [] t55921 = true := by
  dsimp only [t55921, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t92390_ok,t92391_ok,t92392_ok,t92393_ok]
  decide +kernel
def t55920 : CertTree := (.dual 10001 [(1042,p 0x5cb4a05a4e448314398818c3162882),(69,p 0x172d281693911cc5162882),(278,p 0x18c60e1882)] [])
theorem t55920_ok : checkTreeNode 12 85 10 [1,0,4,7,9,0,8,6,0,2,3] [] [] t55920 = true := by
  decide +kernel
def t55919 : CertTree := (.conflictDup 0 3 6 8)
theorem t55919_ok : checkTreeNode 12 85 10 [1,9,4,7,0,0,8,6,0,2,3] [] [] t55919 = true := by
  decide +kernel
def t55918 : CertTree := (.dual 48 [(2,p 0xb96940b49c9a2394818a3162882),(1,p 0xb96940949c89e314814a3122082),(2,p 0x2e5a5044f18a4122082),(3,p 0x5a523cd14a40e1882),(1,p 0xd14a50a1082)] [])
theorem t55918_ok : checkTreeNode 12 85 10 [1,0,4,7,0,0,8,6,0,2,3] [9] [] t55918 = true := by
  decide +kernel
def t55917 : CertTree := (.conflictDup 2 4 8 10)
theorem t55917_ok : checkTreeNode 12 85 10 [1,0,4,7,0,8,0,6,9,2,3] [] [] t55917 = true := by
  decide +kernel
def t55916 : CertTree := (.branch false t92386 [(1,t92387),(4,t92388),(8,t92389)])
theorem t55916_ok : checkTreeNode 12 85 10 [1,0,4,7,0,8,9,6,0,2,3] [] [] t55916 = true := by
  dsimp only [t55916, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t92386_ok,t92387_ok,t92388_ok,t92389_ok]
  decide +kernel
def t55915 : CertTree := (.dual 10002 [(294,p 0x5cb4a0b92730839441c820e31a3082),(1177,p 0x172d282241cc1ce5122082)] [])
theorem t55915_ok : checkTreeNode 12 85 10 [1,0,4,7,9,8,0,6,0,2,3] [] [] t55915 = true := by
  decide +kernel
def t55914 : CertTree := (.dual 10002 [(1667,p 0x172d282241cc3462902946),(1666,p 0x839c294a)] [])
theorem t55914_ok : checkTreeNode 12 85 10 [1,9,4,7,0,8,0,6,0,2,3] [] [] t55914 = true := by
  decide +kernel
def t55913 : CertTree := (.dual 48 [(2,p 0xb96941724e622394818a3162882),(1,p 0xb96941320e61e314814a3122082),(2,p 0x5cb4a0890730f18a4122082),(3,p 0xb4a488e730d14a40e1882),(1,p 0x39ce14a50a1082)] [])
theorem t55913_ok : checkTreeNode 12 85 10 [1,0,4,7,0,8,0,6,0,2,3] [9] [] t55913 = true := by
  decide +kernel
def t55912 : CertTree := (.conflictDup 1 3 8 10)
theorem t55912_ok : checkTreeNode 12 85 10 [1,7,4,0,0,0,0,6,9,2,3] [] [] t55912 = true := by
  decide +kernel
def t55911 : CertTree := (.dual 1 [(1,p 0x94a46962108)] [])
theorem t55911_ok : checkTreeNode 12 85 10 [1,7,4,0,0,0,9,6,0,2,3] [] [] t55911 = true := by
  decide +kernel
def t55910 : CertTree := (.branch false t92381 [(3,t92382),(4,t92383),(6,t92384),(8,t92385)])
theorem t55910_ok : checkTreeNode 12 85 10 [1,7,4,0,0,9,0,6,0,2,3] [] [] t55910 = true := by
  dsimp only [t55910, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t92381_ok,t92382_ok,t92383_ok,t92384_ok,t92385_ok]
  decide +kernel
def t55909 : CertTree := (.branch false t92376 [(3,t92377),(5,t92378),(6,t92379),(8,t92380)])
theorem t55909_ok : checkTreeNode 12 85 10 [1,7,4,0,9,0,0,6,0,2,3] [] [] t55909 = true := by
  dsimp only [t55909, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t92376_ok,t92377_ok,t92378_ok,t92379_ok,t92380_ok]
  decide +kernel
def t55908 : CertTree := (.dual 10002 [(1667,p 0x2e5a504513462902946),(1666,p 0x79a294a)] [])
theorem t55908_ok : checkTreeNode 12 85 10 [1,7,4,9,0,0,0,6,0,2,3] [] [] t55908 = true := by
  decide +kernel
def t55907 : CertTree := (.dual 48 [(2,p 0x172d282e9a278c41852082902),(1,p 0x172d282689e68a41842082102),(2,p 0x172d282289e68841842082102),(3,p 0x2d292279a2908),(1,p 0x1e6962108)] [])
theorem t55907_ok : checkTreeNode 12 85 10 [1,7,4,0,0,0,0,6,0,2,3] [9] [] t55907 = true := by
  decide +kernel
def t29956 : CertTree := (.conflictDup 6 8 8 11)
theorem t29956_ok : checkTreeNode 12 85 9 [1,0,4,0,0,0,7,6,8,2,3] [] [] t29956 = true := by
  decide +kernel
def t29955 : CertTree := (.branch false t55960 [(1,t55961),(3,t55962),(4,t55963),(8,t55964)])
theorem t29955_ok : checkTreeNode 12 85 9 [1,0,4,0,0,8,7,6,0,2,3] [] [] t29955 = true := by
  dsimp only [t29955, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t55960_ok,t55961_ok,t55962_ok,t55963_ok,t55964_ok]
  decide +kernel
def t29954 : CertTree := (.branch false t55955 [(1,t55956),(3,t55957),(5,t55958),(8,t55959)])
theorem t29954_ok : checkTreeNode 12 85 9 [1,0,4,0,8,0,7,6,0,2,3] [] [] t29954 = true := by
  dsimp only [t29954, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t55955_ok,t55956_ok,t55957_ok,t55958_ok,t55959_ok]
  decide +kernel
def t29953 : CertTree := (.branch false t55950 [(1,t55951),(4,t55952),(5,t55953),(8,t55954)])
theorem t29953_ok : checkTreeNode 12 85 9 [1,0,4,8,0,0,7,6,0,2,3] [] [] t29953 = true := by
  dsimp only [t29953, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t55950_ok,t55951_ok,t55952_ok,t55953_ok,t55954_ok]
  decide +kernel
def t29952 : CertTree := (.conflictDup 0 3 6 8)
theorem t29952_ok : checkTreeNode 12 85 9 [1,8,4,0,0,0,7,6,0,2,3] [] [] t29952 = true := by
  decide +kernel
def t29951 : CertTree := (.dual 48 [(2,p 0x172d2816939344f1883162882),(1,p 0x172d281293913cd1483122082),(2,p 0xb9694113cd1083122082),(3,p 0x5a523cd14840e1882),(1,p 0x34b10840a1082)] [])
theorem t29951_ok : checkTreeNode 12 85 9 [1,0,4,0,0,0,7,6,0,2,3] [8] [] t29951 = true := by
  decide +kernel
def t29950 : CertTree := (.dual 10000 [(143,p 0x2e59cc44d1883122082),(571,p 0x2a41cc3cd1883122082),(1429,p 0x2239cc34b10830e1882)] [])
theorem t29950_ok : checkTreeNode 12 85 9 [1,0,4,0,0,7,0,6,8,2,3] [] [] t29950 = true := by
  decide +kernel
def t29949 : CertTree := (.branch false t55945 [(1,t55946),(3,t55947),(4,t55948),(8,t55949)])
theorem t29949_ok : checkTreeNode 12 85 9 [1,0,4,0,0,7,8,6,0,2,3] [] [] t29949 = true := by
  dsimp only [t29949, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t55945_ok,t55946_ok,t55947_ok,t55948_ok,t55949_ok]
  decide +kernel
def t29948 : CertTree := (.branch false t55940 [(1,t55941),(3,t55942),(6,t55943),(8,t55944)])
theorem t29948_ok : checkTreeNode 12 85 9 [1,0,4,0,8,7,0,6,0,2,3] [] [] t29948 = true := by
  dsimp only [t29948, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t55940_ok,t55941_ok,t55942_ok,t55943_ok,t55944_ok]
  decide +kernel
def t29947 : CertTree := (.branch false t55935 [(1,t55936),(4,t55937),(6,t55938),(8,t55939)])
theorem t29947_ok : checkTreeNode 12 85 9 [1,0,4,8,0,7,0,6,0,2,3] [] [] t29947 = true := by
  dsimp only [t29947, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t55935_ok,t55936_ok,t55937_ok,t55938_ok,t55939_ok]
  decide +kernel
def t29946 : CertTree := (.advance 0 2 t55934)
theorem t29946_ok : checkTreeNode 12 85 9 [1,8,4,0,0,7,0,6,0,2,3] [] [] t29946 = true := by
  dsimp only [t29946, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t55934_ok]
  decide +kernel
def t29945 : CertTree := (.dual 48 [(2,p 0x172d282e49cc44f1883162882),(1,p 0x172d282641cc3cd1483122082),(2,p 0x172d282241cc3cd1083122082),(3,p 0xb4a488e730d14840e1882),(1,p 0xe738b10840a1082)] [])
theorem t29945_ok : checkTreeNode 12 85 9 [1,0,4,0,0,7,0,6,0,2,3] [8] [] t29945 = true := by
  decide +kernel
def t29944 : CertTree := (.dual 4 [(1,p 0x2278e628b14830e1882)] [])
theorem t29944_ok : checkTreeNode 12 85 9 [1,0,4,0,7,0,0,6,8,2,3] [] [] t29944 = true := by
  decide +kernel
def t29943 : CertTree := (.branch false t55929 [(1,t55930),(3,t55931),(5,t55932),(8,t55933)])
theorem t29943_ok : checkTreeNode 12 85 9 [1,0,4,0,7,0,8,6,0,2,3] [] [] t29943 = true := by
  dsimp only [t29943, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t55929_ok,t55930_ok,t55931_ok,t55932_ok,t55933_ok]
  decide +kernel
def t29942 : CertTree := (.branch false t55924 [(1,t55925),(3,t55926),(6,t55927),(8,t55928)])
theorem t29942_ok : checkTreeNode 12 85 9 [1,0,4,0,7,8,0,6,0,2,3] [] [] t29942 = true := by
  dsimp only [t29942, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t55924_ok,t55925_ok,t55926_ok,t55927_ok,t55928_ok]
  decide +kernel
def t29941 : CertTree := (.dual 10000 [(114,p 0xb9694174c8314398818c3162882),(454,p 0xb969417448314398818c3162882),(227,p 0xb969417447314318818c3162882),(455,p 0xb969411447314318818c3162882)] [])
theorem t29941_ok : checkTreeNode 12 85 9 [1,0,4,8,7,0,0,6,0,2,3] [] [] t29941 = true := by
  decide +kernel
def t29940 : CertTree := (.advance 0 2 t55923)
theorem t29940_ok : checkTreeNode 12 85 9 [1,8,4,0,7,0,0,6,0,2,3] [] [] t29940 = true := by
  dsimp only [t29940, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t55923_ok]
  decide +kernel
def t29939 : CertTree := (.dual 48 [(2,p 0x172d282e990628f1883162882),(1,p 0x172d282688e628d1483122082),(2,p 0x172d282288e628d1083122082),(3,p 0xb4a489e318a14840e1882),(1,p 0x1e318c10840a1082)] [])
theorem t29939_ok : checkTreeNode 12 85 9 [1,0,4,0,7,0,0,6,0,2,3] [8] [] t29939 = true := by
  decide +kernel
def t29938 : CertTree := (.dual 48 [(2,p 0x2e9a2394818a3162882),(1,p 0x2689e314814a3122082),(2,p 0x1144f18a4122082),(3,p 0x113cd14a40e1882),(1,p 0x3cd14a50a1082)] [])
theorem t29938_ok : checkTreeNode 12 85 9 [1,0,4,7,0,0,0,6,8,2,3] [] [] t29938 = true := by
  decide +kernel
def t29937 : CertTree := (.branch false t55918 [(1,t55919),(4,t55920),(5,t55921),(8,t55922)])
theorem t29937_ok : checkTreeNode 12 85 9 [1,0,4,7,0,0,8,6,0,2,3] [] [] t29937 = true := by
  dsimp only [t29937, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t55918_ok,t55919_ok,t55920_ok,t55921_ok,t55922_ok]
  decide +kernel
def t29936 : CertTree := (.branch false t55913 [(1,t55914),(4,t55915),(6,t55916),(8,t55917)])
theorem t29936_ok : checkTreeNode 12 85 9 [1,0,4,7,0,8,0,6,0,2,3] [] [] t29936 = true := by
  dsimp only [t29936, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t55913_ok,t55914_ok,t55915_ok,t55916_ok,t55917_ok]
  decide +kernel
def t29935 : CertTree := (.dual 10000 [(114,p 0xb9694174c8314398818c3162882),(454,p 0xb969417448314398818c3162882),(227,p 0xb969417447314318818c3162882),(455,p 0xb969411447314318818c3162882)] [])
theorem t29935_ok : checkTreeNode 12 85 9 [1,0,4,7,8,0,0,6,0,2,3] [] [] t29935 = true := by
  decide +kernel
def t29934 : CertTree := (.dual 10002 [(1667,p 0x2e5a504513462902946),(1666,p 0x89a294a)] [])
theorem t29934_ok : checkTreeNode 12 85 9 [1,8,4,7,0,0,0,6,0,2,3] [] [] t29934 = true := by
  decide +kernel
def t29933 : CertTree := (.dual 48 [(2,p 0x172d282e9a2394818a3162882),(1,p 0x172d282689e314814a3122082),(2,p 0xb96941144f18a4122082),(3,p 0x1694913cd14a40e1882),(1,p 0x3cd14a50a1082)] [])
theorem t29933_ok : checkTreeNode 12 85 9 [1,0,4,7,0,0,0,6,0,2,3] [8] [] t29933 = true := by
  decide +kernel
def t29932 : CertTree := (.branch false t55907 [(3,t55908),(4,t55909),(5,t55910),(6,t55911),(8,t55912)])
theorem t29932_ok : checkTreeNode 12 85 9 [1,7,4,0,0,0,0,6,0,2,3] [] [] t29932 = true := by
  dsimp only [t29932, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t55907_ok,t55908_ok,t55909_ok,t55910_ok,t55911_ok,t55912_ok]
  decide +kernel
def t15198 : CertTree := (.dual 10000 [(234,p 0x5d73cf1883122082),(351,p 0x54f3cd1483122082),(351,p 0x4cf3cd14830e1882),(204,p 0x4cf3cd10830e1882),(410,p 0x3cf34b10830e1882),(146,p 0x3cf34b10830a1082),(29,p 0xf3cd14840a1082),(1140,p 0xf34b10840a1082)] [])
theorem t15198_ok : checkTreeNode 12 85 8 [1,0,4,0,0,0,0,6,7,2,3] [] [] t15198 = true := by
  decide +kernel
def t15197 : CertTree := (.branch false t29951 [(1,t29952),(3,t29953),(4,t29954),(5,t29955),(8,t29956)])
theorem t15197_ok : checkTreeNode 12 85 8 [1,0,4,0,0,0,7,6,0,2,3] [] [] t15197 = true := by
  dsimp only [t15197, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t29951_ok,t29952_ok,t29953_ok,t29954_ok,t29955_ok,t29956_ok]
  decide +kernel
def t15196 : CertTree := (.branch false t29945 [(1,t29946),(3,t29947),(4,t29948),(6,t29949),(8,t29950)])
theorem t15196_ok : checkTreeNode 12 85 8 [1,0,4,0,0,7,0,6,0,2,3] [] [] t15196 = true := by
  dsimp only [t15196, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t29945_ok,t29946_ok,t29947_ok,t29948_ok,t29949_ok,t29950_ok]
  decide +kernel
def t15195 : CertTree := (.branch false t29939 [(1,t29940),(3,t29941),(5,t29942),(6,t29943),(8,t29944)])
theorem t15195_ok : checkTreeNode 12 85 8 [1,0,4,0,7,0,0,6,0,2,3] [] [] t15195 = true := by
  dsimp only [t15195, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t29939_ok,t29940_ok,t29941_ok,t29942_ok,t29943_ok,t29944_ok]
  decide +kernel
def t15194 : CertTree := (.branch false t29933 [(1,t29934),(4,t29935),(5,t29936),(6,t29937),(8,t29938)])
theorem t15194_ok : checkTreeNode 12 85 8 [1,0,4,7,0,0,0,6,0,2,3] [] [] t15194 = true := by
  dsimp only [t15194, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t29933_ok,t29934_ok,t29935_ok,t29936_ok,t29937_ok,t29938_ok]
  decide +kernel
def t15193 : CertTree := (.advance 0 2 t29932)
theorem t15193_ok : checkTreeNode 12 85 8 [1,7,4,0,0,0,0,6,0,2,3] [] [] t15193 = true := by
  dsimp only [t15193, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t29932_ok]
  decide +kernel
def t15192 : CertTree := (.dual 48 [(2,p 0x2e5a505d344f1883162882),(1,p 0x2e5a504d13cd1483122082),(2,p 0x2e5a504513cd1083122082),(3,p 0x1694913cd14840e1882),(1,p 0xf34b10840a1082)] [])
theorem t15192_ok : checkTreeNode 12 85 8 [1,0,4,0,0,0,0,6,0,2,3] [7] [] t15192 = true := by
  decide +kernel
def t7151 : CertTree := (.branch false t15192 [(1,t15193),(3,t15194),(4,t15195),(5,t15196),(6,t15197),(8,t15198)])
theorem t7151_ok : checkTreeNode 12 85 7 [1,0,4,0,0,0,0,6,0,2,3] [] [] t7151 = true := by
  dsimp only [t7151, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t15192_ok,t15193_ok,t15194_ok,t15195_ok,t15196_ok,t15197_ok,t15198_ok]
  decide +kernel
end Pure12L85
