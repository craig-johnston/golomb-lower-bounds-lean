import Pure12L85C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000

namespace Pure12L85
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge
open LeapsInBounds.Golomb
def t205323 : CertTree := (.conflictDup 4 7 8 11)
theorem t205323_ok : checkTreeNode 12 85 15 [1,8,11,13,3,12,6,4,14,5,2] [] [] t205323 = true := by
  decide +kernel
def t205322 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c),(1,p 0x5cb4a04a4e),(2,p 0x2e5a50),(3,p 0x5a52)] [])
theorem t205322_ok : checkTreeNode 12 85 15 [1,8,11,13,3,12,6,4,0,5,2] [14] [] t205322 = true := by
  decide +kernel
def t194751 : CertTree := (.conflictDup 0 3 8 11)
theorem t194751_ok : checkTreeNode 12 85 14 [1,8,11,0,3,12,6,4,13,5,2] [] [] t194751 = true := by
  decide +kernel
def t194750 : CertTree := (.branch false t205322 [(8,t205323)])
theorem t194750_ok : checkTreeNode 12 85 14 [1,8,11,13,3,12,6,4,0,5,2] [] [] t194750 = true := by
  dsimp only [t194750, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t205322_ok,t205323_ok]
  decide +kernel
def t194749 : CertTree := (.dual 48 [(2,p 0x172d2816938949878c41852082902),(1,p 0xb96940949c68a41842082102),(2,p 0x5cb4a068841842082102),(3,p 0xb4a42908),(1,p 0x2108)] [])
theorem t194749_ok : checkTreeNode 12 85 14 [1,8,11,0,3,12,6,4,0,5,2] [13] [] t194749 = true := by
  decide +kernel
def t194748 : CertTree := (.conflictDup 0 3 8 11)
theorem t194748_ok : checkTreeNode 12 85 14 [1,8,11,12,3,0,6,4,13,5,2] [] [] t194748 = true := by
  decide +kernel
def t194747 : CertTree := (.conflictDup 2 4 5 8)
theorem t194747_ok : checkTreeNode 12 85 14 [1,8,11,12,3,13,6,4,0,5,2] [] [] t194747 = true := by
  decide +kernel
def t194746 : CertTree := (.dual 48 [(2,p 0xb96940b49c99062873103186),(1,p 0x5cb4a04a4e4473143188),(2,p 0x2e5a504473143188),(3,p 0x2d291e318a),(1,p 0x318c)] [])
theorem t194746_ok : checkTreeNode 12 85 14 [1,8,11,12,3,0,6,4,0,5,2] [13] [] t194746 = true := by
  decide +kernel
def t194745 : CertTree := (.conflictDup 4 7 7 10)
theorem t194745_ok : checkTreeNode 12 85 14 [1,9,6,0,3,11,8,4,13,5,2] [] [] t194745 = true := by
  decide +kernel
def t194744 : CertTree := (.conflictDup 2 4 5 7)
theorem t194744_ok : checkTreeNode 12 85 14 [1,9,6,13,3,11,8,4,0,5,2] [] [] t194744 = true := by
  decide +kernel
def t194743 : CertTree := (.dual 48 [(2,p 0x172d2816938949878c41852082902),(1,p 0xb96940949c68a41842082102),(2,p 0x5cb4a068841842082102),(3,p 0xb4a42908),(1,p 0x2108)] [])
theorem t194743_ok : checkTreeNode 12 85 14 [1,9,6,0,3,11,8,4,0,5,2] [13] [] t194743 = true := by
  decide +kernel
def t173357 : CertTree := (.conflictDup 5 7 8 10)
theorem t173357_ok : checkTreeNode 12 85 13 [1,8,0,0,3,11,6,4,12,5,2] [] [] t173357 = true := by
  decide +kernel
def t173356 : CertTree := (.dual 10 [(1,p 0xb96940b49c4a4c34518828c2)] [])
theorem t173356_ok : checkTreeNode 12 85 13 [1,8,0,12,3,11,6,4,0,5,2] [] [] t173356 = true := by
  decide +kernel
def t173355 : CertTree := (.conflictDup 0 3 5 8)
theorem t173355_ok : checkTreeNode 12 85 13 [1,8,12,0,3,11,6,4,0,5,2] [] [] t173355 = true := by
  decide +kernel
def t173354 : CertTree := (.dual 48 [(2,p 0x2e5a502d2712930f34518828c2),(1,p 0x172d2812938d2c418820c2),(2,p 0xb96940d24418820c2),(3,p 0x16948b1c318818c2),(1,p 0x2108)] [])
theorem t173354_ok : checkTreeNode 12 85 13 [1,8,0,0,3,11,6,4,0,5,2] [12] [] t173354 = true := by
  decide +kernel
def t173353 : CertTree := (.conflictDup 1 3 8 11)
theorem t173353_ok : checkTreeNode 12 85 13 [1,8,11,0,3,0,6,4,12,5,2] [] [] t173353 = true := by
  decide +kernel
def t173352 : CertTree := (.branch false t194749 [(3,t194750),(8,t194751)])
theorem t173352_ok : checkTreeNode 12 85 13 [1,8,11,0,3,12,6,4,0,5,2] [] [] t173352 = true := by
  dsimp only [t173352, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t194749_ok,t194750_ok,t194751_ok]
  decide +kernel
def t173351 : CertTree := (.branch false t194746 [(5,t194747),(8,t194748)])
theorem t173351_ok : checkTreeNode 12 85 13 [1,8,11,12,3,0,6,4,0,5,2] [] [] t173351 = true := by
  dsimp only [t173351, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t194746_ok,t194747_ok,t194748_ok]
  decide +kernel
def t173350 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e4c831478c41852082902),(1,p 0x5cb4a04a4e44731468a41842082102),(2,p 0x2e5a5044731468841842082102),(3,p 0x5a523c63142908),(1,p 0x63182108)] [])
theorem t173350_ok : checkTreeNode 12 85 13 [1,8,11,0,3,0,6,4,0,5,2] [12] [] t173350 = true := by
  decide +kernel
def t173349 : CertTree := (.conflictDup 0 3 8 11)
theorem t173349_ok : checkTreeNode 12 85 13 [1,10,8,0,3,6,0,4,12,5,2] [] [] t173349 = true := by
  decide +kernel
def t173348 : CertTree := (.conflictDup 1 3 5 7)
theorem t173348_ok : checkTreeNode 12 85 13 [1,10,8,0,3,6,12,4,0,5,2] [] [] t173348 = true := by
  decide +kernel
def t173347 : CertTree := (.dual 10003 [(455,p 0x2e5a5054839841ca),(909,p 0x2e5a504c839841ca)] [])
theorem t173347_ok : checkTreeNode 12 85 13 [1,10,8,12,3,6,0,4,0,5,2] [] [] t173347 = true := by
  decide +kernel
def t173346 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839478c41852082902),(1,p 0x5cb4a0990730739468a41842082102),(2,p 0x5cb4a0890730739468841842082102),(3,p 0x5a524473982908),(1,p 0x739c2108)] [])
theorem t173346_ok : checkTreeNode 12 85 13 [1,10,8,0,3,6,0,4,0,5,2] [12] [] t173346 = true := by
  decide +kernel
def t173345 : CertTree := (.branch false t194743 [(3,t194744),(8,t194745)])
theorem t173345_ok : checkTreeNode 12 85 13 [1,9,6,0,3,11,8,4,0,5,2] [] [] t173345 = true := by
  dsimp only [t173345, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t194743_ok,t194744_ok,t194745_ok]
  decide +kernel
def t173344 : CertTree := (.conflictDup 0 3 7 9)
theorem t173344_ok : checkTreeNode 12 85 13 [1,9,6,0,3,8,0,4,12,5,2] [] [] t173344 = true := by
  decide +kernel
def t173343 : CertTree := (.conflictDup 0 3 6 8)
theorem t173343_ok : checkTreeNode 12 85 13 [1,9,6,0,3,8,12,4,0,5,2] [] [] t173343 = true := by
  decide +kernel
def t173342 : CertTree := (.conflictDup 1 3 3 5)
theorem t173342_ok : checkTreeNode 12 85 13 [1,9,6,12,3,8,0,4,0,5,2] [] [] t173342 = true := by
  decide +kernel
def t173341 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839478c41852082902),(1,p 0x5cb4a0990730739468a41842082102),(2,p 0x5cb4a0890730739468841842082102),(3,p 0x5a524473982908),(1,p 0x739c2108)] [])
theorem t173341_ok : checkTreeNode 12 85 13 [1,9,6,0,3,8,0,4,0,5,2] [12] [] t173341 = true := by
  decide +kernel
def t139137 : CertTree := (.dual 9998 [(312,p 0x992628f2c518828c2),(625,p 0x990628d2c518828c2),(313,p 0x890628b2c318818c2)] [])
theorem t139137_ok : checkTreeNode 12 85 12 [1,8,0,0,3,0,6,4,11,5,2] [] [] t139137 = true := by
  decide +kernel
def t139136 : CertTree := (.branch false t173354 [(2,t173355),(3,t173356),(8,t173357)])
theorem t139136_ok : checkTreeNode 12 85 12 [1,8,0,0,3,11,6,4,0,5,2] [] [] t139136 = true := by
  dsimp only [t139136, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t173354_ok,t173355_ok,t173356_ok,t173357_ok]
  decide +kernel
def t139135 : CertTree := (.dual 9 [(1,p 0x5cb4a05a4e44831441882c518828c2)] [])
theorem t139135_ok : checkTreeNode 12 85 12 [1,8,0,11,3,0,6,4,0,5,2] [] [] t139135 = true := by
  decide +kernel
def t139134 : CertTree := (.branch false t173350 [(3,t173351),(5,t173352),(8,t173353)])
theorem t139134_ok : checkTreeNode 12 85 12 [1,8,11,0,3,0,6,4,0,5,2] [] [] t139134 = true := by
  dsimp only [t139134, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t173350_ok,t173351_ok,t173352_ok,t173353_ok]
  decide +kernel
def t139133 : CertTree := (.dual 48 [(2,p 0xb96940b49c990628f34518828c2),(1,p 0xb96940949c88e628d2c418820c2),(2,p 0x5cb4a088e628d24418820c2),(3,p 0xb4a478c628b1c318818c2),(1,p 0x63182108)] [])
theorem t139133_ok : checkTreeNode 12 85 12 [1,8,0,0,3,0,6,4,0,5,2] [11] [] t139133 = true := by
  decide +kernel
def t139132 : CertTree := (.branch false t173346 [(3,t173347),(6,t173348),(8,t173349)])
theorem t139132_ok : checkTreeNode 12 85 12 [1,10,8,0,3,6,0,4,0,5,2] [] [] t139132 = true := by
  dsimp only [t139132, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t173346_ok,t173347_ok,t173348_ok,t173349_ok]
  decide +kernel
def t139131 : CertTree := (.conflictDup 0 3 8 10)
theorem t139131_ok : checkTreeNode 12 85 12 [1,9,6,0,3,0,8,4,11,5,2] [] [] t139131 = true := by
  decide +kernel
def t139130 : CertTree := (.advance 6 8 t173345)
theorem t139130_ok : checkTreeNode 12 85 12 [1,9,6,0,3,11,8,4,0,5,2] [] [] t139130 = true := by
  dsimp only [t139130, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t173345_ok]
  decide +kernel
def t139129 : CertTree := (.dual 9 [(1,p 0xb96940b49c89062873103186)] [])
theorem t139129_ok : checkTreeNode 12 85 12 [1,9,6,11,3,0,8,4,0,5,2] [] [] t139129 = true := by
  decide +kernel
def t139128 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e4c831478c41852082902),(1,p 0x5cb4a04a4e44731468a41842082102),(2,p 0x2e5a5044731468841842082102),(3,p 0x5a523c63142908),(1,p 0x63182108)] [])
theorem t139128_ok : checkTreeNode 12 85 12 [1,9,6,0,3,0,8,4,0,5,2] [11] [] t139128 = true := by
  decide +kernel
def t139127 : CertTree := (.branch false t173341 [(3,t173342),(6,t173343),(8,t173344)])
theorem t139127_ok : checkTreeNode 12 85 12 [1,9,6,0,3,8,0,4,0,5,2] [] [] t139127 = true := by
  dsimp only [t139127, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t173341_ok,t173342_ok,t173343_ok,t173344_ok]
  decide +kernel
def t139126 : CertTree := (.conflictDup 0 3 7 9)
theorem t139126_ok : checkTreeNode 12 85 12 [1,8,6,0,3,10,0,4,11,5,2] [] [] t139126 = true := by
  decide +kernel
def t139125 : CertTree := (.conflictDup 0 3 6 8)
theorem t139125_ok : checkTreeNode 12 85 12 [1,8,6,0,3,10,11,4,0,5,2] [] [] t139125 = true := by
  decide +kernel
def t139124 : CertTree := (.conflictDup 1 3 3 5)
theorem t139124_ok : checkTreeNode 12 85 12 [1,8,6,11,3,10,0,4,0,5,2] [] [] t139124 = true := by
  decide +kernel
def t139123 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839478c41852082902),(1,p 0x5cb4a0990730739468a41842082102),(2,p 0x5cb4a0890730739468841842082102),(3,p 0x5a524473982908),(1,p 0x739c2108)] [])
theorem t139123_ok : checkTreeNode 12 85 12 [1,8,6,0,3,10,0,4,0,5,2] [11] [] t139123 = true := by
  decide +kernel
def t100416 : CertTree := (.branch false t139133 [(2,t139134),(3,t139135),(5,t139136),(8,t139137)])
theorem t100416_ok : checkTreeNode 12 85 11 [1,8,0,0,3,0,6,4,0,5,2] [] [] t100416 = true := by
  dsimp only [t100416, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t139133_ok,t139134_ok,t139135_ok,t139136_ok,t139137_ok]
  decide +kernel
def t100415 : CertTree := (.conflictDup 3 6 8 11)
theorem t100415_ok : checkTreeNode 12 85 11 [1,0,0,8,3,6,0,4,10,5,2] [] [] t100415 = true := by
  decide +kernel
def t100414 : CertTree := (.dual 9998 [(526,p 0x172d281693894986962882),(181,p 0x172d281693894985962882),(115,p 0x172d281693894985922082),(181,p 0xb96940b49c5922082),(148,p 0x94a448e1882),(148,p 0x38e1882),(691,p 0xa1082)] [])
theorem t100414_ok : checkTreeNode 12 85 11 [1,0,0,8,3,6,10,4,0,5,2] [] [] t100414 = true := by
  decide +kernel
def t100413 : CertTree := (.dual 10000 [(208,p 0x5cb4a0b92730939441c820e31a3082),(105,p 0x5cb4a0992730839441c81ce31a3082),(1145,p 0x172d282241cc1ce5122082)] [])
theorem t100413_ok : checkTreeNode 12 85 11 [1,0,10,8,3,6,0,4,0,5,2] [] [] t100413 = true := by
  decide +kernel
def t100412 : CertTree := (.conflictDup 0 2 3 5)
theorem t100412_ok : checkTreeNode 12 85 11 [1,10,0,8,3,6,0,4,0,5,2] [] [] t100412 = true := by
  decide +kernel
def t100411 : CertTree := (.dual 48 [(2,p 0xb96941724e61072873906962882),(1,p 0x5cb4a099073073945922082),(2,p 0x5cb4a089073073944922082),(3,p 0x5a5244739838e1882),(1,p 0x1ce70a1082)] [])
theorem t100411_ok : checkTreeNode 12 85 11 [1,0,0,8,3,6,0,4,0,5,2] [10] [] t100411 = true := by
  decide +kernel
def t100410 : CertTree := (.dual 10001 [(588,p 0x1320e610728d18830e1882),(588,p 0x1120e60e728d18830e1882),(589,p 0x1120e60e728d14830e1882)] [])
theorem t100410_ok : checkTreeNode 12 85 11 [1,0,8,0,3,6,0,4,10,5,2] [] [] t100410 = true := by
  decide +kernel
def t100409 : CertTree := (.dual 15 [(1,p 0x5cb4a05a4e2d261692911c831a3082)] [])
theorem t100409_ok : checkTreeNode 12 85 11 [1,0,8,0,3,6,10,4,0,5,2] [] [] t100409 = true := by
  decide +kernel
def t100408 : CertTree := (.dual 10000 [(208,p 0x5cb4a0b92730939441c820e31a3082),(105,p 0x5cb4a0992730839441c81ce31a3082),(1145,p 0x172d282241cc1ce5122082)] [])
theorem t100408_ok : checkTreeNode 12 85 11 [1,0,8,10,3,6,0,4,0,5,2] [] [] t100408 = true := by
  decide +kernel
def t100407 : CertTree := (.advance 0 2 t139132)
theorem t100407_ok : checkTreeNode 12 85 11 [1,10,8,0,3,6,0,4,0,5,2] [] [] t100407 = true := by
  dsimp only [t100407, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t139132_ok]
  decide +kernel
def t100406 : CertTree := (.dual 48 [(2,p 0xb96941724e610728f1883162882),(1,p 0xb96941320e60e728d1483122082),(2,p 0xb96941120e60e728d1083122082),(3,p 0x2d292239cc14840e1882),(1,p 0x39ce10840a1082)] [])
theorem t100406_ok : checkTreeNode 12 85 11 [1,0,8,0,3,6,0,4,0,5,2] [10] [] t100406 = true := by
  decide +kernel
def t100405 : CertTree := (.conflictDup 3 6 8 11)
theorem t100405_ok : checkTreeNode 12 85 11 [1,0,0,6,3,8,0,4,10,5,2] [] [] t100405 = true := by
  decide +kernel
def t100404 : CertTree := (.dual 9998 [(526,p 0x172d281693894986962882),(181,p 0x172d281693894985962882),(115,p 0x172d281693894985922082),(181,p 0xb96940b49c5922082),(148,p 0x94a448e1882),(148,p 0x38e1882),(691,p 0xa1082)] [])
theorem t100404_ok : checkTreeNode 12 85 11 [1,0,0,6,3,8,10,4,0,5,2] [] [] t100404 = true := by
  decide +kernel
def t100403 : CertTree := (.dual 10000 [(208,p 0x5cb4a0b92730939441c820e31a3082),(105,p 0x5cb4a0992730839441c81ce31a3082),(1145,p 0x172d282241cc1ce5122082)] [])
theorem t100403_ok : checkTreeNode 12 85 11 [1,0,10,6,3,8,0,4,0,5,2] [] [] t100403 = true := by
  decide +kernel
def t100402 : CertTree := (.conflictDup 0 2 4 6)
theorem t100402_ok : checkTreeNode 12 85 11 [1,10,0,6,3,8,0,4,0,5,2] [] [] t100402 = true := by
  decide +kernel
def t100401 : CertTree := (.dual 48 [(2,p 0xb96941724e61072873906962882),(1,p 0x5cb4a099073073945922082),(2,p 0x5cb4a089073073944922082),(3,p 0x5a5244739838e1882),(1,p 0x1ce70a1082)] [])
theorem t100401_ok : checkTreeNode 12 85 11 [1,0,0,6,3,8,0,4,0,5,2] [10] [] t100401 = true := by
  decide +kernel
def t100400 : CertTree := (.branch false t139128 [(3,t139129),(5,t139130),(8,t139131)])
theorem t100400_ok : checkTreeNode 12 85 11 [1,9,6,0,3,0,8,4,0,5,2] [] [] t100400 = true := by
  dsimp only [t100400, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t139128_ok,t139129_ok,t139130_ok,t139131_ok]
  decide +kernel
def t100399 : CertTree := (.conflictDup 5 7 8 11)
theorem t100399_ok : checkTreeNode 12 85 11 [1,0,6,0,3,8,9,4,10,5,2] [] [] t100399 = true := by
  decide +kernel
def t100398 : CertTree := (.conflictDup 3 5 6 8)
theorem t100398_ok : checkTreeNode 12 85 11 [1,0,6,10,3,8,9,4,0,5,2] [] [] t100398 = true := by
  decide +kernel
def t100397 : CertTree := (.conflictDup 0 3 5 7)
theorem t100397_ok : checkTreeNode 12 85 11 [1,10,6,0,3,8,9,4,0,5,2] [] [] t100397 = true := by
  decide +kernel
def t100396 : CertTree := (.dual 48 [(2,p 0x2e5a502d2712930f1883162882),(1,p 0x172d2812938d1483122082),(2,p 0xb96940d1083122082),(3,p 0x5a5214840e1882),(1,p 0x10840a1082)] [])
theorem t100396_ok : checkTreeNode 12 85 11 [1,0,6,0,3,8,9,4,0,5,2] [10] [] t100396 = true := by
  decide +kernel
def t100395 : CertTree := (.advance 4 6 t139127)
theorem t100395_ok : checkTreeNode 12 85 11 [1,9,6,0,3,8,0,4,0,5,2] [] [] t100395 = true := by
  dsimp only [t100395, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t139127_ok]
  decide +kernel
def t100394 : CertTree := (.conflictDup 0 3 8 10)
theorem t100394_ok : checkTreeNode 12 85 11 [1,8,6,0,3,0,0,4,10,5,2] [] [] t100394 = true := by
  decide +kernel
def t100393 : CertTree := (.conflictDup 1 3 6 8)
theorem t100393_ok : checkTreeNode 12 85 11 [1,8,6,0,3,0,10,4,0,5,2] [] [] t100393 = true := by
  decide +kernel
def t100392 : CertTree := (.branch false t139123 [(3,t139124),(6,t139125),(8,t139126)])
theorem t100392_ok : checkTreeNode 12 85 11 [1,8,6,0,3,10,0,4,0,5,2] [] [] t100392 = true := by
  dsimp only [t100392, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t139123_ok,t139124_ok,t139125_ok,t139126_ok]
  decide +kernel
def t100391 : CertTree := (.dual 8 [(1,p 0x172d282a89062863103186)] [])
theorem t100391_ok : checkTreeNode 12 85 11 [1,8,6,10,3,0,0,4,0,5,2] [] [] t100391 = true := by
  decide +kernel
def t100390 : CertTree := (.dual 48 [(2,p 0xb9694174c831478c41852082902),(1,p 0xb96941344731468a41842082102),(2,p 0xb96941144731468841842082102),(3,p 0x1694913c63142908),(1,p 0x3c63182108)] [])
theorem t100390_ok : checkTreeNode 12 85 11 [1,8,6,0,3,0,0,4,0,5,2] [10] [] t100390 = true := by
  decide +kernel
def t62511 : CertTree := (.dual 48 [(2,p 0x990628f1883162882),(1,p 0x88e628d1483122082),(2,p 0x88e628d1083122082),(3,p 0x1e318a14840e1882),(1,p 0x318c10840a1082)] [])
theorem t62511_ok : checkTreeNode 12 85 10 [1,0,8,0,3,0,6,4,9,5,2] [] [] t62511 = true := by
  decide +kernel
def t62510 : CertTree := (.dual 9998 [(769,p 0x5cb4a05a4e2d261292911c83162882),(1923,p 0xa1082)] [])
theorem t62510_ok : checkTreeNode 12 85 10 [1,0,8,0,3,9,6,4,0,5,2] [] [] t62510 = true := by
  decide +kernel
def t62509 : CertTree := (.dual 10003 [(526,p 0x5cb4a05a4e4c8314418818c3162882),(527,p 0x2e5a502d2722418a1cc4162882)] [])
theorem t62509_ok : checkTreeNode 12 85 10 [1,0,8,9,3,0,6,4,0,5,2] [] [] t62509 = true := by
  decide +kernel
def t62508 : CertTree := (.conflictDup 0 2 6 8)
theorem t62508_ok : checkTreeNode 12 85 10 [1,9,8,0,3,0,6,4,0,5,2] [] [] t62508 = true := by
  decide +kernel
def t62507 : CertTree := (.dual 48 [(2,p 0xb96940b49c990628f1883162882),(1,p 0xb96940949c88e628d1483122082),(2,p 0x5cb4a088e628d1083122082),(3,p 0x2d291e318a14840e1882),(1,p 0x318c10840a1082)] [])
theorem t62507_ok : checkTreeNode 12 85 10 [1,0,8,0,3,0,6,4,0,5,2] [9] [] t62507 = true := by
  decide +kernel
def t62506 : CertTree := (.advance 6 8 t100416)
theorem t62506_ok : checkTreeNode 12 85 10 [1,8,0,0,3,0,6,4,0,5,2] [] [] t62506 = true := by
  dsimp only [t62506, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t100416_ok]
  decide +kernel
def t62505 : CertTree := (.branch false t100411 [(1,t100412),(2,t100413),(6,t100414),(8,t100415)])
theorem t62505_ok : checkTreeNode 12 85 10 [1,0,0,8,3,6,0,4,0,5,2] [] [] t62505 = true := by
  dsimp only [t62505, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t100411_ok,t100412_ok,t100413_ok,t100414_ok,t100415_ok]
  decide +kernel
def t62504 : CertTree := (.branch false t100406 [(1,t100407),(3,t100408),(6,t100409),(8,t100410)])
theorem t62504_ok : checkTreeNode 12 85 10 [1,0,8,0,3,6,0,4,0,5,2] [] [] t62504 = true := by
  dsimp only [t62504, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t100406_ok,t100407_ok,t100408_ok,t100409_ok,t100410_ok]
  decide +kernel
def t62503 : CertTree := (.branch false t100401 [(1,t100402),(2,t100403),(6,t100404),(8,t100405)])
theorem t62503_ok : checkTreeNode 12 85 10 [1,0,0,6,3,8,0,4,0,5,2] [] [] t62503 = true := by
  dsimp only [t62503, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t100401_ok,t100402_ok,t100403_ok,t100404_ok,t100405_ok]
  decide +kernel
def t62502 : CertTree := (.dual 48 [(2,p 0x990628f1883162882),(1,p 0x88e628d1483122082),(2,p 0x88e628d1083122082),(3,p 0x1e318a14840e1882),(1,p 0x318c10840a1082)] [])
theorem t62502_ok : checkTreeNode 12 85 10 [1,0,6,0,3,0,8,4,9,5,2] [] [] t62502 = true := by
  decide +kernel
def t62501 : CertTree := (.conflictDup 4 6 6 8)
theorem t62501_ok : checkTreeNode 12 85 10 [1,0,6,0,3,9,8,4,0,5,2] [] [] t62501 = true := by
  decide +kernel
def t62500 : CertTree := (.conflictDup 3 5 6 8)
theorem t62500_ok : checkTreeNode 12 85 10 [1,0,6,9,3,0,8,4,0,5,2] [] [] t62500 = true := by
  decide +kernel
def t62499 : CertTree := (.advance 0 2 t100400)
theorem t62499_ok : checkTreeNode 12 85 10 [1,9,6,0,3,0,8,4,0,5,2] [] [] t62499 = true := by
  dsimp only [t62499, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t100400_ok]
  decide +kernel
def t62498 : CertTree := (.dual 48 [(2,p 0xb96940b49c990628f1883162882),(1,p 0xb96940949c88e628d1483122082),(2,p 0x5cb4a088e628d1083122082),(3,p 0x2d291e318a14840e1882),(1,p 0x318c10840a1082)] [])
theorem t62498_ok : checkTreeNode 12 85 10 [1,0,6,0,3,0,8,4,0,5,2] [9] [] t62498 = true := by
  decide +kernel
def t62497 : CertTree := (.dual 10 [(1,p 0x1320e60e728d14830e1882),(1,p 0x111ce60e728d14830e1882),(1,p 0xa1082)] [])
theorem t62497_ok : checkTreeNode 12 85 10 [1,0,6,0,3,8,0,4,9,5,2] [] [] t62497 = true := by
  decide +kernel
def t62496 : CertTree := (.branch false t100396 [(1,t100397),(3,t100398),(8,t100399)])
theorem t62496_ok : checkTreeNode 12 85 10 [1,0,6,0,3,8,9,4,0,5,2] [] [] t62496 = true := by
  dsimp only [t62496, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t100396_ok,t100397_ok,t100398_ok,t100399_ok]
  decide +kernel
def t62495 : CertTree := (.dual 10001 [(278,p 0x2e5a505c939841ca1ce4162882),(555,p 0x172d282641cc1ce5162882),(556,p 0x172d282241cc1ce5122082)] [])
theorem t62495_ok : checkTreeNode 12 85 10 [1,0,6,9,3,8,0,4,0,5,2] [] [] t62495 = true := by
  decide +kernel
def t62494 : CertTree := (.advance 0 2 t100395)
theorem t62494_ok : checkTreeNode 12 85 10 [1,9,6,0,3,8,0,4,0,5,2] [] [] t62494 = true := by
  dsimp only [t62494, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t100395_ok]
  decide +kernel
def t62493 : CertTree := (.dual 48 [(2,p 0xb96941724e610728f1883162882),(1,p 0xb96941320e60e728d1483122082),(2,p 0xb96941120e60e728d1083122082),(3,p 0x2d292239cc14840e1882),(1,p 0x39ce10840a1082)] [])
theorem t62493_ok : checkTreeNode 12 85 10 [1,0,6,0,3,8,0,4,0,5,2] [9] [] t62493 = true := by
  decide +kernel
def t62492 : CertTree := (.branch false t100390 [(3,t100391),(5,t100392),(6,t100393),(8,t100394)])
theorem t62492_ok : checkTreeNode 12 85 10 [1,8,6,0,3,0,0,4,0,5,2] [] [] t62492 = true := by
  dsimp only [t62492, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t100390_ok,t100391_ok,t100392_ok,t100393_ok,t100394_ok]
  decide +kernel
def t33306 : CertTree := (.dual 48 [(2,p 0x1320c51e6962882),(1,p 0x111cc51a5922082),(2,p 0x111cc51a4922082),(3,p 0xf18c51638e1882),(1,p 0x318c10840a1082)] [])
theorem t33306_ok : checkTreeNode 12 85 9 [1,0,0,0,3,0,6,4,8,5,2] [] [] t33306 = true := by
  decide +kernel
def t33305 : CertTree := (.dual 9998 [(385,p 0xb96940b49c5a4c2525227962882),(384,p 0xb96940b49c5a4c2525226962882),(385,p 0x1238a1082),(1538,p 0x38a1082)] [])
theorem t33305_ok : checkTreeNode 12 85 9 [1,0,0,0,3,8,6,4,0,5,2] [] [] t33305 = true := by
  decide +kernel
def t33304 : CertTree := (.dual 9 [(1,p 0xb96940b49c89062883105962882)] [])
theorem t33304_ok : checkTreeNode 12 85 9 [1,0,0,8,3,0,6,4,0,5,2] [] [] t33304 = true := by
  decide +kernel
def t33303 : CertTree := (.branch false t62507 [(1,t62508),(3,t62509),(5,t62510),(8,t62511)])
theorem t33303_ok : checkTreeNode 12 85 9 [1,0,8,0,3,0,6,4,0,5,2] [] [] t33303 = true := by
  dsimp only [t33303, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t62507_ok,t62508_ok,t62509_ok,t62510_ok,t62511_ok]
  decide +kernel
def t33302 : CertTree := (.advance 0 2 t62506)
theorem t33302_ok : checkTreeNode 12 85 9 [1,8,0,0,3,0,6,4,0,5,2] [] [] t33302 = true := by
  dsimp only [t33302, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t62506_ok]
  decide +kernel
def t33301 : CertTree := (.dual 48 [(2,p 0x172d2816939320c51e6962882),(1,p 0x172d281293911cc51a5922082),(2,p 0xb9694111cc51a4922082),(3,p 0x16948f18c51638e1882),(1,p 0x318c10840a1082)] [])
theorem t33301_ok : checkTreeNode 12 85 9 [1,0,0,0,3,0,6,4,0,5,2] [8] [] t33301 = true := by
  decide +kernel
def t33300 : CertTree := (.dual 4 [(1,p 0x2239cc1ce51a48e1882)] [])
theorem t33300_ok : checkTreeNode 12 85 9 [1,0,0,0,3,6,0,4,8,5,2] [] [] t33300 = true := by
  decide +kernel
def t33299 : CertTree := (.dual 9998 [(385,p 0xb96940b49c5a4c2525227962882),(384,p 0xb96940b49c5a4c2525226962882),(385,p 0x1238a1082),(1538,p 0x38a1082)] [])
theorem t33299_ok : checkTreeNode 12 85 9 [1,0,0,0,3,6,8,4,0,5,2] [] [] t33299 = true := by
  decide +kernel
def t33298 : CertTree := (.advance 4 6 t62505)
theorem t33298_ok : checkTreeNode 12 85 9 [1,0,0,8,3,6,0,4,0,5,2] [] [] t33298 = true := by
  dsimp only [t33298, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t62505_ok]
  decide +kernel
def t33297 : CertTree := (.advance 4 6 t62504)
theorem t33297_ok : checkTreeNode 12 85 9 [1,0,8,0,3,6,0,4,0,5,2] [] [] t33297 = true := by
  dsimp only [t33297, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t62504_ok]
  decide +kernel
def t33296 : CertTree := (.conflictDup 0 2 4 6)
theorem t33296_ok : checkTreeNode 12 85 9 [1,8,0,0,3,6,0,4,0,5,2] [] [] t33296 = true := by
  decide +kernel
def t33295 : CertTree := (.dual 48 [(2,p 0x172d282e49cc20e51e6962882),(1,p 0x172d282641cc1ce51a5922082),(2,p 0x172d282241cc1ce51a4922082),(3,p 0x1694911ce61638e1882),(1,p 0x39ce10840a1082)] [])
theorem t33295_ok : checkTreeNode 12 85 9 [1,0,0,0,3,6,0,4,0,5,2] [8] [] t33295 = true := by
  decide +kernel
def t33294 : CertTree := (.dual 4 [(1,p 0x2268c628631048a1082),(1,p 0x44631848a1082)] [])
theorem t33294_ok : checkTreeNode 12 85 9 [1,0,0,6,3,0,0,4,8,5,2] [] [] t33294 = true := by
  decide +kernel
def t33293 : CertTree := (.dual 9 [(1,p 0xb96940b49c89062883105962882)] [])
theorem t33293_ok : checkTreeNode 12 85 9 [1,0,0,6,3,0,8,4,0,5,2] [] [] t33293 = true := by
  decide +kernel
def t33292 : CertTree := (.advance 3 5 t62503)
theorem t33292_ok : checkTreeNode 12 85 9 [1,0,0,6,3,8,0,4,0,5,2] [] [] t33292 = true := by
  dsimp only [t33292, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t62503_ok]
  decide +kernel
def t33291 : CertTree := (.dual 16 [(1,p 0xb969417448314318818c3162882),(1,p 0xb969413448314318818c3162882)] [])
theorem t33291_ok : checkTreeNode 12 85 9 [1,0,8,6,3,0,0,4,0,5,2] [] [] t33291 = true := by
  decide +kernel
def t33290 : CertTree := (.conflictDup 0 2 3 5)
theorem t33290_ok : checkTreeNode 12 85 9 [1,8,0,6,3,0,0,4,0,5,2] [] [] t33290 = true := by
  decide +kernel
def t33289 : CertTree := (.dual 48 [(2,p 0x172d282e99062873106962882),(1,p 0x172d282688e62863105922082),(2,p 0x172d282288e62863104922082),(3,p 0x1694913c631438e1882),(1,p 0xf18c60a1082)] [])
theorem t33289_ok : checkTreeNode 12 85 9 [1,0,0,6,3,0,0,4,0,5,2] [8] [] t33289 = true := by
  decide +kernel
def t33288 : CertTree := (.dual 50 [(1,p 0x2678e628d1483122082),(6,p 0x2678e628d14830e1882),(1,p 0x2278c628d14830e1882),(3,p 0x89e318a14840e1882),(1,p 0x79a318a14840e1882)] [])
theorem t33288_ok : checkTreeNode 12 85 9 [1,0,6,0,3,0,0,4,8,5,2] [] [] t33288 = true := by
  decide +kernel
def t33287 : CertTree := (.branch false t62498 [(1,t62499),(3,t62500),(5,t62501),(8,t62502)])
theorem t33287_ok : checkTreeNode 12 85 9 [1,0,6,0,3,0,8,4,0,5,2] [] [] t33287 = true := by
  dsimp only [t33287, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t62498_ok,t62499_ok,t62500_ok,t62501_ok,t62502_ok]
  decide +kernel
def t33286 : CertTree := (.branch false t62493 [(1,t62494),(3,t62495),(6,t62496),(8,t62497)])
theorem t33286_ok : checkTreeNode 12 85 9 [1,0,6,0,3,8,0,4,0,5,2] [] [] t33286 = true := by
  dsimp only [t33286, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t62493_ok,t62494_ok,t62495_ok,t62496_ok,t62497_ok]
  decide +kernel
def t33285 : CertTree := (.dual 16 [(1,p 0xb969417448314318818c3162882),(1,p 0xb969413448314318818c3162882)] [])
theorem t33285_ok : checkTreeNode 12 85 9 [1,0,6,8,3,0,0,4,0,5,2] [] [] t33285 = true := by
  decide +kernel
def t33284 : CertTree := (.advance 0 2 t62492)
theorem t33284_ok : checkTreeNode 12 85 9 [1,8,6,0,3,0,0,4,0,5,2] [] [] t33284 = true := by
  dsimp only [t33284, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t62492_ok]
  decide +kernel
def t33283 : CertTree := (.dual 48 [(2,p 0x172d282e990628f1883162882),(1,p 0x172d282688e628d1483122082),(2,p 0x172d282288e628d1083122082),(3,p 0xb4a489e318a14840e1882),(1,p 0x1e318c10840a1082)] [])
theorem t33283_ok : checkTreeNode 12 85 9 [1,0,6,0,3,0,0,4,0,5,2] [8] [] t33283 = true := by
  decide +kernel
def t16720 : CertTree := (.branch false t33301 [(1,t33302),(2,t33303),(3,t33304),(5,t33305),(8,t33306)])
theorem t16720_ok : checkTreeNode 12 85 8 [1,0,0,0,3,0,6,4,0,5,2] [] [] t16720 = true := by
  dsimp only [t16720, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t33301_ok,t33302_ok,t33303_ok,t33304_ok,t33305_ok,t33306_ok]
  decide +kernel
def t16719 : CertTree := (.branch false t33295 [(1,t33296),(2,t33297),(3,t33298),(6,t33299),(8,t33300)])
theorem t16719_ok : checkTreeNode 12 85 8 [1,0,0,0,3,6,0,4,0,5,2] [] [] t16719 = true := by
  dsimp only [t16719, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t33295_ok,t33296_ok,t33297_ok,t33298_ok,t33299_ok,t33300_ok]
  decide +kernel
def t16718 : CertTree := (.branch false t33289 [(1,t33290),(2,t33291),(5,t33292),(6,t33293),(8,t33294)])
theorem t16718_ok : checkTreeNode 12 85 8 [1,0,0,6,3,0,0,4,0,5,2] [] [] t16718 = true := by
  dsimp only [t16718, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t33289_ok,t33290_ok,t33291_ok,t33292_ok,t33293_ok,t33294_ok]
  decide +kernel
def t16717 : CertTree := (.branch false t33283 [(1,t33284),(3,t33285),(5,t33286),(6,t33287),(8,t33288)])
theorem t16717_ok : checkTreeNode 12 85 8 [1,0,6,0,3,0,0,4,0,5,2] [] [] t16717 = true := by
  dsimp only [t16717, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t33283_ok,t33284_ok,t33285_ok,t33286_ok,t33287_ok,t33288_ok]
  decide +kernel
def t7769 : CertTree := (.dual 50 [(2,p 0x5d320c51e6962882),(2,p 0x4d11cc51a5922082),(1,p 0x44f18c51a38e1882),(4,p 0x44f18c51638e1882),(1,p 0x3cd18c51638a1082)] [])
theorem t7769_ok : checkTreeNode 12 85 7 [1,0,0,0,3,0,0,4,6,5,2] [] [] t7769 = true := by
  decide +kernel
def t7768 : CertTree := (.advance 9 11 t16720)
theorem t7768_ok : checkTreeNode 12 85 7 [1,0,0,0,3,0,6,4,0,5,2] [] [] t7768 = true := by
  dsimp only [t7768, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t16720_ok]
  decide +kernel
def t7767 : CertTree := (.advance 9 11 t16719)
theorem t7767_ok : checkTreeNode 12 85 7 [1,0,0,0,3,6,0,4,0,5,2] [] [] t7767 = true := by
  dsimp only [t7767, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t16719_ok]
  decide +kernel
def t7766 : CertTree := (.advance 9 11 t16718)
theorem t7766_ok : checkTreeNode 12 85 7 [1,0,0,6,3,0,0,4,0,5,2] [] [] t7766 = true := by
  dsimp only [t7766, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t16718_ok]
  decide +kernel
def t7765 : CertTree := (.advance 9 11 t16717)
theorem t7765_ok : checkTreeNode 12 85 7 [1,0,6,0,3,0,0,4,0,5,2] [] [] t7765 = true := by
  dsimp only [t7765, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t16717_ok]
  decide +kernel
def t7764 : CertTree := (.conflictDup 0 2 9 11)
theorem t7764_ok : checkTreeNode 12 85 7 [1,6,0,0,3,0,0,4,0,5,2] [] [] t7764 = true := by
  decide +kernel
def t7763 : CertTree := (.dual 48 [(2,p 0x2e5a505d320c51e6962882),(1,p 0x2e5a504d11cc51a5922082),(2,p 0x2e5a504511cc51a4922082),(3,p 0x5a5244f18c51638e1882),(1,p 0x1e318c10840a1082)] [])
theorem t7763_ok : checkTreeNode 12 85 7 [1,0,0,0,3,0,0,4,0,5,2] [6] [] t7763 = true := by
  decide +kernel
def t2994 : CertTree := (.dual 48 [(2,p 0xb96a4975d320c51e6962882),(1,p 0xb96a4974d11cc51a5922082),(2,p 0xb96a4974511cc51a4922082),(3,p 0xb96a49144f18c51638e1882),(1,p 0xb52889e318c10840a1082)] [])
theorem t2994_ok : checkTreeNode 12 85 6 [1,0,0,0,3,0,0,0,4,0,2] [5] [] t2994 = true := by
  decide +kernel
def t2993 : CertTree := (.branch false t7763 [(1,t7764),(2,t7765),(3,t7766),(5,t7767),(6,t7768),(8,t7769)])
theorem t2993_ok : checkTreeNode 12 85 6 [1,0,0,0,3,0,0,4,0,5,2] [] [] t2993 = true := by
  dsimp only [t2993, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t7763_ok,t7764_ok,t7765_ok,t7766_ok,t7767_ok,t7768_ok,t7769_ok]
  decide +kernel
end Pure12L85
