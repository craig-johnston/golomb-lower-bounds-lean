import Pure12L85C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000

namespace Pure12L85
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge
open LeapsInBounds.Golomb
def t205321 : CertTree := (.conflictDup 5 7 8 10)
theorem t205321_ok : checkTreeNode 12 85 15 [1,6,11,0,3,5,14,4,9,10,2] [] [] t205321 = true := by
  decide +kernel
def t205320 : CertTree := (.conflictDup 2 4 7 11)
theorem t205320_ok : checkTreeNode 12 85 15 [1,6,11,14,3,5,0,4,9,10,2] [] [] t205320 = true := by
  decide +kernel
def t205319 : CertTree := (.dual 48 [(2,p 0xb92730839478c41852082902),(1,p 0x990730739468a41842082102),(2,p 0x890730739468841842082102),(3,p 0x4473982908),(1,p 0x739c2108)] [])
theorem t205319_ok : checkTreeNode 12 85 15 [1,6,11,0,3,5,0,4,9,10,2] [14] [] t205319 = true := by
  decide +kernel
def t194742 : CertTree := (.conflictDup 4 7 8 11)
theorem t194742_ok : checkTreeNode 12 85 14 [1,6,0,12,3,5,13,4,10,9,2] [] [] t194742 = true := by
  decide +kernel
def t194741 : CertTree := (.conflictDup 1 3 8 10)
theorem t194741_ok : checkTreeNode 12 85 14 [1,6,13,12,3,5,0,4,10,9,2] [] [] t194741 = true := by
  decide +kernel
def t194740 : CertTree := (.dual 48 [(2,p 0xb92730839439c834518828c2),(1,p 0x4c839839ca2c418820c2),(2,p 0x44839839ca24418820c2),(3,p 0x2239cc1c318818c2),(1,p 0x39ce)] [])
theorem t194740_ok : checkTreeNode 12 85 14 [1,6,0,12,3,5,0,4,10,9,2] [13] [] t194740 = true := by
  decide +kernel
def t194739 : CertTree := (.branch false t205319 [(3,t205320),(6,t205321)])
theorem t194739_ok : checkTreeNode 12 85 14 [1,6,11,0,3,5,0,4,9,10,2] [] [] t194739 = true := by
  dsimp only [t194739, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t205319_ok,t205320_ok,t205321_ok]
  decide +kernel
def t173340 : CertTree := (.conflictDup 3 6 7 10)
theorem t173340_ok : checkTreeNode 12 85 13 [1,6,0,10,3,8,0,4,5,12,2] [] [] t173340 = true := by
  decide +kernel
def t173339 : CertTree := (.conflictDup 3 6 6 9)
theorem t173339_ok : checkTreeNode 12 85 13 [1,6,0,10,3,8,12,4,5,0,2] [] [] t173339 = true := by
  decide +kernel
def t173338 : CertTree := (.dual 10000 [(1250,p 0x5cb5245a9054839841ca),(1250,p 0x5294)] [])
theorem t173338_ok : checkTreeNode 12 85 13 [1,6,12,10,3,8,0,4,5,0,2] [] [] t173338 = true := by
  decide +kernel
def t173337 : CertTree := (.dual 48 [(2,p 0xb96a48b520b92730839439c834518828c2),(1,p 0x5cb5245a904c839839ca2c418820c2),(2,p 0x5cb5245a9044839839ca24418820c2),(3,p 0x172d492239cc1c318818c2),(1,p 0xb52839ce)] [])
theorem t173337_ok : checkTreeNode 12 85 13 [1,6,0,10,3,8,0,4,5,0,2] [12] [] t173337 = true := by
  decide +kernel
def t173336 : CertTree := (.conflictDup 0 3 8 10)
theorem t173336_ok : checkTreeNode 12 85 13 [1,6,10,0,3,8,0,4,5,12,2] [] [] t173336 = true := by
  decide +kernel
def t173335 : CertTree := (.conflictDup 1 3 6 8)
theorem t173335_ok : checkTreeNode 12 85 13 [1,6,10,0,3,8,12,4,5,0,2] [] [] t173335 = true := by
  decide +kernel
def t173334 : CertTree := (.dual 10000 [(1250,p 0x5cb5245a9054839841ca),(1250,p 0x5294)] [])
theorem t173334_ok : checkTreeNode 12 85 13 [1,6,10,12,3,8,0,4,5,0,2] [] [] t173334 = true := by
  decide +kernel
def t173333 : CertTree := (.dual 48 [(2,p 0xb96a48b520b92730839478c41852082902),(1,p 0xb96a48b520990730739468a41842082102),(2,p 0xb96a48b520890730739468841842082102),(3,p 0x2e5a924473982908),(1,p 0x16a50739c2108)] [])
theorem t173333_ok : checkTreeNode 12 85 13 [1,6,10,0,3,8,0,4,5,0,2] [12] [] t173333 = true := by
  decide +kernel
def t173332 : CertTree := (.conflictDup 3 6 7 10)
theorem t173332_ok : checkTreeNode 12 85 13 [1,6,0,8,3,10,0,4,5,12,2] [] [] t173332 = true := by
  decide +kernel
def t173331 : CertTree := (.conflictDup 3 6 6 9)
theorem t173331_ok : checkTreeNode 12 85 13 [1,6,0,8,3,10,12,4,5,0,2] [] [] t173331 = true := by
  decide +kernel
def t173330 : CertTree := (.dual 48 [(2,p 0xb96a48b520b92730839439c8),(1,p 0x5cb5245a904c839839ca),(2,p 0x5cb5245a9044839839ca),(3,p 0x172d492239cc),(1,p 0xb52839ce)] [])
theorem t173330_ok : checkTreeNode 12 85 13 [1,6,12,8,3,10,0,4,5,0,2] [] [] t173330 = true := by
  decide +kernel
def t173329 : CertTree := (.dual 48 [(2,p 0xb96a48b520b92730839439c834518828c2),(1,p 0x5cb5245a904c839839ca2c418820c2),(2,p 0x5cb5245a9044839839ca24418820c2),(3,p 0x172d492239cc1c318818c2),(1,p 0xb52839ce)] [])
theorem t173329_ok : checkTreeNode 12 85 13 [1,6,0,8,3,10,0,4,5,0,2] [12] [] t173329 = true := by
  decide +kernel
def t173328 : CertTree := (.conflictDup 0 3 8 10)
theorem t173328_ok : checkTreeNode 12 85 13 [1,10,7,0,3,0,5,4,12,6,2] [] [] t173328 = true := by
  decide +kernel
def t173327 : CertTree := (.conflictDup 1 3 5 7)
theorem t173327_ok : checkTreeNode 12 85 13 [1,10,7,0,3,12,5,4,0,6,2] [] [] t173327 = true := by
  decide +kernel
def t173326 : CertTree := (.dual 16 [(1,p 0x5cb4a05a4e4483143988),(1,p 0x5cb4a04a4e4483143988)] [])
theorem t173326_ok : checkTreeNode 12 85 13 [1,10,7,12,3,0,5,4,0,6,2] [] [] t173326 = true := by
  decide +kernel
def t173325 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e4c831478c41852082902),(1,p 0x5cb4a04a4e44731468a41842082102),(2,p 0x2e5a5044731468841842082102),(3,p 0x5a523c63142908),(1,p 0x63182108)] [])
theorem t173325_ok : checkTreeNode 12 85 13 [1,10,7,0,3,0,5,4,0,6,2] [12] [] t173325 = true := by
  decide +kernel
def t173324 : CertTree := (.conflictDup 5 8 8 10)
theorem t173324_ok : checkTreeNode 12 85 13 [1,6,0,0,3,11,5,4,12,8,2] [] [] t173324 = true := by
  decide +kernel
def t173323 : CertTree := (.dual 9997 [(109,p 0xb96940b49c524c34518828c2),(656,p 0xb96940b49c4a4c34518828c2),(109,p 0xb96940b49c4a4c2c418820c2),(55,p 0x5cb4a04a4e2c418820c2),(109,p 0x5cb4a04a4e24418820c2),(164,p 0x1c318818c2)] [])
theorem t173323_ok : checkTreeNode 12 85 13 [1,6,0,12,3,11,5,4,0,8,2] [] [] t173323 = true := by
  decide +kernel
def t173322 : CertTree := (.conflictDup 0 3 4 7)
theorem t173322_ok : checkTreeNode 12 85 13 [1,6,12,0,3,11,5,4,0,8,2] [] [] t173322 = true := by
  decide +kernel
def t173321 : CertTree := (.dual 48 [(2,p 0x2e5a502d2712930f34518828c2),(1,p 0x172d2812938d2c418820c2),(2,p 0xb96940d24418820c2),(3,p 0x16948b1c318818c2),(1,p 0x2108)] [])
theorem t173321_ok : checkTreeNode 12 85 13 [1,6,0,0,3,11,5,4,0,8,2] [12] [] t173321 = true := by
  decide +kernel
def t173320 : CertTree := (.dual 10 [(1,p 0x4c931478a41852082902)] [])
theorem t173320_ok : checkTreeNode 12 85 13 [1,6,11,0,3,0,5,4,12,8,2] [] [] t173320 = true := by
  decide +kernel
def t173319 : CertTree := (.conflictDup 1 3 5 7)
theorem t173319_ok : checkTreeNode 12 85 13 [1,6,11,0,3,12,5,4,0,8,2] [] [] t173319 = true := by
  decide +kernel
def t173318 : CertTree := (.dual 10000 [(556,p 0xb96940b49c89062883103186),(555,p 0x5cb4a05a4e4483143988)] [])
theorem t173318_ok : checkTreeNode 12 85 13 [1,6,11,12,3,0,5,4,0,8,2] [] [] t173318 = true := by
  decide +kernel
def t173317 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e4c831478c41852082902),(1,p 0x5cb4a04a4e44731468a41842082102),(2,p 0x2e5a5044731468841842082102),(3,p 0x5a523c63142908),(1,p 0x63182108)] [])
theorem t173317_ok : checkTreeNode 12 85 13 [1,6,11,0,3,0,5,4,0,8,2] [12] [] t173317 = true := by
  decide +kernel
def t173316 : CertTree := (.conflictDup 1 3 7 9)
theorem t173316_ok : checkTreeNode 12 85 13 [1,10,6,0,3,5,0,4,12,7,2] [] [] t173316 = true := by
  decide +kernel
def t173315 : CertTree := (.conflictDup 1 3 6 8)
theorem t173315_ok : checkTreeNode 12 85 13 [1,10,6,0,3,5,12,4,0,7,2] [] [] t173315 = true := by
  decide +kernel
def t173314 : CertTree := (.dual 9 [(1,p 0x5cb4a0992730839439c8)] [])
theorem t173314_ok : checkTreeNode 12 85 13 [1,10,6,12,3,5,0,4,0,7,2] [] [] t173314 = true := by
  decide +kernel
def t173313 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839478c41852082902),(1,p 0x5cb4a0990730739468a41842082102),(2,p 0x5cb4a0890730739468841842082102),(3,p 0x5a524473982908),(1,p 0x739c2108)] [])
theorem t173313_ok : checkTreeNode 12 85 13 [1,10,6,0,3,5,0,4,0,7,2] [12] [] t173313 = true := by
  decide +kernel
def t173312 : CertTree := (.conflictDup 5 8 8 11)
theorem t173312_ok : checkTreeNode 12 85 13 [1,6,0,0,3,5,12,4,10,9,2] [] [] t173312 = true := by
  decide +kernel
def t173311 : CertTree := (.branch false t194740 [(2,t194741),(6,t194742)])
theorem t173311_ok : checkTreeNode 12 85 13 [1,6,0,12,3,5,0,4,10,9,2] [] [] t173311 = true := by
  dsimp only [t173311, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t194740_ok,t194741_ok,t194742_ok]
  decide +kernel
def t173310 : CertTree := (.conflictDup 0 3 8 10)
theorem t173310_ok : checkTreeNode 12 85 13 [1,6,12,0,3,5,0,4,10,9,2] [] [] t173310 = true := by
  decide +kernel
def t173309 : CertTree := (.dual 48 [(2,p 0x1724e610728f34518828c2),(1,p 0x1320e60e728d2c418820c2),(2,p 0x1120e60e728d24418820c2),(3,p 0x88e730b1c318818c2),(1,p 0x739c2108)] [])
theorem t173309_ok : checkTreeNode 12 85 13 [1,6,0,0,3,5,0,4,10,9,2] [12] [] t173309 = true := by
  decide +kernel
def t173308 : CertTree := (.conflictDup 1 3 7 9)
theorem t173308_ok : checkTreeNode 12 85 13 [1,6,10,0,3,5,0,4,12,9,2] [] [] t173308 = true := by
  decide +kernel
def t173307 : CertTree := (.conflictDup 1 3 6 8)
theorem t173307_ok : checkTreeNode 12 85 13 [1,6,10,0,3,5,12,4,0,9,2] [] [] t173307 = true := by
  decide +kernel
def t173306 : CertTree := (.dual 9 [(1,p 0x5cb4a0992730839439c8)] [])
theorem t173306_ok : checkTreeNode 12 85 13 [1,6,10,12,3,5,0,4,0,9,2] [] [] t173306 = true := by
  decide +kernel
def t173305 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839478c41852082902),(1,p 0x5cb4a0990730739468a41842082102),(2,p 0x5cb4a0890730739468841842082102),(3,p 0x5a524473982908),(1,p 0x739c2108)] [])
theorem t173305_ok : checkTreeNode 12 85 13 [1,6,10,0,3,5,0,4,0,9,2] [12] [] t173305 = true := by
  decide +kernel
def t173304 : CertTree := (.advance 7 9 t194739)
theorem t173304_ok : checkTreeNode 12 85 13 [1,6,11,0,3,5,0,4,9,10,2] [] [] t173304 = true := by
  dsimp only [t173304, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t194739_ok]
  decide +kernel
def t173303 : CertTree := (.conflictDup 5 8 8 10)
theorem t173303_ok : checkTreeNode 12 85 13 [1,6,9,0,3,5,12,4,10,11,2] [] [] t173303 = true := by
  decide +kernel
def t173302 : CertTree := (.conflictDup 2 4 8 10)
theorem t173302_ok : checkTreeNode 12 85 13 [1,6,9,12,3,5,0,4,10,11,2] [] [] t173302 = true := by
  decide +kernel
def t173301 : CertTree := (.dual 48 [(2,p 0xb92730839478c41852082902),(1,p 0x990730739468a41842082102),(2,p 0x890730739468841842082102),(3,p 0x4473982908),(1,p 0x739c2108)] [])
theorem t173301_ok : checkTreeNode 12 85 13 [1,6,9,0,3,5,0,4,10,11,2] [12] [] t173301 = true := by
  decide +kernel
def t139122 : CertTree := (.branch false t173337 [(2,t173338),(6,t173339),(9,t173340)])
theorem t139122_ok : checkTreeNode 12 85 12 [1,6,0,10,3,8,0,4,5,0,2] [] [] t139122 = true := by
  dsimp only [t139122, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t173337_ok,t173338_ok,t173339_ok,t173340_ok]
  decide +kernel
def t139121 : CertTree := (.branch false t173333 [(3,t173334),(6,t173335),(9,t173336)])
theorem t139121_ok : checkTreeNode 12 85 12 [1,6,10,0,3,8,0,4,5,0,2] [] [] t139121 = true := by
  dsimp only [t139121, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t173333_ok,t173334_ok,t173335_ok,t173336_ok]
  decide +kernel
def t139120 : CertTree := (.branch false t173329 [(2,t173330),(6,t173331),(9,t173332)])
theorem t139120_ok : checkTreeNode 12 85 12 [1,6,0,8,3,10,0,4,5,0,2] [] [] t139120 = true := by
  dsimp only [t139120, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t173329_ok,t173330_ok,t173331_ok,t173332_ok]
  decide +kernel
def t139119 : CertTree := (.conflictDup 4 6 9 11)
theorem t139119_ok : checkTreeNode 12 85 12 [1,6,8,0,3,10,0,4,5,11,2] [] [] t139119 = true := by
  decide +kernel
def t139118 : CertTree := (.conflictDup 0 3 6 8)
theorem t139118_ok : checkTreeNode 12 85 12 [1,6,8,0,3,10,11,4,5,0,2] [] [] t139118 = true := by
  decide +kernel
def t139117 : CertTree := (.conflictDup 1 3 3 5)
theorem t139117_ok : checkTreeNode 12 85 12 [1,6,8,11,3,10,0,4,5,0,2] [] [] t139117 = true := by
  decide +kernel
def t139116 : CertTree := (.dual 48 [(2,p 0xb96a48b520b92730839478c41852082902),(1,p 0xb96a48b520990730739468a41842082102),(2,p 0xb96a48b520890730739468841842082102),(3,p 0x2e5a924473982908),(1,p 0x16a50739c2108)] [])
theorem t139116_ok : checkTreeNode 12 85 12 [1,6,8,0,3,10,0,4,5,0,2] [11] [] t139116 = true := by
  decide +kernel
def t139115 : CertTree := (.branch false t173325 [(3,t173326),(5,t173327),(8,t173328)])
theorem t139115_ok : checkTreeNode 12 85 12 [1,10,7,0,3,0,5,4,0,6,2] [] [] t139115 = true := by
  dsimp only [t139115, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t173325_ok,t173326_ok,t173327_ok,t173328_ok]
  decide +kernel
def t139114 : CertTree := (.dual 9998 [(312,p 0x4c931478a41852082902),(625,p 0x4c831468a41852082902),(313,p 0x1120c5162906)] [])
theorem t139114_ok : checkTreeNode 12 85 12 [1,7,6,0,3,0,5,4,11,10,2] [] [] t139114 = true := by
  decide +kernel
def t139113 : CertTree := (.conflictDup 0 3 4 6)
theorem t139113_ok : checkTreeNode 12 85 12 [1,7,6,0,3,11,5,4,0,10,2] [] [] t139113 = true := by
  decide +kernel
def t139112 : CertTree := (.conflictDup 0 3 3 5)
theorem t139112_ok : checkTreeNode 12 85 12 [1,7,6,11,3,0,5,4,0,10,2] [] [] t139112 = true := by
  decide +kernel
def t139111 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e4c831478c41852082902),(1,p 0x5cb4a04a4e44731468a41842082102),(2,p 0x2e5a5044731468841842082102),(3,p 0x5a523c63142908),(1,p 0x63182108)] [])
theorem t139111_ok : checkTreeNode 12 85 12 [1,7,6,0,3,0,5,4,0,10,2] [11] [] t139111 = true := by
  decide +kernel
def t139110 : CertTree := (.dual 9998 [(312,p 0x992628f2c518828c2),(625,p 0x990628d2c518828c2),(313,p 0x890628b2c318818c2)] [])
theorem t139110_ok : checkTreeNode 12 85 12 [1,6,0,0,3,0,5,4,11,8,2] [] [] t139110 = true := by
  decide +kernel
def t139109 : CertTree := (.branch false t173321 [(2,t173322),(3,t173323),(8,t173324)])
theorem t139109_ok : checkTreeNode 12 85 12 [1,6,0,0,3,11,5,4,0,8,2] [] [] t139109 = true := by
  dsimp only [t139109, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t173321_ok,t173322_ok,t173323_ok,t173324_ok]
  decide +kernel
def t139108 : CertTree := (.dual 20 [(1,p 0x5cb4a05a4e4c9314418834518828c2),(1,p 0x5cb4a05a4e44831439882c518828c2)] [])
theorem t139108_ok : checkTreeNode 12 85 12 [1,6,0,11,3,0,5,4,0,8,2] [] [] t139108 = true := by
  decide +kernel
def t139107 : CertTree := (.branch false t173317 [(3,t173318),(5,t173319),(8,t173320)])
theorem t139107_ok : checkTreeNode 12 85 12 [1,6,11,0,3,0,5,4,0,8,2] [] [] t139107 = true := by
  dsimp only [t139107, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t173317_ok,t173318_ok,t173319_ok,t173320_ok]
  decide +kernel
def t139106 : CertTree := (.dual 48 [(2,p 0xb96940b49c990628f34518828c2),(1,p 0xb96940949c88e628d2c418820c2),(2,p 0x5cb4a088e628d24418820c2),(3,p 0xb4a478c628b1c318818c2),(1,p 0x63182108)] [])
theorem t139106_ok : checkTreeNode 12 85 12 [1,6,0,0,3,0,5,4,0,8,2] [11] [] t139106 = true := by
  decide +kernel
def t139105 : CertTree := (.conflictDup 0 3 7 9)
theorem t139105_ok : checkTreeNode 12 85 12 [1,6,8,0,3,0,5,4,11,10,2] [] [] t139105 = true := by
  decide +kernel
def t139104 : CertTree := (.conflictDup 1 3 4 6)
theorem t139104_ok : checkTreeNode 12 85 12 [1,6,8,0,3,11,5,4,0,10,2] [] [] t139104 = true := by
  decide +kernel
def t139103 : CertTree := (.conflictDup 1 3 3 5)
theorem t139103_ok : checkTreeNode 12 85 12 [1,6,8,11,3,0,5,4,0,10,2] [] [] t139103 = true := by
  decide +kernel
def t139102 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e4c831478c41852082902),(1,p 0x5cb4a04a4e44731468a41842082102),(2,p 0x2e5a5044731468841842082102),(3,p 0x5a523c63142908),(1,p 0x63182108)] [])
theorem t139102_ok : checkTreeNode 12 85 12 [1,6,8,0,3,0,5,4,0,10,2] [11] [] t139102 = true := by
  decide +kernel
def t139101 : CertTree := (.branch false t173313 [(3,t173314),(6,t173315),(8,t173316)])
theorem t139101_ok : checkTreeNode 12 85 12 [1,10,6,0,3,5,0,4,0,7,2] [] [] t139101 = true := by
  dsimp only [t139101, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t173313_ok,t173314_ok,t173315_ok,t173316_ok]
  decide +kernel
def t139100 : CertTree := (.branch false t173309 [(2,t173310),(3,t173311),(6,t173312)])
theorem t139100_ok : checkTreeNode 12 85 12 [1,6,0,0,3,5,0,4,10,9,2] [] [] t139100 = true := by
  dsimp only [t139100, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t173309_ok,t173310_ok,t173311_ok,t173312_ok]
  decide +kernel
def t139099 : CertTree := (.branch false t173305 [(3,t173306),(6,t173307),(8,t173308)])
theorem t139099_ok : checkTreeNode 12 85 12 [1,6,10,0,3,5,0,4,0,9,2] [] [] t139099 = true := by
  dsimp only [t139099, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t173305_ok,t173306_ok,t173307_ok,t173308_ok]
  decide +kernel
def t139098 : CertTree := (.conflictDup 4 7 8 10)
theorem t139098_ok : checkTreeNode 12 85 12 [1,6,0,0,3,5,11,4,9,10,2] [] [] t139098 = true := by
  decide +kernel
def t139097 : CertTree := (.conflictDup 3 6 8 10)
theorem t139097_ok : checkTreeNode 12 85 12 [1,6,0,11,3,5,0,4,9,10,2] [] [] t139097 = true := by
  decide +kernel
def t139096 : CertTree := (.advance 9 11 t173304)
theorem t139096_ok : checkTreeNode 12 85 12 [1,6,11,0,3,5,0,4,9,10,2] [] [] t139096 = true := by
  dsimp only [t139096, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t173304_ok]
  decide +kernel
def t139095 : CertTree := (.dual 48 [(2,p 0x1724e610728f34518828c2),(1,p 0x1320e60e728d2c418820c2),(2,p 0x1120e60e728d24418820c2),(3,p 0x88e730b1c318818c2),(1,p 0x739c2108)] [])
theorem t139095_ok : checkTreeNode 12 85 12 [1,6,0,0,3,5,0,4,9,10,2] [11] [] t139095 = true := by
  decide +kernel
def t139094 : CertTree := (.conflictDup 7 9 9 11)
theorem t139094_ok : checkTreeNode 12 85 12 [1,6,10,0,3,5,0,4,9,11,2] [] [] t139094 = true := by
  decide +kernel
def t139093 : CertTree := (.conflictDup 1 3 5 7)
theorem t139093_ok : checkTreeNode 12 85 12 [1,6,10,0,3,5,11,4,9,0,2] [] [] t139093 = true := by
  decide +kernel
def t139092 : CertTree := (.dual 48 [(2,p 0xb96a48b520b92730839439c8),(1,p 0x5cb5245a904c839839ca),(2,p 0x5cb5245a9044839839ca),(3,p 0x172d492239cc),(1,p 0xb52839ce)] [])
theorem t139092_ok : checkTreeNode 12 85 12 [1,6,10,11,3,5,0,4,9,0,2] [] [] t139092 = true := by
  decide +kernel
def t139091 : CertTree := (.dual 48 [(2,p 0xb96a48b520b92730839478c41852082902),(1,p 0xb96a48b520990730739468a41842082102),(2,p 0xb96a48b520890730739468841842082102),(3,p 0x2e5a924473982908),(1,p 0x16a50739c2108)] [])
theorem t139091_ok : checkTreeNode 12 85 12 [1,6,10,0,3,5,0,4,9,0,2] [11] [] t139091 = true := by
  decide +kernel
def t139090 : CertTree := (.conflictDup 1 3 7 9)
theorem t139090_ok : checkTreeNode 12 85 12 [1,6,9,0,3,5,0,4,11,10,2] [] [] t139090 = true := by
  decide +kernel
def t139089 : CertTree := (.conflictDup 1 3 6 8)
theorem t139089_ok : checkTreeNode 12 85 12 [1,6,9,0,3,5,11,4,0,10,2] [] [] t139089 = true := by
  decide +kernel
def t139088 : CertTree := (.dual 6 [(1,p 0x5cb4a0890730739439c8)] [])
theorem t139088_ok : checkTreeNode 12 85 12 [1,6,9,11,3,5,0,4,0,10,2] [] [] t139088 = true := by
  decide +kernel
def t139087 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839478c41852082902),(1,p 0x5cb4a0990730739468a41842082102),(2,p 0x5cb4a0890730739468841842082102),(3,p 0x5a524473982908),(1,p 0x739c2108)] [])
theorem t139087_ok : checkTreeNode 12 85 12 [1,6,9,0,3,5,0,4,0,10,2] [11] [] t139087 = true := by
  decide +kernel
def t139086 : CertTree := (.branch false t173301 [(3,t173302),(6,t173303)])
theorem t139086_ok : checkTreeNode 12 85 12 [1,6,9,0,3,5,0,4,10,11,2] [] [] t139086 = true := by
  dsimp only [t139086, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t173301_ok,t173302_ok,t173303_ok]
  decide +kernel
def t139085 : CertTree := (.conflictDup 1 3 6 8)
theorem t139085_ok : checkTreeNode 12 85 12 [1,6,9,0,3,5,11,4,10,0,2] [] [] t139085 = true := by
  decide +kernel
def t139084 : CertTree := (.conflictDup 3 5 7 9)
theorem t139084_ok : checkTreeNode 12 85 12 [1,6,9,11,3,5,0,4,10,0,2] [] [] t139084 = true := by
  decide +kernel
def t139083 : CertTree := (.dual 48 [(2,p 0xb96a48b520b92730839478c41852082902),(1,p 0xb96a48b520990730739468a41842082102),(2,p 0xb96a48b520890730739468841842082102),(3,p 0x2e5a924473982908),(1,p 0x16a50739c2108)] [])
theorem t139083_ok : checkTreeNode 12 85 12 [1,6,9,0,3,5,0,4,10,0,2] [11] [] t139083 = true := by
  decide +kernel
def t100389 : CertTree := (.dual 10000 [(1667,p 0x98e730d1c318818c2),(1666,p 0x10738b1c318818c2),(1667,p 0x2108)] [])
theorem t100389_ok : checkTreeNode 12 85 11 [1,6,0,0,3,8,0,4,5,10,2] [] [] t100389 = true := by
  decide +kernel
def t100388 : CertTree := (.dual 48 [(2,p 0x2e5a922d4816a38f34518828c2),(1,p 0x172d4916a40d2c418820c2),(2,p 0x172d4916a40d24418820c2),(3,p 0xb96a48b1c318818c2),(1,p 0xb5282108)] [])
theorem t100388_ok : checkTreeNode 12 85 11 [1,6,0,0,3,8,10,4,5,0,2] [] [] t100388 = true := by
  decide +kernel
def t100387 : CertTree := (.advance 4 6 t139122)
theorem t100387_ok : checkTreeNode 12 85 11 [1,6,0,10,3,8,0,4,5,0,2] [] [] t100387 = true := by
  dsimp only [t100387, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t139122_ok]
  decide +kernel
def t100386 : CertTree := (.advance 4 6 t139121)
theorem t100386_ok : checkTreeNode 12 85 11 [1,6,10,0,3,8,0,4,5,0,2] [] [] t100386 = true := by
  dsimp only [t100386, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t139121_ok]
  decide +kernel
def t100385 : CertTree := (.dual 48 [(2,p 0x172d4916a41724e610728f34518828c2),(1,p 0x172d4916a41320e60e728d2c418820c2),(2,p 0x172d4916a41120e60e728d24418820c2),(3,p 0x5cb52488e730b1c318818c2),(1,p 0x16a50739c2108)] [])
theorem t100385_ok : checkTreeNode 12 85 11 [1,6,0,0,3,8,0,4,5,0,2] [10] [] t100385 = true := by
  decide +kernel
def t100384 : CertTree := (.dual 5 [(1,p 0x13346314318824318818c2),(1,p 0x1134631418c6)] [])
theorem t100384_ok : checkTreeNode 12 85 11 [1,6,0,8,3,0,0,4,5,10,2] [] [] t100384 = true := by
  decide +kernel
def t100383 : CertTree := (.dual 10 [(1,p 0xb96a48b5205a8e4c8314398834518828c2)] [])
theorem t100383_ok : checkTreeNode 12 85 11 [1,6,0,8,3,0,10,4,5,0,2] [] [] t100383 = true := by
  decide +kernel
def t100382 : CertTree := (.advance 3 5 t139120)
theorem t100382_ok : checkTreeNode 12 85 11 [1,6,0,8,3,10,0,4,5,0,2] [] [] t100382 = true := by
  dsimp only [t100382, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t139120_ok]
  decide +kernel
def t100381 : CertTree := (.dual 48 [(2,p 0x2e5a922d482e99062873103186),(1,p 0x172d4916a4134473143188),(2,p 0x172d4916a4114473143188),(3,p 0x5cb52489e318a),(1,p 0x2d4a1e318c)] [])
theorem t100381_ok : checkTreeNode 12 85 11 [1,6,10,8,3,0,0,4,5,0,2] [] [] t100381 = true := by
  decide +kernel
def t100380 : CertTree := (.dual 48 [(2,p 0x172d4916a4174c8314398834518828c2),(1,p 0x172d4916a41344731431882c418820c2),(2,p 0x172d4916a411447314318824418820c2),(3,p 0x5cb52489e318a1c318818c2),(1,p 0x2d4a1e318c)] [])
theorem t100380_ok : checkTreeNode 12 85 11 [1,6,0,8,3,0,0,4,5,0,2] [10] [] t100380 = true := by
  decide +kernel
def t100379 : CertTree := (.conflictDup 0 3 8 10)
theorem t100379_ok : checkTreeNode 12 85 11 [1,6,8,0,3,0,0,4,5,10,2] [] [] t100379 = true := by
  decide +kernel
def t100378 : CertTree := (.conflictDup 1 3 6 8)
theorem t100378_ok : checkTreeNode 12 85 11 [1,6,8,0,3,0,10,4,5,0,2] [] [] t100378 = true := by
  decide +kernel
def t100377 : CertTree := (.branch false t139116 [(3,t139117),(6,t139118),(9,t139119)])
theorem t100377_ok : checkTreeNode 12 85 11 [1,6,8,0,3,10,0,4,5,0,2] [] [] t100377 = true := by
  dsimp only [t100377, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t139116_ok,t139117_ok,t139118_ok,t139119_ok]
  decide +kernel
def t100376 : CertTree := (.dual 48 [(2,p 0x2e5a922d482e99062873103186),(1,p 0x172d4916a4134473143188),(2,p 0x172d4916a4114473143188),(3,p 0x5cb52489e318a),(1,p 0x2d4a1e318c)] [])
theorem t100376_ok : checkTreeNode 12 85 11 [1,6,8,10,3,0,0,4,5,0,2] [] [] t100376 = true := by
  decide +kernel
def t100375 : CertTree := (.dual 48 [(2,p 0x172d4916a4174c831478c41852082902),(1,p 0x172d4916a41344731468a41842082102),(2,p 0x172d4916a41144731468841842082102),(3,p 0xb96a4913c63142908),(1,p 0x5a943c63182108)] [])
theorem t100375_ok : checkTreeNode 12 85 11 [1,6,8,0,3,0,0,4,5,0,2] [10] [] t100375 = true := by
  decide +kernel
def t100374 : CertTree := (.dual 48 [(2,p 0x990628f1883162882),(1,p 0x88e628d1483122082),(2,p 0x88e628d1083122082),(3,p 0x1e318a14840e1882),(1,p 0x318c10840a1082)] [])
theorem t100374_ok : checkTreeNode 12 85 11 [1,0,7,0,3,0,5,4,10,6,2] [] [] t100374 = true := by
  decide +kernel
def t100373 : CertTree := (.dual 15 [(1,p 0x5cb4a05a4e2d261692911c831a3082)] [])
theorem t100373_ok : checkTreeNode 12 85 11 [1,0,7,0,3,10,5,4,0,6,2] [] [] t100373 = true := by
  decide +kernel
def t100372 : CertTree := (.dual 10 [(1,p 0x5cb4a05a4e4c8314398818c3162882)] [])
theorem t100372_ok : checkTreeNode 12 85 11 [1,0,7,10,3,0,5,4,0,6,2] [] [] t100372 = true := by
  decide +kernel
def t100371 : CertTree := (.advance 0 2 t139115)
theorem t100371_ok : checkTreeNode 12 85 11 [1,10,7,0,3,0,5,4,0,6,2] [] [] t100371 = true := by
  dsimp only [t100371, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t139115_ok]
  decide +kernel
def t100370 : CertTree := (.dual 48 [(2,p 0xb96940b49c990628f1883162882),(1,p 0xb96940949c88e628d1483122082),(2,p 0x5cb4a088e628d1083122082),(3,p 0x2d291e318a14840e1882),(1,p 0x318c10840a1082)] [])
theorem t100370_ok : checkTreeNode 12 85 11 [1,0,7,0,3,0,5,4,0,6,2] [10] [] t100370 = true := by
  decide +kernel
def t100369 : CertTree := (.branch false t139111 [(3,t139112),(5,t139113),(8,t139114)])
theorem t100369_ok : checkTreeNode 12 85 11 [1,7,6,0,3,0,5,4,0,10,2] [] [] t100369 = true := by
  dsimp only [t100369, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t139111_ok,t139112_ok,t139113_ok,t139114_ok]
  decide +kernel
def t100368 : CertTree := (.conflictDup 0 3 7 9)
theorem t100368_ok : checkTreeNode 12 85 11 [1,7,6,0,3,0,5,4,10,0,2] [] [] t100368 = true := by
  decide +kernel
def t100367 : CertTree := (.conflictDup 1 3 4 6)
theorem t100367_ok : checkTreeNode 12 85 11 [1,7,6,0,3,10,5,4,0,0,2] [] [] t100367 = true := by
  decide +kernel
def t100366 : CertTree := (.conflictDup 1 3 3 5)
theorem t100366_ok : checkTreeNode 12 85 11 [1,7,6,10,3,0,5,4,0,0,2] [] [] t100366 = true := by
  decide +kernel
def t100365 : CertTree := (.dual 48 [(2,p 0x175cb4a05a4e4c831478c41852082902),(1,p 0x175cb4a04a4e44731468a41842082102),(2,p 0xbae5a5044731468841842082102),(3,p 0x2e5a523c63142908),(1,p 0x16a5063182108)] [])
theorem t100365_ok : checkTreeNode 12 85 11 [1,7,6,0,3,0,5,4,0,0,2] [10] [] t100365 = true := by
  decide +kernel
def t100364 : CertTree := (.branch false t139106 [(2,t139107),(3,t139108),(5,t139109),(8,t139110)])
theorem t100364_ok : checkTreeNode 12 85 11 [1,6,0,0,3,0,5,4,0,8,2] [] [] t100364 = true := by
  dsimp only [t100364, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t139106_ok,t139107_ok,t139108_ok,t139109_ok,t139110_ok]
  decide +kernel
def t100363 : CertTree := (.branch false t139102 [(3,t139103),(5,t139104),(8,t139105)])
theorem t100363_ok : checkTreeNode 12 85 11 [1,6,8,0,3,0,5,4,0,10,2] [] [] t100363 = true := by
  dsimp only [t100363, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t139102_ok,t139103_ok,t139104_ok,t139105_ok]
  decide +kernel
def t100362 : CertTree := (.conflictDup 1 3 7 9)
theorem t100362_ok : checkTreeNode 12 85 11 [1,6,8,0,3,0,5,4,10,0,2] [] [] t100362 = true := by
  decide +kernel
def t100361 : CertTree := (.conflictDup 0 3 5 7)
theorem t100361_ok : checkTreeNode 12 85 11 [1,6,8,0,3,10,5,4,0,0,2] [] [] t100361 = true := by
  decide +kernel
def t100360 : CertTree := (.dual 10000 [(1250,p 0x175cb4a0524e4483143188),(1250,p 0xa528318c)] [])
theorem t100360_ok : checkTreeNode 12 85 11 [1,6,8,10,3,0,5,4,0,0,2] [] [] t100360 = true := by
  decide +kernel
def t100359 : CertTree := (.dual 48 [(2,p 0x175cb4a05a4e4c831478c41852082902),(1,p 0x175cb4a04a4e44731468a41842082102),(2,p 0xbae5a5044731468841842082102),(3,p 0x2e5a523c63142908),(1,p 0x16a5063182108)] [])
theorem t100359_ok : checkTreeNode 12 85 11 [1,6,8,0,3,0,5,4,0,0,2] [10] [] t100359 = true := by
  decide +kernel
def t100358 : CertTree := (.dual 10001 [(588,p 0x1320e610728d18830e1882),(588,p 0x1120e60e728d18830e1882),(589,p 0x1120e60e728d14830e1882)] [])
theorem t100358_ok : checkTreeNode 12 85 11 [1,0,6,0,3,5,0,4,10,7,2] [] [] t100358 = true := by
  decide +kernel
def t100357 : CertTree := (.dual 15 [(1,p 0x5cb4a05a4e2d261692911c831a3082)] [])
theorem t100357_ok : checkTreeNode 12 85 11 [1,0,6,0,3,5,10,4,0,7,2] [] [] t100357 = true := by
  decide +kernel
def t100356 : CertTree := (.dual 10000 [(208,p 0x5cb4a0b92730939441c820e31a3082),(105,p 0x5cb4a0992730839441c81ce31a3082),(1145,p 0x172d282241cc1ce5122082)] [])
theorem t100356_ok : checkTreeNode 12 85 11 [1,0,6,10,3,5,0,4,0,7,2] [] [] t100356 = true := by
  decide +kernel
def t100355 : CertTree := (.advance 0 2 t139101)
theorem t100355_ok : checkTreeNode 12 85 11 [1,10,6,0,3,5,0,4,0,7,2] [] [] t100355 = true := by
  dsimp only [t100355, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t139101_ok]
  decide +kernel
def t100354 : CertTree := (.dual 48 [(2,p 0xb96941724e610728f1883162882),(1,p 0xb96941320e60e728d1483122082),(2,p 0xb96941120e60e728d1083122082),(3,p 0x2d292239cc14840e1882),(1,p 0x39ce10840a1082)] [])
theorem t100354_ok : checkTreeNode 12 85 11 [1,0,6,0,3,5,0,4,0,7,2] [10] [] t100354 = true := by
  decide +kernel
def t100353 : CertTree := (.advance 9 11 t139100)
theorem t100353_ok : checkTreeNode 12 85 11 [1,6,0,0,3,5,0,4,10,9,2] [] [] t100353 = true := by
  dsimp only [t100353, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t139100_ok]
  decide +kernel
def t100352 : CertTree := (.dual 10006 [(270,p 0x5cb4a05a4e2d261692913c618830c2),(271,p 0x5cb4a05a4e2d2614929134618830c2),(1081,p 0x992940b1c318818c2)] [])
theorem t100352_ok : checkTreeNode 12 85 11 [1,6,0,0,3,5,10,4,0,9,2] [] [] t100352 = true := by
  decide +kernel
def t100351 : CertTree := (.dual 9997 [(833,p 0x5cb4a0a92730939441c834618830c2),(1667,p 0x4a52)] [])
theorem t100351_ok : checkTreeNode 12 85 11 [1,6,0,10,3,5,0,4,0,9,2] [] [] t100351 = true := by
  decide +kernel
def t100350 : CertTree := (.advance 9 11 t139099)
theorem t100350_ok : checkTreeNode 12 85 11 [1,6,10,0,3,5,0,4,0,9,2] [] [] t100350 = true := by
  dsimp only [t100350, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t139099_ok]
  decide +kernel
def t100349 : CertTree := (.dual 48 [(2,p 0xb96941724e610728f34518828c2),(1,p 0xb96941320e60e728d2c418820c2),(2,p 0xb96941120e60e728d24418820c2),(3,p 0xb4a488e730b1c318818c2),(1,p 0x739c2108)] [])
theorem t100349_ok : checkTreeNode 12 85 11 [1,6,0,0,3,5,0,4,0,9,2] [10] [] t100349 = true := by
  decide +kernel
def t100348 : CertTree := (.branch false t139095 [(2,t139096),(3,t139097),(6,t139098)])
theorem t100348_ok : checkTreeNode 12 85 11 [1,6,0,0,3,5,0,4,9,10,2] [] [] t100348 = true := by
  dsimp only [t100348, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t139095_ok,t139096_ok,t139097_ok,t139098_ok]
  decide +kernel
def t100347 : CertTree := (.dual 48 [(2,p 0x2e5a922d4816a38f34518828c2),(1,p 0x172d4916a40d2c418820c2),(2,p 0x172d4916a40d24418820c2),(3,p 0xb96a48b1c318818c2),(1,p 0xb5282108)] [])
theorem t100347_ok : checkTreeNode 12 85 11 [1,6,0,0,3,5,10,4,9,0,2] [] [] t100347 = true := by
  decide +kernel
def t100346 : CertTree := (.conflictDup 3 5 7 9)
theorem t100346_ok : checkTreeNode 12 85 11 [1,6,0,10,3,5,0,4,9,0,2] [] [] t100346 = true := by
  decide +kernel
def t100345 : CertTree := (.branch false t139091 [(3,t139092),(6,t139093),(9,t139094)])
theorem t100345_ok : checkTreeNode 12 85 11 [1,6,10,0,3,5,0,4,9,0,2] [] [] t100345 = true := by
  dsimp only [t100345, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t139091_ok,t139092_ok,t139093_ok,t139094_ok]
  decide +kernel
def t100344 : CertTree := (.dual 48 [(2,p 0x172d4916a41724e610728f34518828c2),(1,p 0x172d4916a41320e60e728d2c418820c2),(2,p 0x172d4916a41120e60e728d24418820c2),(3,p 0x5cb52488e730b1c318818c2),(1,p 0x16a50739c2108)] [])
theorem t100344_ok : checkTreeNode 12 85 11 [1,6,0,0,3,5,0,4,9,0,2] [10] [] t100344 = true := by
  decide +kernel
def t100343 : CertTree := (.branch false t139087 [(3,t139088),(6,t139089),(8,t139090)])
theorem t100343_ok : checkTreeNode 12 85 11 [1,6,9,0,3,5,0,4,0,10,2] [] [] t100343 = true := by
  dsimp only [t100343, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t139087_ok,t139088_ok,t139089_ok,t139090_ok]
  decide +kernel
def t100342 : CertTree := (.branch false t139083 [(3,t139084),(6,t139085),(9,t139086)])
theorem t100342_ok : checkTreeNode 12 85 11 [1,6,9,0,3,5,0,4,10,0,2] [] [] t100342 = true := by
  dsimp only [t100342, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t139083_ok,t139084_ok,t139085_ok,t139086_ok]
  decide +kernel
def t100341 : CertTree := (.conflictDup 1 3 5 7)
theorem t100341_ok : checkTreeNode 12 85 11 [1,6,9,0,3,5,10,4,0,0,2] [] [] t100341 = true := by
  decide +kernel
def t100340 : CertTree := (.dual 48 [(2,p 0x175cb4a0b92730839439c8),(1,p 0xbae5a504c839839ca),(2,p 0xbae5a5044839839ca),(3,p 0x172d292239cc),(1,p 0xb52839ce)] [])
theorem t100340_ok : checkTreeNode 12 85 11 [1,6,9,10,3,5,0,4,0,0,2] [] [] t100340 = true := by
  decide +kernel
def t100339 : CertTree := (.dual 48 [(2,p 0x175cb4a0b92730839478c41852082902),(1,p 0x175cb4a0990730739468a41842082102),(2,p 0x175cb4a0890730739468841842082102),(3,p 0x2e5a524473982908),(1,p 0x16a50739c2108)] [])
theorem t100339_ok : checkTreeNode 12 85 11 [1,6,9,0,3,5,0,4,0,0,2] [10] [] t100339 = true := by
  decide +kernel
def t62491 : CertTree := (.branch false t100385 [(2,t100386),(3,t100387),(6,t100388),(9,t100389)])
theorem t62491_ok : checkTreeNode 12 85 10 [1,6,0,0,3,8,0,4,5,0,2] [] [] t62491 = true := by
  dsimp only [t62491, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t100385_ok,t100386_ok,t100387_ok,t100388_ok,t100389_ok]
  decide +kernel
def t62490 : CertTree := (.branch false t100380 [(2,t100381),(5,t100382),(6,t100383),(9,t100384)])
theorem t62490_ok : checkTreeNode 12 85 10 [1,6,0,8,3,0,0,4,5,0,2] [] [] t62490 = true := by
  dsimp only [t62490, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t100380_ok,t100381_ok,t100382_ok,t100383_ok,t100384_ok]
  decide +kernel
def t62489 : CertTree := (.branch false t100375 [(3,t100376),(5,t100377),(6,t100378),(9,t100379)])
theorem t62489_ok : checkTreeNode 12 85 10 [1,6,8,0,3,0,0,4,5,0,2] [] [] t62489 = true := by
  dsimp only [t62489, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t100375_ok,t100376_ok,t100377_ok,t100378_ok,t100379_ok]
  decide +kernel
def t62488 : CertTree := (.branch false t100370 [(1,t100371),(3,t100372),(5,t100373),(8,t100374)])
theorem t62488_ok : checkTreeNode 12 85 10 [1,0,7,0,3,0,5,4,0,6,2] [] [] t62488 = true := by
  dsimp only [t62488, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t100370_ok,t100371_ok,t100372_ok,t100373_ok,t100374_ok]
  decide +kernel
def t62487 : CertTree := (.branch false t100365 [(3,t100366),(5,t100367),(8,t100368),(9,t100369)])
theorem t62487_ok : checkTreeNode 12 85 10 [1,7,6,0,3,0,5,4,0,0,2] [] [] t62487 = true := by
  dsimp only [t62487, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t100365_ok,t100366_ok,t100367_ok,t100368_ok,t100369_ok]
  decide +kernel
def t62486 : CertTree := (.advance 9 11 t100364)
theorem t62486_ok : checkTreeNode 12 85 10 [1,6,0,0,3,0,5,4,0,8,2] [] [] t62486 = true := by
  dsimp only [t62486, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t100364_ok]
  decide +kernel
def t62485 : CertTree := (.branch false t100359 [(3,t100360),(5,t100361),(8,t100362),(9,t100363)])
theorem t62485_ok : checkTreeNode 12 85 10 [1,6,8,0,3,0,5,4,0,0,2] [] [] t62485 = true := by
  dsimp only [t62485, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t100359_ok,t100360_ok,t100361_ok,t100362_ok,t100363_ok]
  decide +kernel
def t62484 : CertTree := (.branch false t100354 [(1,t100355),(3,t100356),(6,t100357),(8,t100358)])
theorem t62484_ok : checkTreeNode 12 85 10 [1,0,6,0,3,5,0,4,0,7,2] [] [] t62484 = true := by
  dsimp only [t62484, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t100354_ok,t100355_ok,t100356_ok,t100357_ok,t100358_ok]
  decide +kernel
def t62483 : CertTree := (.branch false t100349 [(2,t100350),(3,t100351),(6,t100352),(8,t100353)])
theorem t62483_ok : checkTreeNode 12 85 10 [1,6,0,0,3,5,0,4,0,9,2] [] [] t62483 = true := by
  dsimp only [t62483, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t100349_ok,t100350_ok,t100351_ok,t100352_ok,t100353_ok]
  decide +kernel
def t62482 : CertTree := (.branch false t100344 [(2,t100345),(3,t100346),(6,t100347),(9,t100348)])
theorem t62482_ok : checkTreeNode 12 85 10 [1,6,0,0,3,5,0,4,9,0,2] [] [] t62482 = true := by
  dsimp only [t62482, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t100344_ok,t100345_ok,t100346_ok,t100347_ok,t100348_ok]
  decide +kernel
def t62481 : CertTree := (.dual 40 [(1,p 0x175cb4a0524e25261292913c618830c2),(7,p 0x2eb92940d1c318818c2),(2,p 0xb92948b1c318818c2)] [])
theorem t62481_ok : checkTreeNode 12 85 10 [1,6,0,0,3,5,9,4,0,0,2] [] [] t62481 = true := by
  decide +kernel
def t62480 : CertTree := (.dual 9999 [(667,p 0x175cb4a0b92730939441c834618830c2),(166,p 0x175cb4a0990730839439c834618830c2)] [])
theorem t62480_ok : checkTreeNode 12 85 10 [1,6,0,9,3,5,0,4,0,0,2] [] [] t62480 = true := by
  decide +kernel
def t62479 : CertTree := (.branch false t100339 [(3,t100340),(6,t100341),(8,t100342),(9,t100343)])
theorem t62479_ok : checkTreeNode 12 85 10 [1,6,9,0,3,5,0,4,0,0,2] [] [] t62479 = true := by
  dsimp only [t62479, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t100339_ok,t100340_ok,t100341_ok,t100342_ok,t100343_ok]
  decide +kernel
def t62478 : CertTree := (.dual 48 [(2,p 0x2eb96941724e610728f34518828c2),(1,p 0x2eb96941320e60e728d2c418820c2),(2,p 0x2eb96941120e60e728d24418820c2),(3,p 0x5cb4a488e730b1c318818c2),(1,p 0x16a50739c2108)] [])
theorem t62478_ok : checkTreeNode 12 85 10 [1,6,0,0,3,5,0,4,0,0,2] [9] [] t62478 = true := by
  decide +kernel
def t33282 : CertTree := (.dual 3 [(1,p 0x2278c628b1c318818c2)] [])
theorem t33282_ok : checkTreeNode 12 85 9 [1,6,0,0,3,0,0,4,5,8,2] [] [] t33282 = true := by
  decide +kernel
def t33281 : CertTree := (.dual 16 [(1,p 0x172d4916a40b51c990628d2c518828c2),(1,p 0x172d4916a40b51c990628d2c418820c2)] [])
theorem t33281_ok : checkTreeNode 12 85 9 [1,6,0,0,3,0,8,4,5,0,2] [] [] t33281 = true := by
  decide +kernel
def t33280 : CertTree := (.advance 7 9 t62491)
theorem t33280_ok : checkTreeNode 12 85 9 [1,6,0,0,3,8,0,4,5,0,2] [] [] t33280 = true := by
  dsimp only [t33280, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t62491_ok]
  decide +kernel
def t33279 : CertTree := (.advance 7 9 t62490)
theorem t33279_ok : checkTreeNode 12 85 9 [1,6,0,8,3,0,0,4,5,0,2] [] [] t33279 = true := by
  dsimp only [t33279, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t62490_ok]
  decide +kernel
def t33278 : CertTree := (.advance 7 9 t62489)
theorem t33278_ok : checkTreeNode 12 85 9 [1,6,8,0,3,0,0,4,5,0,2] [] [] t33278 = true := by
  dsimp only [t33278, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t62489_ok]
  decide +kernel
def t33277 : CertTree := (.dual 48 [(2,p 0x2e5a922d482e990628f34518828c2),(1,p 0x2e5a922d482688e628d2c418820c2),(2,p 0x2e5a922d482288e628d24418820c2),(3,p 0x172d492278c628b1c318818c2),(1,p 0x5a943c63182108)] [])
theorem t33277_ok : checkTreeNode 12 85 9 [1,6,0,0,3,0,0,4,5,0,2] [8] [] t33277 = true := by
  decide +kernel
def t33276 : CertTree := (.advance 6 8 t62488)
theorem t33276_ok : checkTreeNode 12 85 9 [1,0,7,0,3,0,5,4,0,6,2] [] [] t33276 = true := by
  dsimp only [t33276, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t62488_ok]
  decide +kernel
def t33275 : CertTree := (.advance 6 8 t62487)
theorem t33275_ok : checkTreeNode 12 85 9 [1,7,6,0,3,0,5,4,0,0,2] [] [] t33275 = true := by
  dsimp only [t33275, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t62487_ok]
  decide +kernel
def t33274 : CertTree := (.advance 6 8 t62486)
theorem t33274_ok : checkTreeNode 12 85 9 [1,6,0,0,3,0,5,4,0,8,2] [] [] t33274 = true := by
  dsimp only [t33274, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t62486_ok]
  decide +kernel
def t33273 : CertTree := (.dual 16 [(1,p 0x172d4916a40b51c990628d2c518828c2),(1,p 0x172d4916a40b51c990628d2c418820c2)] [])
theorem t33273_ok : checkTreeNode 12 85 9 [1,6,0,0,3,0,5,4,8,0,2] [] [] t33273 = true := by
  decide +kernel
def t33272 : CertTree := (.dual 9997 [(526,p 0x175cb4a05a4e2d261692913c618830c2),(1053,p 0x2e992940b1c318818c2)] [])
theorem t33272_ok : checkTreeNode 12 85 9 [1,6,0,0,3,8,5,4,0,0,2] [] [] t33272 = true := by
  decide +kernel
def t33271 : CertTree := (.dual 9 [(1,p 0x175cb4a05a4e44831441882c518828c2)] [])
theorem t33271_ok : checkTreeNode 12 85 9 [1,6,0,8,3,0,5,4,0,0,2] [] [] t33271 = true := by
  decide +kernel
def t33270 : CertTree := (.advance 6 8 t62485)
theorem t33270_ok : checkTreeNode 12 85 9 [1,6,8,0,3,0,5,4,0,0,2] [] [] t33270 = true := by
  dsimp only [t33270, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t62485_ok]
  decide +kernel
def t33269 : CertTree := (.dual 48 [(2,p 0x2eb96940b49c990628f34518828c2),(1,p 0x2eb96940949c88e628d2c418820c2),(2,p 0x175cb4a088e628d24418820c2),(3,p 0x5cb4a478c628b1c318818c2),(1,p 0x16a5063182108)] [])
theorem t33269_ok : checkTreeNode 12 85 9 [1,6,0,0,3,0,5,4,0,0,2] [8] [] t33269 = true := by
  decide +kernel
def t33268 : CertTree := (.advance 9 11 t62484)
theorem t33268_ok : checkTreeNode 12 85 9 [1,0,6,0,3,5,0,4,0,7,2] [] [] t33268 = true := by
  dsimp only [t33268, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t62484_ok]
  decide +kernel
def t33267 : CertTree := (.branch false t62478 [(2,t62479),(3,t62480),(6,t62481),(8,t62482),(9,t62483)])
theorem t33267_ok : checkTreeNode 12 85 9 [1,6,0,0,3,5,0,4,0,0,2] [] [] t33267 = true := by
  dsimp only [t33267, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t62478_ok,t62479_ok,t62480_ok,t62481_ok,t62482_ok,t62483_ok]
  decide +kernel
def t16716 : CertTree := (.branch false t33277 [(2,t33278),(3,t33279),(5,t33280),(6,t33281),(9,t33282)])
theorem t16716_ok : checkTreeNode 12 85 8 [1,6,0,0,3,0,0,4,5,0,2] [] [] t16716 = true := by
  dsimp only [t16716, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t33277_ok,t33278_ok,t33279_ok,t33280_ok,t33281_ok,t33282_ok]
  decide +kernel
def t16715 : CertTree := (.dual 48 [(2,p 0x1320c51e6962882),(1,p 0x111cc51a5922082),(2,p 0x111cc51a4922082),(3,p 0xf18c51638e1882),(1,p 0x318c10840a1082)] [])
theorem t16715_ok : checkTreeNode 12 85 8 [1,0,0,0,3,0,5,4,7,6,2] [] [] t16715 = true := by
  decide +kernel
def t16714 : CertTree := (.dual 10000 [(455,p 0x5cb4a05a4e29261e6922082),(454,p 0x5cb4a05a4e29261e5922082),(2273,p 0x1238a1082)] [])
theorem t16714_ok : checkTreeNode 12 85 8 [1,0,0,0,3,7,5,4,0,6,2] [] [] t16714 = true := by
  decide +kernel
def t16713 : CertTree := (.dual 10 [(1,p 0xb96940b49c99062873106962882)] [])
theorem t16713_ok : checkTreeNode 12 85 8 [1,0,0,7,3,0,5,4,0,6,2] [] [] t16713 = true := by
  decide +kernel
def t16712 : CertTree := (.advance 9 11 t33276)
theorem t16712_ok : checkTreeNode 12 85 8 [1,0,7,0,3,0,5,4,0,6,2] [] [] t16712 = true := by
  dsimp only [t16712, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t33276_ok]
  decide +kernel
def t16711 : CertTree := (.conflictDup 0 2 9 11)
theorem t16711_ok : checkTreeNode 12 85 8 [1,7,0,0,3,0,5,4,0,6,2] [] [] t16711 = true := by
  decide +kernel
def t16710 : CertTree := (.dual 48 [(2,p 0x172d2816939320c51e6962882),(1,p 0x172d281293911cc51a5922082),(2,p 0xb9694111cc51a4922082),(3,p 0x16948f18c51638e1882),(1,p 0x318c10840a1082)] [])
theorem t16710_ok : checkTreeNode 12 85 8 [1,0,0,0,3,0,5,4,0,6,2] [7] [] t16710 = true := by
  decide +kernel
def t16709 : CertTree := (.conflictDup 6 8 9 11)
theorem t16709_ok : checkTreeNode 12 85 8 [1,0,6,0,3,0,5,4,0,7,2] [] [] t16709 = true := by
  decide +kernel
def t16708 : CertTree := (.dual 10001 [(577,p 0x172d4916a40b51c990628f1883162882),(240,p 0x172d4916a40b51c990628b1483162882),(193,p 0x172d4916a40b51c990628b14830e1882),(240,p 0x172d4916a40b51c88e628b14830e1882)] [])
theorem t16708_ok : checkTreeNode 12 85 8 [1,0,6,0,3,0,5,4,7,0,2] [] [] t16708 = true := by
  decide +kernel
def t16707 : CertTree := (.dual 10002 [(625,p 0x175cb4a05a4e2d2614929120831a3082),(938,p 0x1725290e1882)] [])
theorem t16707_ok : checkTreeNode 12 85 8 [1,0,6,0,3,7,5,4,0,0,2] [] [] t16707 = true := by
  decide +kernel
def t16706 : CertTree := (.dual 10002 [(531,p 0x175cb4a05a4e4c8314398818c3162882),(439,p 0x175cb4a04a4e447314398818c3162882),(151,p 0x5d729281a318a18c40a1082),(19,p 0x5d725281a318a18c40a1082),(15,p 0x5d525281a318a18c40a1082),(19,p 0x1729291a318a18c40a1082),(351,p 0x2e525218c60a1082),(215,p 0x5a9418c60a1082),(351,p 0x2d4a0a1082)] [])
theorem t16706_ok : checkTreeNode 12 85 8 [1,0,6,7,3,0,5,4,0,0,2] [] [] t16706 = true := by
  decide +kernel
def t16705 : CertTree := (.advance 0 2 t33275)
theorem t16705_ok : checkTreeNode 12 85 8 [1,7,6,0,3,0,5,4,0,0,2] [] [] t16705 = true := by
  dsimp only [t16705, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t33275_ok]
  decide +kernel
def t16704 : CertTree := (.dual 48 [(2,p 0x2eb96940b49c990628f1883162882),(1,p 0x2eb96940949c88e628d1483122082),(2,p 0x175cb4a088e628d1083122082),(3,p 0x172d291e318a14840e1882),(1,p 0xb528318c10840a1082)] [])
theorem t16704_ok : checkTreeNode 12 85 8 [1,0,6,0,3,0,5,4,0,0,2] [7] [] t16704 = true := by
  decide +kernel
def t16703 : CertTree := (.branch false t33269 [(2,t33270),(3,t33271),(5,t33272),(8,t33273),(9,t33274)])
theorem t16703_ok : checkTreeNode 12 85 8 [1,6,0,0,3,0,5,4,0,0,2] [] [] t16703 = true := by
  dsimp only [t16703, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t33269_ok,t33270_ok,t33271_ok,t33272_ok,t33273_ok,t33274_ok]
  decide +kernel
def t16702 : CertTree := (.dual 10007 [(132,p 0x2e59cc2ce52279a3082),(789,p 0x2239cc1ce51a48e1882),(1053,p 0x1e39cc1ce51a48e1882),(658,p 0xf1ce61238a1082)] [])
theorem t16702_ok : checkTreeNode 12 85 8 [1,0,0,0,3,5,0,4,6,7,2] [] [] t16702 = true := by
  decide +kernel
def t16701 : CertTree := (.dual 48 [(2,p 0x5cb5245a902d471e6962882),(1,p 0x2e5a922d481a5922082),(2,p 0x2e5a922d481a4922082),(3,p 0x172d491638e1882),(1,p 0x5a9410840a1082)] [])
theorem t16701_ok : checkTreeNode 12 85 8 [1,0,0,0,3,5,7,4,6,0,2] [] [] t16701 = true := by
  decide +kernel
def t16700 : CertTree := (.conflictDup 3 5 7 9)
theorem t16700_ok : checkTreeNode 12 85 8 [1,0,0,7,3,5,0,4,6,0,2] [] [] t16700 = true := by
  decide +kernel
def t16699 : CertTree := (.dual 10000 [(667,p 0x172d4916a41324e610728d1883162882),(666,p 0x172d4916a41320e610728d14830e1882),(1000,p 0x2d4a0a1082)] [])
theorem t16699_ok : checkTreeNode 12 85 8 [1,0,7,0,3,5,0,4,6,0,2] [] [] t16699 = true := by
  decide +kernel
def t16698 : CertTree := (.conflictDup 0 2 4 6)
theorem t16698_ok : checkTreeNode 12 85 8 [1,7,0,0,3,5,0,4,6,0,2] [] [] t16698 = true := by
  decide +kernel
def t16697 : CertTree := (.dual 48 [(2,p 0x2e5a922d482e49cc20e51e6962882),(1,p 0x2e5a922d482641cc1ce51a5922082),(2,p 0x2e5a922d482241cc1ce51a4922082),(3,p 0xb96a4911ce61638e1882),(1,p 0xb52839ce10840a1082)] [])
theorem t16697_ok : checkTreeNode 12 85 8 [1,0,0,0,3,5,0,4,6,0,2] [7] [] t16697 = true := by
  decide +kernel
def t16696 : CertTree := (.advance 4 6 t33268)
theorem t16696_ok : checkTreeNode 12 85 8 [1,0,6,0,3,5,0,4,0,7,2] [] [] t16696 = true := by
  dsimp only [t16696, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t33268_ok]
  decide +kernel
def t16695 : CertTree := (.dual 10000 [(667,p 0x172d4916a41324e610728d1883162882),(666,p 0x172d4916a41320e610728d14830e1882),(1000,p 0x2d4a0a1082)] [])
theorem t16695_ok : checkTreeNode 12 85 8 [1,0,6,0,3,5,0,4,7,0,2] [] [] t16695 = true := by
  decide +kernel
def t16694 : CertTree := (.dual 10002 [(625,p 0x175cb4a05a4e2d2614929120831a3082),(938,p 0x1725290e1882)] [])
theorem t16694_ok : checkTreeNode 12 85 8 [1,0,6,0,3,5,7,4,0,0,2] [] [] t16694 = true := by
  decide +kernel
def t16693 : CertTree := (.dual 48 [(2,p 0xbae5a505c939841ca1ce4162882),(1,p 0x5d72d282641cc1ce5122082),(2,p 0x5d72d282241cc1ce5122082),(3,p 0xb9694911ce60e1882),(1,p 0x5a941ce70a1082)] [])
theorem t16693_ok : checkTreeNode 12 85 8 [1,0,6,7,3,5,0,4,0,0,2] [] [] t16693 = true := by
  decide +kernel
def t16692 : CertTree := (.conflictDup 0 2 4 6)
theorem t16692_ok : checkTreeNode 12 85 8 [1,7,6,0,3,5,0,4,0,0,2] [] [] t16692 = true := by
  decide +kernel
def t16691 : CertTree := (.dual 48 [(2,p 0x2eb96941724e610728f1883162882),(1,p 0x2eb96941320e60e728d1483122082),(2,p 0x2eb96941120e60e728d1083122082),(3,p 0x172d292239cc14840e1882),(1,p 0xb52839ce10840a1082)] [])
theorem t16691_ok : checkTreeNode 12 85 8 [1,0,6,0,3,5,0,4,0,0,2] [7] [] t16691 = true := by
  decide +kernel
def t16690 : CertTree := (.advance 4 6 t33267)
theorem t16690_ok : checkTreeNode 12 85 8 [1,6,0,0,3,5,0,4,0,0,2] [] [] t16690 = true := by
  dsimp only [t16690, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t33267_ok]
  decide +kernel
def t7762 : CertTree := (.dual 10001 [(234,p 0x5d71cc51e6922082),(351,p 0x54f1cc51a5922082),(351,p 0x4cf1cc51a58e1882),(204,p 0x4cf1cc51a48e1882),(410,p 0x3cf18c51648e1882),(146,p 0x3cf18c51648a1082),(29,p 0x3cf18c51638a1082),(1140,p 0xf18c61238a1082)] [])
theorem t7762_ok : checkTreeNode 12 85 7 [1,0,0,0,3,0,0,4,5,6,2] [] [] t7762 = true := by
  decide +kernel
def t7761 : CertTree := (.dual 10002 [(93,p 0x2e5a922d4816a39324c51e6962882),(561,p 0x2e5a922d4816a39320c51e6962882),(94,p 0x2e5a922d4816a39320c51e5962882),(327,p 0xb96a48f1cc51638e1882),(514,p 0xb96a48d18c51638e1882),(93,p 0xb96a48d18c51638a1082),(94,p 0x1729490a1082),(280,p 0x1084)] [])
theorem t7761_ok : checkTreeNode 12 85 7 [1,0,0,0,3,0,6,4,5,0,2] [] [] t7761 = true := by
  decide +kernel
def t7760 : CertTree := (.conflictDup 4 6 7 9)
theorem t7760_ok : checkTreeNode 12 85 7 [1,0,0,0,3,6,0,4,5,0,2] [] [] t7760 = true := by
  decide +kernel
def t7759 : CertTree := (.conflictDup 3 5 7 9)
theorem t7759_ok : checkTreeNode 12 85 7 [1,0,0,6,3,0,0,4,5,0,2] [] [] t7759 = true := by
  decide +kernel
def t7758 : CertTree := (.dual 9998 [(417,p 0x2e5a922d482e992628d1883162882),(416,p 0x2e5a922d482a992628d1883162882),(417,p 0x2e5a922d482268c628b10830e1882),(208,p 0xb96a48b52089a318a14840e1882),(417,p 0x18c60a1082)] [])
theorem t7758_ok : checkTreeNode 12 85 7 [1,0,6,0,3,0,0,4,5,0,2] [] [] t7758 = true := by
  decide +kernel
def t7757 : CertTree := (.advance 0 2 t16716)
theorem t7757_ok : checkTreeNode 12 85 7 [1,6,0,0,3,0,0,4,5,0,2] [] [] t7757 = true := by
  dsimp only [t7757, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t16716_ok]
  decide +kernel
def t7756 : CertTree := (.dual 48 [(2,p 0x5cb5245a905d320c51e6962882),(1,p 0x5cb5245a904d11cc51a5922082),(2,p 0x5cb5245a904511cc51a4922082),(3,p 0x2e5a9244f18c51638e1882),(1,p 0x2d4a1e318c10840a1082)] [])
theorem t7756_ok : checkTreeNode 12 85 7 [1,0,0,0,3,0,0,4,5,0,2] [6] [] t7756 = true := by
  decide +kernel
def t7755 : CertTree := (.branch false t16710 [(1,t16711),(2,t16712),(3,t16713),(5,t16714),(8,t16715)])
theorem t7755_ok : checkTreeNode 12 85 7 [1,0,0,0,3,0,5,4,0,6,2] [] [] t7755 = true := by
  dsimp only [t7755, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t16710_ok,t16711_ok,t16712_ok,t16713_ok,t16714_ok,t16715_ok]
  decide +kernel
def t7754 : CertTree := (.dual 10002 [(93,p 0x2e5a922d4816a39324c51e6962882),(561,p 0x2e5a922d4816a39320c51e6962882),(94,p 0x2e5a922d4816a39320c51e5962882),(327,p 0xb96a48f1cc51638e1882),(514,p 0xb96a48d18c51638e1882),(93,p 0xb96a48d18c51638a1082),(94,p 0x1729490a1082),(280,p 0x1084)] [])
theorem t7754_ok : checkTreeNode 12 85 7 [1,0,0,0,3,0,5,4,6,0,2] [] [] t7754 = true := by
  decide +kernel
def t7753 : CertTree := (.conflictDup 4 6 6 8)
theorem t7753_ok : checkTreeNode 12 85 7 [1,0,0,0,3,6,5,4,0,0,2] [] [] t7753 = true := by
  decide +kernel
def t7752 : CertTree := (.conflictDup 3 5 6 8)
theorem t7752_ok : checkTreeNode 12 85 7 [1,0,0,6,3,0,5,4,0,0,2] [] [] t7752 = true := by
  decide +kernel
def t7751 : CertTree := (.branch false t16704 [(1,t16705),(3,t16706),(5,t16707),(8,t16708),(9,t16709)])
theorem t7751_ok : checkTreeNode 12 85 7 [1,0,6,0,3,0,5,4,0,0,2] [] [] t7751 = true := by
  dsimp only [t7751, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t16704_ok,t16705_ok,t16706_ok,t16707_ok,t16708_ok,t16709_ok]
  decide +kernel
def t7750 : CertTree := (.advance 0 2 t16703)
theorem t7750_ok : checkTreeNode 12 85 7 [1,6,0,0,3,0,5,4,0,0,2] [] [] t7750 = true := by
  dsimp only [t7750, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t16703_ok]
  decide +kernel
def t7749 : CertTree := (.dual 48 [(2,p 0x5d72d2816939320c51e6962882),(1,p 0x5d72d281293911cc51a5922082),(2,p 0x2eb9694111cc51a4922082),(3,p 0xb96948f18c51638e1882),(1,p 0xb528318c10840a1082)] [])
theorem t7749_ok : checkTreeNode 12 85 7 [1,0,0,0,3,0,5,4,0,0,2] [6] [] t7749 = true := by
  decide +kernel
def t7748 : CertTree := (.conflictDup 4 6 9 11)
theorem t7748_ok : checkTreeNode 12 85 7 [1,0,0,0,3,5,0,4,0,6,2] [] [] t7748 = true := by
  decide +kernel
def t7747 : CertTree := (.branch false t16697 [(1,t16698),(2,t16699),(3,t16700),(6,t16701),(9,t16702)])
theorem t7747_ok : checkTreeNode 12 85 7 [1,0,0,0,3,5,0,4,6,0,2] [] [] t7747 = true := by
  dsimp only [t7747, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t16697_ok,t16698_ok,t16699_ok,t16700_ok,t16701_ok,t16702_ok]
  decide +kernel
def t7746 : CertTree := (.dual 9998 [(294,p 0x2eb96940b49c524c29252279a3082),(294,p 0x2eb96940a49c4a4c25251e69a3082),(588,p 0x5d725281a38e1882),(883,p 0x5c94a438a1082),(882,p 0x5294)] [])
theorem t7746_ok : checkTreeNode 12 85 7 [1,0,0,0,3,5,6,4,0,0,2] [] [] t7746 = true := by
  decide +kernel
def t7745 : CertTree := (.dual 10000 [(278,p 0x2eb96941324e610728839069a3082),(555,p 0x2eb96941324e61072873906922082),(278,p 0x2eb96941320e61072873906922082),(93,p 0x5d725280a1082),(1018,p 0x1725290a1082)] [])
theorem t7745_ok : checkTreeNode 12 85 7 [1,0,0,6,3,5,0,4,0,0,2] [] [] t7745 = true := by
  decide +kernel
def t7744 : CertTree := (.branch false t16691 [(1,t16692),(3,t16693),(6,t16694),(8,t16695),(9,t16696)])
theorem t7744_ok : checkTreeNode 12 85 7 [1,0,6,0,3,5,0,4,0,0,2] [] [] t7744 = true := by
  dsimp only [t7744, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t16691_ok,t16692_ok,t16693_ok,t16694_ok,t16695_ok,t16696_ok]
  decide +kernel
def t7743 : CertTree := (.advance 0 2 t16690)
theorem t7743_ok : checkTreeNode 12 85 7 [1,6,0,0,3,5,0,4,0,0,2] [] [] t7743 = true := by
  dsimp only [t7743, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t16690_ok]
  decide +kernel
def t7742 : CertTree := (.dual 48 [(2,p 0x5d72d282e49cc20e51e6962882),(1,p 0x5d72d282641cc1ce51a5922082),(2,p 0x5d72d282241cc1ce51a4922082),(3,p 0xb9694911ce61638e1882),(1,p 0xb52839ce10840a1082)] [])
theorem t7742_ok : checkTreeNode 12 85 7 [1,0,0,0,3,5,0,4,0,0,2] [6] [] t7742 = true := by
  decide +kernel
def t2992 : CertTree := (.branch false t7756 [(1,t7757),(2,t7758),(3,t7759),(5,t7760),(6,t7761),(9,t7762)])
theorem t2992_ok : checkTreeNode 12 85 6 [1,0,0,0,3,0,0,4,5,0,2] [] [] t2992 = true := by
  dsimp only [t2992, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t7756_ok,t7757_ok,t7758_ok,t7759_ok,t7760_ok,t7761_ok,t7762_ok]
  decide +kernel
def t2991 : CertTree := (.branch false t7749 [(1,t7750),(2,t7751),(3,t7752),(5,t7753),(8,t7754),(9,t7755)])
theorem t2991_ok : checkTreeNode 12 85 6 [1,0,0,0,3,0,5,4,0,0,2] [] [] t2991 = true := by
  dsimp only [t2991, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t7749_ok,t7750_ok,t7751_ok,t7752_ok,t7753_ok,t7754_ok,t7755_ok]
  decide +kernel
def t2990 : CertTree := (.branch false t7742 [(1,t7743),(2,t7744),(3,t7745),(6,t7746),(8,t7747),(9,t7748)])
theorem t2990_ok : checkTreeNode 12 85 6 [1,0,0,0,3,5,0,4,0,0,2] [] [] t2990 = true := by
  dsimp only [t2990, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t7742_ok,t7743_ok,t7744_ok,t7745_ok,t7746_ok,t7747_ok,t7748_ok]
  decide +kernel
end Pure12L85
