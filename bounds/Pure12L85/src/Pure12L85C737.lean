import Pure12L85C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000

namespace Pure12L85
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge
open LeapsInBounds.Golomb
def t201425 : CertTree := (.conflictDup 1 3 5 7)
theorem t201425_ok : checkTreeNode 12 85 14 [2,3,11,0,6,1,13,10,9,8,4] [] [] t201425 = true := by
  decide +kernel
def t201424 : CertTree := (.conflictDup 2 6 7 11)
theorem t201424_ok : checkTreeNode 12 85 14 [2,3,11,13,6,1,0,10,9,8,4] [] [] t201424 = true := by
  decide +kernel
def t201423 : CertTree := (.dual 48 [(2,p 0xb92730839478c41852082902),(1,p 0x990730739468a41842082102),(2,p 0x890730739468841842082102),(3,p 0x4473982908),(1,p 0x739c2108)] [])
theorem t201423_ok : checkTreeNode 12 85 14 [2,3,11,0,6,1,0,10,9,8,4] [13] [] t201423 = true := by
  decide +kernel
def t201422 : CertTree := (.conflictDup 6 8 8 11)
theorem t201422_ok : checkTreeNode 12 85 14 [2,3,11,0,6,1,13,9,10,8,4] [] [] t201422 = true := by
  decide +kernel
def t201421 : CertTree := (.conflictDup 2 6 7 11)
theorem t201421_ok : checkTreeNode 12 85 14 [2,3,11,13,6,1,0,9,10,8,4] [] [] t201421 = true := by
  decide +kernel
def t201420 : CertTree := (.dual 48 [(2,p 0xb92730839478c41852082902),(1,p 0x990730739468a41842082102),(2,p 0x890730739468841842082102),(3,p 0x4473982908),(1,p 0x739c2108)] [])
theorem t201420_ok : checkTreeNode 12 85 14 [2,3,11,0,6,1,0,9,10,8,4] [13] [] t201420 = true := by
  decide +kernel
def t201419 : CertTree := (.conflictDup 6 8 8 11)
theorem t201419_ok : checkTreeNode 12 85 14 [4,7,8,0,1,9,12,6,13,3,2] [] [] t201419 = true := by
  decide +kernel
def t201418 : CertTree := (.conflictDup 2 4 5 7)
theorem t201418_ok : checkTreeNode 12 85 14 [4,7,8,13,1,9,12,6,0,3,2] [] [] t201418 = true := by
  decide +kernel
def t201417 : CertTree := (.dual 48 [(2,p 0x172d2816938949878c41852082902),(1,p 0xb96940949c68a41842082102),(2,p 0x5cb4a068841842082102),(3,p 0xb4a42908),(1,p 0x2108)] [])
theorem t201417_ok : checkTreeNode 12 85 14 [4,7,8,0,1,9,12,6,0,3,2] [13] [] t201417 = true := by
  decide +kernel
def t186134 : CertTree := (.branch false t201423 [(3,t201424),(6,t201425)])
theorem t186134_ok : checkTreeNode 12 85 13 [2,3,11,0,6,1,0,10,9,8,4] [] [] t186134 = true := by
  dsimp only [t186134, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t201423_ok,t201424_ok,t201425_ok]
  decide +kernel
def t186133 : CertTree := (.branch false t201420 [(3,t201421),(6,t201422)])
theorem t186133_ok : checkTreeNode 12 85 13 [2,3,11,0,6,1,0,9,10,8,4] [] [] t186133 = true := by
  dsimp only [t186133, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t201420_ok,t201421_ok,t201422_ok]
  decide +kernel
def t186132 : CertTree := (.dual 6 [(1,p 0x1e394824418820c2)] [])
theorem t186132_ok : checkTreeNode 12 85 13 [2,3,0,6,0,1,9,12,8,7,4] [] [] t186132 = true := by
  decide +kernel
def t186131 : CertTree := (.conflictDup 3 6 8 11)
theorem t186131_ok : checkTreeNode 12 85 13 [2,3,0,6,12,1,9,0,8,7,4] [] [] t186131 = true := by
  decide +kernel
def t186130 : CertTree := (.conflictDup 1 3 8 10)
theorem t186130_ok : checkTreeNode 12 85 13 [2,3,12,6,0,1,9,0,8,7,4] [] [] t186130 = true := by
  decide +kernel
def t186129 : CertTree := (.dual 48 [(2,p 0x2e5a0e250622394834518828c2),(1,p 0x2e4a0e21061e31482c418820c2),(2,p 0x2e420e21061e314824418820c2),(3,p 0x1121071a29481c318818c2),(1,p 0x8420294a)] [])
theorem t186129_ok : checkTreeNode 12 85 13 [2,3,0,6,0,1,9,0,8,7,4] [12] [] t186129 = true := by
  decide +kernel
def t186128 : CertTree := (.conflictDup 5 8 8 11)
theorem t186128_ok : checkTreeNode 12 85 13 [2,3,0,6,0,1,8,12,10,7,4] [] [] t186128 = true := by
  decide +kernel
def t186127 : CertTree := (.conflictDup 4 7 8 11)
theorem t186127_ok : checkTreeNode 12 85 13 [2,3,0,6,12,1,8,0,10,7,4] [] [] t186127 = true := by
  decide +kernel
def t186126 : CertTree := (.conflictDup 1 4 8 11)
theorem t186126_ok : checkTreeNode 12 85 13 [2,3,12,6,0,1,8,0,10,7,4] [] [] t186126 = true := by
  decide +kernel
def t186125 : CertTree := (.dual 48 [(2,p 0x2e5a0e250622394834518828c2),(1,p 0x2e4a0e21061e31482c418820c2),(2,p 0x2e420e21061e314824418820c2),(3,p 0x1121071a29481c318818c2),(1,p 0x8420294a)] [])
theorem t186125_ok : checkTreeNode 12 85 13 [2,3,0,6,0,1,8,0,10,7,4] [12] [] t186125 = true := by
  decide +kernel
def t186124 : CertTree := (.conflictDup 1 3 8 11)
theorem t186124_ok : checkTreeNode 12 85 13 [4,7,10,0,1,8,0,6,12,3,2] [] [] t186124 = true := by
  decide +kernel
def t186123 : CertTree := (.conflictDup 0 3 4 7)
theorem t186123_ok : checkTreeNode 12 85 13 [4,7,10,0,1,8,12,6,0,3,2] [] [] t186123 = true := by
  decide +kernel
def t186122 : CertTree := (.conflictDup 0 3 3 6)
theorem t186122_ok : checkTreeNode 12 85 13 [4,7,10,12,1,8,0,6,0,3,2] [] [] t186122 = true := by
  decide +kernel
def t186121 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839478c41852082902),(1,p 0x5cb4a0990730739468a41842082102),(2,p 0x5cb4a0890730739468841842082102),(3,p 0x5a524473982908),(1,p 0x739c2108)] [])
theorem t186121_ok : checkTreeNode 12 85 13 [4,7,10,0,1,8,0,6,0,3,2] [12] [] t186121 = true := by
  decide +kernel
def t186120 : CertTree := (.conflictDup 1 3 8 10)
theorem t186120_ok : checkTreeNode 12 85 13 [4,7,8,0,1,9,0,6,12,3,2] [] [] t186120 = true := by
  decide +kernel
def t186119 : CertTree := (.branch false t201417 [(3,t201418),(8,t201419)])
theorem t186119_ok : checkTreeNode 12 85 13 [4,7,8,0,1,9,12,6,0,3,2] [] [] t186119 = true := by
  dsimp only [t186119, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t201417_ok,t201418_ok,t201419_ok]
  decide +kernel
def t186118 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c8),(1,p 0x2e5a504c839839ca),(2,p 0x2e5a5044839839ca),(3,p 0x2d292239cc),(1,p 0x39ce)] [])
theorem t186118_ok : checkTreeNode 12 85 13 [4,7,8,12,1,9,0,6,0,3,2] [] [] t186118 = true := by
  decide +kernel
def t186117 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839478c41852082902),(1,p 0x5cb4a0990730739468a41842082102),(2,p 0x5cb4a0890730739468841842082102),(3,p 0x5a524473982908),(1,p 0x739c2108)] [])
theorem t186117_ok : checkTreeNode 12 85 13 [4,7,8,0,1,9,0,6,0,3,2] [12] [] t186117 = true := by
  decide +kernel
def t157299 : CertTree := (.conflictDup 5 7 9 11)
theorem t157299_ok : checkTreeNode 12 85 12 [2,3,0,0,6,1,11,10,9,8,4] [] [] t157299 = true := by
  decide +kernel
def t157298 : CertTree := (.conflictDup 3 5 8 10)
theorem t157298_ok : checkTreeNode 12 85 12 [2,3,0,11,6,1,0,10,9,8,4] [] [] t157298 = true := by
  decide +kernel
def t157297 : CertTree := (.advance 9 11 t186134)
theorem t157297_ok : checkTreeNode 12 85 12 [2,3,11,0,6,1,0,10,9,8,4] [] [] t157297 = true := by
  dsimp only [t157297, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t186134_ok]
  decide +kernel
def t157296 : CertTree := (.dual 48 [(2,p 0x1724e610728f34518828c2),(1,p 0x1320e60e728d2c418820c2),(2,p 0x1120e60e728d24418820c2),(3,p 0x88e730b1c318818c2),(1,p 0x739c2108)] [])
theorem t157296_ok : checkTreeNode 12 85 12 [2,3,0,0,6,1,0,10,9,8,4] [11] [] t157296 = true := by
  decide +kernel
def t157295 : CertTree := (.conflictDup 5 7 9 11)
theorem t157295_ok : checkTreeNode 12 85 12 [2,3,0,0,6,1,11,9,10,8,4] [] [] t157295 = true := by
  decide +kernel
def t157294 : CertTree := (.conflictDup 3 6 8 10)
theorem t157294_ok : checkTreeNode 12 85 12 [2,3,0,11,6,1,0,9,10,8,4] [] [] t157294 = true := by
  decide +kernel
def t157293 : CertTree := (.advance 9 11 t186133)
theorem t157293_ok : checkTreeNode 12 85 12 [2,3,11,0,6,1,0,9,10,8,4] [] [] t157293 = true := by
  dsimp only [t157293, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t186133_ok]
  decide +kernel
def t157292 : CertTree := (.dual 48 [(2,p 0x1724e610728f34518828c2),(1,p 0x1320e60e728d2c418820c2),(2,p 0x1120e60e728d24418820c2),(3,p 0x88e730b1c318818c2),(1,p 0x739c2108)] [])
theorem t157292_ok : checkTreeNode 12 85 12 [2,3,0,0,6,1,0,9,10,8,4] [11] [] t157292 = true := by
  decide +kernel
def t157291 : CertTree := (.branch false t186129 [(2,t186130),(4,t186131),(7,t186132)])
theorem t157291_ok : checkTreeNode 12 85 12 [2,3,0,6,0,1,9,0,8,7,4] [] [] t157291 = true := by
  dsimp only [t157291, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t186129_ok,t186130_ok,t186131_ok,t186132_ok]
  decide +kernel
def t157290 : CertTree := (.branch false t186125 [(2,t186126),(4,t186127),(7,t186128)])
theorem t157290_ok : checkTreeNode 12 85 12 [2,3,0,6,0,1,8,0,10,7,4] [] [] t157290 = true := by
  dsimp only [t157290, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t186125_ok,t186126_ok,t186127_ok,t186128_ok]
  decide +kernel
def t157289 : CertTree := (.dual 5 [(1,p 0x1e314824418818c2)] [])
theorem t157289_ok : checkTreeNode 12 85 12 [2,3,0,6,0,1,9,11,7,8,4] [] [] t157289 = true := by
  decide +kernel
def t157288 : CertTree := (.conflictDup 4 6 9 11)
theorem t157288_ok : checkTreeNode 12 85 12 [2,3,0,6,11,1,9,0,7,8,4] [] [] t157288 = true := by
  decide +kernel
def t157287 : CertTree := (.dual 5 [(1,p 0x2a420e21061e3148)] [])
theorem t157287_ok : checkTreeNode 12 85 12 [2,3,11,6,0,1,9,0,7,8,4] [] [] t157287 = true := by
  decide +kernel
def t157286 : CertTree := (.dual 48 [(2,p 0x2e5a0e250622394834518828c2),(1,p 0x2e4a0e21061e31482c418820c2),(2,p 0x2e420e21061e314824418820c2),(3,p 0x1121071a29481c318818c2),(1,p 0x8420294a)] [])
theorem t157286_ok : checkTreeNode 12 85 12 [2,3,0,6,0,1,9,0,7,8,4] [11] [] t157286 = true := by
  decide +kernel
def t157285 : CertTree := (.dual 8 [(1,p 0x2239cc1ce51a2906),(1,p 0x88e73073943108)] [])
theorem t157285_ok : checkTreeNode 12 85 12 [4,8,7,0,1,9,0,6,11,3,2] [] [] t157285 = true := by
  decide +kernel
def t157284 : CertTree := (.dual 10002 [(476,p 0xb96940b49c78c41852082902),(953,p 0x172d281a2906)] [])
theorem t157284_ok : checkTreeNode 12 85 12 [4,8,7,0,1,9,11,6,0,3,2] [] [] t157284 = true := by
  decide +kernel
def t157283 : CertTree := (.conflictDup 0 2 3 5)
theorem t157283_ok : checkTreeNode 12 85 12 [4,8,7,11,1,9,0,6,0,3,2] [] [] t157283 = true := by
  decide +kernel
def t157282 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839478c41852082902),(1,p 0x5cb4a0990730739468a41842082102),(2,p 0x5cb4a0890730739468841842082102),(3,p 0x5a524473982908),(1,p 0x739c2108)] [])
theorem t157282_ok : checkTreeNode 12 85 12 [4,8,7,0,1,9,0,6,0,3,2] [11] [] t157282 = true := by
  decide +kernel
def t157281 : CertTree := (.branch false t186121 [(3,t186122),(6,t186123),(8,t186124)])
theorem t157281_ok : checkTreeNode 12 85 12 [4,7,10,0,1,8,0,6,0,3,2] [] [] t157281 = true := by
  dsimp only [t157281, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t186121_ok,t186122_ok,t186123_ok,t186124_ok]
  decide +kernel
def t157280 : CertTree := (.branch false t186117 [(3,t186118),(6,t186119),(8,t186120)])
theorem t157280_ok : checkTreeNode 12 85 12 [4,7,8,0,1,9,0,6,0,3,2] [] [] t157280 = true := by
  dsimp only [t157280, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t186117_ok,t186118_ok,t186119_ok,t186120_ok]
  decide +kernel
def t117385 : CertTree := (.conflictDup 5 8 8 10)
theorem t117385_ok : checkTreeNode 12 85 11 [2,3,0,0,0,1,6,10,9,8,4] [] [] t117385 = true := by
  decide +kernel
def t117384 : CertTree := (.conflictDup 4 7 8 10)
theorem t117384_ok : checkTreeNode 12 85 11 [2,3,0,0,10,1,6,0,9,8,4] [] [] t117384 = true := by
  decide +kernel
def t117383 : CertTree := (.dual 9999 [(145,p 0x2e5a0e2d062641483c718838c2),(869,p 0x2a4a0e25061e394824418820c2),(435,p 0x26420e21061e314824418820c2)] [])
theorem t117383_ok : checkTreeNode 12 85 11 [2,3,0,10,0,1,6,0,9,8,4] [] [] t117383 = true := by
  decide +kernel
def t117382 : CertTree := (.dual 9 [(1,p 0x2a4a0e25061e68841842082102),(2,p 0x21081a2108)] [])
theorem t117382_ok : checkTreeNode 12 85 11 [2,3,10,0,0,1,6,0,9,8,4] [] [] t117382 = true := by
  decide +kernel
def t117381 : CertTree := (.dual 48 [(2,p 0x5cb41c4a0c44f34518828c2),(1,p 0x5c941c420c3cd2c418820c2),(2,p 0x5c841c420c3cd24418820c2),(3,p 0x22420e34b1c318818c2),(1,p 0x2108162108)] [])
theorem t117381_ok : checkTreeNode 12 85 11 [2,3,0,0,0,1,6,0,9,8,4] [10] [] t117381 = true := by
  decide +kernel
def t117380 : CertTree := (.branch false t157296 [(2,t157297),(3,t157298),(6,t157299)])
theorem t117380_ok : checkTreeNode 12 85 11 [2,3,0,0,6,1,0,10,9,8,4] [] [] t117380 = true := by
  dsimp only [t117380, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t157296_ok,t157297_ok,t157298_ok,t157299_ok]
  decide +kernel
def t117379 : CertTree := (.conflictDup 4 7 8 10)
theorem t117379_ok : checkTreeNode 12 85 11 [2,3,0,0,6,1,10,0,9,8,4] [] [] t117379 = true := by
  decide +kernel
def t117378 : CertTree := (.conflictDup 3 6 8 10)
theorem t117378_ok : checkTreeNode 12 85 11 [2,3,0,10,6,1,0,0,9,8,4] [] [] t117378 = true := by
  decide +kernel
def t117377 : CertTree := (.dual 9998 [(588,p 0x2e992730839478c41862083102),(2353,p 0x113c73982108)] [])
theorem t117377_ok : checkTreeNode 12 85 11 [2,3,10,0,6,1,0,0,9,8,4] [] [] t117377 = true := by
  decide +kernel
def t117376 : CertTree := (.dual 48 [(2,p 0x5d724e610728f34518828c2),(1,p 0x5d320e60e728d2c418820c2),(2,p 0x5d120e60e728d24418820c2),(3,p 0x2288e730b1c318818c2),(1,p 0x44739c2108)] [])
theorem t117376_ok : checkTreeNode 12 85 11 [2,3,0,0,6,1,0,0,9,8,4] [10] [] t117376 = true := by
  decide +kernel
def t117375 : CertTree := (.branch false t157292 [(2,t157293),(3,t157294),(6,t157295)])
theorem t117375_ok : checkTreeNode 12 85 11 [2,3,0,0,6,1,0,9,10,8,4] [] [] t117375 = true := by
  dsimp only [t117375, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t157292_ok,t157293_ok,t157294_ok,t157295_ok]
  decide +kernel
def t117374 : CertTree := (.dual 10006 [(139,p 0x5cb4a05a4e2d2616929134618830c2),(417,p 0x5cb4a05a4e252612929134618830c2),(1111,p 0xa92940b1c318818c2)] [])
theorem t117374_ok : checkTreeNode 12 85 11 [2,3,0,0,6,1,10,9,0,8,4] [] [] t117374 = true := by
  decide +kernel
def t117373 : CertTree := (.dual 33 [(2,p 0x5cb4a0b92730939441c834618830c2),(1,p 0x2e5a504c839841ca2c518828c2),(4,p 0x4a52)] [])
theorem t117373_ok : checkTreeNode 12 85 11 [2,3,0,10,6,1,0,9,0,8,4] [] [] t117373 = true := by
  decide +kernel
def t117372 : CertTree := (.dual 9998 [(714,p 0x5cb4a0a94730939478c41862083102),(715,p 0x4a523c73982108)] [])
theorem t117372_ok : checkTreeNode 12 85 11 [2,3,10,0,6,1,0,9,0,8,4] [] [] t117372 = true := by
  decide +kernel
def t117371 : CertTree := (.dual 48 [(2,p 0xb96941724e610728f34518828c2),(1,p 0xb96941320e60e728d2c418820c2),(2,p 0xb96941120e60e728d24418820c2),(3,p 0xb4a488e730b1c318818c2),(1,p 0x739c2108)] [])
theorem t117371_ok : checkTreeNode 12 85 11 [2,3,0,0,6,1,0,9,0,8,4] [10] [] t117371 = true := by
  decide +kernel
def t117370 : CertTree := (.conflictDup 5 7 9 11)
theorem t117370_ok : checkTreeNode 12 85 11 [2,3,0,6,0,1,10,9,8,7,4] [] [] t117370 = true := by
  decide +kernel
def t117369 : CertTree := (.conflictDup 4 6 9 11)
theorem t117369_ok : checkTreeNode 12 85 11 [2,3,0,6,10,1,0,9,8,7,4] [] [] t117369 = true := by
  decide +kernel
def t117368 : CertTree := (.conflictDup 1 4 8 11)
theorem t117368_ok : checkTreeNode 12 85 11 [2,3,10,6,0,1,0,9,8,7,4] [] [] t117368 = true := by
  decide +kernel
def t117367 : CertTree := (.dual 48 [(2,p 0x1724e622394834518828c2),(1,p 0x1320e61e31482c418820c2),(2,p 0x1120e61e314824418820c2),(3,p 0x111ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t117367_ok : checkTreeNode 12 85 11 [2,3,0,6,0,1,0,9,8,7,4] [10] [] t117367 = true := by
  decide +kernel
def t117366 : CertTree := (.advance 9 11 t157291)
theorem t117366_ok : checkTreeNode 12 85 11 [2,3,0,6,0,1,9,0,8,7,4] [] [] t117366 = true := by
  dsimp only [t117366, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t157291_ok]
  decide +kernel
def t117365 : CertTree := (.conflictDup 5 7 9 11)
theorem t117365_ok : checkTreeNode 12 85 11 [2,3,0,6,0,1,10,8,9,7,4] [] [] t117365 = true := by
  decide +kernel
def t117364 : CertTree := (.conflictDup 4 6 9 11)
theorem t117364_ok : checkTreeNode 12 85 11 [2,3,0,6,10,1,0,8,9,7,4] [] [] t117364 = true := by
  decide +kernel
def t117363 : CertTree := (.conflictDup 2 4 8 10)
theorem t117363_ok : checkTreeNode 12 85 11 [2,3,10,6,0,1,0,8,9,7,4] [] [] t117363 = true := by
  decide +kernel
def t117362 : CertTree := (.dual 48 [(2,p 0x1724e622394834518828c2),(1,p 0x1320e61e31482c418820c2),(2,p 0x1120e61e314824418820c2),(3,p 0x111ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t117362_ok : checkTreeNode 12 85 11 [2,3,0,6,0,1,0,8,9,7,4] [10] [] t117362 = true := by
  decide +kernel
def t117361 : CertTree := (.advance 9 11 t157290)
theorem t117361_ok : checkTreeNode 12 85 11 [2,3,0,6,0,1,8,0,10,7,4] [] [] t117361 = true := by
  dsimp only [t117361, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t157290_ok]
  decide +kernel
def t117360 : CertTree := (.dual 10004 [(182,p 0x5cb4a05a4e2d262241483c618830c2),(909,p 0x5ca4a04a4e25261e394824418820c2),(364,p 0x1725281e314824418820c2)] [])
theorem t117360_ok : checkTreeNode 12 85 11 [2,3,0,6,0,1,8,10,0,7,4] [] [] t117360 = true := by
  decide +kernel
def t117359 : CertTree := (.conflictDup 4 6 9 11)
theorem t117359_ok : checkTreeNode 12 85 11 [2,3,0,6,10,1,8,0,0,7,4] [] [] t117359 = true := by
  decide +kernel
def t117358 : CertTree := (.dual 5 [(1,p 0xbaa420e21061e3148)] [])
theorem t117358_ok : checkTreeNode 12 85 11 [2,3,10,6,0,1,8,0,0,7,4] [] [] t117358 = true := by
  decide +kernel
def t117357 : CertTree := (.dual 48 [(2,p 0xbae5a0e250622394834518828c2),(1,p 0xbae4a0e21061e31482c418820c2),(2,p 0xbae420e21061e314824418820c2),(3,p 0x5d121071a29481c318818c2),(1,p 0x8420294a)] [])
theorem t117357_ok : checkTreeNode 12 85 11 [2,3,0,6,0,1,8,0,0,7,4] [10] [] t117357 = true := by
  decide +kernel
def t117356 : CertTree := (.conflictDup 6 8 8 11)
theorem t117356_ok : checkTreeNode 12 85 11 [2,3,0,6,0,1,10,9,7,8,4] [] [] t117356 = true := by
  decide +kernel
def t117355 : CertTree := (.conflictDup 3 5 7 9)
theorem t117355_ok : checkTreeNode 12 85 11 [2,3,0,6,10,1,0,9,7,8,4] [] [] t117355 = true := by
  decide +kernel
def t117354 : CertTree := (.conflictDup 1 4 8 11)
theorem t117354_ok : checkTreeNode 12 85 11 [2,3,10,6,0,1,0,9,7,8,4] [] [] t117354 = true := by
  decide +kernel
def t117353 : CertTree := (.dual 48 [(2,p 0x1724e622394834518828c2),(1,p 0x1320e61e31482c418820c2),(2,p 0x1120e61e314824418820c2),(3,p 0x111ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t117353_ok : checkTreeNode 12 85 11 [2,3,0,6,0,1,0,9,7,8,4] [10] [] t117353 = true := by
  decide +kernel
def t117352 : CertTree := (.branch false t157286 [(2,t157287),(4,t157288),(7,t157289)])
theorem t117352_ok : checkTreeNode 12 85 11 [2,3,0,6,0,1,9,0,7,8,4] [] [] t117352 = true := by
  dsimp only [t117352, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t157286_ok,t157287_ok,t157288_ok,t157289_ok]
  decide +kernel
def t117351 : CertTree := (.branch false t157282 [(3,t157283),(6,t157284),(8,t157285)])
theorem t117351_ok : checkTreeNode 12 85 11 [4,8,7,0,1,9,0,6,0,3,2] [] [] t117351 = true := by
  dsimp only [t117351, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t157282_ok,t157283_ok,t157284_ok,t157285_ok]
  decide +kernel
def t117350 : CertTree := (.conflictDup 1 3 7 9)
theorem t117350_ok : checkTreeNode 12 85 11 [4,7,9,0,1,0,8,6,10,3,2] [] [] t117350 = true := by
  decide +kernel
def t117349 : CertTree := (.conflictDup 0 2 4 6)
theorem t117349_ok : checkTreeNode 12 85 11 [4,7,9,0,1,10,8,6,0,3,2] [] [] t117349 = true := by
  decide +kernel
def t117348 : CertTree := (.conflictDup 0 2 3 5)
theorem t117348_ok : checkTreeNode 12 85 11 [4,7,9,10,1,0,8,6,0,3,2] [] [] t117348 = true := by
  decide +kernel
def t117347 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e4c831478c41852082902),(1,p 0x5cb4a04a4e44731468a41842082102),(2,p 0x2e5a5044731468841842082102),(3,p 0x5a523c63142908),(1,p 0x63182108)] [])
theorem t117347_ok : checkTreeNode 12 85 11 [4,7,9,0,1,0,8,6,0,3,2] [10] [] t117347 = true := by
  decide +kernel
def t117346 : CertTree := (.dual 5 [(1,p 0x88e730b1c318818c2),(1,p 0x739c58e18c4),(1,p 0x739c2108)] [])
theorem t117346_ok : checkTreeNode 12 85 11 [4,7,0,0,1,8,0,6,10,3,2] [] [] t117346 = true := by
  decide +kernel
def t117345 : CertTree := (.dual 5000 [(345,p 0x5cb4a05a4e252612929134518828c2),(172,p 0x172d2812938d2c318818c2),(690,p 0x18c6)] [])
theorem t117345_ok : checkTreeNode 12 85 11 [4,7,0,0,1,8,10,6,0,3,2] [] [] t117345 = true := by
  decide +kernel
def t117344 : CertTree := (.conflictDup 0 2 3 5)
theorem t117344_ok : checkTreeNode 12 85 11 [4,7,0,10,1,8,0,6,0,3,2] [] [] t117344 = true := by
  decide +kernel
def t117343 : CertTree := (.advance 0 2 t157281)
theorem t117343_ok : checkTreeNode 12 85 11 [4,7,10,0,1,8,0,6,0,3,2] [] [] t117343 = true := by
  dsimp only [t117343, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t157281_ok]
  decide +kernel
def t117342 : CertTree := (.dual 48 [(2,p 0xb96941724e610728f34518828c2),(1,p 0xb96941320e60e728d2c418820c2),(2,p 0xb96941120e60e728d24418820c2),(3,p 0xb4a488e730b1c318818c2),(1,p 0x739c2108)] [])
theorem t117342_ok : checkTreeNode 12 85 11 [4,7,0,0,1,8,0,6,0,3,2] [10] [] t117342 = true := by
  decide +kernel
def t117341 : CertTree := (.advance 0 2 t157280)
theorem t117341_ok : checkTreeNode 12 85 11 [4,7,8,0,1,9,0,6,0,3,2] [] [] t117341 = true := by
  dsimp only [t117341, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t157280_ok]
  decide +kernel
def t78483 : CertTree := (.branch false t117381 [(2,t117382),(3,t117383),(4,t117384),(7,t117385)])
theorem t78483_ok : checkTreeNode 12 85 10 [2,3,0,0,0,1,6,0,9,8,4] [] [] t78483 = true := by
  dsimp only [t78483, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t117381_ok,t117382_ok,t117383_ok,t117384_ok,t117385_ok]
  decide +kernel
def t78482 : CertTree := (.dual 9999 [(357,p 0xb96940b49c5a4c4d13c618830c2),(714,p 0xb94940949c4a4c3cd24418820c2),(358,p 0x4a523491c318818c2)] [])
theorem t78482_ok : checkTreeNode 12 85 10 [2,3,0,0,0,1,6,9,0,8,4] [] [] t78482 = true := by
  decide +kernel
def t78481 : CertTree := (.dual 9997 [(370,p 0xbae5a0e2d061682913c618830c2),(1482,p 0x2e890838d1c318818c2),(741,p 0x842018c6)] [])
theorem t78481_ok : checkTreeNode 12 85 10 [2,3,0,0,9,1,6,0,0,8,4] [] [] t78481 = true := by
  decide +kernel
def t78480 : CertTree := (.dual 33 [(1,p 0xbae5a0e2d062641483c718838c2),(2,p 0xbaa4a0e25061e314824418820c2),(1,p 0xba6420e21061e314824418820c2)] [])
theorem t78480_ok : checkTreeNode 12 85 10 [2,3,0,9,0,1,6,0,0,8,4] [] [] t78480 = true := by
  decide +kernel
def t78479 : CertTree := (.conflictDup 1 3 9 11)
theorem t78479_ok : checkTreeNode 12 85 10 [2,3,9,0,0,1,6,0,0,8,4] [] [] t78479 = true := by
  decide +kernel
def t78478 : CertTree := (.dual 48 [(2,p 0x175cb41c4a0c44f34518828c2),(1,p 0x175c941c420c3cd2c418820c2),(2,p 0x175c841c420c3cd24418820c2),(3,p 0xba2420e34b1c318818c2),(1,p 0x2108162108)] [])
theorem t78478_ok : checkTreeNode 12 85 10 [2,3,0,0,0,1,6,0,0,8,4] [9] [] t78478 = true := by
  decide +kernel
def t78477 : CertTree := (.branch false t117376 [(2,t117377),(3,t117378),(6,t117379),(7,t117380)])
theorem t78477_ok : checkTreeNode 12 85 10 [2,3,0,0,6,1,0,0,9,8,4] [] [] t78477 = true := by
  dsimp only [t78477, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t117376_ok,t117377_ok,t117378_ok,t117379_ok,t117380_ok]
  decide +kernel
def t78476 : CertTree := (.branch false t117371 [(2,t117372),(3,t117373),(6,t117374),(8,t117375)])
theorem t78476_ok : checkTreeNode 12 85 10 [2,3,0,0,6,1,0,9,0,8,4] [] [] t78476 = true := by
  dsimp only [t78476, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t117371_ok,t117372_ok,t117373_ok,t117374_ok,t117375_ok]
  decide +kernel
def t78475 : CertTree := (.dual 9997 [(370,p 0xbae5a0e2d061682913c618830c2),(1482,p 0x2e890838d1c318818c2),(741,p 0x842018c6)] [])
theorem t78475_ok : checkTreeNode 12 85 10 [2,3,0,0,6,1,9,0,0,8,4] [] [] t78475 = true := by
  decide +kernel
def t78474 : CertTree := (.dual 9997 [(294,p 0xbaeb94730a39441c83c618830c2),(294,p 0xbaea92730939439c834618830c2),(294,p 0x5d344739839ca1c318818c2),(294,p 0x5d33c739839ca1c318818c2),(883,p 0x4c842018c6)] [])
theorem t78474_ok : checkTreeNode 12 85 10 [2,3,0,9,6,1,0,0,0,8,4] [] [] t78474 = true := by
  decide +kernel
def t78473 : CertTree := (.conflictDup 1 3 9 11)
theorem t78473_ok : checkTreeNode 12 85 10 [2,3,9,0,6,1,0,0,0,8,4] [] [] t78473 = true := by
  decide +kernel
def t78472 : CertTree := (.dual 48 [(2,p 0x175d724e610728f34518828c2),(1,p 0x175d320e60e728d2c418820c2),(2,p 0x175d120e60e728d24418820c2),(3,p 0xba288e730b1c318818c2),(1,p 0x44739c2108)] [])
theorem t78472_ok : checkTreeNode 12 85 10 [2,3,0,0,6,1,0,0,0,8,4] [9] [] t78472 = true := by
  decide +kernel
def t78471 : CertTree := (.branch false t117367 [(2,t117368),(4,t117369),(6,t117370)])
theorem t78471_ok : checkTreeNode 12 85 10 [2,3,0,6,0,1,0,9,8,7,4] [] [] t78471 = true := by
  dsimp only [t78471, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t117367_ok,t117368_ok,t117369_ok,t117370_ok]
  decide +kernel
def t78470 : CertTree := (.advance 5 7 t117366)
theorem t78470_ok : checkTreeNode 12 85 10 [2,3,0,6,0,1,9,0,8,7,4] [] [] t78470 = true := by
  dsimp only [t78470, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t117366_ok]
  decide +kernel
def t78469 : CertTree := (.conflictDup 3 5 8 10)
theorem t78469_ok : checkTreeNode 12 85 10 [2,3,0,6,9,1,0,0,8,7,4] [] [] t78469 = true := by
  decide +kernel
def t78468 : CertTree := (.conflictDup 2 4 8 10)
theorem t78468_ok : checkTreeNode 12 85 10 [2,3,9,6,0,1,0,0,8,7,4] [] [] t78468 = true := by
  decide +kernel
def t78467 : CertTree := (.dual 48 [(2,p 0x5d724e622394834518828c2),(1,p 0x5d320e61e31482c418820c2),(2,p 0x5d120e61e314824418820c2),(3,p 0x4511ce61a29481c318818c2),(1,p 0x44739c294a)] [])
theorem t78467_ok : checkTreeNode 12 85 10 [2,3,0,6,0,1,0,0,8,7,4] [9] [] t78467 = true := by
  decide +kernel
def t78466 : CertTree := (.branch false t117362 [(2,t117363),(4,t117364),(6,t117365)])
theorem t78466_ok : checkTreeNode 12 85 10 [2,3,0,6,0,1,0,8,9,7,4] [] [] t78466 = true := by
  dsimp only [t78466, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t117362_ok,t117363_ok,t117364_ok,t117365_ok]
  decide +kernel
def t78465 : CertTree := (.dual 10002 [(294,p 0x5cb4a05a4e2d262241483c618830c2),(441,p 0x5cb4a04a4e25261e394824418820c2),(589,p 0x1729281e314824418820c2)] [])
theorem t78465_ok : checkTreeNode 12 85 10 [2,3,0,6,0,1,9,8,0,7,4] [] [] t78465 = true := by
  decide +kernel
def t78464 : CertTree := (.dual 9997 [(833,p 0x5cb4a0b92730839441c834618830c2),(1667,p 0x4a52)] [])
theorem t78464_ok : checkTreeNode 12 85 10 [2,3,0,6,9,1,0,8,0,7,4] [] [] t78464 = true := by
  decide +kernel
def t78463 : CertTree := (.dual 11 [(1,p 0x172d282641cc3c62902946),(1,p 0x1725282241cc3462902946),(1,p 0x39ce)] [])
theorem t78463_ok : checkTreeNode 12 85 10 [2,3,9,6,0,1,0,8,0,7,4] [] [] t78463 = true := by
  decide +kernel
def t78462 : CertTree := (.dual 48 [(2,p 0xb96941724e622394834518828c2),(1,p 0xb96941320e61e31482c418820c2),(2,p 0xb96941120e61e314824418820c2),(3,p 0x1694911ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t78462_ok : checkTreeNode 12 85 10 [2,3,0,6,0,1,0,8,0,7,4] [9] [] t78462 = true := by
  decide +kernel
def t78461 : CertTree := (.branch false t117357 [(2,t117358),(4,t117359),(7,t117360),(8,t117361)])
theorem t78461_ok : checkTreeNode 12 85 10 [2,3,0,6,0,1,8,0,0,7,4] [] [] t78461 = true := by
  dsimp only [t78461, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t117357_ok,t117358_ok,t117359_ok,t117360_ok,t117361_ok]
  decide +kernel
def t78460 : CertTree := (.branch false t117353 [(2,t117354),(4,t117355),(6,t117356)])
theorem t78460_ok : checkTreeNode 12 85 10 [2,3,0,6,0,1,0,9,7,8,4] [] [] t78460 = true := by
  dsimp only [t78460, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t117353_ok,t117354_ok,t117355_ok,t117356_ok]
  decide +kernel
def t78459 : CertTree := (.advance 5 7 t117352)
theorem t78459_ok : checkTreeNode 12 85 10 [2,3,0,6,0,1,9,0,7,8,4] [] [] t78459 = true := by
  dsimp only [t78459, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t117352_ok]
  decide +kernel
def t78458 : CertTree := (.conflictDup 3 5 8 10)
theorem t78458_ok : checkTreeNode 12 85 10 [2,3,0,6,9,1,0,0,7,8,4] [] [] t78458 = true := by
  decide +kernel
def t78457 : CertTree := (.conflictDup 1 3 9 11)
theorem t78457_ok : checkTreeNode 12 85 10 [2,3,9,6,0,1,0,0,7,8,4] [] [] t78457 = true := by
  decide +kernel
def t78456 : CertTree := (.dual 48 [(2,p 0x5d724e622394834518828c2),(1,p 0x5d320e61e31482c418820c2),(2,p 0x5d120e61e314824418820c2),(3,p 0x4511ce61a29481c318818c2),(1,p 0x44739c294a)] [])
theorem t78456_ok : checkTreeNode 12 85 10 [2,3,0,6,0,1,0,0,7,8,4] [9] [] t78456 = true := by
  decide +kernel
def t78455 : CertTree := (.conflictDup 0 2 8 10)
theorem t78455_ok : checkTreeNode 12 85 10 [4,8,7,0,1,0,0,6,9,3,2] [] [] t78455 = true := by
  decide +kernel
def t78454 : CertTree := (.conflictDup 1 3 6 8)
theorem t78454_ok : checkTreeNode 12 85 10 [4,8,7,0,1,0,9,6,0,3,2] [] [] t78454 = true := by
  decide +kernel
def t78453 : CertTree := (.advance 4 6 t117351)
theorem t78453_ok : checkTreeNode 12 85 10 [4,8,7,0,1,9,0,6,0,3,2] [] [] t78453 = true := by
  dsimp only [t78453, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t117351_ok]
  decide +kernel
def t78452 : CertTree := (.dual 48 [(2,p 0x172d282e99062873103186),(1,p 0xb9694134473143188),(2,p 0xb9694114473143188),(3,p 0xb4a489e318a),(1,p 0x1e318c)] [])
theorem t78452_ok : checkTreeNode 12 85 10 [4,8,7,9,1,0,0,6,0,3,2] [] [] t78452 = true := by
  decide +kernel
def t78451 : CertTree := (.dual 48 [(2,p 0xb9694174c831478c41852082902),(1,p 0xb96941344731468a41842082102),(2,p 0xb96941144731468841842082102),(3,p 0x1694913c63142908),(1,p 0x3c63182108)] [])
theorem t78451_ok : checkTreeNode 12 85 10 [4,8,7,0,1,0,0,6,0,3,2] [9] [] t78451 = true := by
  decide +kernel
def t78450 : CertTree := (.conflictDup 6 8 8 11)
theorem t78450_ok : checkTreeNode 12 85 10 [4,7,0,0,1,0,8,6,9,3,2] [] [] t78450 = true := by
  decide +kernel
def t78449 : CertTree := (.dual 9999 [(351,p 0x5cb4a05a4e2d261692913c618830c2),(263,p 0xb96940d34518818c2),(526,p 0xb96940d2c318818c2)] [])
theorem t78449_ok : checkTreeNode 12 85 10 [4,7,0,0,1,9,8,6,0,3,2] [] [] t78449 = true := by
  decide +kernel
def t78448 : CertTree := (.dual 10000 [(556,p 0x5cb4a05a4e44831439882c518828c2),(555,p 0x5cb4a04a4e44831439882c518828c2),(556,p 0x25291a318a),(555,p 0x4a52)] [])
theorem t78448_ok : checkTreeNode 12 85 10 [4,7,0,9,1,0,8,6,0,3,2] [] [] t78448 = true := by
  decide +kernel
def t78447 : CertTree := (.branch false t117347 [(3,t117348),(5,t117349),(8,t117350)])
theorem t78447_ok : checkTreeNode 12 85 10 [4,7,9,0,1,0,8,6,0,3,2] [] [] t78447 = true := by
  dsimp only [t78447, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t117347_ok,t117348_ok,t117349_ok,t117350_ok]
  decide +kernel
def t78446 : CertTree := (.dual 48 [(2,p 0xb96940b49c990628f34518828c2),(1,p 0xb96940949c88e628d2c418820c2),(2,p 0x5cb4a088e628d24418820c2),(3,p 0xb4a478c628b1c318818c2),(1,p 0x63182108)] [])
theorem t78446_ok : checkTreeNode 12 85 10 [4,7,0,0,1,0,8,6,0,3,2] [9] [] t78446 = true := by
  decide +kernel
def t78445 : CertTree := (.branch false t117342 [(2,t117343),(3,t117344),(6,t117345),(8,t117346)])
theorem t78445_ok : checkTreeNode 12 85 10 [4,7,0,0,1,8,0,6,0,3,2] [] [] t78445 = true := by
  dsimp only [t78445, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t117342_ok,t117343_ok,t117344_ok,t117345_ok,t117346_ok]
  decide +kernel
def t78444 : CertTree := (.conflictDup 1 3 7 9)
theorem t78444_ok : checkTreeNode 12 85 10 [4,7,8,0,1,0,0,6,9,3,2] [] [] t78444 = true := by
  decide +kernel
def t78443 : CertTree := (.conflictDup 1 3 6 8)
theorem t78443_ok : checkTreeNode 12 85 10 [4,7,8,0,1,0,9,6,0,3,2] [] [] t78443 = true := by
  decide +kernel
def t78442 : CertTree := (.advance 4 6 t117341)
theorem t78442_ok : checkTreeNode 12 85 10 [4,7,8,0,1,9,0,6,0,3,2] [] [] t78442 = true := by
  dsimp only [t78442, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t117341_ok]
  decide +kernel
def t78441 : CertTree := (.dual 48 [(2,p 0x172d282e99062873103186),(1,p 0xb9694134473143188),(2,p 0xb9694114473143188),(3,p 0xb4a489e318a),(1,p 0x1e318c)] [])
theorem t78441_ok : checkTreeNode 12 85 10 [4,7,8,9,1,0,0,6,0,3,2] [] [] t78441 = true := by
  decide +kernel
def t78440 : CertTree := (.dual 48 [(2,p 0xb9694174c831478c41852082902),(1,p 0xb96941344731468a41842082102),(2,p 0xb96941144731468841842082102),(3,p 0x1694913c63142908),(1,p 0x3c63182108)] [])
theorem t78440_ok : checkTreeNode 12 85 10 [4,7,8,0,1,0,0,6,0,3,2] [9] [] t78440 = true := by
  decide +kernel
def t42672 : CertTree := (.branch false t78478 [(2,t78479),(3,t78480),(4,t78481),(7,t78482),(8,t78483)])
theorem t42672_ok : checkTreeNode 12 85 9 [2,3,0,0,0,1,6,0,0,8,4] [] [] t42672 = true := by
  dsimp only [t42672, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t78478_ok,t78479_ok,t78480_ok,t78481_ok,t78482_ok,t78483_ok]
  decide +kernel
def t42671 : CertTree := (.dual 10007 [(391,p 0x2e5a925cb41c5a0c4d13c718838c2),(547,p 0x2e5a9254941c4a0c3cd24418820c2),(78,p 0x2e5a924c841c420c3c91c318818c2),(625,p 0xa52818c6)] [])
theorem t42671_ok : checkTreeNode 12 85 9 [2,3,0,0,0,1,6,0,8,0,4] [] [] t42671 = true := by
  decide +kernel
def t42670 : CertTree := (.dual 10005 [(301,p 0x2eb96940b49c5a4c4d144718838c2),(564,p 0x2eb96940a49c524c44d24418820c2),(451,p 0x2e4a5234924318818c2)] [])
theorem t42670_ok : checkTreeNode 12 85 9 [2,3,0,0,0,1,6,8,0,0,4] [] [] t42670 = true := by
  decide +kernel
def t42669 : CertTree := (.dual 9998 [(294,p 0x2ebae5a0e29061482913c618830c2),(294,p 0x2ebae520e250612828f34618830c2),(294,p 0xbae990838d1c318818c2),(294,p 0x2eb92840d1c318818c2),(883,p 0x174c842018c6),(882,p 0x5294)] [])
theorem t42669_ok : checkTreeNode 12 85 9 [2,3,0,0,8,1,6,0,0,0,4] [] [] t42669 = true := by
  decide +kernel
def t42668 : CertTree := (.dual 10001 [(303,p 0x2ebae5a0e2d062641483c718838c2),(455,p 0x2ebae4a0e25061e314824418820c2),(454,p 0x2eba6420e21061e314824418820c2)] [])
theorem t42668_ok : checkTreeNode 12 85 9 [2,3,0,8,0,1,6,0,0,0,4] [] [] t42668 = true := by
  decide +kernel
def t42667 : CertTree := (.dual 10003 [(93,p 0x2ebae4a0e25062268841842082102),(1388,p 0x2eba6420e21061e68841842082102),(834,p 0x2eba6420e21061e2108),(278,p 0x174c84202108)] [])
theorem t42667_ok : checkTreeNode 12 85 9 [2,3,8,0,0,1,6,0,0,0,4] [] [] t42667 = true := by
  decide +kernel
def t42666 : CertTree := (.dual 48 [(2,p 0x5d75cb41c4a0c44f34518828c2),(1,p 0x5d75c941c420c3cd2c418820c2),(2,p 0x5d75c841c420c3cd24418820c2),(3,p 0x2eba2420e34b1c318818c2),(1,p 0x5a942108162108)] [])
theorem t42666_ok : checkTreeNode 12 85 9 [2,3,0,0,0,1,6,0,0,0,4] [8] [] t42666 = true := by
  decide +kernel
def t42665 : CertTree := (.branch false t78472 [(2,t78473),(3,t78474),(6,t78475),(7,t78476),(8,t78477)])
theorem t42665_ok : checkTreeNode 12 85 9 [2,3,0,0,6,1,0,0,0,8,4] [] [] t42665 = true := by
  dsimp only [t42665, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t78472_ok,t78473_ok,t78474_ok,t78475_ok,t78476_ok,t78477_ok]
  decide +kernel
def t42664 : CertTree := (.dual 10003 [(741,p 0x2e5a925d528e612728f34618830c2),(370,p 0x2e5a924cf1ce60e72891c318818c2)] [])
theorem t42664_ok : checkTreeNode 12 85 9 [2,3,0,0,6,1,0,0,8,0,4] [] [] t42664 = true := by
  decide +kernel
def t42663 : CertTree := (.dual 9997 [(615,p 0x2eb9694172ce612728f34618830c2),(154,p 0x2eb96941324e610728f34618830c2),(769,p 0x5494a418c6)] [])
theorem t42663_ok : checkTreeNode 12 85 9 [2,3,0,0,6,1,0,8,0,0,4] [] [] t42663 = true := by
  decide +kernel
def t42662 : CertTree := (.dual 9998 [(294,p 0x2ebae5a0e29061482913c618830c2),(294,p 0x2ebae520e250612828f34618830c2),(294,p 0xbae990838d1c318818c2),(294,p 0x2eb92840d1c318818c2),(883,p 0x174c842018c6),(882,p 0x5294)] [])
theorem t42662_ok : checkTreeNode 12 85 9 [2,3,0,0,6,1,8,0,0,0,4] [] [] t42662 = true := by
  decide +kernel
def t42661 : CertTree := (.dual 9998 [(294,p 0x2ebaeb94730a39441c83c618830c2),(294,p 0x2ebaea92730939439c834618830c2),(294,p 0x175d344739839ca1c318818c2),(294,p 0x175d33c739839ca1c318818c2),(883,p 0x174c842018c6),(882,p 0x5294)] [])
theorem t42661_ok : checkTreeNode 12 85 9 [2,3,0,8,6,1,0,0,0,0,4] [] [] t42661 = true := by
  decide +kernel
def t42660 : CertTree := (.dual 9999 [(769,p 0x2ebae992730939478c41862083102),(2308,p 0x2e9a239ce),(769,p 0x2a4a52)] [])
theorem t42660_ok : checkTreeNode 12 85 9 [2,3,8,0,6,1,0,0,0,0,4] [] [] t42660 = true := by
  decide +kernel
def t42659 : CertTree := (.dual 48 [(2,p 0x5d75d724e610728f34518828c2),(1,p 0x5d75d320e60e728d2c418820c2),(2,p 0x5d75d120e60e728d24418820c2),(3,p 0x2eba288e730b1c318818c2),(1,p 0x5a9444739c2108)] [])
theorem t42659_ok : checkTreeNode 12 85 9 [2,3,0,0,6,1,0,0,0,0,4] [8] [] t42659 = true := by
  decide +kernel
def t42658 : CertTree := (.branch false t78467 [(2,t78468),(4,t78469),(6,t78470),(7,t78471)])
theorem t42658_ok : checkTreeNode 12 85 9 [2,3,0,6,0,1,0,0,8,7,4] [] [] t42658 = true := by
  dsimp only [t42658, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t78467_ok,t78468_ok,t78469_ok,t78470_ok,t78471_ok]
  decide +kernel
def t42657 : CertTree := (.branch false t78462 [(2,t78463),(4,t78464),(6,t78465),(8,t78466)])
theorem t42657_ok : checkTreeNode 12 85 9 [2,3,0,6,0,1,0,8,0,7,4] [] [] t42657 = true := by
  dsimp only [t42657, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t78462_ok,t78463_ok,t78464_ok,t78465_ok,t78466_ok]
  decide +kernel
def t42656 : CertTree := (.advance 5 7 t78461)
theorem t42656_ok : checkTreeNode 12 85 9 [2,3,0,6,0,1,8,0,0,7,4] [] [] t42656 = true := by
  dsimp only [t42656, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t78461_ok]
  decide +kernel
def t42655 : CertTree := (.dual 9998 [(833,p 0xbae992730839439c834618830c2),(1250,p 0x2689e39cc),(1250,p 0x264210),(834,p 0x4a52)] [])
theorem t42655_ok : checkTreeNode 12 85 9 [2,3,0,6,8,1,0,0,0,7,4] [] [] t42655 = true := by
  decide +kernel
def t42654 : CertTree := (.conflictDup 1 3 9 11)
theorem t42654_ok : checkTreeNode 12 85 9 [2,3,8,6,0,1,0,0,0,7,4] [] [] t42654 = true := by
  decide +kernel
def t42653 : CertTree := (.dual 48 [(2,p 0x175d724e622394834518828c2),(1,p 0x175d320e61e31482c418820c2),(2,p 0x175d120e61e314824418820c2),(3,p 0x174511ce61a29481c318818c2),(1,p 0x44739c294a)] [])
theorem t42653_ok : checkTreeNode 12 85 9 [2,3,0,6,0,1,0,0,0,7,4] [8] [] t42653 = true := by
  decide +kernel
def t42652 : CertTree := (.branch false t78456 [(2,t78457),(4,t78458),(6,t78459),(7,t78460)])
theorem t42652_ok : checkTreeNode 12 85 9 [2,3,0,6,0,1,0,0,7,8,4] [] [] t42652 = true := by
  dsimp only [t42652, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t78456_ok,t78457_ok,t78458_ok,t78459_ok,t78460_ok]
  decide +kernel
def t42651 : CertTree := (.dual 10003 [(278,p 0x172d4916a4172ce626494834618830c2),(1111,p 0x172d4916a41120e61e314824418820c2)] [])
theorem t42651_ok : checkTreeNode 12 85 9 [2,3,0,6,0,1,0,8,7,0,4] [] [] t42651 = true := by
  decide +kernel
def t42650 : CertTree := (.dual 13 [(1,p 0x172d492e4a0e25061e39482c418820c2),(1,p 0x172d49264a0e21061e394824418820c2)] [])
theorem t42650_ok : checkTreeNode 12 85 9 [2,3,0,6,0,1,8,0,7,0,4] [] [] t42650 = true := by
  decide +kernel
def t42649 : CertTree := (.dual 9998 [(833,p 0x172d492eb92730839441c834618830c2),(3334,p 0x5294)] [])
theorem t42649_ok : checkTreeNode 12 85 9 [2,3,0,6,8,1,0,0,7,0,4] [] [] t42649 = true := by
  decide +kernel
def t42648 : CertTree := (.dual 10001 [(263,p 0x172d492eb9273111ca40c51852882942),(790,p 0x5cb524ba641cc3c62902946),(789,p 0x2e5a924511ce61a2948)] [])
theorem t42648_ok : checkTreeNode 12 85 9 [2,3,8,6,0,1,0,0,7,0,4] [] [] t42648 = true := by
  decide +kernel
def t42647 : CertTree := (.dual 48 [(2,p 0x2e5a925d724e622394834518828c2),(1,p 0x2e5a925d320e61e31482c418820c2),(2,p 0x2e5a925d120e61e314824418820c2),(3,p 0x2e5a924511ce61a29481c318818c2),(1,p 0x5a9444739c294a)] [])
theorem t42647_ok : checkTreeNode 12 85 9 [2,3,0,6,0,1,0,0,7,0,4] [8] [] t42647 = true := by
  decide +kernel
def t42640 : CertTree := (.dual 10001 [(312,p 0x2e990628f1883162882),(313,p 0x2a890628d1883162882),(313,p 0x2278e628d14830e1882),(937,p 0x89e318a14840e1882)] [])
theorem t42640_ok : checkTreeNode 12 85 9 [4,0,7,0,1,0,0,6,8,3,2] [] [] t42640 = true := by
  decide +kernel
def t42639 : CertTree := (.dual 16 [(1,p 0xb96940b49c890628f1883162882),(1,p 0xb96940949c890628d14830e1882)] [])
theorem t42639_ok : checkTreeNode 12 85 9 [4,0,7,0,1,0,8,6,0,3,2] [] [] t42639 = true := by
  decide +kernel
def t42638 : CertTree := (.dual 25 [(1,p 0xb96941320e610728d1883162882),(3,p 0xb96941120e610728d14830e1882),(5,p 0x1084)] [])
theorem t42638_ok : checkTreeNode 12 85 9 [4,0,7,0,1,8,0,6,0,3,2] [] [] t42638 = true := by
  decide +kernel
def t42637 : CertTree := (.dual 10002 [(531,p 0xb9694174c8314398818c3162882),(439,p 0xb969413447314398818c3162882),(151,p 0x5ca4a079a318a18c40a1082),(19,p 0x5c94a079a318a18c40a1082),(15,p 0x5494a079a318a18c40a1082),(19,p 0xa4a479a318a18c40a1082),(351,p 0x14948f18c60a1082),(215,p 0xf18c60a1082),(317,p 0x1ce70a1082),(34,p 0xa1082)] [])
theorem t42637_ok : checkTreeNode 12 85 9 [4,0,7,8,1,0,0,6,0,3,2] [] [] t42637 = true := by
  decide +kernel
def t42636 : CertTree := (.branch false t78451 [(3,t78452),(5,t78453),(6,t78454),(8,t78455)])
theorem t42636_ok : checkTreeNode 12 85 9 [4,8,7,0,1,0,0,6,0,3,2] [] [] t42636 = true := by
  dsimp only [t42636, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t78451_ok,t78452_ok,t78453_ok,t78454_ok,t78455_ok]
  decide +kernel
def t42635 : CertTree := (.dual 48 [(2,p 0x172d282e990628f1883162882),(1,p 0x172d282688e628d1483122082),(2,p 0x172d282288e628d1083122082),(3,p 0xb4a489e318a14840e1882),(1,p 0x1e318c10840a1082)] [])
theorem t42635_ok : checkTreeNode 12 85 9 [4,0,7,0,1,0,0,6,0,3,2] [8] [] t42635 = true := by
  decide +kernel
def t42634 : CertTree := (.conflictDup 0 2 8 10)
theorem t42634_ok : checkTreeNode 12 85 9 [4,7,0,0,1,0,0,6,8,3,2] [] [] t42634 = true := by
  decide +kernel
def t42633 : CertTree := (.branch false t78446 [(2,t78447),(3,t78448),(5,t78449),(8,t78450)])
theorem t42633_ok : checkTreeNode 12 85 9 [4,7,0,0,1,0,8,6,0,3,2] [] [] t42633 = true := by
  dsimp only [t42633, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t78446_ok,t78447_ok,t78448_ok,t78449_ok,t78450_ok]
  decide +kernel
def t42632 : CertTree := (.advance 4 6 t78445)
theorem t42632_ok : checkTreeNode 12 85 9 [4,7,0,0,1,8,0,6,0,3,2] [] [] t42632 = true := by
  dsimp only [t42632, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t78445_ok]
  decide +kernel
def t42631 : CertTree := (.dual 9998 [(980,p 0xb969417448314398834518828c2),(196,p 0xb92940f34631418c6),(393,p 0x25291a318a)] [])
theorem t42631_ok : checkTreeNode 12 85 9 [4,7,0,8,1,0,0,6,0,3,2] [] [] t42631 = true := by
  decide +kernel
def t42630 : CertTree := (.branch false t78440 [(3,t78441),(5,t78442),(6,t78443),(8,t78444)])
theorem t42630_ok : checkTreeNode 12 85 9 [4,7,8,0,1,0,0,6,0,3,2] [] [] t42630 = true := by
  dsimp only [t42630, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t78440_ok,t78441_ok,t78442_ok,t78443_ok,t78444_ok]
  decide +kernel
def t42629 : CertTree := (.dual 48 [(2,p 0x172d282e990628f34518828c2),(1,p 0x172d282688e628d2c418820c2),(2,p 0x172d282288e628d24418820c2),(3,p 0x2d292278c628b1c318818c2),(1,p 0x3c63182108)] [])
theorem t42629_ok : checkTreeNode 12 85 9 [4,7,0,0,1,0,0,6,0,3,2] [8] [] t42629 = true := by
  decide +kernel
def t21383 : CertTree := (.branch false t42666 [(2,t42667),(3,t42668),(4,t42669),(7,t42670),(8,t42671),(9,t42672)])
theorem t21383_ok : checkTreeNode 12 85 8 [2,3,0,0,0,1,6,0,0,0,4] [] [] t21383 = true := by
  dsimp only [t21383, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t42666_ok,t42667_ok,t42668_ok,t42669_ok,t42670_ok,t42671_ok,t42672_ok]
  decide +kernel
def t21382 : CertTree := (.branch false t42659 [(2,t42660),(3,t42661),(6,t42662),(7,t42663),(8,t42664),(9,t42665)])
theorem t21382_ok : checkTreeNode 12 85 8 [2,3,0,0,6,1,0,0,0,0,4] [] [] t21382 = true := by
  dsimp only [t21382, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t42659_ok,t42660_ok,t42661_ok,t42662_ok,t42663_ok,t42664_ok,t42665_ok]
  decide +kernel
def t21381 : CertTree := (.branch false t42653 [(2,t42654),(4,t42655),(6,t42656),(7,t42657),(8,t42658)])
theorem t21381_ok : checkTreeNode 12 85 8 [2,3,0,6,0,1,0,0,0,7,4] [] [] t21381 = true := by
  dsimp only [t21381, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t42653_ok,t42654_ok,t42655_ok,t42656_ok,t42657_ok,t42658_ok]
  decide +kernel
def t21380 : CertTree := (.branch false t42647 [(2,t42648),(4,t42649),(6,t42650),(7,t42651),(9,t42652)])
theorem t21380_ok : checkTreeNode 12 85 8 [2,3,0,6,0,1,0,0,7,0,4] [] [] t21380 = true := by
  dsimp only [t21380, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t42647_ok,t42648_ok,t42649_ok,t42650_ok,t42651_ok,t42652_ok]
  decide +kernel
def t21379 : CertTree := (.dual 10003 [(417,p 0x2eb9694172ce622414834618830c2),(833,p 0x2eb96941120e61e314824418820c2)] [])
theorem t21379_ok : checkTreeNode 12 85 8 [2,3,0,6,0,1,0,7,0,0,4] [] [] t21379 = true := by
  decide +kernel
def t21378 : CertTree := (.dual 10002 [(238,p 0x2ebae5a0e2d062641483c718838c2),(357,p 0x2ebaa4a0e25061e394824418820c2),(357,p 0x2ebaa4a0e25061e314824418820c2),(358,p 0x2eba6420e21061e314824418820c2),(476,p 0x2a4a52),(2143,p 0x5294)] [])
theorem t21378_ok : checkTreeNode 12 85 8 [2,3,0,6,0,1,7,0,0,0,4] [] [] t21378 = true := by
  decide +kernel
def t21377 : CertTree := (.dual 10003 [(179,p 0x2ebaeb92730839441c834618830c2),(714,p 0x2ebae990730839439c834618828c2),(2143,p 0x2e9a239ce)] [])
theorem t21377_ok : checkTreeNode 12 85 8 [2,3,0,6,7,1,0,0,0,0,4] [] [] t21377 = true := by
  decide +kernel
def t21376 : CertTree := (.dual 10002 [(55,p 0x2ebaeb9273111ca40c51862883142),(164,p 0x2ebaeb9273111ca40c51852882942),(54,p 0x2ebae990731118a40c51852882942),(765,p 0xbaeba641cc3c62902946),(55,p 0xbaeaa241cc3c62902946),(492,p 0x5d74511ce61a2948),(328,p 0x174d13c7398294a),(218,p 0x5a9444739c294a)] [])
theorem t21376_ok : checkTreeNode 12 85 8 [2,3,7,6,0,1,0,0,0,0,4] [] [] t21376 = true := by
  decide +kernel
def t21375 : CertTree := (.dual 48 [(2,p 0x5d75d724e622394834518828c2),(1,p 0x5d75d320e61e31482c418820c2),(2,p 0x5d75d120e61e314824418820c2),(3,p 0x5d74511ce61a29481c318818c2),(1,p 0x5a9444739c294a)] [])
theorem t21375_ok : checkTreeNode 12 85 8 [2,3,0,6,0,1,0,0,0,0,4] [7] [] t21375 = true := by
  decide +kernel
def t21367 : CertTree := (.dual 10001 [(234,p 0x5d71cc51e6922082),(351,p 0x54f1cc51a5922082),(351,p 0x4cf1cc51a58e1882),(204,p 0x4cf1cc51a48e1882),(410,p 0x3cf18c51648e1882),(146,p 0x3cf18c51648a1082),(29,p 0x3cf18c51638a1082),(1140,p 0xf18c61238a1082)] [])
theorem t21367_ok : checkTreeNode 12 85 8 [4,0,0,0,1,0,0,6,7,3,2] [] [] t21367 = true := by
  decide +kernel
def t21366 : CertTree := (.dual 10001 [(741,p 0x172d2816939320c51e6962882),(370,p 0x172d2812939120c51a58e1882)] [])
theorem t21366_ok : checkTreeNode 12 85 8 [4,0,0,0,1,0,7,6,0,3,2] [] [] t21366 = true := by
  decide +kernel
def t21365 : CertTree := (.dual 25 [(1,p 0x172d282641cc20e51a6962882),(3,p 0x172d282241cc20e51a58e1882),(5,p 0x1084)] [])
theorem t21365_ok : checkTreeNode 12 85 8 [4,0,0,0,1,7,0,6,0,3,2] [] [] t21365 = true := by
  decide +kernel
def t21364 : CertTree := (.dual 5001 [(20,p 0x172d282e992628831069a3082),(223,p 0x172d282e99062873106962882),(243,p 0x172d282a89062873106962882),(101,p 0x172d281e68c628631038a1082)] [])
theorem t21364_ok : checkTreeNode 12 85 8 [4,0,0,7,1,0,0,6,0,3,2] [] [] t21364 = true := by
  decide +kernel
def t21363 : CertTree := (.branch false t42635 [(1,t42636),(3,t42637),(5,t42638),(6,t42639),(8,t42640)])
theorem t21363_ok : checkTreeNode 12 85 8 [4,0,7,0,1,0,0,6,0,3,2] [] [] t21363 = true := by
  dsimp only [t21363, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t42635_ok,t42636_ok,t42637_ok,t42638_ok,t42639_ok,t42640_ok]
  decide +kernel
def t21362 : CertTree := (.branch false t42629 [(2,t42630),(3,t42631),(5,t42632),(6,t42633),(8,t42634)])
theorem t21362_ok : checkTreeNode 12 85 8 [4,7,0,0,1,0,0,6,0,3,2] [] [] t21362 = true := by
  dsimp only [t21362, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t42629_ok,t42630_ok,t42631_ok,t42632_ok,t42633_ok,t42634_ok]
  decide +kernel
def t21361 : CertTree := (.dual 48 [(2,p 0x2e5a505d320c51e6962882),(1,p 0x2e5a504d11cc51a5922082),(2,p 0x2e5a504511cc51a4922082),(3,p 0x5a5244f18c51638e1882),(1,p 0x1e318c10840a1082)] [])
theorem t21361_ok : checkTreeNode 12 85 8 [4,0,0,0,1,0,0,6,0,3,2] [7] [] t21361 = true := by
  decide +kernel
def t10241 : CertTree := (.advance 5 7 t21383)
theorem t10241_ok : checkTreeNode 12 85 7 [2,3,0,0,0,1,6,0,0,0,4] [] [] t10241 = true := by
  dsimp only [t10241, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t21383_ok]
  decide +kernel
def t10240 : CertTree := (.advance 4 6 t21382)
theorem t10240_ok : checkTreeNode 12 85 7 [2,3,0,0,6,1,0,0,0,0,4] [] [] t10240 = true := by
  dsimp only [t10240, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t21382_ok]
  decide +kernel
def t10239 : CertTree := (.branch false t21375 [(2,t21376),(4,t21377),(6,t21378),(7,t21379),(8,t21380),(9,t21381)])
theorem t10239_ok : checkTreeNode 12 85 7 [2,3,0,6,0,1,0,0,0,0,4] [] [] t10239 = true := by
  dsimp only [t10239, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t21375_ok,t21376_ok,t21377_ok,t21378_ok,t21379_ok,t21380_ok,t21381_ok]
  decide +kernel
def t10238 : CertTree := (.dual 40 [(1,p 0x5d75d320e61e68c41862082902),(4,p 0x5d74d120e61a58841842082102),(8,p 0x5d34cf1ce61a2108),(1,p 0x5d344f1ce61a2108)] [])
theorem t10238_ok : checkTreeNode 12 85 7 [2,3,6,0,0,1,0,0,0,0,4] [] [] t10238 = true := by
  decide +kernel
def t10237 : CertTree := (.dual 48 [(2,p 0xbaebae49cc44f34518828c2),(1,p 0xbaeba641cc3cd2c418820c2),(2,p 0xbaeba241cc3cd24418820c2),(3,p 0xbae8a239cc34b1c318818c2),(1,p 0x16a5111ce7162108)] [])
theorem t10237_ok : checkTreeNode 12 85 7 [2,3,0,0,0,1,0,0,0,0,4] [6] [] t10237 = true := by
  decide +kernel
def t10228 : CertTree := (.dual 10001 [(1429,p 0x1744f1cc51a58e1882),(1428,p 0x133cd18c51638e1082)] [])
theorem t10228_ok : checkTreeNode 12 85 7 [4,0,0,0,1,0,0,0,6,3,2] [] [] t10228 = true := by
  decide +kernel
def t10227 : CertTree := (.branch false t21361 [(1,t21362),(2,t21363),(3,t21364),(5,t21365),(6,t21366),(8,t21367)])
theorem t10227_ok : checkTreeNode 12 85 7 [4,0,0,0,1,0,0,6,0,3,2] [] [] t10227 = true := by
  dsimp only [t10227, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t21361_ok,t21362_ok,t21363_ok,t21364_ok,t21365_ok,t21366_ok,t21367_ok]
  decide +kernel
end Pure12L85
