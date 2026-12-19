import Pure12L85C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000

namespace Pure12L85
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge
open LeapsInBounds.Golomb
def t204450 : CertTree := (.conflictDup 5 7 8 10)
theorem t204450_ok : checkTreeNode 12 85 15 [1,3,8,0,10,6,14,5,13,7,2] [] [] t204450 = true := by
  decide +kernel
def t204449 : CertTree := (.conflictDup 2 4 8 11)
theorem t204449_ok : checkTreeNode 12 85 15 [1,3,8,14,10,6,0,5,13,7,2] [] [] t204449 = true := by
  decide +kernel
def t204448 : CertTree := (.dual 48 [(2,p 0xb92730839478c41852082902),(1,p 0x990730739468a41842082102),(2,p 0x890730739468841842082102),(3,p 0x4473982908),(1,p 0x739c2108)] [])
theorem t204448_ok : checkTreeNode 12 85 15 [1,3,8,0,10,6,0,5,13,7,2] [14] [] t204448 = true := by
  decide +kernel
def t204447 : CertTree := (.conflictDup 5 7 7 9)
theorem t204447_ok : checkTreeNode 12 85 15 [1,3,8,0,10,6,13,5,14,7,2] [] [] t204447 = true := by
  decide +kernel
def t204446 : CertTree := (.conflictDup 3 5 5 8)
theorem t204446_ok : checkTreeNode 12 85 15 [1,3,8,14,10,6,13,5,0,7,2] [] [] t204446 = true := by
  decide +kernel
def t204445 : CertTree := (.dual 48 [(2,p 0x172d2816938949878c41852082902),(1,p 0xb96940949c68a41842082102),(2,p 0x5cb4a068841842082102),(3,p 0xb4a42908),(1,p 0x2108)] [])
theorem t204445_ok : checkTreeNode 12 85 15 [1,3,8,0,10,6,13,5,0,7,2] [14] [] t204445 = true := by
  decide +kernel
def t204444 : CertTree := (.conflictDup 3 5 8 11)
theorem t204444_ok : checkTreeNode 12 85 15 [1,3,8,13,10,6,0,5,14,7,2] [] [] t204444 = true := by
  decide +kernel
def t204443 : CertTree := (.conflictDup 0 4 5 8)
theorem t204443_ok : checkTreeNode 12 85 15 [1,3,8,13,10,6,14,5,0,7,2] [] [] t204443 = true := by
  decide +kernel
def t204442 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c8),(1,p 0x2e5a504c839839ca),(2,p 0x2e5a5044839839ca),(3,p 0x2d292239cc),(1,p 0x39ce)] [])
theorem t204442_ok : checkTreeNode 12 85 15 [1,3,8,13,10,6,0,5,0,7,2] [14] [] t204442 = true := by
  decide +kernel
def t204441 : CertTree := (.conflictDup 3 5 8 11)
theorem t204441_ok : checkTreeNode 12 85 15 [1,3,8,10,13,6,0,5,14,7,2] [] [] t204441 = true := by
  decide +kernel
def t204440 : CertTree := (.conflictDup 4 6 6 8)
theorem t204440_ok : checkTreeNode 12 85 15 [1,3,8,10,13,6,14,5,0,7,2] [] [] t204440 = true := by
  decide +kernel
def t204439 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c8),(1,p 0x2e5a504c839839ca),(2,p 0x2e5a5044839839ca),(3,p 0x2d292239cc),(1,p 0x39ce)] [])
theorem t204439_ok : checkTreeNode 12 85 15 [1,3,8,10,13,6,0,5,0,7,2] [14] [] t204439 = true := by
  decide +kernel
def t204438 : CertTree := (.conflictDup 4 7 8 10)
theorem t204438_ok : checkTreeNode 12 85 15 [1,3,0,11,9,6,7,5,14,8,2] [] [] t204438 = true := by
  decide +kernel
def t204437 : CertTree := (.conflictDup 0 3 5 8)
theorem t204437_ok : checkTreeNode 12 85 15 [1,3,14,11,9,6,7,5,0,8,2] [] [] t204437 = true := by
  decide +kernel
def t204436 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t204436_ok : checkTreeNode 12 85 15 [1,3,0,11,9,6,7,5,0,8,2] [14] [] t204436 = true := by
  decide +kernel
def t204435 : CertTree := (.conflictDup 4 7 8 11)
theorem t204435_ok : checkTreeNode 12 85 15 [1,3,0,9,11,6,7,5,14,8,2] [] [] t204435 = true := by
  decide +kernel
def t204434 : CertTree := (.conflictDup 0 3 5 8)
theorem t204434_ok : checkTreeNode 12 85 15 [1,3,14,9,11,6,7,5,0,8,2] [] [] t204434 = true := by
  decide +kernel
def t204433 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t204433_ok : checkTreeNode 12 85 15 [1,3,0,9,11,6,7,5,0,8,2] [14] [] t204433 = true := by
  decide +kernel
def t193350 : CertTree := (.conflictDup 4 6 8 11)
theorem t193350_ok : checkTreeNode 12 85 14 [1,3,12,7,10,11,9,5,13,6,2] [] [] t193350 = true := by
  decide +kernel
def t193349 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c),(1,p 0x5cb4a04a4e),(2,p 0x2e5a50),(3,p 0x5a52)] [])
theorem t193349_ok : checkTreeNode 12 85 14 [1,3,12,7,10,11,9,5,0,6,2] [13] [] t193349 = true := by
  decide +kernel
def t193274 : CertTree := (.branch false t204448 [(3,t204449),(6,t204450)])
theorem t193274_ok : checkTreeNode 12 85 14 [1,3,8,0,10,6,0,5,13,7,2] [] [] t193274 = true := by
  dsimp only [t193274, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t204448_ok,t204449_ok,t204450_ok]
  decide +kernel
def t193273 : CertTree := (.branch false t204445 [(3,t204446),(8,t204447)])
theorem t193273_ok : checkTreeNode 12 85 14 [1,3,8,0,10,6,13,5,0,7,2] [] [] t193273 = true := by
  dsimp only [t193273, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t204445_ok,t204446_ok,t204447_ok]
  decide +kernel
def t193272 : CertTree := (.branch false t204442 [(6,t204443),(8,t204444)])
theorem t193272_ok : checkTreeNode 12 85 14 [1,3,8,13,10,6,0,5,0,7,2] [] [] t193272 = true := by
  dsimp only [t193272, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t204442_ok,t204443_ok,t204444_ok]
  decide +kernel
def t193271 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839478c41852082902),(1,p 0x5cb4a0990730739468a41842082102),(2,p 0x5cb4a0890730739468841842082102),(3,p 0x5a524473982908),(1,p 0x739c2108)] [])
theorem t193271_ok : checkTreeNode 12 85 14 [1,3,8,0,10,6,0,5,0,7,2] [13] [] t193271 = true := by
  decide +kernel
def t193270 : CertTree := (.conflictDup 0 4 8 11)
theorem t193270_ok : checkTreeNode 12 85 14 [1,3,8,10,0,6,0,5,13,7,2] [] [] t193270 = true := by
  decide +kernel
def t193269 : CertTree := (.conflictDup 2 4 6 8)
theorem t193269_ok : checkTreeNode 12 85 14 [1,3,8,10,0,6,13,5,0,7,2] [] [] t193269 = true := by
  decide +kernel
def t193268 : CertTree := (.branch false t204439 [(6,t204440),(8,t204441)])
theorem t193268_ok : checkTreeNode 12 85 14 [1,3,8,10,13,6,0,5,0,7,2] [] [] t193268 = true := by
  dsimp only [t193268, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t204439_ok,t204440_ok,t204441_ok]
  decide +kernel
def t193267 : CertTree := (.dual 48 [(2,p 0x5cb4a0b9273111ca40c51852882942),(1,p 0x172d282641cc3c62902946),(2,p 0xb96941120e61e3148),(3,p 0x1694911ce61a2948),(1,p 0x739c294a)] [])
theorem t193267_ok : checkTreeNode 12 85 14 [1,3,8,10,0,6,0,5,0,7,2] [13] [] t193267 = true := by
  decide +kernel
def t193266 : CertTree := (.branch false t204436 [(2,t204437),(8,t204438)])
theorem t193266_ok : checkTreeNode 12 85 14 [1,3,0,11,9,6,7,5,0,8,2] [] [] t193266 = true := by
  dsimp only [t193266, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t204436_ok,t204437_ok,t204438_ok]
  decide +kernel
def t193265 : CertTree := (.branch false t204433 [(2,t204434),(8,t204435)])
theorem t193265_ok : checkTreeNode 12 85 14 [1,3,0,9,11,6,7,5,0,8,2] [] [] t193265 = true := by
  dsimp only [t193265, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t204433_ok,t204434_ok,t204435_ok]
  decide +kernel
def t170360 : CertTree := (.conflictDup 4 6 7 11)
theorem t170360_ok : checkTreeNode 12 85 13 [1,3,0,7,12,10,11,5,9,6,2] [] [] t170360 = true := by
  decide +kernel
def t170359 : CertTree := (.conflictDup 1 3 8 10)
theorem t170359_ok : checkTreeNode 12 85 13 [1,3,12,7,0,10,11,5,9,6,2] [] [] t170359 = true := by
  decide +kernel
def t170358 : CertTree := (.dual 48 [(2,p 0x22394834518828c2),(1,p 0x1e31482c418820c2),(2,p 0x1e314824418820c2),(3,p 0x1a29481c318818c2),(1,p 0x294a)] [])
theorem t170358_ok : checkTreeNode 12 85 13 [1,3,0,7,0,10,11,5,9,6,2] [12] [] t170358 = true := by
  decide +kernel
def t170357 : CertTree := (.conflictDup 6 8 8 11)
theorem t170357_ok : checkTreeNode 12 85 13 [1,3,0,7,11,10,12,5,9,6,2] [] [] t170357 = true := by
  decide +kernel
def t170356 : CertTree := (.conflictDup 1 3 8 10)
theorem t170356_ok : checkTreeNode 12 85 13 [1,3,12,7,11,10,0,5,9,6,2] [] [] t170356 = true := by
  decide +kernel
def t170355 : CertTree := (.dual 48 [(2,p 0xb92730839439c834518828c2),(1,p 0x4c839839ca2c418820c2),(2,p 0x44839839ca24418820c2),(3,p 0x2239cc1c318818c2),(1,p 0x39ce)] [])
theorem t170355_ok : checkTreeNode 12 85 13 [1,3,0,7,11,10,0,5,9,6,2] [12] [] t170355 = true := by
  decide +kernel
def t170354 : CertTree := (.conflictDup 4 6 7 11)
theorem t170354_ok : checkTreeNode 12 85 13 [1,3,0,7,12,11,9,5,10,6,2] [] [] t170354 = true := by
  decide +kernel
def t170353 : CertTree := (.conflictDup 0 3 8 10)
theorem t170353_ok : checkTreeNode 12 85 13 [1,3,12,7,0,11,9,5,10,6,2] [] [] t170353 = true := by
  decide +kernel
def t170352 : CertTree := (.dual 48 [(2,p 0x22394834518828c2),(1,p 0x1e31482c418820c2),(2,p 0x1e314824418820c2),(3,p 0x1a29481c318818c2),(1,p 0x294a)] [])
theorem t170352_ok : checkTreeNode 12 85 13 [1,3,0,7,0,11,9,5,10,6,2] [12] [] t170352 = true := by
  decide +kernel
def t170351 : CertTree := (.conflictDup 3 5 8 10)
theorem t170351_ok : checkTreeNode 12 85 13 [1,3,0,7,11,10,9,5,12,6,2] [] [] t170351 = true := by
  decide +kernel
def t170350 : CertTree := (.conflictDup 2 4 5 7)
theorem t170350_ok : checkTreeNode 12 85 13 [1,3,12,7,11,10,9,5,0,6,2] [] [] t170350 = true := by
  decide +kernel
def t170349 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t170349_ok : checkTreeNode 12 85 13 [1,3,0,7,11,10,9,5,0,6,2] [12] [] t170349 = true := by
  decide +kernel
def t170348 : CertTree := (.conflictDup 5 7 8 11)
theorem t170348_ok : checkTreeNode 12 85 13 [1,3,0,7,10,11,9,5,12,6,2] [] [] t170348 = true := by
  decide +kernel
def t170347 : CertTree := (.branch false t193349 [(8,t193350)])
theorem t170347_ok : checkTreeNode 12 85 13 [1,3,12,7,10,11,9,5,0,6,2] [] [] t170347 = true := by
  dsimp only [t170347, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t193349_ok,t193350_ok]
  decide +kernel
def t170346 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t170346_ok : checkTreeNode 12 85 13 [1,3,0,7,10,11,9,5,0,6,2] [12] [] t170346 = true := by
  decide +kernel
def t170345 : CertTree := (.conflictDup 4 6 8 11)
theorem t170345_ok : checkTreeNode 12 85 13 [1,3,0,7,11,9,10,5,12,6,2] [] [] t170345 = true := by
  decide +kernel
def t170344 : CertTree := (.conflictDup 1 3 6 8)
theorem t170344_ok : checkTreeNode 12 85 13 [1,3,12,7,11,9,10,5,0,6,2] [] [] t170344 = true := by
  decide +kernel
def t170343 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t170343_ok : checkTreeNode 12 85 13 [1,3,0,7,11,9,10,5,0,6,2] [12] [] t170343 = true := by
  decide +kernel
def t170342 : CertTree := (.conflictDup 5 7 8 11)
theorem t170342_ok : checkTreeNode 12 85 13 [1,3,0,7,10,9,11,5,12,6,2] [] [] t170342 = true := by
  decide +kernel
def t170341 : CertTree := (.conflictDup 0 3 6 8)
theorem t170341_ok : checkTreeNode 12 85 13 [1,3,12,7,10,9,11,5,0,6,2] [] [] t170341 = true := by
  decide +kernel
def t170340 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t170340_ok : checkTreeNode 12 85 13 [1,3,0,7,10,9,11,5,0,6,2] [12] [] t170340 = true := by
  decide +kernel
def t170339 : CertTree := (.conflictDup 2 4 8 10)
theorem t170339_ok : checkTreeNode 12 85 13 [1,3,11,7,10,9,0,5,12,6,2] [] [] t170339 = true := by
  decide +kernel
def t170338 : CertTree := (.conflictDup 3 5 6 8)
theorem t170338_ok : checkTreeNode 12 85 13 [1,3,11,7,10,9,12,5,0,6,2] [] [] t170338 = true := by
  decide +kernel
def t170337 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c8),(1,p 0x2e5a504c839839ca),(2,p 0x2e5a5044839839ca),(3,p 0x2d292239cc),(1,p 0x39ce)] [])
theorem t170337_ok : checkTreeNode 12 85 13 [1,3,11,7,10,9,0,5,0,6,2] [12] [] t170337 = true := by
  decide +kernel
def t170336 : CertTree := (.conflictDup 4 6 8 11)
theorem t170336_ok : checkTreeNode 12 85 13 [1,3,0,7,9,11,10,5,12,6,2] [] [] t170336 = true := by
  decide +kernel
def t170335 : CertTree := (.conflictDup 1 3 6 8)
theorem t170335_ok : checkTreeNode 12 85 13 [1,3,12,7,9,11,10,5,0,6,2] [] [] t170335 = true := by
  decide +kernel
def t170334 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t170334_ok : checkTreeNode 12 85 13 [1,3,0,7,9,11,10,5,0,6,2] [12] [] t170334 = true := by
  decide +kernel
def t170333 : CertTree := (.conflictDup 2 4 8 10)
theorem t170333_ok : checkTreeNode 12 85 13 [1,3,11,7,9,10,0,5,12,6,2] [] [] t170333 = true := by
  decide +kernel
def t170332 : CertTree := (.conflictDup 2 5 5 8)
theorem t170332_ok : checkTreeNode 12 85 13 [1,3,11,7,9,10,12,5,0,6,2] [] [] t170332 = true := by
  decide +kernel
def t170331 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c8),(1,p 0x2e5a504c839839ca),(2,p 0x2e5a5044839839ca),(3,p 0x2d292239cc),(1,p 0x39ce)] [])
theorem t170331_ok : checkTreeNode 12 85 13 [1,3,11,7,9,10,0,5,0,6,2] [12] [] t170331 = true := by
  decide +kernel
def t170266 : CertTree := (.conflictDup 6 8 8 11)
theorem t170266_ok : checkTreeNode 12 85 13 [1,3,0,11,10,6,12,5,8,7,2] [] [] t170266 = true := by
  decide +kernel
def t170265 : CertTree := (.conflictDup 1 3 8 10)
theorem t170265_ok : checkTreeNode 12 85 13 [1,3,12,11,10,6,0,5,8,7,2] [] [] t170265 = true := by
  decide +kernel
def t170264 : CertTree := (.dual 48 [(2,p 0xb92730839439c834518828c2),(1,p 0x4c839839ca2c418820c2),(2,p 0x44839839ca24418820c2),(3,p 0x2239cc1c318818c2),(1,p 0x39ce)] [])
theorem t170264_ok : checkTreeNode 12 85 13 [1,3,0,11,10,6,0,5,8,7,2] [12] [] t170264 = true := by
  decide +kernel
def t170263 : CertTree := (.conflictDup 3 5 8 11)
theorem t170263_ok : checkTreeNode 12 85 13 [1,3,0,11,10,6,8,5,12,7,2] [] [] t170263 = true := by
  decide +kernel
def t170262 : CertTree := (.conflictDup 0 3 4 6)
theorem t170262_ok : checkTreeNode 12 85 13 [1,3,12,11,10,6,8,5,0,7,2] [] [] t170262 = true := by
  decide +kernel
def t170261 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t170261_ok : checkTreeNode 12 85 13 [1,3,0,11,10,6,8,5,0,7,2] [12] [] t170261 = true := by
  decide +kernel
def t170260 : CertTree := (.conflictDup 3 5 8 11)
theorem t170260_ok : checkTreeNode 12 85 13 [1,3,0,10,11,6,8,5,12,7,2] [] [] t170260 = true := by
  decide +kernel
def t170259 : CertTree := (.conflictDup 1 4 4 7)
theorem t170259_ok : checkTreeNode 12 85 13 [1,3,12,10,11,6,8,5,0,7,2] [] [] t170259 = true := by
  decide +kernel
def t170258 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t170258_ok : checkTreeNode 12 85 13 [1,3,0,10,11,6,8,5,0,7,2] [12] [] t170258 = true := by
  decide +kernel
def t170257 : CertTree := (.conflictDup 5 8 8 11)
theorem t170257_ok : checkTreeNode 12 85 13 [1,3,0,11,8,6,10,5,12,7,2] [] [] t170257 = true := by
  decide +kernel
def t170256 : CertTree := (.conflictDup 1 3 6 8)
theorem t170256_ok : checkTreeNode 12 85 13 [1,3,12,11,8,6,10,5,0,7,2] [] [] t170256 = true := by
  decide +kernel
def t170255 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t170255_ok : checkTreeNode 12 85 13 [1,3,0,11,8,6,10,5,0,7,2] [12] [] t170255 = true := by
  decide +kernel
def t170254 : CertTree := (.conflictDup 3 6 7 10)
theorem t170254_ok : checkTreeNode 12 85 13 [1,3,0,10,8,6,11,5,12,7,2] [] [] t170254 = true := by
  decide +kernel
def t170253 : CertTree := (.conflictDup 0 3 6 8)
theorem t170253_ok : checkTreeNode 12 85 13 [1,3,12,10,8,6,11,5,0,7,2] [] [] t170253 = true := by
  decide +kernel
def t170252 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t170252_ok : checkTreeNode 12 85 13 [1,3,0,10,8,6,11,5,0,7,2] [12] [] t170252 = true := by
  decide +kernel
def t170251 : CertTree := (.conflictDup 5 8 8 11)
theorem t170251_ok : checkTreeNode 12 85 13 [1,3,0,8,11,6,10,5,12,7,2] [] [] t170251 = true := by
  decide +kernel
def t170250 : CertTree := (.conflictDup 1 3 6 8)
theorem t170250_ok : checkTreeNode 12 85 13 [1,3,12,8,11,6,10,5,0,7,2] [] [] t170250 = true := by
  decide +kernel
def t170249 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t170249_ok : checkTreeNode 12 85 13 [1,3,0,8,11,6,10,5,0,7,2] [12] [] t170249 = true := by
  decide +kernel
def t170248 : CertTree := (.conflictDup 2 4 8 10)
theorem t170248_ok : checkTreeNode 12 85 13 [1,3,11,8,10,6,0,5,12,7,2] [] [] t170248 = true := by
  decide +kernel
def t170247 : CertTree := (.conflictDup 0 4 5 8)
theorem t170247_ok : checkTreeNode 12 85 13 [1,3,11,8,10,6,12,5,0,7,2] [] [] t170247 = true := by
  decide +kernel
def t170246 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c8),(1,p 0x2e5a504c839839ca),(2,p 0x2e5a5044839839ca),(3,p 0x2d292239cc),(1,p 0x39ce)] [])
theorem t170246_ok : checkTreeNode 12 85 13 [1,3,11,8,10,6,0,5,0,7,2] [12] [] t170246 = true := by
  decide +kernel
def t170245 : CertTree := (.conflictDup 1 4 8 11)
theorem t170245_ok : checkTreeNode 12 85 13 [1,3,10,8,11,6,0,5,12,7,2] [] [] t170245 = true := by
  decide +kernel
def t170244 : CertTree := (.conflictDup 4 6 6 8)
theorem t170244_ok : checkTreeNode 12 85 13 [1,3,10,8,11,6,12,5,0,7,2] [] [] t170244 = true := by
  decide +kernel
def t170243 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c8),(1,p 0x2e5a504c839839ca),(2,p 0x2e5a5044839839ca),(3,p 0x2d292239cc),(1,p 0x39ce)] [])
theorem t170243_ok : checkTreeNode 12 85 13 [1,3,10,8,11,6,0,5,0,7,2] [12] [] t170243 = true := by
  decide +kernel
def t170242 : CertTree := (.branch false t193271 [(3,t193272),(6,t193273),(8,t193274)])
theorem t170242_ok : checkTreeNode 12 85 13 [1,3,8,0,10,6,0,5,0,7,2] [] [] t170242 = true := by
  dsimp only [t170242, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t193271_ok,t193272_ok,t193273_ok,t193274_ok]
  decide +kernel
def t170241 : CertTree := (.branch false t193267 [(4,t193268),(6,t193269),(8,t193270)])
theorem t170241_ok : checkTreeNode 12 85 13 [1,3,8,10,0,6,0,5,0,7,2] [] [] t170241 = true := by
  dsimp only [t170241, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t193267_ok,t193268_ok,t193269_ok,t193270_ok]
  decide +kernel
def t170240 : CertTree := (.advance 5 7 t193266)
theorem t170240_ok : checkTreeNode 12 85 13 [1,3,0,11,9,6,7,5,0,8,2] [] [] t170240 = true := by
  dsimp only [t170240, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t193266_ok]
  decide +kernel
def t170239 : CertTree := (.advance 5 7 t193265)
theorem t170239_ok : checkTreeNode 12 85 13 [1,3,0,9,11,6,7,5,0,8,2] [] [] t170239 = true := by
  dsimp only [t170239, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t193265_ok]
  decide +kernel
def t135260 : CertTree := (.branch false t170358 [(2,t170359),(4,t170360)])
theorem t135260_ok : checkTreeNode 12 85 12 [1,3,0,7,0,10,11,5,9,6,2] [] [] t135260 = true := by
  dsimp only [t135260, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t170358_ok,t170359_ok,t170360_ok]
  decide +kernel
def t135259 : CertTree := (.branch false t170355 [(2,t170356),(6,t170357)])
theorem t135259_ok : checkTreeNode 12 85 12 [1,3,0,7,11,10,0,5,9,6,2] [] [] t135259 = true := by
  dsimp only [t135259, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t170355_ok,t170356_ok,t170357_ok]
  decide +kernel
def t135258 : CertTree := (.conflictDup 0 3 8 10)
theorem t135258_ok : checkTreeNode 12 85 12 [1,3,11,7,0,10,0,5,9,6,2] [] [] t135258 = true := by
  decide +kernel
def t135257 : CertTree := (.dual 48 [(2,p 0x1724e622394834518828c2),(1,p 0x1320e61e31482c418820c2),(2,p 0x1120e61e314824418820c2),(3,p 0x111ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t135257_ok : checkTreeNode 12 85 12 [1,3,0,7,0,10,0,5,9,6,2] [11] [] t135257 = true := by
  decide +kernel
def t135256 : CertTree := (.branch false t170352 [(2,t170353),(4,t170354)])
theorem t135256_ok : checkTreeNode 12 85 12 [1,3,0,7,0,11,9,5,10,6,2] [] [] t135256 = true := by
  dsimp only [t135256, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t170352_ok,t170353_ok,t170354_ok]
  decide +kernel
def t135255 : CertTree := (.conflictDup 3 5 8 11)
theorem t135255_ok : checkTreeNode 12 85 12 [1,3,0,7,11,0,9,5,10,6,2] [] [] t135255 = true := by
  decide +kernel
def t135254 : CertTree := (.conflictDup 2 4 8 11)
theorem t135254_ok : checkTreeNode 12 85 12 [1,3,11,7,0,0,9,5,10,6,2] [] [] t135254 = true := by
  decide +kernel
def t135253 : CertTree := (.dual 48 [(2,p 0x9a2394834518828c2),(1,p 0x89e31482c418820c2),(2,p 0x89e314824418820c2),(3,p 0x79a29481c318818c2),(1,p 0x1a294a)] [])
theorem t135253_ok : checkTreeNode 12 85 12 [1,3,0,7,0,0,9,5,10,6,2] [11] [] t135253 = true := by
  decide +kernel
def t135252 : CertTree := (.conflictDup 5 7 8 11)
theorem t135252_ok : checkTreeNode 12 85 12 [1,3,0,7,0,10,9,5,11,6,2] [] [] t135252 = true := by
  decide +kernel
def t135251 : CertTree := (.branch false t170349 [(2,t170350),(8,t170351)])
theorem t135251_ok : checkTreeNode 12 85 12 [1,3,0,7,11,10,9,5,0,6,2] [] [] t135251 = true := by
  dsimp only [t135251, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t170349_ok,t170350_ok,t170351_ok]
  decide +kernel
def t135250 : CertTree := (.conflictDup 1 3 6 8)
theorem t135250_ok : checkTreeNode 12 85 12 [1,3,11,7,0,10,9,5,0,6,2] [] [] t135250 = true := by
  decide +kernel
def t135249 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e252622394834518828c2),(1,p 0x2e5a5025271e31482c418820c2),(2,p 0x172d281e314824418820c2),(3,p 0x2d291a29481c318818c2),(1,p 0x294a)] [])
theorem t135249_ok : checkTreeNode 12 85 12 [1,3,0,7,0,10,9,5,0,6,2] [11] [] t135249 = true := by
  decide +kernel
def t135248 : CertTree := (.conflictDup 3 5 8 10)
theorem t135248_ok : checkTreeNode 12 85 12 [1,3,0,7,10,0,9,5,11,6,2] [] [] t135248 = true := by
  decide +kernel
def t135247 : CertTree := (.branch false t170346 [(2,t170347),(8,t170348)])
theorem t135247_ok : checkTreeNode 12 85 12 [1,3,0,7,10,11,9,5,0,6,2] [] [] t135247 = true := by
  dsimp only [t135247, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t170346_ok,t170347_ok,t170348_ok]
  decide +kernel
def t135246 : CertTree := (.conflictDup 1 3 6 8)
theorem t135246_ok : checkTreeNode 12 85 12 [1,3,11,7,10,0,9,5,0,6,2] [] [] t135246 = true := by
  decide +kernel
def t135245 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e4c8314398834518828c2),(1,p 0x5cb4a04a4e44731431882c418820c2),(2,p 0x2e5a50447314318824418820c2),(3,p 0x2d291e318a1c318818c2),(1,p 0x318c)] [])
theorem t135245_ok : checkTreeNode 12 85 12 [1,3,0,7,10,0,9,5,0,6,2] [11] [] t135245 = true := by
  decide +kernel
def t135244 : CertTree := (.conflictDup 6 8 8 10)
theorem t135244_ok : checkTreeNode 12 85 12 [1,3,0,7,0,9,11,5,10,6,2] [] [] t135244 = true := by
  decide +kernel
def t135243 : CertTree := (.conflictDup 3 5 8 11)
theorem t135243_ok : checkTreeNode 12 85 12 [1,3,0,7,11,9,0,5,10,6,2] [] [] t135243 = true := by
  decide +kernel
def t135242 : CertTree := (.conflictDup 2 4 8 11)
theorem t135242_ok : checkTreeNode 12 85 12 [1,3,11,7,0,9,0,5,10,6,2] [] [] t135242 = true := by
  decide +kernel
def t135241 : CertTree := (.dual 48 [(2,p 0x1724e622394834518828c2),(1,p 0x1320e61e31482c418820c2),(2,p 0x1120e61e314824418820c2),(3,p 0x111ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t135241_ok : checkTreeNode 12 85 12 [1,3,0,7,0,9,0,5,10,6,2] [11] [] t135241 = true := by
  decide +kernel
def t135240 : CertTree := (.conflictDup 5 7 8 11)
theorem t135240_ok : checkTreeNode 12 85 12 [1,3,0,7,0,9,10,5,11,6,2] [] [] t135240 = true := by
  decide +kernel
def t135239 : CertTree := (.branch false t170343 [(2,t170344),(8,t170345)])
theorem t135239_ok : checkTreeNode 12 85 12 [1,3,0,7,11,9,10,5,0,6,2] [] [] t135239 = true := by
  dsimp only [t135239, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t170343_ok,t170344_ok,t170345_ok]
  decide +kernel
def t135238 : CertTree := (.conflictDup 0 3 6 8)
theorem t135238_ok : checkTreeNode 12 85 12 [1,3,11,7,0,9,10,5,0,6,2] [] [] t135238 = true := by
  decide +kernel
def t135237 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e252622394834518828c2),(1,p 0x2e5a5025271e31482c418820c2),(2,p 0x172d281e314824418820c2),(3,p 0x2d291a29481c318818c2),(1,p 0x294a)] [])
theorem t135237_ok : checkTreeNode 12 85 12 [1,3,0,7,0,9,10,5,0,6,2] [11] [] t135237 = true := by
  decide +kernel
def t135236 : CertTree := (.conflictDup 4 6 8 11)
theorem t135236_ok : checkTreeNode 12 85 12 [1,3,0,7,10,9,0,5,11,6,2] [] [] t135236 = true := by
  decide +kernel
def t135235 : CertTree := (.branch false t170340 [(2,t170341),(8,t170342)])
theorem t135235_ok : checkTreeNode 12 85 12 [1,3,0,7,10,9,11,5,0,6,2] [] [] t135235 = true := by
  dsimp only [t135235, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t170340_ok,t170341_ok,t170342_ok]
  decide +kernel
def t135234 : CertTree := (.branch false t170337 [(6,t170338),(8,t170339)])
theorem t135234_ok : checkTreeNode 12 85 12 [1,3,11,7,10,9,0,5,0,6,2] [] [] t135234 = true := by
  dsimp only [t135234, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t170337_ok,t170338_ok,t170339_ok]
  decide +kernel
def t135233 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c834518828c2),(1,p 0x2e5a504c839839ca2c418820c2),(2,p 0x2e5a5044839839ca24418820c2),(3,p 0x2d292239cc1c318818c2),(1,p 0x39ce)] [])
theorem t135233_ok : checkTreeNode 12 85 12 [1,3,0,7,10,9,0,5,0,6,2] [11] [] t135233 = true := by
  decide +kernel
def t135232 : CertTree := (.conflictDup 2 4 8 10)
theorem t135232_ok : checkTreeNode 12 85 12 [1,3,10,7,0,9,0,5,11,6,2] [] [] t135232 = true := by
  decide +kernel
def t135231 : CertTree := (.conflictDup 1 4 5 7)
theorem t135231_ok : checkTreeNode 12 85 12 [1,3,10,7,0,9,11,5,0,6,2] [] [] t135231 = true := by
  decide +kernel
def t135230 : CertTree := (.conflictDup 1 4 4 6)
theorem t135230_ok : checkTreeNode 12 85 12 [1,3,10,7,11,9,0,5,0,6,2] [] [] t135230 = true := by
  decide +kernel
def t135229 : CertTree := (.dual 48 [(2,p 0x5cb4a0b9273111ca40c51852882942),(1,p 0x172d282641cc3c62902946),(2,p 0xb96941120e61e3148),(3,p 0x1694911ce61a2948),(1,p 0x739c294a)] [])
theorem t135229_ok : checkTreeNode 12 85 12 [1,3,10,7,0,9,0,5,0,6,2] [11] [] t135229 = true := by
  decide +kernel
def t135228 : CertTree := (.conflictDup 3 5 7 9)
theorem t135228_ok : checkTreeNode 12 85 12 [1,3,0,7,9,0,10,5,11,6,2] [] [] t135228 = true := by
  decide +kernel
def t135227 : CertTree := (.branch false t170334 [(2,t170335),(8,t170336)])
theorem t135227_ok : checkTreeNode 12 85 12 [1,3,0,7,9,11,10,5,0,6,2] [] [] t135227 = true := by
  dsimp only [t135227, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t170334_ok,t170335_ok,t170336_ok]
  decide +kernel
def t135226 : CertTree := (.conflictDup 0 3 6 8)
theorem t135226_ok : checkTreeNode 12 85 12 [1,3,11,7,9,0,10,5,0,6,2] [] [] t135226 = true := by
  decide +kernel
def t135225 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e4c8314398834518828c2),(1,p 0x5cb4a04a4e44731431882c418820c2),(2,p 0x2e5a50447314318824418820c2),(3,p 0x2d291e318a1c318818c2),(1,p 0x318c)] [])
theorem t135225_ok : checkTreeNode 12 85 12 [1,3,0,7,9,0,10,5,0,6,2] [11] [] t135225 = true := by
  decide +kernel
def t135224 : CertTree := (.conflictDup 4 6 8 11)
theorem t135224_ok : checkTreeNode 12 85 12 [1,3,0,7,9,10,0,5,11,6,2] [] [] t135224 = true := by
  decide +kernel
def t135223 : CertTree := (.conflictDup 3 5 6 8)
theorem t135223_ok : checkTreeNode 12 85 12 [1,3,0,7,9,10,11,5,0,6,2] [] [] t135223 = true := by
  decide +kernel
def t135222 : CertTree := (.branch false t170331 [(6,t170332),(8,t170333)])
theorem t135222_ok : checkTreeNode 12 85 12 [1,3,11,7,9,10,0,5,0,6,2] [] [] t135222 = true := by
  dsimp only [t135222, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t170331_ok,t170332_ok,t170333_ok]
  decide +kernel
def t135221 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c834518828c2),(1,p 0x2e5a504c839839ca2c418820c2),(2,p 0x2e5a5044839839ca24418820c2),(3,p 0x2d292239cc1c318818c2),(1,p 0x39ce)] [])
theorem t135221_ok : checkTreeNode 12 85 12 [1,3,0,7,9,10,0,5,0,6,2] [11] [] t135221 = true := by
  decide +kernel
def t135220 : CertTree := (.conflictDup 2 4 8 10)
theorem t135220_ok : checkTreeNode 12 85 12 [1,3,10,7,9,0,0,5,11,6,2] [] [] t135220 = true := by
  decide +kernel
def t135219 : CertTree := (.conflictDup 3 5 6 8)
theorem t135219_ok : checkTreeNode 12 85 12 [1,3,10,7,9,0,11,5,0,6,2] [] [] t135219 = true := by
  decide +kernel
def t135218 : CertTree := (.conflictDup 1 4 4 6)
theorem t135218_ok : checkTreeNode 12 85 12 [1,3,10,7,9,11,0,5,0,6,2] [] [] t135218 = true := by
  decide +kernel
def t135217 : CertTree := (.dual 48 [(2,p 0x172d282e99062873103186),(1,p 0xb9694134473143188),(2,p 0xb9694114473143188),(3,p 0xb4a489e318a),(1,p 0x1e318c)] [])
theorem t135217_ok : checkTreeNode 12 85 12 [1,3,10,7,9,0,0,5,0,6,2] [11] [] t135217 = true := by
  decide +kernel
def t135216 : CertTree := (.conflictDup 1 4 8 11)
theorem t135216_ok : checkTreeNode 12 85 12 [1,3,9,7,0,10,0,5,11,6,2] [] [] t135216 = true := by
  decide +kernel
def t135215 : CertTree := (.conflictDup 2 4 6 8)
theorem t135215_ok : checkTreeNode 12 85 12 [1,3,9,7,0,10,11,5,0,6,2] [] [] t135215 = true := by
  decide +kernel
def t135214 : CertTree := (.dual 10002 [(1667,p 0x172d282241cc),(3333,p 0x39ce)] [])
theorem t135214_ok : checkTreeNode 12 85 12 [1,3,9,7,11,10,0,5,0,6,2] [] [] t135214 = true := by
  decide +kernel
def t135213 : CertTree := (.dual 48 [(2,p 0x5cb4a0b9273111ca40c51852882942),(1,p 0x172d282641cc3c62902946),(2,p 0xb96941120e61e3148),(3,p 0x1694911ce61a2948),(1,p 0x739c294a)] [])
theorem t135213_ok : checkTreeNode 12 85 12 [1,3,9,7,0,10,0,5,0,6,2] [11] [] t135213 = true := by
  decide +kernel
def t135190 : CertTree := (.conflictDup 5 7 8 11)
theorem t135190_ok : checkTreeNode 12 85 12 [1,3,0,0,10,6,11,5,8,7,2] [] [] t135190 = true := by
  decide +kernel
def t135189 : CertTree := (.branch false t170264 [(2,t170265),(6,t170266)])
theorem t135189_ok : checkTreeNode 12 85 12 [1,3,0,11,10,6,0,5,8,7,2] [] [] t135189 = true := by
  dsimp only [t135189, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t170264_ok,t170265_ok,t170266_ok]
  decide +kernel
def t135188 : CertTree := (.conflictDup 0 3 8 10)
theorem t135188_ok : checkTreeNode 12 85 12 [1,3,11,0,10,6,0,5,8,7,2] [] [] t135188 = true := by
  decide +kernel
def t135187 : CertTree := (.dual 48 [(2,p 0x1724e610728f34518828c2),(1,p 0x1320e60e728d2c418820c2),(2,p 0x1120e60e728d24418820c2),(3,p 0x88e730b1c318818c2),(1,p 0x739c2108)] [])
theorem t135187_ok : checkTreeNode 12 85 12 [1,3,0,0,10,6,0,5,8,7,2] [11] [] t135187 = true := by
  decide +kernel
def t135186 : CertTree := (.conflictDup 5 7 8 11)
theorem t135186_ok : checkTreeNode 12 85 12 [1,3,0,10,0,6,11,5,8,7,2] [] [] t135186 = true := by
  decide +kernel
def t135185 : CertTree := (.conflictDup 4 6 8 11)
theorem t135185_ok : checkTreeNode 12 85 12 [1,3,0,10,11,6,0,5,8,7,2] [] [] t135185 = true := by
  decide +kernel
def t135184 : CertTree := (.conflictDup 0 3 8 10)
theorem t135184_ok : checkTreeNode 12 85 12 [1,3,11,10,0,6,0,5,8,7,2] [] [] t135184 = true := by
  decide +kernel
def t135183 : CertTree := (.dual 48 [(2,p 0x1724e622394834518828c2),(1,p 0x1320e61e31482c418820c2),(2,p 0x1120e61e314824418820c2),(3,p 0x111ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t135183_ok : checkTreeNode 12 85 12 [1,3,0,10,0,6,0,5,8,7,2] [11] [] t135183 = true := by
  decide +kernel
def t135182 : CertTree := (.conflictDup 4 6 7 9)
theorem t135182_ok : checkTreeNode 12 85 12 [1,3,0,0,10,6,8,5,11,7,2] [] [] t135182 = true := by
  decide +kernel
def t135181 : CertTree := (.branch false t170261 [(2,t170262),(8,t170263)])
theorem t135181_ok : checkTreeNode 12 85 12 [1,3,0,11,10,6,8,5,0,7,2] [] [] t135181 = true := by
  dsimp only [t135181, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t170261_ok,t170262_ok,t170263_ok]
  decide +kernel
def t135180 : CertTree := (.conflictDup 1 3 5 7)
theorem t135180_ok : checkTreeNode 12 85 12 [1,3,11,0,10,6,8,5,0,7,2] [] [] t135180 = true := by
  decide +kernel
def t135179 : CertTree := (.dual 48 [(2,p 0x2e5a502d2712930f34518828c2),(1,p 0x172d2812938d2c418820c2),(2,p 0xb96940d24418820c2),(3,p 0x16948b1c318818c2),(1,p 0x2108)] [])
theorem t135179_ok : checkTreeNode 12 85 12 [1,3,0,0,10,6,8,5,0,7,2] [11] [] t135179 = true := by
  decide +kernel
def t135178 : CertTree := (.dual 6 [(1,p 0x22314824418820c2)] [])
theorem t135178_ok : checkTreeNode 12 85 12 [1,3,0,10,0,6,8,5,11,7,2] [] [] t135178 = true := by
  decide +kernel
def t135177 : CertTree := (.branch false t170258 [(2,t170259),(8,t170260)])
theorem t135177_ok : checkTreeNode 12 85 12 [1,3,0,10,11,6,8,5,0,7,2] [] [] t135177 = true := by
  dsimp only [t135177, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t170258_ok,t170259_ok,t170260_ok]
  decide +kernel
def t135176 : CertTree := (.conflictDup 1 3 5 7)
theorem t135176_ok : checkTreeNode 12 85 12 [1,3,11,10,0,6,8,5,0,7,2] [] [] t135176 = true := by
  decide +kernel
def t135175 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e252622394834518828c2),(1,p 0x2e5a5025271e31482c418820c2),(2,p 0x172d281e314824418820c2),(3,p 0x2d291a29481c318818c2),(1,p 0x294a)] [])
theorem t135175_ok : checkTreeNode 12 85 12 [1,3,0,10,0,6,8,5,0,7,2] [11] [] t135175 = true := by
  decide +kernel
def t135174 : CertTree := (.conflictDup 5 7 8 10)
theorem t135174_ok : checkTreeNode 12 85 12 [1,3,0,0,8,6,11,5,10,7,2] [] [] t135174 = true := by
  decide +kernel
def t135173 : CertTree := (.conflictDup 3 5 8 11)
theorem t135173_ok : checkTreeNode 12 85 12 [1,3,0,11,8,6,0,5,10,7,2] [] [] t135173 = true := by
  decide +kernel
def t135172 : CertTree := (.conflictDup 0 3 7 9)
theorem t135172_ok : checkTreeNode 12 85 12 [1,3,11,0,8,6,0,5,10,7,2] [] [] t135172 = true := by
  decide +kernel
def t135171 : CertTree := (.dual 48 [(2,p 0x1724e610728f34518828c2),(1,p 0x1320e60e728d2c418820c2),(2,p 0x1120e60e728d24418820c2),(3,p 0x88e730b1c318818c2),(1,p 0x739c2108)] [])
theorem t135171_ok : checkTreeNode 12 85 12 [1,3,0,0,8,6,0,5,10,7,2] [11] [] t135171 = true := by
  decide +kernel
def t135170 : CertTree := (.conflictDup 5 7 7 9)
theorem t135170_ok : checkTreeNode 12 85 12 [1,3,0,0,8,6,10,5,11,7,2] [] [] t135170 = true := by
  decide +kernel
def t135169 : CertTree := (.branch false t170255 [(2,t170256),(8,t170257)])
theorem t135169_ok : checkTreeNode 12 85 12 [1,3,0,11,8,6,10,5,0,7,2] [] [] t135169 = true := by
  dsimp only [t135169, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t170255_ok,t170256_ok,t170257_ok]
  decide +kernel
def t135168 : CertTree := (.conflictDup 0 3 6 8)
theorem t135168_ok : checkTreeNode 12 85 12 [1,3,11,0,8,6,10,5,0,7,2] [] [] t135168 = true := by
  decide +kernel
def t135167 : CertTree := (.dual 48 [(2,p 0x2e5a502d2712930f34518828c2),(1,p 0x172d2812938d2c418820c2),(2,p 0xb96940d24418820c2),(3,p 0x16948b1c318818c2),(1,p 0x2108)] [])
theorem t135167_ok : checkTreeNode 12 85 12 [1,3,0,0,8,6,10,5,0,7,2] [11] [] t135167 = true := by
  decide +kernel
def t135166 : CertTree := (.conflictDup 3 5 8 10)
theorem t135166_ok : checkTreeNode 12 85 12 [1,3,0,10,8,6,0,5,11,7,2] [] [] t135166 = true := by
  decide +kernel
def t135165 : CertTree := (.branch false t170252 [(2,t170253),(8,t170254)])
theorem t135165_ok : checkTreeNode 12 85 12 [1,3,0,10,8,6,11,5,0,7,2] [] [] t135165 = true := by
  dsimp only [t135165, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t170252_ok,t170253_ok,t170254_ok]
  decide +kernel
def t135164 : CertTree := (.conflictDup 1 3 4 6)
theorem t135164_ok : checkTreeNode 12 85 12 [1,3,11,10,8,6,0,5,0,7,2] [] [] t135164 = true := by
  decide +kernel
def t135163 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c834518828c2),(1,p 0x2e5a504c839839ca2c418820c2),(2,p 0x2e5a5044839839ca24418820c2),(3,p 0x2d292239cc1c318818c2),(1,p 0x39ce)] [])
theorem t135163_ok : checkTreeNode 12 85 12 [1,3,0,10,8,6,0,5,0,7,2] [11] [] t135163 = true := by
  decide +kernel
def t135162 : CertTree := (.conflictDup 5 7 8 10)
theorem t135162_ok : checkTreeNode 12 85 12 [1,3,0,8,0,6,11,5,10,7,2] [] [] t135162 = true := by
  decide +kernel
def t135161 : CertTree := (.conflictDup 3 5 8 11)
theorem t135161_ok : checkTreeNode 12 85 12 [1,3,0,8,11,6,0,5,10,7,2] [] [] t135161 = true := by
  decide +kernel
def t135160 : CertTree := (.conflictDup 2 4 8 11)
theorem t135160_ok : checkTreeNode 12 85 12 [1,3,11,8,0,6,0,5,10,7,2] [] [] t135160 = true := by
  decide +kernel
def t135159 : CertTree := (.dual 48 [(2,p 0x1724e622394834518828c2),(1,p 0x1320e61e31482c418820c2),(2,p 0x1120e61e314824418820c2),(3,p 0x111ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t135159_ok : checkTreeNode 12 85 12 [1,3,0,8,0,6,0,5,10,7,2] [11] [] t135159 = true := by
  decide +kernel
def t135158 : CertTree := (.conflictDup 5 7 7 9)
theorem t135158_ok : checkTreeNode 12 85 12 [1,3,0,8,0,6,10,5,11,7,2] [] [] t135158 = true := by
  decide +kernel
def t135157 : CertTree := (.branch false t170249 [(2,t170250),(8,t170251)])
theorem t135157_ok : checkTreeNode 12 85 12 [1,3,0,8,11,6,10,5,0,7,2] [] [] t135157 = true := by
  dsimp only [t135157, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t170249_ok,t170250_ok,t170251_ok]
  decide +kernel
def t135156 : CertTree := (.conflictDup 0 3 6 8)
theorem t135156_ok : checkTreeNode 12 85 12 [1,3,11,8,0,6,10,5,0,7,2] [] [] t135156 = true := by
  decide +kernel
def t135155 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e252622394834518828c2),(1,p 0x2e5a5025271e31482c418820c2),(2,p 0x172d281e314824418820c2),(3,p 0x2d291a29481c318818c2),(1,p 0x294a)] [])
theorem t135155_ok : checkTreeNode 12 85 12 [1,3,0,8,0,6,10,5,0,7,2] [11] [] t135155 = true := by
  decide +kernel
def t135154 : CertTree := (.conflictDup 3 5 8 10)
theorem t135154_ok : checkTreeNode 12 85 12 [1,3,0,8,10,6,0,5,11,7,2] [] [] t135154 = true := by
  decide +kernel
def t135153 : CertTree := (.conflictDup 4 6 6 8)
theorem t135153_ok : checkTreeNode 12 85 12 [1,3,0,8,10,6,11,5,0,7,2] [] [] t135153 = true := by
  decide +kernel
def t135152 : CertTree := (.branch false t170246 [(6,t170247),(8,t170248)])
theorem t135152_ok : checkTreeNode 12 85 12 [1,3,11,8,10,6,0,5,0,7,2] [] [] t135152 = true := by
  dsimp only [t135152, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t170246_ok,t170247_ok,t170248_ok]
  decide +kernel
def t135151 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c834518828c2),(1,p 0x2e5a504c839839ca2c418820c2),(2,p 0x2e5a5044839839ca24418820c2),(3,p 0x2d292239cc1c318818c2),(1,p 0x39ce)] [])
theorem t135151_ok : checkTreeNode 12 85 12 [1,3,0,8,10,6,0,5,0,7,2] [11] [] t135151 = true := by
  decide +kernel
def t135150 : CertTree := (.conflictDup 2 4 8 10)
theorem t135150_ok : checkTreeNode 12 85 12 [1,3,10,8,0,6,0,5,11,7,2] [] [] t135150 = true := by
  decide +kernel
def t135149 : CertTree := (.conflictDup 0 4 5 8)
theorem t135149_ok : checkTreeNode 12 85 12 [1,3,10,8,0,6,11,5,0,7,2] [] [] t135149 = true := by
  decide +kernel
def t135148 : CertTree := (.branch false t170243 [(6,t170244),(8,t170245)])
theorem t135148_ok : checkTreeNode 12 85 12 [1,3,10,8,11,6,0,5,0,7,2] [] [] t135148 = true := by
  dsimp only [t135148, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t170243_ok,t170244_ok,t170245_ok]
  decide +kernel
def t135147 : CertTree := (.dual 48 [(2,p 0x5cb4a0b9273111ca40c51852882942),(1,p 0x172d282641cc3c62902946),(2,p 0xb96941120e61e3148),(3,p 0x1694911ce61a2948),(1,p 0x739c294a)] [])
theorem t135147_ok : checkTreeNode 12 85 12 [1,3,10,8,0,6,0,5,0,7,2] [11] [] t135147 = true := by
  decide +kernel
def t135146 : CertTree := (.advance 0 3 t170242)
theorem t135146_ok : checkTreeNode 12 85 12 [1,3,8,0,10,6,0,5,0,7,2] [] [] t135146 = true := by
  dsimp only [t135146, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t170242_ok]
  decide +kernel
def t135145 : CertTree := (.advance 0 3 t170241)
theorem t135145_ok : checkTreeNode 12 85 12 [1,3,8,10,0,6,0,5,0,7,2] [] [] t135145 = true := by
  dsimp only [t135145, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t170241_ok]
  decide +kernel
def t135144 : CertTree := (.conflictDup 5 7 8 11)
theorem t135144_ok : checkTreeNode 12 85 12 [1,3,0,9,0,6,11,5,7,8,2] [] [] t135144 = true := by
  decide +kernel
def t135143 : CertTree := (.conflictDup 4 6 8 11)
theorem t135143_ok : checkTreeNode 12 85 12 [1,3,0,9,11,6,0,5,7,8,2] [] [] t135143 = true := by
  decide +kernel
def t135142 : CertTree := (.conflictDup 0 3 8 10)
theorem t135142_ok : checkTreeNode 12 85 12 [1,3,11,9,0,6,0,5,7,8,2] [] [] t135142 = true := by
  decide +kernel
def t135141 : CertTree := (.dual 48 [(2,p 0x1724e622394834518828c2),(1,p 0x1320e61e31482c418820c2),(2,p 0x1120e61e314824418820c2),(3,p 0x111ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t135141_ok : checkTreeNode 12 85 12 [1,3,0,9,0,6,0,5,7,8,2] [11] [] t135141 = true := by
  decide +kernel
def t135140 : CertTree := (.dual 48 [(2,p 0xf34518828c2),(1,p 0xd2c418820c2),(2,p 0xd24418820c2),(3,p 0xb1c318818c2),(1,p 0x2108)] [])
theorem t135140_ok : checkTreeNode 12 85 12 [1,3,0,0,9,6,7,5,11,8,2] [] [] t135140 = true := by
  decide +kernel
def t135139 : CertTree := (.advance 6 8 t170240)
theorem t135139_ok : checkTreeNode 12 85 12 [1,3,0,11,9,6,7,5,0,8,2] [] [] t135139 = true := by
  dsimp only [t135139, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t170240_ok]
  decide +kernel
def t135138 : CertTree := (.conflictDup 0 3 4 6)
theorem t135138_ok : checkTreeNode 12 85 12 [1,3,11,0,9,6,7,5,0,8,2] [] [] t135138 = true := by
  decide +kernel
def t135137 : CertTree := (.dual 48 [(2,p 0x2e5a502d2712930f34518828c2),(1,p 0x172d2812938d2c418820c2),(2,p 0xb96940d24418820c2),(3,p 0x16948b1c318818c2),(1,p 0x2108)] [])
theorem t135137_ok : checkTreeNode 12 85 12 [1,3,0,0,9,6,7,5,0,8,2] [11] [] t135137 = true := by
  decide +kernel
def t135136 : CertTree := (.dual 10000 [(741,p 0x22394824418820c2),(740,p 0x1e314824418820c2),(371,p 0x394a1c318818c2)] [])
theorem t135136_ok : checkTreeNode 12 85 12 [1,3,0,9,0,6,7,5,11,8,2] [] [] t135136 = true := by
  decide +kernel
def t135135 : CertTree := (.advance 6 8 t170239)
theorem t135135_ok : checkTreeNode 12 85 12 [1,3,0,9,11,6,7,5,0,8,2] [] [] t135135 = true := by
  dsimp only [t135135, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t170239_ok]
  decide +kernel
def t135134 : CertTree := (.dual 1 [(1,p 0x94a4294a)] [])
theorem t135134_ok : checkTreeNode 12 85 12 [1,3,11,9,0,6,7,5,0,8,2] [] [] t135134 = true := by
  decide +kernel
def t135133 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e252622394834518828c2),(1,p 0x2e5a5025271e31482c418820c2),(2,p 0x172d281e314824418820c2),(3,p 0x2d291a29481c318818c2),(1,p 0x294a)] [])
theorem t135133_ok : checkTreeNode 12 85 12 [1,3,0,9,0,6,7,5,0,8,2] [11] [] t135133 = true := by
  decide +kernel
def t97027 : CertTree := (.conflictDup 6 8 8 10)
theorem t97027_ok : checkTreeNode 12 85 11 [1,3,0,7,0,0,10,5,9,6,2] [] [] t97027 = true := by
  decide +kernel
def t97026 : CertTree := (.branch false t135257 [(2,t135258),(4,t135259),(6,t135260)])
theorem t97026_ok : checkTreeNode 12 85 11 [1,3,0,7,0,10,0,5,9,6,2] [] [] t97026 = true := by
  dsimp only [t97026, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t135257_ok,t135258_ok,t135259_ok,t135260_ok]
  decide +kernel
def t97025 : CertTree := (.conflictDup 3 5 8 11)
theorem t97025_ok : checkTreeNode 12 85 11 [1,3,0,7,10,0,0,5,9,6,2] [] [] t97025 = true := by
  decide +kernel
def t97024 : CertTree := (.conflictDup 2 4 8 11)
theorem t97024_ok : checkTreeNode 12 85 11 [1,3,10,7,0,0,0,5,9,6,2] [] [] t97024 = true := by
  decide +kernel
def t97023 : CertTree := (.dual 48 [(2,p 0x2e9a2394834518828c2),(1,p 0x2689e31482c418820c2),(2,p 0x2289e314824418820c2),(3,p 0x2279a29481c318818c2),(1,p 0x79a294a)] [])
theorem t97023_ok : checkTreeNode 12 85 11 [1,3,0,7,0,0,0,5,9,6,2] [10] [] t97023 = true := by
  decide +kernel
def t97022 : CertTree := (.branch false t135253 [(2,t135254),(4,t135255),(5,t135256)])
theorem t97022_ok : checkTreeNode 12 85 11 [1,3,0,7,0,0,9,5,10,6,2] [] [] t97022 = true := by
  dsimp only [t97022, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t135253_ok,t135254_ok,t135255_ok,t135256_ok]
  decide +kernel
def t97021 : CertTree := (.branch false t135249 [(2,t135250),(4,t135251),(8,t135252)])
theorem t97021_ok : checkTreeNode 12 85 11 [1,3,0,7,0,10,9,5,0,6,2] [] [] t97021 = true := by
  dsimp only [t97021, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t135249_ok,t135250_ok,t135251_ok,t135252_ok]
  decide +kernel
def t97020 : CertTree := (.branch false t135245 [(2,t135246),(5,t135247),(8,t135248)])
theorem t97020_ok : checkTreeNode 12 85 11 [1,3,0,7,10,0,9,5,0,6,2] [] [] t97020 = true := by
  dsimp only [t97020, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t135245_ok,t135246_ok,t135247_ok,t135248_ok]
  decide +kernel
def t97019 : CertTree := (.conflictDup 0 3 6 8)
theorem t97019_ok : checkTreeNode 12 85 11 [1,3,10,7,0,0,9,5,0,6,2] [] [] t97019 = true := by
  decide +kernel
def t97018 : CertTree := (.dual 48 [(2,p 0xb96940b49c9a2394834518828c2),(1,p 0xb96940949c89e31482c418820c2),(2,p 0x5cb4a089e314824418820c2),(3,p 0xb4a479a29481c318818c2),(1,p 0x1a294a)] [])
theorem t97018_ok : checkTreeNode 12 85 11 [1,3,0,7,0,0,9,5,0,6,2] [10] [] t97018 = true := by
  decide +kernel
def t97017 : CertTree := (.branch false t135241 [(2,t135242),(4,t135243),(6,t135244)])
theorem t97017_ok : checkTreeNode 12 85 11 [1,3,0,7,0,9,0,5,10,6,2] [] [] t97017 = true := by
  dsimp only [t97017, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t135241_ok,t135242_ok,t135243_ok,t135244_ok]
  decide +kernel
def t97016 : CertTree := (.branch false t135237 [(2,t135238),(4,t135239),(8,t135240)])
theorem t97016_ok : checkTreeNode 12 85 11 [1,3,0,7,0,9,10,5,0,6,2] [] [] t97016 = true := by
  dsimp only [t97016, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t135237_ok,t135238_ok,t135239_ok,t135240_ok]
  decide +kernel
def t97015 : CertTree := (.branch false t135233 [(2,t135234),(6,t135235),(8,t135236)])
theorem t97015_ok : checkTreeNode 12 85 11 [1,3,0,7,10,9,0,5,0,6,2] [] [] t97015 = true := by
  dsimp only [t97015, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t135233_ok,t135234_ok,t135235_ok,t135236_ok]
  decide +kernel
def t97014 : CertTree := (.branch false t135229 [(4,t135230),(6,t135231),(8,t135232)])
theorem t97014_ok : checkTreeNode 12 85 11 [1,3,10,7,0,9,0,5,0,6,2] [] [] t97014 = true := by
  dsimp only [t97014, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t135229_ok,t135230_ok,t135231_ok,t135232_ok]
  decide +kernel
def t97013 : CertTree := (.dual 48 [(2,p 0xb96941724e622394834518828c2),(1,p 0xb96941320e61e31482c418820c2),(2,p 0xb96941120e61e314824418820c2),(3,p 0x1694911ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t97013_ok : checkTreeNode 12 85 11 [1,3,0,7,0,9,0,5,0,6,2] [10] [] t97013 = true := by
  decide +kernel
def t97012 : CertTree := (.conflictDup 3 5 8 10)
theorem t97012_ok : checkTreeNode 12 85 11 [1,3,0,7,9,0,0,5,10,6,2] [] [] t97012 = true := by
  decide +kernel
def t97011 : CertTree := (.branch false t135225 [(2,t135226),(5,t135227),(8,t135228)])
theorem t97011_ok : checkTreeNode 12 85 11 [1,3,0,7,9,0,10,5,0,6,2] [] [] t97011 = true := by
  dsimp only [t97011, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t135225_ok,t135226_ok,t135227_ok,t135228_ok]
  decide +kernel
def t97010 : CertTree := (.branch false t135221 [(2,t135222),(6,t135223),(8,t135224)])
theorem t97010_ok : checkTreeNode 12 85 11 [1,3,0,7,9,10,0,5,0,6,2] [] [] t97010 = true := by
  dsimp only [t97010, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t135221_ok,t135222_ok,t135223_ok,t135224_ok]
  decide +kernel
def t97009 : CertTree := (.branch false t135217 [(5,t135218),(6,t135219),(8,t135220)])
theorem t97009_ok : checkTreeNode 12 85 11 [1,3,10,7,9,0,0,5,0,6,2] [] [] t97009 = true := by
  dsimp only [t97009, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t135217_ok,t135218_ok,t135219_ok,t135220_ok]
  decide +kernel
def t97008 : CertTree := (.dual 48 [(2,p 0xb9694174c8314398834518828c2),(1,p 0xb96941344731431882c418820c2),(2,p 0xb969411447314318824418820c2),(3,p 0xb4a489e318a1c318818c2),(1,p 0x1e318c)] [])
theorem t97008_ok : checkTreeNode 12 85 11 [1,3,0,7,9,0,0,5,0,6,2] [10] [] t97008 = true := by
  decide +kernel
def t97007 : CertTree := (.conflictDup 2 4 8 10)
theorem t97007_ok : checkTreeNode 12 85 11 [1,3,9,7,0,0,0,5,10,6,2] [] [] t97007 = true := by
  decide +kernel
def t97006 : CertTree := (.dual 1 [(1,p 0x25291a294a)] [])
theorem t97006_ok : checkTreeNode 12 85 11 [1,3,9,7,0,0,10,5,0,6,2] [] [] t97006 = true := by
  decide +kernel
def t97005 : CertTree := (.branch false t135213 [(4,t135214),(6,t135215),(8,t135216)])
theorem t97005_ok : checkTreeNode 12 85 11 [1,3,9,7,0,10,0,5,0,6,2] [] [] t97005 = true := by
  dsimp only [t97005, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t135213_ok,t135214_ok,t135215_ok,t135216_ok]
  decide +kernel
def t97004 : CertTree := (.dual 10003 [(1429,p 0xb9694134473143188),(1428,p 0x1e318c)] [])
theorem t97004_ok : checkTreeNode 12 85 11 [1,3,9,7,10,0,0,5,0,6,2] [] [] t97004 = true := by
  decide +kernel
def t97003 : CertTree := (.dual 48 [(2,p 0xb9694174d11ca40c51852882942),(1,p 0x2e5a504d13c62902946),(2,p 0x172d282289e3148),(3,p 0x2d292279a2948),(1,p 0x79a294a)] [])
theorem t97003_ok : checkTreeNode 12 85 11 [1,3,9,7,0,0,0,5,0,6,2] [10] [] t97003 = true := by
  decide +kernel
def t96924 : CertTree := (.conflictDup 6 8 8 10)
theorem t96924_ok : checkTreeNode 12 85 11 [1,3,0,0,0,6,10,5,8,7,2] [] [] t96924 = true := by
  decide +kernel
def t96923 : CertTree := (.branch false t135187 [(2,t135188),(3,t135189),(6,t135190)])
theorem t96923_ok : checkTreeNode 12 85 11 [1,3,0,0,10,6,0,5,8,7,2] [] [] t96923 = true := by
  dsimp only [t96923, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t135187_ok,t135188_ok,t135189_ok,t135190_ok]
  decide +kernel
def t96922 : CertTree := (.branch false t135183 [(2,t135184),(4,t135185),(6,t135186)])
theorem t96922_ok : checkTreeNode 12 85 11 [1,3,0,10,0,6,0,5,8,7,2] [] [] t96922 = true := by
  dsimp only [t96922, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t135183_ok,t135184_ok,t135185_ok,t135186_ok]
  decide +kernel
def t96921 : CertTree := (.conflictDup 1 3 7 9)
theorem t96921_ok : checkTreeNode 12 85 11 [1,3,10,0,0,6,0,5,8,7,2] [] [] t96921 = true := by
  decide +kernel
def t96920 : CertTree := (.dual 48 [(2,p 0x2e49cc44f34518828c2),(1,p 0x2641cc3cd2c418820c2),(2,p 0x2241cc3cd24418820c2),(3,p 0x2239cc34b1c318818c2),(1,p 0x1ce7162108)] [])
theorem t96920_ok : checkTreeNode 12 85 11 [1,3,0,0,0,6,0,5,8,7,2] [10] [] t96920 = true := by
  decide +kernel
def t96919 : CertTree := (.conflictDup 5 8 8 11)
theorem t96919_ok : checkTreeNode 12 85 11 [1,3,0,0,0,6,8,5,10,7,2] [] [] t96919 = true := by
  decide +kernel
def t96918 : CertTree := (.branch false t135179 [(2,t135180),(3,t135181),(8,t135182)])
theorem t96918_ok : checkTreeNode 12 85 11 [1,3,0,0,10,6,8,5,0,7,2] [] [] t96918 = true := by
  dsimp only [t96918, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t135179_ok,t135180_ok,t135181_ok,t135182_ok]
  decide +kernel
def t96917 : CertTree := (.branch false t135175 [(2,t135176),(4,t135177),(8,t135178)])
theorem t96917_ok : checkTreeNode 12 85 11 [1,3,0,10,0,6,8,5,0,7,2] [] [] t96917 = true := by
  dsimp only [t96917, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t135175_ok,t135176_ok,t135177_ok,t135178_ok]
  decide +kernel
def t96916 : CertTree := (.conflictDup 1 3 6 8)
theorem t96916_ok : checkTreeNode 12 85 11 [1,3,10,0,0,6,8,5,0,7,2] [] [] t96916 = true := by
  decide +kernel
def t96915 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c44f34518828c2),(1,p 0x5cb4a04a4e3cd2c418820c2),(2,p 0x2e5a503cd24418820c2),(3,p 0x5a5234b1c318818c2),(1,p 0x162108)] [])
theorem t96915_ok : checkTreeNode 12 85 11 [1,3,0,0,0,6,8,5,0,7,2] [10] [] t96915 = true := by
  decide +kernel
def t96914 : CertTree := (.branch false t135171 [(2,t135172),(3,t135173),(6,t135174)])
theorem t96914_ok : checkTreeNode 12 85 11 [1,3,0,0,8,6,0,5,10,7,2] [] [] t96914 = true := by
  dsimp only [t96914, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t135171_ok,t135172_ok,t135173_ok,t135174_ok]
  decide +kernel
def t96913 : CertTree := (.branch false t135167 [(2,t135168),(3,t135169),(8,t135170)])
theorem t96913_ok : checkTreeNode 12 85 11 [1,3,0,0,8,6,10,5,0,7,2] [] [] t96913 = true := by
  dsimp only [t96913, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t135167_ok,t135168_ok,t135169_ok,t135170_ok]
  decide +kernel
def t96912 : CertTree := (.branch false t135163 [(2,t135164),(6,t135165),(8,t135166)])
theorem t96912_ok : checkTreeNode 12 85 11 [1,3,0,10,8,6,0,5,0,7,2] [] [] t96912 = true := by
  dsimp only [t96912, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t135163_ok,t135164_ok,t135165_ok,t135166_ok]
  decide +kernel
def t96911 : CertTree := (.conflictDup 0 3 4 6)
theorem t96911_ok : checkTreeNode 12 85 11 [1,3,10,0,8,6,0,5,0,7,2] [] [] t96911 = true := by
  decide +kernel
def t96910 : CertTree := (.dual 48 [(2,p 0xb96941724e610728f34518828c2),(1,p 0xb96941320e60e728d2c418820c2),(2,p 0xb96941120e60e728d24418820c2),(3,p 0xb4a488e730b1c318818c2),(1,p 0x739c2108)] [])
theorem t96910_ok : checkTreeNode 12 85 11 [1,3,0,0,8,6,0,5,0,7,2] [10] [] t96910 = true := by
  decide +kernel
def t96909 : CertTree := (.branch false t135159 [(2,t135160),(4,t135161),(6,t135162)])
theorem t96909_ok : checkTreeNode 12 85 11 [1,3,0,8,0,6,0,5,10,7,2] [] [] t96909 = true := by
  dsimp only [t96909, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t135159_ok,t135160_ok,t135161_ok,t135162_ok]
  decide +kernel
def t96908 : CertTree := (.branch false t135155 [(2,t135156),(4,t135157),(8,t135158)])
theorem t96908_ok : checkTreeNode 12 85 11 [1,3,0,8,0,6,10,5,0,7,2] [] [] t96908 = true := by
  dsimp only [t96908, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t135155_ok,t135156_ok,t135157_ok,t135158_ok]
  decide +kernel
def t96907 : CertTree := (.branch false t135151 [(2,t135152),(6,t135153),(8,t135154)])
theorem t96907_ok : checkTreeNode 12 85 11 [1,3,0,8,10,6,0,5,0,7,2] [] [] t96907 = true := by
  dsimp only [t96907, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t135151_ok,t135152_ok,t135153_ok,t135154_ok]
  decide +kernel
def t96906 : CertTree := (.branch false t135147 [(4,t135148),(6,t135149),(8,t135150)])
theorem t96906_ok : checkTreeNode 12 85 11 [1,3,10,8,0,6,0,5,0,7,2] [] [] t96906 = true := by
  dsimp only [t96906, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t135147_ok,t135148_ok,t135149_ok,t135150_ok]
  decide +kernel
def t96905 : CertTree := (.dual 48 [(2,p 0xb96941724e622394834518828c2),(1,p 0xb96941320e61e31482c418820c2),(2,p 0xb96941120e61e314824418820c2),(3,p 0x1694911ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t96905_ok : checkTreeNode 12 85 11 [1,3,0,8,0,6,0,5,0,7,2] [10] [] t96905 = true := by
  decide +kernel
def t96904 : CertTree := (.dual 10002 [(1429,p 0x1120e61a58841842082102),(714,p 0x111ce61a2108),(2143,p 0x1ce71a2108)] [])
theorem t96904_ok : checkTreeNode 12 85 11 [1,3,8,0,0,6,0,5,10,7,2] [] [] t96904 = true := by
  decide +kernel
def t96903 : CertTree := (.dual 1 [(1,p 0x2529162108)] [])
theorem t96903_ok : checkTreeNode 12 85 11 [1,3,8,0,0,6,10,5,0,7,2] [] [] t96903 = true := by
  decide +kernel
def t96902 : CertTree := (.advance 1 3 t135146)
theorem t96902_ok : checkTreeNode 12 85 11 [1,3,8,0,10,6,0,5,0,7,2] [] [] t96902 = true := by
  dsimp only [t96902, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t135146_ok]
  decide +kernel
def t96901 : CertTree := (.advance 1 3 t135145)
theorem t96901_ok : checkTreeNode 12 85 11 [1,3,8,10,0,6,0,5,0,7,2] [] [] t96901 = true := by
  dsimp only [t96901, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t135145_ok]
  decide +kernel
def t96900 : CertTree := (.dual 48 [(2,p 0xb96941724e62278c41852082902),(1,p 0xb96941320e61e68a41842082102),(2,p 0xb96941120e61e68841842082102),(3,p 0x1694911ce61a2908),(1,p 0x1ce7162108)] [])
theorem t96900_ok : checkTreeNode 12 85 11 [1,3,8,0,0,6,0,5,0,7,2] [10] [] t96900 = true := by
  decide +kernel
def t96899 : CertTree := (.branch false t135141 [(2,t135142),(4,t135143),(6,t135144)])
theorem t96899_ok : checkTreeNode 12 85 11 [1,3,0,9,0,6,0,5,7,8,2] [] [] t96899 = true := by
  dsimp only [t96899, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t135141_ok,t135142_ok,t135143_ok,t135144_ok]
  decide +kernel
def t96898 : CertTree := (.conflictDup 5 7 8 10)
theorem t96898_ok : checkTreeNode 12 85 11 [1,3,0,0,8,6,10,5,7,9,2] [] [] t96898 = true := by
  decide +kernel
def t96897 : CertTree := (.conflictDup 3 5 8 11)
theorem t96897_ok : checkTreeNode 12 85 11 [1,3,0,10,8,6,0,5,7,9,2] [] [] t96897 = true := by
  decide +kernel
def t96896 : CertTree := (.conflictDup 0 3 4 6)
theorem t96896_ok : checkTreeNode 12 85 11 [1,3,10,0,8,6,0,5,7,9,2] [] [] t96896 = true := by
  decide +kernel
def t96895 : CertTree := (.dual 48 [(2,p 0x1724e610728f34518828c2),(1,p 0x1320e60e728d2c418820c2),(2,p 0x1120e60e728d24418820c2),(3,p 0x88e730b1c318818c2),(1,p 0x739c2108)] [])
theorem t96895_ok : checkTreeNode 12 85 11 [1,3,0,0,8,6,0,5,7,9,2] [10] [] t96895 = true := by
  decide +kernel
def t96894 : CertTree := (.conflictDup 7 9 9 11)
theorem t96894_ok : checkTreeNode 12 85 11 [1,3,0,9,8,6,0,5,7,10,2] [] [] t96894 = true := by
  decide +kernel
def t96893 : CertTree := (.dual 12 [(1,p 0x2e5a922d4816a38b518528a34618830c2)] [])
theorem t96893_ok : checkTreeNode 12 85 11 [1,3,0,9,8,6,10,5,7,0,2] [] [] t96893 = true := by
  decide +kernel
def t96892 : CertTree := (.conflictDup 0 3 4 6)
theorem t96892_ok : checkTreeNode 12 85 11 [1,3,10,9,8,6,0,5,7,0,2] [] [] t96892 = true := by
  decide +kernel
def t96891 : CertTree := (.dual 48 [(2,p 0xb96a48b520b92730839439c834518828c2),(1,p 0x5cb5245a904c839839ca2c418820c2),(2,p 0x5cb5245a9044839839ca24418820c2),(3,p 0x172d492239cc1c318818c2),(1,p 0xb52839ce)] [])
theorem t96891_ok : checkTreeNode 12 85 11 [1,3,0,9,8,6,0,5,7,0,2] [10] [] t96891 = true := by
  decide +kernel
def t96890 : CertTree := (.conflictDup 5 7 8 10)
theorem t96890_ok : checkTreeNode 12 85 11 [1,3,0,8,0,6,10,5,7,9,2] [] [] t96890 = true := by
  decide +kernel
def t96889 : CertTree := (.conflictDup 3 5 8 11)
theorem t96889_ok : checkTreeNode 12 85 11 [1,3,0,8,10,6,0,5,7,9,2] [] [] t96889 = true := by
  decide +kernel
def t96888 : CertTree := (.conflictDup 2 4 8 11)
theorem t96888_ok : checkTreeNode 12 85 11 [1,3,10,8,0,6,0,5,7,9,2] [] [] t96888 = true := by
  decide +kernel
def t96887 : CertTree := (.dual 48 [(2,p 0x1724e622394834518828c2),(1,p 0x1320e61e31482c418820c2),(2,p 0x1120e61e314824418820c2),(3,p 0x111ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t96887_ok : checkTreeNode 12 85 11 [1,3,0,8,0,6,0,5,7,9,2] [10] [] t96887 = true := by
  decide +kernel
def t96886 : CertTree := (.conflictDup 7 9 9 11)
theorem t96886_ok : checkTreeNode 12 85 11 [1,3,0,8,9,6,0,5,7,10,2] [] [] t96886 = true := by
  decide +kernel
def t96885 : CertTree := (.conflictDup 4 6 6 8)
theorem t96885_ok : checkTreeNode 12 85 11 [1,3,0,8,9,6,10,5,7,0,2] [] [] t96885 = true := by
  decide +kernel
def t96884 : CertTree := (.dual 48 [(2,p 0xb96a48b520b92730839439c8),(1,p 0x5cb5245a904c839839ca),(2,p 0x5cb5245a9044839839ca),(3,p 0x172d492239cc),(1,p 0xb52839ce)] [])
theorem t96884_ok : checkTreeNode 12 85 11 [1,3,10,8,9,6,0,5,7,0,2] [] [] t96884 = true := by
  decide +kernel
def t96883 : CertTree := (.dual 48 [(2,p 0xb96a48b520b92730839439c834518828c2),(1,p 0x5cb5245a904c839839ca2c418820c2),(2,p 0x5cb5245a9044839839ca24418820c2),(3,p 0x172d492239cc1c318818c2),(1,p 0xb52839ce)] [])
theorem t96883_ok : checkTreeNode 12 85 11 [1,3,0,8,9,6,0,5,7,0,2] [10] [] t96883 = true := by
  decide +kernel
def t96882 : CertTree := (.branch false t135137 [(2,t135138),(3,t135139),(8,t135140)])
theorem t96882_ok : checkTreeNode 12 85 11 [1,3,0,0,9,6,7,5,0,8,2] [] [] t96882 = true := by
  dsimp only [t96882, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t135137_ok,t135138_ok,t135139_ok,t135140_ok]
  decide +kernel
def t96881 : CertTree := (.branch false t135133 [(2,t135134),(4,t135135),(8,t135136)])
theorem t96881_ok : checkTreeNode 12 85 11 [1,3,0,9,0,6,7,5,0,8,2] [] [] t96881 = true := by
  dsimp only [t96881, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t135133_ok,t135134_ok,t135135_ok,t135136_ok]
  decide +kernel
def t96880 : CertTree := (.conflictDup 4 7 8 11)
theorem t96880_ok : checkTreeNode 12 85 11 [1,3,0,0,8,6,7,5,10,9,2] [] [] t96880 = true := by
  decide +kernel
def t96879 : CertTree := (.conflictDup 3 5 5 8)
theorem t96879_ok : checkTreeNode 12 85 11 [1,3,0,10,8,6,7,5,0,9,2] [] [] t96879 = true := by
  decide +kernel
def t96878 : CertTree := (.conflictDup 1 3 5 7)
theorem t96878_ok : checkTreeNode 12 85 11 [1,3,10,0,8,6,7,5,0,9,2] [] [] t96878 = true := by
  decide +kernel
def t96877 : CertTree := (.dual 48 [(2,p 0x2e5a502d2712930f34518828c2),(1,p 0x172d2812938d2c418820c2),(2,p 0xb96940d24418820c2),(3,p 0x16948b1c318818c2),(1,p 0x2108)] [])
theorem t96877_ok : checkTreeNode 12 85 11 [1,3,0,0,8,6,7,5,0,9,2] [10] [] t96877 = true := by
  decide +kernel
def t96876 : CertTree := (.conflictDup 6 8 9 11)
theorem t96876_ok : checkTreeNode 12 85 11 [1,3,0,9,8,6,7,5,0,10,2] [] [] t96876 = true := by
  decide +kernel
def t96875 : CertTree := (.dual 48 [(2,p 0xb96a48b5205a8e34518828c2),(1,p 0x5cb5245a902c418820c2),(2,p 0x5cb5245a9024418820c2),(3,p 0x2e5a921c318818c2),(1,p 0x5a94)] [])
theorem t96875_ok : checkTreeNode 12 85 11 [1,3,0,9,8,6,7,5,10,0,2] [] [] t96875 = true := by
  decide +kernel
def t96874 : CertTree := (.conflictDup 1 3 5 7)
theorem t96874_ok : checkTreeNode 12 85 11 [1,3,10,9,8,6,7,5,0,0,2] [] [] t96874 = true := by
  decide +kernel
def t96873 : CertTree := (.dual 48 [(2,p 0x2eb96940b49c4a4c34518828c2),(1,p 0x175cb4a04a4e2c418820c2),(2,p 0xbae5a5024418820c2),(3,p 0x2e5a521c318818c2),(1,p 0x5a94)] [])
theorem t96873_ok : checkTreeNode 12 85 11 [1,3,0,9,8,6,7,5,0,0,2] [10] [] t96873 = true := by
  decide +kernel
def t96872 : CertTree := (.dual 10002 [(833,p 0x22394824418820c2),(834,p 0x1e314824418820c2)] [])
theorem t96872_ok : checkTreeNode 12 85 11 [1,3,0,8,0,6,7,5,10,9,2] [] [] t96872 = true := by
  decide +kernel
def t96871 : CertTree := (.conflictDup 3 5 5 8)
theorem t96871_ok : checkTreeNode 12 85 11 [1,3,0,8,10,6,7,5,0,9,2] [] [] t96871 = true := by
  decide +kernel
def t96870 : CertTree := (.conflictDup 2 4 5 8)
theorem t96870_ok : checkTreeNode 12 85 11 [1,3,10,8,0,6,7,5,0,9,2] [] [] t96870 = true := by
  decide +kernel
def t96869 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e252622394834518828c2),(1,p 0x2e5a5025271e31482c418820c2),(2,p 0x172d281e314824418820c2),(3,p 0x2d291a29481c318818c2),(1,p 0x294a)] [])
theorem t96869_ok : checkTreeNode 12 85 11 [1,3,0,8,0,6,7,5,0,9,2] [10] [] t96869 = true := by
  decide +kernel
def t96868 : CertTree := (.conflictDup 6 8 9 11)
theorem t96868_ok : checkTreeNode 12 85 11 [1,3,0,8,9,6,7,5,0,10,2] [] [] t96868 = true := by
  decide +kernel
def t96867 : CertTree := (.conflictDup 4 6 7 9)
theorem t96867_ok : checkTreeNode 12 85 11 [1,3,0,8,9,6,7,5,10,0,2] [] [] t96867 = true := by
  decide +kernel
def t96866 : CertTree := (.conflictDup 2 4 5 8)
theorem t96866_ok : checkTreeNode 12 85 11 [1,3,10,8,9,6,7,5,0,0,2] [] [] t96866 = true := by
  decide +kernel
def t96865 : CertTree := (.dual 48 [(2,p 0x2eb96940b49c4a4c34518828c2),(1,p 0x175cb4a04a4e2c418820c2),(2,p 0xbae5a5024418820c2),(3,p 0x2e5a521c318818c2),(1,p 0x5a94)] [])
theorem t96865_ok : checkTreeNode 12 85 11 [1,3,0,8,9,6,7,5,0,0,2] [10] [] t96865 = true := by
  decide +kernel
def t59486 : CertTree := (.branch false t97023 [(2,t97024),(4,t97025),(5,t97026),(6,t97027)])
theorem t59486_ok : checkTreeNode 12 85 10 [1,3,0,7,0,0,0,5,9,6,2] [] [] t59486 = true := by
  dsimp only [t59486, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t97023_ok,t97024_ok,t97025_ok,t97026_ok,t97027_ok]
  decide +kernel
def t59485 : CertTree := (.branch false t97018 [(2,t97019),(4,t97020),(5,t97021),(8,t97022)])
theorem t59485_ok : checkTreeNode 12 85 10 [1,3,0,7,0,0,9,5,0,6,2] [] [] t59485 = true := by
  dsimp only [t59485, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t97018_ok,t97019_ok,t97020_ok,t97021_ok,t97022_ok]
  decide +kernel
def t59484 : CertTree := (.branch false t97013 [(2,t97014),(4,t97015),(6,t97016),(8,t97017)])
theorem t59484_ok : checkTreeNode 12 85 10 [1,3,0,7,0,9,0,5,0,6,2] [] [] t59484 = true := by
  dsimp only [t59484, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t97013_ok,t97014_ok,t97015_ok,t97016_ok,t97017_ok]
  decide +kernel
def t59483 : CertTree := (.branch false t97008 [(2,t97009),(5,t97010),(6,t97011),(8,t97012)])
theorem t59483_ok : checkTreeNode 12 85 10 [1,3,0,7,9,0,0,5,0,6,2] [] [] t59483 = true := by
  dsimp only [t59483, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t97008_ok,t97009_ok,t97010_ok,t97011_ok,t97012_ok]
  decide +kernel
def t59482 : CertTree := (.branch false t97003 [(4,t97004),(5,t97005),(6,t97006),(8,t97007)])
theorem t59482_ok : checkTreeNode 12 85 10 [1,3,9,7,0,0,0,5,0,6,2] [] [] t59482 = true := by
  dsimp only [t59482, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t97003_ok,t97004_ok,t97005_ok,t97006_ok,t97007_ok]
  decide +kernel
def t59481 : CertTree := (.dual 48 [(2,p 0x172d282e9a2394834518828c2),(1,p 0x172d282689e31482c418820c2),(2,p 0x172d282289e314824418820c2),(3,p 0x2d292279a29481c318818c2),(1,p 0x79a294a)] [])
theorem t59481_ok : checkTreeNode 12 85 10 [1,3,0,7,0,0,0,5,0,6,2] [9] [] t59481 = true := by
  decide +kernel
def t59397 : CertTree := (.branch false t96920 [(2,t96921),(3,t96922),(4,t96923),(6,t96924)])
theorem t59397_ok : checkTreeNode 12 85 10 [1,3,0,0,0,6,0,5,8,7,2] [] [] t59397 = true := by
  dsimp only [t59397, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t96920_ok,t96921_ok,t96922_ok,t96923_ok,t96924_ok]
  decide +kernel
def t59396 : CertTree := (.branch false t96915 [(2,t96916),(3,t96917),(4,t96918),(8,t96919)])
theorem t59396_ok : checkTreeNode 12 85 10 [1,3,0,0,0,6,8,5,0,7,2] [] [] t59396 = true := by
  dsimp only [t59396, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t96915_ok,t96916_ok,t96917_ok,t96918_ok,t96919_ok]
  decide +kernel
def t59395 : CertTree := (.branch false t96910 [(2,t96911),(3,t96912),(6,t96913),(8,t96914)])
theorem t59395_ok : checkTreeNode 12 85 10 [1,3,0,0,8,6,0,5,0,7,2] [] [] t59395 = true := by
  dsimp only [t59395, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t96910_ok,t96911_ok,t96912_ok,t96913_ok,t96914_ok]
  decide +kernel
def t59394 : CertTree := (.branch false t96905 [(2,t96906),(4,t96907),(6,t96908),(8,t96909)])
theorem t59394_ok : checkTreeNode 12 85 10 [1,3,0,8,0,6,0,5,0,7,2] [] [] t59394 = true := by
  dsimp only [t59394, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t96905_ok,t96906_ok,t96907_ok,t96908_ok,t96909_ok]
  decide +kernel
def t59393 : CertTree := (.branch false t96900 [(3,t96901),(4,t96902),(6,t96903),(8,t96904)])
theorem t59393_ok : checkTreeNode 12 85 10 [1,3,8,0,0,6,0,5,0,7,2] [] [] t59393 = true := by
  dsimp only [t59393, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t96900_ok,t96901_ok,t96902_ok,t96903_ok,t96904_ok]
  decide +kernel
def t59392 : CertTree := (.conflictDup 5 7 8 10)
theorem t59392_ok : checkTreeNode 12 85 10 [1,3,0,0,0,6,9,5,7,8,2] [] [] t59392 = true := by
  decide +kernel
def t59391 : CertTree := (.conflictDup 4 6 8 10)
theorem t59391_ok : checkTreeNode 12 85 10 [1,3,0,0,9,6,0,5,7,8,2] [] [] t59391 = true := by
  decide +kernel
def t59390 : CertTree := (.advance 9 11 t96899)
theorem t59390_ok : checkTreeNode 12 85 10 [1,3,0,9,0,6,0,5,7,8,2] [] [] t59390 = true := by
  dsimp only [t59390, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t96899_ok]
  decide +kernel
def t59389 : CertTree := (.conflictDup 1 3 7 9)
theorem t59389_ok : checkTreeNode 12 85 10 [1,3,9,0,0,6,0,5,7,8,2] [] [] t59389 = true := by
  decide +kernel
def t59388 : CertTree := (.dual 48 [(2,p 0x2e49cc44f34518828c2),(1,p 0x2641cc3cd2c418820c2),(2,p 0x2241cc3cd24418820c2),(3,p 0x2239cc34b1c318818c2),(1,p 0x1ce7162108)] [])
theorem t59388_ok : checkTreeNode 12 85 10 [1,3,0,0,0,6,0,5,7,8,2] [9] [] t59388 = true := by
  decide +kernel
def t59387 : CertTree := (.branch false t96895 [(2,t96896),(3,t96897),(6,t96898)])
theorem t59387_ok : checkTreeNode 12 85 10 [1,3,0,0,8,6,0,5,7,9,2] [] [] t59387 = true := by
  dsimp only [t59387, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t96895_ok,t96896_ok,t96897_ok,t96898_ok]
  decide +kernel
def t59386 : CertTree := (.conflictDup 4 6 6 8)
theorem t59386_ok : checkTreeNode 12 85 10 [1,3,0,0,8,6,9,5,7,0,2] [] [] t59386 = true := by
  decide +kernel
def t59385 : CertTree := (.branch false t96891 [(2,t96892),(6,t96893),(9,t96894)])
theorem t59385_ok : checkTreeNode 12 85 10 [1,3,0,9,8,6,0,5,7,0,2] [] [] t59385 = true := by
  dsimp only [t59385, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t96891_ok,t96892_ok,t96893_ok,t96894_ok]
  decide +kernel
def t59384 : CertTree := (.conflictDup 1 3 7 9)
theorem t59384_ok : checkTreeNode 12 85 10 [1,3,9,0,8,6,0,5,7,0,2] [] [] t59384 = true := by
  decide +kernel
def t59383 : CertTree := (.dual 48 [(2,p 0x172d4916a41724e610728f34518828c2),(1,p 0x172d4916a41320e60e728d2c418820c2),(2,p 0x172d4916a41120e60e728d24418820c2),(3,p 0x5cb52488e730b1c318818c2),(1,p 0x16a50739c2108)] [])
theorem t59383_ok : checkTreeNode 12 85 10 [1,3,0,0,8,6,0,5,7,0,2] [9] [] t59383 = true := by
  decide +kernel
def t59382 : CertTree := (.branch false t96887 [(2,t96888),(4,t96889),(6,t96890)])
theorem t59382_ok : checkTreeNode 12 85 10 [1,3,0,8,0,6,0,5,7,9,2] [] [] t59382 = true := by
  dsimp only [t59382, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t96887_ok,t96888_ok,t96889_ok,t96890_ok]
  decide +kernel
def t59381 : CertTree := (.dual 10002 [(476,p 0x5cb5245a902d472239482c518828c2),(238,p 0x5cb5245a902d4722394824418820c2),(715,p 0x2e5a922d481e314824418820c2)] [])
theorem t59381_ok : checkTreeNode 12 85 10 [1,3,0,8,0,6,9,5,7,0,2] [] [] t59381 = true := by
  decide +kernel
def t59380 : CertTree := (.branch false t96883 [(2,t96884),(6,t96885),(9,t96886)])
theorem t59380_ok : checkTreeNode 12 85 10 [1,3,0,8,9,6,0,5,7,0,2] [] [] t59380 = true := by
  dsimp only [t59380, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t96883_ok,t96884_ok,t96885_ok,t96886_ok]
  decide +kernel
def t59379 : CertTree := (.conflictDup 1 3 7 9)
theorem t59379_ok : checkTreeNode 12 85 10 [1,3,9,8,0,6,0,5,7,0,2] [] [] t59379 = true := by
  decide +kernel
def t59378 : CertTree := (.dual 48 [(2,p 0x172d4916a41724e622394834518828c2),(1,p 0x172d4916a41320e61e31482c418820c2),(2,p 0x172d4916a41120e61e314824418820c2),(3,p 0xb96a4911ce61a29481c318818c2),(1,p 0x16a50739c294a)] [])
theorem t59378_ok : checkTreeNode 12 85 10 [1,3,0,8,0,6,0,5,7,0,2] [9] [] t59378 = true := by
  decide +kernel
def t59377 : CertTree := (.dual 48 [(2,p 0x44f34518828c2),(1,p 0x3cd2c418820c2),(2,p 0x3cd24418820c2),(3,p 0x34b1c318818c2),(1,p 0x162108)] [])
theorem t59377_ok : checkTreeNode 12 85 10 [1,3,0,0,0,6,7,5,9,8,2] [] [] t59377 = true := by
  decide +kernel
def t59376 : CertTree := (.advance 9 11 t96882)
theorem t59376_ok : checkTreeNode 12 85 10 [1,3,0,0,9,6,7,5,0,8,2] [] [] t59376 = true := by
  dsimp only [t59376, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t96882_ok]
  decide +kernel
def t59375 : CertTree := (.advance 9 11 t96881)
theorem t59375_ok : checkTreeNode 12 85 10 [1,3,0,9,0,6,7,5,0,8,2] [] [] t59375 = true := by
  dsimp only [t59375, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t96881_ok]
  decide +kernel
def t59374 : CertTree := (.conflictDup 1 3 6 8)
theorem t59374_ok : checkTreeNode 12 85 10 [1,3,9,0,0,6,7,5,0,8,2] [] [] t59374 = true := by
  decide +kernel
def t59373 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c44f34518828c2),(1,p 0x5cb4a04a4e3cd2c418820c2),(2,p 0x2e5a503cd24418820c2),(3,p 0x5a5234b1c318818c2),(1,p 0x162108)] [])
theorem t59373_ok : checkTreeNode 12 85 10 [1,3,0,0,0,6,7,5,0,8,2] [9] [] t59373 = true := by
  decide +kernel
def t59372 : CertTree := (.branch false t96877 [(2,t96878),(3,t96879),(8,t96880)])
theorem t59372_ok : checkTreeNode 12 85 10 [1,3,0,0,8,6,7,5,0,9,2] [] [] t59372 = true := by
  dsimp only [t59372, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t96877_ok,t96878_ok,t96879_ok,t96880_ok]
  decide +kernel
def t59371 : CertTree := (.conflictDup 4 6 7 9)
theorem t59371_ok : checkTreeNode 12 85 10 [1,3,0,0,8,6,7,5,9,0,2] [] [] t59371 = true := by
  decide +kernel
def t59370 : CertTree := (.branch false t96873 [(2,t96874),(8,t96875),(9,t96876)])
theorem t59370_ok : checkTreeNode 12 85 10 [1,3,0,9,8,6,7,5,0,0,2] [] [] t59370 = true := by
  dsimp only [t59370, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t96873_ok,t96874_ok,t96875_ok,t96876_ok]
  decide +kernel
def t59369 : CertTree := (.conflictDup 1 3 6 8)
theorem t59369_ok : checkTreeNode 12 85 10 [1,3,9,0,8,6,7,5,0,0,2] [] [] t59369 = true := by
  decide +kernel
def t59368 : CertTree := (.dual 48 [(2,p 0xbae5a502d2712930f34518828c2),(1,p 0x5d72d2812938d2c418820c2),(2,p 0x2eb96940d24418820c2),(3,p 0xb96948b1c318818c2),(1,p 0xb5282108)] [])
theorem t59368_ok : checkTreeNode 12 85 10 [1,3,0,0,8,6,7,5,0,0,2] [9] [] t59368 = true := by
  decide +kernel
def t59367 : CertTree := (.branch false t96869 [(2,t96870),(4,t96871),(8,t96872)])
theorem t59367_ok : checkTreeNode 12 85 10 [1,3,0,8,0,6,7,5,0,9,2] [] [] t59367 = true := by
  dsimp only [t59367, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t96869_ok,t96870_ok,t96871_ok,t96872_ok]
  decide +kernel
def t59366 : CertTree := (.dual 10002 [(476,p 0x5cb5245a902d472239482c518828c2),(238,p 0x5cb5245a902d4722394824418820c2),(715,p 0x2e5a922d481e314824418820c2)] [])
theorem t59366_ok : checkTreeNode 12 85 10 [1,3,0,8,0,6,7,5,9,0,2] [] [] t59366 = true := by
  decide +kernel
def t59365 : CertTree := (.branch false t96865 [(2,t96866),(8,t96867),(9,t96868)])
theorem t59365_ok : checkTreeNode 12 85 10 [1,3,0,8,9,6,7,5,0,0,2] [] [] t59365 = true := by
  dsimp only [t59365, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t96865_ok,t96866_ok,t96867_ok,t96868_ok]
  decide +kernel
def t59364 : CertTree := (.conflictDup 1 3 6 8)
theorem t59364_ok : checkTreeNode 12 85 10 [1,3,9,8,0,6,7,5,0,0,2] [] [] t59364 = true := by
  decide +kernel
def t59363 : CertTree := (.dual 48 [(2,p 0x175cb4a05a4e252622394834518828c2),(1,p 0xbae5a5025271e31482c418820c2),(2,p 0x5d72d281e314824418820c2),(3,p 0x172d291a29481c318818c2),(1,p 0xb528294a)] [])
theorem t59363_ok : checkTreeNode 12 85 10 [1,3,0,8,0,6,7,5,0,0,2] [9] [] t59363 = true := by
  decide +kernel
def t31495 : CertTree := (.branch false t59481 [(2,t59482),(4,t59483),(5,t59484),(6,t59485),(8,t59486)])
theorem t31495_ok : checkTreeNode 12 85 9 [1,3,0,7,0,0,0,5,0,6,2] [] [] t31495 = true := by
  dsimp only [t31495, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t59481_ok,t59482_ok,t59483_ok,t59484_ok,t59485_ok,t59486_ok]
  decide +kernel
def t31452 : CertTree := (.advance 9 11 t59397)
theorem t31452_ok : checkTreeNode 12 85 9 [1,3,0,0,0,6,0,5,8,7,2] [] [] t31452 = true := by
  dsimp only [t31452, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t59397_ok]
  decide +kernel
def t31451 : CertTree := (.advance 9 11 t59396)
theorem t31451_ok : checkTreeNode 12 85 9 [1,3,0,0,0,6,8,5,0,7,2] [] [] t31451 = true := by
  dsimp only [t31451, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t59396_ok]
  decide +kernel
def t31450 : CertTree := (.advance 9 11 t59395)
theorem t31450_ok : checkTreeNode 12 85 9 [1,3,0,0,8,6,0,5,0,7,2] [] [] t31450 = true := by
  dsimp only [t31450, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t59395_ok]
  decide +kernel
def t31449 : CertTree := (.advance 9 11 t59394)
theorem t31449_ok : checkTreeNode 12 85 9 [1,3,0,8,0,6,0,5,0,7,2] [] [] t31449 = true := by
  dsimp only [t31449, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t59394_ok]
  decide +kernel
def t31448 : CertTree := (.advance 9 11 t59393)
theorem t31448_ok : checkTreeNode 12 85 9 [1,3,8,0,0,6,0,5,0,7,2] [] [] t31448 = true := by
  dsimp only [t31448, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t59393_ok]
  decide +kernel
def t31447 : CertTree := (.dual 48 [(2,p 0x172d282e49cc44f34518828c2),(1,p 0x172d282641cc3cd2c418820c2),(2,p 0x172d282241cc3cd24418820c2),(3,p 0x2d292239cc34b1c318818c2),(1,p 0x1ce7162108)] [])
theorem t31447_ok : checkTreeNode 12 85 9 [1,3,0,0,0,6,0,5,0,7,2] [8] [] t31447 = true := by
  decide +kernel
def t31446 : CertTree := (.branch false t59388 [(2,t59389),(3,t59390),(4,t59391),(6,t59392)])
theorem t31446_ok : checkTreeNode 12 85 9 [1,3,0,0,0,6,0,5,7,8,2] [] [] t31446 = true := by
  dsimp only [t31446, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t59388_ok,t59389_ok,t59390_ok,t59391_ok,t59392_ok]
  decide +kernel
def t31445 : CertTree := (.dual 6 [(1,p 0x5cb5245a9044d24418820c2)] [])
theorem t31445_ok : checkTreeNode 12 85 9 [1,3,0,0,0,6,8,5,7,0,2] [] [] t31445 = true := by
  decide +kernel
def t31444 : CertTree := (.branch false t59383 [(2,t59384),(3,t59385),(6,t59386),(9,t59387)])
theorem t31444_ok : checkTreeNode 12 85 9 [1,3,0,0,8,6,0,5,7,0,2] [] [] t31444 = true := by
  dsimp only [t31444, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t59383_ok,t59384_ok,t59385_ok,t59386_ok,t59387_ok]
  decide +kernel
def t31443 : CertTree := (.branch false t59378 [(2,t59379),(4,t59380),(6,t59381),(9,t59382)])
theorem t31443_ok : checkTreeNode 12 85 9 [1,3,0,8,0,6,0,5,7,0,2] [] [] t31443 = true := by
  dsimp only [t31443, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t59378_ok,t59379_ok,t59380_ok,t59381_ok,t59382_ok]
  decide +kernel
def t31442 : CertTree := (.conflictDup 0 3 7 9)
theorem t31442_ok : checkTreeNode 12 85 9 [1,3,8,0,0,6,0,5,7,0,2] [] [] t31442 = true := by
  decide +kernel
def t31441 : CertTree := (.dual 48 [(2,p 0x2e5a922d482e49cc44f34518828c2),(1,p 0x2e5a922d482641cc3cd2c418820c2),(2,p 0x2e5a922d482241cc3cd24418820c2),(3,p 0x172d492239cc34b1c318818c2),(1,p 0x5a941ce7162108)] [])
theorem t31441_ok : checkTreeNode 12 85 9 [1,3,0,0,0,6,0,5,7,0,2] [8] [] t31441 = true := by
  decide +kernel
def t31440 : CertTree := (.branch false t59373 [(2,t59374),(3,t59375),(4,t59376),(8,t59377)])
theorem t31440_ok : checkTreeNode 12 85 9 [1,3,0,0,0,6,7,5,0,8,2] [] [] t31440 = true := by
  dsimp only [t31440, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t59373_ok,t59374_ok,t59375_ok,t59376_ok,t59377_ok]
  decide +kernel
def t31439 : CertTree := (.conflictDup 5 7 7 9)
theorem t31439_ok : checkTreeNode 12 85 9 [1,3,0,0,0,6,7,5,8,0,2] [] [] t31439 = true := by
  decide +kernel
def t31438 : CertTree := (.branch false t59368 [(2,t59369),(3,t59370),(8,t59371),(9,t59372)])
theorem t31438_ok : checkTreeNode 12 85 9 [1,3,0,0,8,6,7,5,0,0,2] [] [] t31438 = true := by
  dsimp only [t31438, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t59368_ok,t59369_ok,t59370_ok,t59371_ok,t59372_ok]
  decide +kernel
def t31437 : CertTree := (.branch false t59363 [(2,t59364),(4,t59365),(8,t59366),(9,t59367)])
theorem t31437_ok : checkTreeNode 12 85 9 [1,3,0,8,0,6,7,5,0,0,2] [] [] t31437 = true := by
  dsimp only [t31437, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t59363_ok,t59364_ok,t59365_ok,t59366_ok,t59367_ok]
  decide +kernel
def t31436 : CertTree := (.conflictDup 0 3 6 8)
theorem t31436_ok : checkTreeNode 12 85 9 [1,3,8,0,0,6,7,5,0,0,2] [] [] t31436 = true := by
  decide +kernel
def t31435 : CertTree := (.dual 48 [(2,p 0x2eb96940b49c4a4c44f34518828c2),(1,p 0x175cb4a04a4e3cd2c418820c2),(2,p 0xbae5a503cd24418820c2),(3,p 0x2e5a5234b1c318818c2),(1,p 0x2d4a162108)] [])
theorem t31435_ok : checkTreeNode 12 85 9 [1,3,0,0,0,6,7,5,0,0,2] [8] [] t31435 = true := by
  decide +kernel
def t15668 : CertTree := (.advance 9 11 t31495)
theorem t15668_ok : checkTreeNode 12 85 8 [1,3,0,7,0,0,0,5,0,6,2] [] [] t15668 = true := by
  dsimp only [t15668, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t31495_ok]
  decide +kernel
def t15667 : CertTree := (.dual 8 [(1,p 0x172d282289a58a41842082102),(2,p 0x25291e6962108),(2,p 0x79a294a)] [])
theorem t15667_ok : checkTreeNode 12 85 8 [1,3,7,0,0,0,0,5,0,6,2] [] [] t15667 = true := by
  decide +kernel
def t15666 : CertTree := (.dual 48 [(2,p 0x2e5a505d344f34518828c2),(1,p 0x2e5a504d13cd2c418820c2),(2,p 0x2e5a504513cd24418820c2),(3,p 0x5a5244f34b1c318818c2),(1,p 0x1e6962108)] [])
theorem t15666_ok : checkTreeNode 12 85 8 [1,3,0,0,0,0,0,5,0,6,2] [7] [] t15666 = true := by
  decide +kernel
def t15651 : CertTree := (.branch false t31447 [(2,t31448),(3,t31449),(4,t31450),(6,t31451),(8,t31452)])
theorem t15651_ok : checkTreeNode 12 85 8 [1,3,0,0,0,6,0,5,0,7,2] [] [] t15651 = true := by
  dsimp only [t15651, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t31447_ok,t31448_ok,t31449_ok,t31450_ok,t31451_ok,t31452_ok]
  decide +kernel
def t15650 : CertTree := (.branch false t31441 [(2,t31442),(3,t31443),(4,t31444),(6,t31445),(9,t31446)])
theorem t15650_ok : checkTreeNode 12 85 8 [1,3,0,0,0,6,0,5,7,0,2] [] [] t15650 = true := by
  dsimp only [t15650, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t31441_ok,t31442_ok,t31443_ok,t31444_ok,t31445_ok,t31446_ok]
  decide +kernel
def t15649 : CertTree := (.branch false t31435 [(2,t31436),(3,t31437),(4,t31438),(8,t31439),(9,t31440)])
theorem t15649_ok : checkTreeNode 12 85 8 [1,3,0,0,0,6,7,5,0,0,2] [] [] t15649 = true := by
  dsimp only [t15649, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t31435_ok,t31436_ok,t31437_ok,t31438_ok,t31439_ok,t31440_ok]
  decide +kernel
end Pure12L85
